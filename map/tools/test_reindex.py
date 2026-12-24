#!/usr/bin/env python3
"""Test the partial index rebuild on a library of four files, with a stand-in for Lean."""
import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import leanindex
import reindex

# D needs C, and C needs B. Nothing needs A.
LIBRARY = {"math/A.lean": "", "math/B.lean": "", "math/C.lean": "import math.B\n", "physics/D.lean": "import math.C\n"}
A, B, C, D = LIBRARY


class PartialRebuild(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.lean = self.root / "lean"
        for module in (leanindex, reindex):
            patch = mock.patch.object(module, "LEAN", self.lean)
            patch.start()
            self.addCleanup(patch.stop)
        fixed = ["results.tsv", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "checks/results.py",
                 *(f"checks/{name}.lean" for name in ("MapIndex", "Audit", "AuditMath"))]
        listed = {"math/All.lean": "import math.A\nimport math.B\nimport math.C\n",
                  "physics/All.lean": "import physics.D\n"}
        for name, text in {**dict.fromkeys(fixed, ""), **listed, **LIBRARY}.items():
            self.write(self.lean / name, text)

    def write(self, path, text, age=None):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        if age is not None:
            os.utime(path, (age, age))

    def edges(self):
        return reindex.project_imports(set(LIBRARY))

    def build(self, spare={}):
        """Copy each source as if Lean compiled it. Return the compiled files in order."""
        compiled = []

        def lean(*args, cwd):
            compiled.append(args[-1])
            Path(args[-2]).write_text((cwd / args[-1]).read_text())
        reindex.build(set(LIBRARY), self.edges(), leanindex.hashes(), spare, self.root / "work", lean, 2)
        return compiled

    def test_importers_get_new_entries_and_their_imports_are_compiled(self):
        self.assertEqual(reindex.select({C}, self.edges()), ({C, D}, {B, C, D}))
        self.assertEqual(reindex.select({"math/Removed.lean"}, self.edges()), (set(), set()))

    def test_a_change_to_the_audits_or_to_lean_needs_a_full_build(self):
        old = leanindex.hashes()
        self.write(self.lean / A, "-- new\n")
        self.write(self.lean / "results.tsv", "new")
        self.assertEqual(reindex.changed_files(old, leanindex.hashes()), ({A}, True))
        for name in ("checks/Audit.lean", "lean-toolchain"):
            self.write(self.lean / name, "new")
            with self.assertRaisesRegex(SystemExit, name + ".*full build"):
                reindex.changed_files(old, leanindex.hashes())
            self.write(self.lean / name, "")

    def test_every_file_must_be_listed(self):
        self.write(self.lean / "math/New.lean", "")
        with self.assertRaisesRegex(SystemExit, "does not list math/New.lean"):
            self.edges()

    def test_only_outdated_files_are_compiled_and_imports_come_first(self):
        first = self.build()
        self.assertEqual(set(first), set(LIBRARY))
        self.assertEqual([f for f in first if f != A], [B, C, D])
        self.assertEqual(self.build(), [])
        self.write(self.lean / B, "-- new\n")
        self.assertEqual(self.build(), [B, C, D])
        self.write(self.lean / "lean-toolchain", "new")
        self.assertEqual(set(self.build()), set(LIBRARY))

    def test_a_failed_build_stops_and_leaves_no_valid_file(self):
        def lean(*args, cwd):
            if args[-1] == C:
                raise SystemExit("Lean failed")
            Path(args[-2]).write_text("")
        with self.assertRaisesRegex(SystemExit, "Lean failed"):
            reindex.build(set(LIBRARY), self.edges(), leanindex.hashes(), {}, self.root / "work", lean, 2)
        again = self.build()
        self.assertTrue({C, D} <= set(again) and B not in again)

    def test_another_build_is_used_only_where_it_is_current(self):
        src, obj = self.root / "src", self.root / "obj"
        for age, (f, text) in enumerate(LIBRARY.items(), 1):
            self.write(src / f, text, 0)
            self.write((obj / f).with_suffix(".olean"), "compiled", age)

        def usable():
            return set(reindex.finished(set(LIBRARY), self.edges(), src, obj))
        self.assertEqual(usable(), set(LIBRARY))
        # B was compiled again after C, so C and D may rest on the old B.
        self.write((obj / B).with_suffix(".olean"), "compiled", 9)
        self.assertEqual(usable(), {A, B})
        self.write((obj / B).with_suffix(".olean"), "compiled", 2)
        self.write(src / C, "import math.B\n", 8)
        self.assertEqual(usable(), {A, B})
        self.write(src / C, "import math.B\n-- other\n", 0)
        self.assertEqual(usable(), {A, B})

        # A later change is compiled here and does not touch the other build.
        spare = reindex.finished(set(LIBRARY), self.edges(), src, obj)
        self.assertEqual(self.build(spare), [C, D])
        self.assertEqual(self.build(), [])
        self.write(self.lean / B, "-- new\n")
        self.build()
        self.assertEqual((obj / B).with_suffix(".olean").read_text(), "compiled")

    def test_only_files_with_changed_results_are_affected_by_the_registry(self):
        old = "id\tdeclaration\tfile\tnote\nM1\tx\tmath/A.lean\told\nM2\ty\tmath/B.lean\tsame\n"
        new = "id\tdeclaration\tfile\tnote\nM1\tx\tmath/A.lean\tnew\nM2\tz\tmath/C.lean\tsame\n"
        self.assertEqual(reindex.registered_files(old, new), {B, C})

    def test_entries_are_replaced_only_after_the_unchanged_files_agree(self):
        old = {"math/A:a": {"line": 1}, "math/B:b": {"line": 1}, "math/C:c": {"line": 1}, "math/Removed:r": {"line": 1}}
        fresh = {"math/B:b": {"line": 1}, "math/C:c": {"line": 2}, "math/C:n": {"line": 3}, "physics/D:d": {"line": 1}}

        def merge():
            return reindex.merge(old, fresh, {C, D}, {B, C, D}, set(LIBRARY))
        self.assertEqual(merge(), {"math/A:a": {"line": 1}, **fresh})
        self.assertEqual(list(merge()), sorted(merge()))
        old["math/B:b"] = {"line": 5}
        with self.assertRaisesRegex(SystemExit, "1 unchanged files got different entries, among them math/B.lean"):
            merge()

    def test_two_files_cannot_declare_the_same_public_name(self):
        self.write(self.lean / A, "theorem same : True := trivial\n")
        self.write(self.lean / C, "import math.B\ntheorem same : True := trivial\n")
        old, fresh = {"math/A:same": {"line": 1}}, {"math/C:same": {"line": 2}}
        with self.assertRaisesRegex(SystemExit, "math/C:same and math/A:same have the same name"):
            reindex.merge(old, fresh, {C, D}, {B, C, D}, set(LIBRARY))
        self.write(self.lean / A, "private theorem same : True := trivial\n")
        self.assertEqual(len(reindex.merge(old, fresh, {C, D}, {B, C, D}, set(LIBRARY))), 2)


if __name__ == "__main__":
    unittest.main()

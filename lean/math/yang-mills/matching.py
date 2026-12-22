"""Prepare the pinned November matching definitions for Lean 4.33.

The release uses Lean 4.32. Only proof scripts in the temporary copy
change. The digest covers the original contents of the entire local
import closure of YangMills.PerturbativeMatching.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys

# OpenAI-YM-20261104, commit c1bb5a5566b2bad9d593980d470439f815895317.
DIGEST = "f38138dc3465219b5025aeb6611a59125a3b4c222636d253f61750011eefa066"
# Four goals now close before the last tactic. Give the fifth proof
# the unique contributing term of the sum explicitly.
EDITS = {
    "YM.Euclid.Comparator": (
        "Register.coord]; exact one_smul _ _,", "Register.coord],"),
    "YM.MS.LandauMatch": (
        "ring_nf; exact Or.inl rfl", "ring_nf"),
    "YM.Next.MAXWELL.Caps": (
        "Register.coord]; exact (L.level p.1).coords.symm_apply_apply _", "Register.coord]"),
    "YM.MS.Wilson.DyedAction": (
        "by simp [Gauge.conjugate,Maurer.runmat]; rfl", "by simp [Gauge.conjugate,Maurer.runmat]"),
    "YM.Next.MAXWELL.Fusion": (
        "rw [← h]; simp", """rw [← h, Finset.sum_eq_single a]
      · exact if_pos rfl
      · intro b _ hba
        exact if_neg fun h' => hba (Option.some.inj (e.injective h').symm)
      · simp"""),
}


def path(name):
    return Path(name.replace(".", "/") + ".lean")


def prepare(source, build):
    modules = {}

    def visit(name):
        if name in modules or name.split(".")[0] in {"Mathlib", "Lean", "Init", "Std"}:
            return
        raw = (source / path(name)).read_bytes()
        for dep in re.findall(r"^(?:public )?import (?:all )?([\w.]+)", raw.decode(), re.M):
            visit(dep)
        modules[name] = raw

    visit("YangMills.PerturbativeMatching")
    manifest = "".join(f"{name} {sha256(modules[name]).hexdigest()}\n" for name in sorted(modules))
    if sha256(manifest.encode()).hexdigest() != DIGEST:
        raise SystemExit("Unexpected November matching sources. See docs/README.md for the pinned revision.")
    for name, raw in modules.items():
        text = raw.decode()
        if name in EDITS:
            before, after = EDITS[name]
            if text.count(before) != 1:
                raise SystemExit(f"Unexpected proof script in {name}")
            text = text.replace(before, after)
        target = build / path(name)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")
        print(target.relative_to(build).with_suffix(""))


if __name__ == "__main__":
    prepare(Path(sys.argv[1]), Path(sys.argv[2]))

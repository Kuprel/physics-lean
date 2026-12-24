#!/usr/bin/env python3
"""Index the current Lean files and the declarations linked from the essay and map."""
import csv
import json
import os
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SITE = Path(os.environ.get("SITE", ROOT))
INDEX = SITE / "info" / "lean-sources.json"
sys.path.insert(0, str(ROOT / "map" / "tools"))
import leanindex


def checked_proofs():
    path = ROOT / "map" / "tools" / "decls.json"
    if not path.exists():
        raise SystemExit("Build the Lean index with python3 -B map/tools/leanindex.py first.")
    data = json.loads(path.read_text(encoding="utf-8"))
    if data["sources"] != leanindex.hashes():
        raise SystemExit("Lean sources changed. Run python3 -B map/tools/reindex.py before updating the essay.")
    return data


def source_index(section, data):
    """Use full declaration names so two namespaces can share a short name."""
    files = {
        source[:-5]: digest[:12] for source, digest in sorted(data["sources"].items())
        if source.startswith(("math/", "physics/")) and not source.endswith("/All.lean")
    }
    declarations = data["declarations"]
    lines = {}
    refs = set(re.findall(r'data-lean="([^"]+)"', section))
    with (ROOT / "lean" / "results.tsv").open(encoding="utf-8") as registry:
        for row in csv.DictReader(registry, delimiter="\t"):
            if not row["id"].startswith("L"):
                refs.add(row["file"][:-5] + ":" + row["declaration"])
    for ref in sorted(refs):
        if ref not in declarations or ref.partition(":")[0] not in files:
            raise ValueError(f"No checked declaration for {ref}")
        lines[ref] = declarations[ref]["line"]
    if not files or not lines:
        raise ValueError("Missing proof sources or references")
    return {"files": files, "lines": lines}


def template():
    section = (HERE / "checked.html").read_text(encoding="utf-8")
    path = Path(os.environ.get("FILLS", HERE / "fills.json"))
    for key, val in json.loads(path.read_text(encoding="utf-8")).items():
        section = section.replace("{{" + key + "}}", val)
    return section


def publish(path, text, check):
    if check:
        if not path.exists() or path.read_text(encoding="utf-8") != text:
            raise SystemExit(f"Regenerate {path.relative_to(SITE)} with python3 -B tools/insert_checked.py")
    else:
        path.write_text(text, encoding="utf-8")


def publish_index(index, check):
    publish(INDEX, json.dumps(index, indent=2, ensure_ascii=False) + "\n", check)
    print(f'{len(index["files"])} Lean files, {len(index["lines"])} checked statement links')


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    publish_index(source_index(template(), checked_proofs()), args.check)

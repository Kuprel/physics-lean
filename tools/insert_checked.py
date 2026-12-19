#!/usr/bin/env python3
"""Refresh the source viewer and the Checked by machine section from the Lean index."""
import argparse
import re

from mksources import ROOT, SITE, checked_proofs, publish, publish_index, source_index, template

START = "<!-- ================= CHECKED BY MACHINE ================= -->\n"
END = "<!-- ================= SOURCES ================= -->"


def render(html, section, counts):
    for key, val in counts.items():
        section = section.replace("{{" + key + "}}", val)
    missing = re.findall(r"\{\{[A-Z0-9_]+\}\}", section)
    if missing:
        raise ValueError(f"Unfilled placeholders {missing}")
    section = re.sub(r"\n[ \t]*\n(?=[ \t]*<li>)", "\n", section)
    if html.count(START) != 1 or html.count(END) != 1 or html.index(START) >= html.index(END):
        raise ValueError("Missing or out-of-order source section boundaries")
    return html[:html.index(START) + len(START)] + section + html[html.index(END):]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    page = SITE / "info" / "essay.html"
    data = checked_proofs()
    section = template()
    index = source_index(section, data)
    lean = ROOT / "lean"
    total = sum(len((lean / (name + ".lean")).read_text(encoding="utf-8").rstrip().splitlines())
                for name in index["files"])
    proofs = sum("logicalAxioms" in d for d in data["declarations"].values())
    counts = {
        "THEOREMS": f"{proofs:,}", "FILES": f'{len(index["files"]):,}', "LINES": f"{total:,}",
        "LEAN_VERSION": (lean / "lean-toolchain").read_text().strip().split(":v")[-1],
    }
    text = render(page.read_text(encoding="utf-8"), section, counts)
    if set(re.findall(r'data-lean="([^"]+)"', text)) - set(index["lines"]):
        raise ValueError("Source buttons outside the checked section need indexing")
    publish_index(index, args.check)
    publish(page, text, args.check)
    print(f"{proofs:,} named proofs in {total:,} lines")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Build the two Claude artifacts, the proof map and the essay, from a commit.

Run python3 -B tools/artifacts.py OUT after committing the regenerated index.
OUT/map-page and OUT/essay-page then hold everything each artifact serves.
Publish each folder in replace mode, so that files it no longer has go away.

An artifact can only load its own files. Links to other pages therefore go to
the public site, and the essay carries the Lean files that its index cites.
Each replacement must match the site exactly, or the build stops.
"""
import argparse
import io
import json
import re
import subprocess
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SITE = "https://kuprel.github.io/quantum/"
SOURCE = "https://github.com/Kuprel/quantum/tree/main/lean"
SHARED = ("header.css", "header.js", "links.js", "theme.js")
SHARDS = 32  # The essay loads one group of Lean files at a time.


def committed(revision):
    """Read a commit, so uncommitted edits cannot disagree with the index."""
    data = subprocess.run(["git", "archive", revision, "index.html", *SHARED, "info", "map",
                           "lean/math", "lean/physics"], cwd=ROOT, check=True, capture_output=True).stdout
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        return {m.name: tar.extractfile(m).read().decode("utf-8") for m in tar if m.isfile()}


def swap(text, old, new, count=1):
    if text.count(old) != count:
        raise SystemExit(f"Expected {count} of {old!r}, found {text.count(old)}. Update tools/artifacts.py.")
    return text.replace(old, new)


def unversioned(page):
    return re.sub(r'\?rev=[0-9a-f]{10}(?=")', "", page)


def compact(data, **kwargs):
    return json.dumps(data, ensure_ascii=False, **kwargs)


def shared(site):
    pages = {name: site[name] for name in SHARED}
    pages["header.js"] = swap(pages["header.js"], "link.href = root + path;",
                              f"link.href = page === 'map' && path[0] === '#' ? path : '{SITE}' + path;")
    pages["links.js"] = swap(pages["links.js"], "'info/essay.html#lean/'", f"'{SITE}info/essay.html#lean/'")
    # The viewer sets data-theme. Keep it until the reader picks a theme here.
    pages["theme.js"] = swap(pages["theme.js"], "else root.removeAttribute('data-theme');",
                             "else if (value === 'system') root.removeAttribute('data-theme');")
    return pages


def proof_map(site):
    page = unversioned(site["index.html"])
    out = {"index.html": page, **shared(site)}
    for name in re.findall(r'"(map/[\w-]+\.(?:js|css))"', page):
        out[name] = site[name]
    for name in ("map/app.js", "map/catalogue.js"):
        out[name] = re.sub(r'href="(?=status/|info/)', f'href="{SITE}', out[name])
    return out


def essay(site):
    index = json.loads(site["info/lean-sources.json"])
    files = sorted({ref.split(":")[0] for ref in index["lines"]} | {"physics/Axioms"})
    shard = {file: i * SHARDS // len(files) for i, file in enumerate(files)}

    page = unversioned(site["info/essay.html"])
    for name in (*SHARED, "map/status-data.js"):
        page = swap(page, f'"../{name}"', f'"{name.split("/")[-1]}"')
    page = swap(page, ' data-src="../map/catalogue-data.js"', "")
    page = swap(page, "<p>Choose a file from the math or physics library to read it here.</p>",
                f"<p>Choose one of the {len(files)} files that the essay and the proof map cite to read it here. "
                f'The <a href="{SOURCE}">whole library</a> is on GitHub.</p>')
    page = page.replace('href="spheres.html', f'href="{SITE}info/spheres.html').replace('href="../', f'href="{SITE}')
    if '"../' in page:
        raise SystemExit("The essay still has a relative link out of the artifact.")

    app = swap(site["info/app.js"], "await load('../lean/' + file + '.lean?rev=' + files[file], 'text');",
               "(await load('lean/' + files[file] + '.json', 'json'))[file];")
    app = swap(app, "load('lean-sources.json?rev=' + (revision || 'main'), 'json', { cache: 'no-cache' })",
               "load('lean-sources.json', 'json')")
    out = {"index.html": page, "app.js": app, "styles.css": site["info/styles.css"],
           "status-data.js": site["map/status-data.js"], **shared(site),
           "lean-sources.json": compact({"files": shard, "lines": index["lines"]}, separators=(",", ":"))}
    for k in range(SHARDS):
        out[f"lean/{k}.json"] = compact({f: site[f"lean/{f}.lean"] for f in files if shard[f] == k}, indent=0)
    return out


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("out", type=Path, help="New or empty folder for the two artifacts")
    cli.add_argument("--revision", default="HEAD", help="Commit to publish")
    args = cli.parse_args()
    if args.out.exists() and any(args.out.iterdir()):
        cli.error(f"{args.out} is not empty")
    site = committed(args.revision)
    for folder, files in (("map-page", proof_map(site)), ("essay-page", essay(site))):
        for name, text in files.items():
            path = args.out / folder / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
        size = sum(len(text.encode("utf-8")) for text in files.values())
        print(f"{folder}: {len(files)} files, {size / 1e6:.1f} MB")


if __name__ == "__main__":
    main()

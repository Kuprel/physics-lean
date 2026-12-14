#!/usr/bin/env python3
"""Insert (or refresh) the "Checked by machine" section of the page.

Usage: insert_checked.py THEOREMS FILES LINES
Reads checked.html and fills.json (placeholder text) from this folder, and the
Lean bundle that mksources.py wrote, then edits /Users/kuprel/quantum/info/index.html.
Refuses to write if any reference button points at a name the bundle does not declare.
"""
import json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
SITE = os.environ.get('SITE', '/Users/kuprel/quantum')        # repository root
PAGE = os.path.join(SITE, 'info', 'index.html')
BUNDLE = os.path.join(SITE, 'info', 'lean-sources.json')
FILLS = os.environ.get('FILLS', os.path.join(HERE, 'fills.json'))

theorems, files, lines = sys.argv[1:4]
section = open(os.path.join(HERE, 'checked.html'), encoding='utf-8').read()
fills = json.load(open(FILLS, encoding='utf-8'))
fills.update({'THEOREMS': theorems, 'FILES': files, 'LINES': f'{int(lines):,}'})
for key, val in fills.items():
    section = section.replace('{{' + key + '}}', val)
left = re.findall(r'\{\{[A-Z0-9_]+\}\}', section)
if left:
    sys.exit(f'unfilled placeholders: {sorted(set(left))}')
section = re.sub(r'\n[ \t]*\n(?=[ \t]*<li>)', '\n', section)          # drop blank lines left by empty fills
if '—' in section or '–' in section:
    sys.exit('dash found in section text')

# every reference must resolve to a declaration in the named file
bundle = {r['file']: r['text'] for r in json.load(open(BUNDLE, encoding='utf-8'))}
bad = []
for ref in re.findall(r'data-lean="([^"]+)"', section):
    f, name = ref.split(':')
    pat = r'^(?:private |protected |noncomputable )*(?:theorem|lemma|def|structure|abbrev)\s+' + re.escape(name) + r"(?![\w'.])"
    if f not in bundle or not re.search(pat, bundle[f], re.M):
        bad.append(ref)
if bad:
    sys.exit('references that do not resolve: ' + ', '.join(bad))
n_refs = len(re.findall(r'data-lean="', section))

html = open(PAGE, encoding='utf-8').read()

# 1. the section itself, before Sources
MARK = '<!-- ================= CHECKED BY MACHINE ================= -->\n'
SRC = '<!-- ================= SOURCES ================= -->'
if MARK in html:
    a = html.index(MARK)
    b = html.index(SRC)
    html = html[:a] + html[b:]
assert html.count(SRC) == 1
html = html.replace(SRC, MARK + section + SRC)

# 2. navigation
nav_old = '    <li><a href="#ledger">The ledger</a></li>\n'
nav_new = nav_old + '    <li><a href="#checked">Checked by machine</a></li>\n'
if '#checked">Checked by machine' not in html:
    assert html.count(nav_old) == 1
    html = html.replace(nav_old, nav_new)

# 3. the search description (kept under 600 characters)
desc = ("An interactive explainer for college students that rebuilds quantum theory from five plain axioms "
        "about probability and information, then adds four axioms about space and time and follows them to "
        "relativity, particles, forces, gravity and the charges of quarks and electrons. Readers drag sliders "
        "to steer a Bloch sphere, dial entanglement and balance particle charges, and can read the Lean proofs "
        "that check each step by machine. A long article with figures and equations, also called a quantum "
        "reconstruction or an axiomatic derivation of physics.")
assert len(desc) < 600, len(desc)
html, n = re.subn(r'<meta name="claude:search" content="[^"]*">', f'<meta name="claude:search" content="{desc}">', html)
assert n == 1

# 4. pointers from the two "did not prove" lists
p1_old = '''  <h3>What this page did not prove</h3>
  <ul class="plain">
'''
p1_new = p1_old + '''    <li>The steps that were shown have since been checked by a proof-checking program. <a href="#checked">Checked by machine</a> lists what it confirmed and what it took as given.</li>
'''
if 'have since been checked by a proof-checking program' not in html:
    assert html.count(p1_old) == 1
    html = html.replace(p1_old, p1_new)

p2_old = '''    <li>H is a conjecture. So is everything said about what lies beyond the Planck length.</li>
  </ul>
'''
p2_new = '''    <li>H is a conjecture. So is everything said about what lies beyond the Planck length.</li>
    <li>The next section repeats the algebra of Steps 6 to 11 in a proof checker. That removes slips of logic. It does not remove any item from this list.</li>
  </ul>
'''
if 'repeats the algebra of Steps 6 to 11' not in html:
    assert html.count(p2_old) == 1
    html = html.replace(p2_old, p2_new)

# 5. one sentence in the opening paragraph
h_old = 'and eight figures let you try the ideas by hand.</p>'
h_new = ('and eight figures let you try the ideas by hand. Much of the reasoning has also been checked line by line '
         'by a proof-checking program, and <a href="#checked">a section near the end</a> says exactly which parts.</p>')
if 'checked line by line by a proof-checking program' not in html:
    assert html.count(h_old) == 1
    html = html.replace(h_old, h_new)

open(PAGE, 'w', encoding='utf-8').write(html)
print(f'section written: {len(section)} bytes, {n_refs} references, description {len(desc)} chars, page {len(html.encode())} bytes')

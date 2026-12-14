#!/usr/bin/env python3
"""Index every declaration of the Lean project and which project declarations each one uses.

Writes decls.json next to this file:
  { "Module:name": {"kind": "theorem", "line": 12, "uses": ["Module:other", ...]} , ... }

`uses` is found by reading the text of each declaration and resolving every identifier in it
against the project's own names (current namespace, opened namespaces, qualified names).
"""
import json, os, re, sys

ROOT = os.path.join(os.path.dirname(__file__), '..', '..', 'lean', 'FromAxioms')
DECL = re.compile(
    r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*'
    r'(theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+([^\s:({\[]+)', re.M)
IDENT = re.compile(r"[A-Za-z_Ͱ-Ͽᴀ-ᶿ⁰-₟][\w'Ͱ-Ͽ⁰-₟ᵢ-ᵪ]*"
                   r"(?:\.[A-Za-z_Ͱ-Ͽ][\w'Ͱ-Ͽ⁰-₟]*)*")


def strip_comments(text):
    """Blank out comments, keeping line numbers."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith('/-', i):
            depth += 1; out.append('  '); i += 2; continue
        if depth and text.startswith('-/', i):
            depth -= 1; out.append('  '); i += 2; continue
        if depth:
            out.append('\n' if text[i] == '\n' else ' '); i += 1; continue
        if text.startswith('--', i):
            j = text.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        out.append(text[i]); i += 1
    return ''.join(out)


def parse(module, text):
    code = strip_comments(text)
    # namespace stack by position
    events = []
    for m in re.finditer(r'^(namespace|end|open)\s+([^\n]*)$', code, re.M):
        events.append((m.start(), m.group(1), m.group(2).strip()))
    decls = [(m.start(), m.group(1), m.group(2)) for m in DECL.finditer(code)]
    items, stack, opens, ei = [], [], [], 0
    bounds = [d[0] for d in decls] + [len(code)]
    for k, (pos, kind, name) in enumerate(decls):
        while ei < len(events) and events[ei][0] < pos:
            _, what, arg = events[ei]; ei += 1
            if what == 'namespace':
                stack.append(arg)
            elif what == 'end' and stack and arg == stack[-1].split('.')[-1] or \
                    (what == 'end' and stack and arg == stack[-1]):
                stack.pop()
            elif what == 'open':
                opens += [a for a in re.split(r'\s+', arg) if a and a not in ('in', 'scoped')]
        ns = '.'.join(stack)
        full = (ns + '.' if ns else '') + name
        body = code[pos:bounds[k + 1]]
        items.append(dict(module=module, kind=kind, name=name, full=full, ns=ns,
                          opens=list(opens), line=code.count('\n', 0, pos) + 1, body=body))
    return items


def main():
    items = []
    with open(ROOT + '.lean', encoding='utf-8') as root:
        modules = sorted(re.findall(r'^import FromAxioms\.(\w+)$', root.read(), re.M))
    for module in modules:
        with open(os.path.join(ROOT, module + '.lean'), encoding='utf-8') as source:
            items += parse(module, source.read())
    by_full = {}
    for it in items:
        by_full.setdefault(it['full'], it)
    out = {}
    for it in items:
        uses = set()
        cands_ns = [it['ns']] + ['.'.join(it['ns'].split('.')[:k]) for k in range(1, it['ns'].count('.') + 1)]
        cands_ns += it['opens'] + ['FromAxioms.' + o for o in it['opens']] + ['FromAxioms', '']
        for tok in set(IDENT.findall(it['body'])):
            for ns in cands_ns:
                full = (ns + '.' if ns else '') + tok
                hit = by_full.get(full)
                if hit and hit is not it:
                    uses.add(hit['module'] + ':' + hit['full'].split('FromAxioms.' + hit['module'] + '.', 1)[-1])
                    break
        key = it['module'] + ':' + it['full'].split('FromAxioms.' + it['module'] + '.', 1)[-1]
        out[key] = dict(kind=it['kind'], line=it['line'], uses=sorted(uses))
    json.dump(out, open(os.path.join(os.path.dirname(__file__), 'decls.json'), 'w'), indent=0, ensure_ascii=False)
    mods = {}
    for k, v in out.items():
        m = k.split(':')[0]
        mods.setdefault(m, [0, 0])
        mods[m][0] += 1
        mods[m][1] += v['kind'] in ('theorem', 'lemma')
    print(len(out), 'declarations;', sum(v[1] for v in mods.values()), 'theorems;', len(mods), 'modules')
    print(' '.join('%s=%d' % (m, v[1]) for m, v in mods.items()))


if __name__ == '__main__':
    main()

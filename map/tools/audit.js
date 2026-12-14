// Print, for each checked box, its claims next to the actual Lean statements it names.
// usage: node tools/audit.js data-1.js [maxChars]
const vm = require('vm'), fs = require('fs'), path = require('path');
const w = {}; const ctx = vm.createContext({ window: w, String });
for (const f of ['data-1.js', 'data-2.js', 'data-3.js', 'data-4.js']) vm.runInContext(fs.readFileSync(path.join(__dirname, '..', f), 'utf8'), ctx);
const {declarations: decls} = JSON.parse(fs.readFileSync(path.join(__dirname, 'decls.json'), 'utf8'));
const which = process.argv[2], MAX = +(process.argv[3] || 520);
const only = new Set((fs.readFileSync(path.join(__dirname, '..', which), 'utf8').match(/id: '([^']+)'/g) || []).map(s => s.slice(5, -1)));
const byId = {}; w.MAP_NODES.forEach(n => byId[n.id] = n);
const LEAN = path.join(__dirname, '..', '..', 'lean', 'FromAxioms');
const cache = {};
function sig(ref) {
  const [mod, name] = ref.split(':'); const d = decls[ref];
  if (!d) return '(not found)';
  const lines = cache[mod] || (cache[mod] = fs.readFileSync(path.join(LEAN, mod + '.lean'), 'utf8').split('\n'));
  let s = '';
  for (let i = d.line - 1; i < Math.min(lines.length, d.line + 40); i++) { s += lines[i] + ' '; if (/:=\s*(by)?\s*$/.test(lines[i]) || /:=/.test(lines[i]) && i > d.line - 1) break; }
  s = s.replace(/\s+/g, ' ').replace(/:=.*$/, '').trim();
  return s.length > MAX ? s.slice(0, MAX) + ' …' : s;
}
w.MAP_NODES.filter(n => n.k === 'pr' && only.has(n.id)).forEach(n => {
  console.log('\n## ' + n.id + ' | ' + n.t);
  console.log('deps: ' + (n.d || []).map(d => { const id = d.replace('~', ''); return d + '[' + byId[id].k + ']'; }).join(', '));
  console.log('X: ' + n.x);
  if (n.g) console.log('G: ' + n.g);
  (n.lean || []).forEach(r => console.log('  • ' + r + ' :: ' + sig(r)));
});

(() => {
  // Keep bookmarks into the original essay and its Lean source viewer working.
  function followBookmark() {
    const id = location.hash.slice(1);
    if (id && id !== 'top' && !document.getElementById(id)) {
      location.replace('essay.html' + location.search + location.hash);
    }
  }
  followBookmark();
  addEventListener('hashchange', followBookmark);

  const flip = document.getElementById('flip');
  function turn() {
    const t = flip.valueAsNumber / 100;
    document.getElementById('coin-zero').setAttribute('cy', 35 + 136 * t);
    document.getElementById('coin-one').setAttribute('cy', 171 - 136 * t);
    document.getElementById('qubit-pair').setAttribute('transform', `rotate(${180 * t} 290 103)`);
    document.getElementById('progress').value = flip.value + '%';
  }
  flip.addEventListener('input', turn);
  turn();

  const audit = window.MAP_STATUS?.proofAudit;
  if (audit) {
    const results = Object.values(audit.results);
    const math = results.filter(r => r.inputs.length === 0).length;
    document.getElementById('total-results').textContent = results.length;
    document.getElementById('math-results').textContent = math;
    document.getElementById('physics-results').textContent = results.length - math;
  }
})();

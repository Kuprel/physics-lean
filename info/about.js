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
  const percent = new Intl.NumberFormat('en-US', { style: 'percent', maximumFractionDigits: 2 });
  function turn() {
    const t = flip.valueAsNumber / 100;
    document.getElementById('coin-zero').setAttribute('cy', 35 + 136 * t);
    document.getElementById('coin-one').setAttribute('cy', 171 - 136 * t);
    document.getElementById('qubit-pair').setAttribute('transform', `rotate(${180 * t} 290 103)`);
    const classical = percent.format(t);
    const quantum = percent.format(Math.sin(Math.PI * t / 2) ** 2);
    document.getElementById('progress').value = classical;
    document.getElementById('coin-chance').textContent = classical;
    document.getElementById('qubit-chance').textContent = quantum;
    flip.setAttribute('aria-valuetext', `${classical} of a flip. Chance of reading 1 from 0 is ${classical} for the classical bit and ${quantum} for the qubit.`);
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

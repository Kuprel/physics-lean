/* Keep source lines tied to the revision that supplied them. */
(() => {
  const repo = 'https://github.com/kuprel/physics-lean';
  function lean(file, line, revision = window.MAP_STATUS?.proofAudit?.snapshot) {
    return `${repo}/blob/${revision || 'main'}/lean/${file}#L${line}`;
  }
  const reader = ref => 'info/essay.html#lean/' + encodeURIComponent(ref);
  window.ProofLinks = { repo, lean, reader };
})();

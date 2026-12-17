/* Apply the preference before the first paint. With no override the site's
   prefers-color-scheme rules follow changes to the system automatically. */
(() => {
  const key = 'physics-lean.theme';
  const root = document.documentElement;
  function preference() {
    const override = new URLSearchParams(location.search).get('theme');
    if (override === 'light' || override === 'dark' || override === 'system') return override;
    try { return localStorage.getItem(key); } catch { return null; }
  }
  function apply(value) {
    if (value === 'light' || value === 'dark') root.dataset.theme = value;
    else root.removeAttribute('data-theme');
  }
  apply(preference());

  document.addEventListener('DOMContentLoaded', () => {
    const header = document.querySelector('.site-header');
    if (!header) return;
    const group = document.createElement('div');
    group.className = 'theme-switch';
    group.setAttribute('role', 'radiogroup');
    group.setAttribute('aria-label', 'Color theme');
    const controls = new Map();
    for (const [value, name, icon] of [
      ['system', 'System', '<rect x="2" y="4" width="20" height="13" rx="2"/><path d="M12 17v4m-4 0h8"/>'],
      ['light', 'Light', '<circle cx="12" cy="12" r="4"/><path d="M12 2v2m0 16v2M2 12h2m16 0h2M5 5l1.5 1.5m11 11L19 19M5 19l1.5-1.5m11-11L19 5"/>'],
      ['dark', 'Dark', '<path d="M20.7 14.3A9 9 0 0 1 9.7 3.3a9 9 0 1 0 11 11Z"/>']
    ]) {
      const label = document.createElement('label');
      label.title = value === 'system' ? 'Use system theme' : name + ' mode';
      label.innerHTML = '<input type="radio" name="theme" value="' + value + '" aria-label="' + name + '">' +
        '<span><svg viewBox="0 0 24 24" aria-hidden="true">' + icon + '</svg></span>';
      controls.set(value, label.firstElementChild);
      group.append(label);
    }
    function sync() {
      apply(preference());
      controls.get(root.dataset.theme || 'system').checked = true;
    }
    group.addEventListener('change', event => {
      const value = event.target.value;
      const url = new URL(location.href);
      if (url.searchParams.has('theme')) {
        url.searchParams.delete('theme');
        history.replaceState(history.state, '', url);
      }
      apply(value);
      try {
        if (value === 'system') localStorage.removeItem(key);
        else localStorage.setItem(key, value);
      } catch { /* The toggle still works without persistent storage. */ }
    });
    header.append(group);
    sync();
    addEventListener('storage', event => { if (event.key === key || event.key === null) sync(); });
    addEventListener('pageshow', event => { if (event.persisted) sync(); });
  });
})();

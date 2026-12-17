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
    const scheme = matchMedia('(prefers-color-scheme: dark)');
    const sun = '<circle cx="12" cy="12" r="4"/><path d="M12 2v2m0 16v2M2 12h2m16 0h2M5 5l1.5 1.5m11 11L19 19M5 19l1.5-1.5m11-11L19 5"/>';
    const moon = '<path d="M20.7 14.3A9 9 0 0 1 9.7 3.3a9 9 0 1 0 11 11Z"/>';
    const button = document.createElement('button');
    button.type = 'button';
    button.className = 'theme-switch';

    function isDark() {
      return root.dataset.theme ? root.dataset.theme === 'dark' : scheme.matches;
    }
    function render() {
      const dark = isDark();
      const action = dark ? 'Switch to light mode' : 'Switch to dark mode';
      button.setAttribute('aria-label', action);
      button.title = action + ' · Shift-click to follow system settings';
      button.innerHTML = '<svg viewBox="0 0 24 24" aria-hidden="true">' + (dark ? sun : moon) + '</svg>';
    }
    function sync() {
      apply(preference());
      render();
    }
    button.addEventListener('click', event => {
      const value = event.shiftKey ? 'system' : isDark() ? 'light' : 'dark';
      const url = new URL(location.href);
      if (url.searchParams.has('theme')) {
        url.searchParams.delete('theme');
        history.replaceState(history.state, '', url);
      }
      apply(value);
      render();
      try {
        if (value === 'system') localStorage.removeItem(key);
        else localStorage.setItem(key, value);
      } catch { /* The toggle still works without persistent storage. */ }
    });
    header.append(button);
    sync();
    scheme.addEventListener('change', render);
    addEventListener('storage', event => { if (event.key === key || event.key === null) sync(); });
    addEventListener('pageshow', event => { if (event.persisted) sync(); });
  });
})();

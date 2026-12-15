/* The map updates the active tab as its hash changes. Other pages keep their own section selected. */
(() => {
  const header = document.querySelector('.site-header');
  const page = header.dataset.page;
  const root = page === 'map' ? '' : '../';
  const nav = document.createElement('nav');
  nav.className = 'views';
  nav.setAttribute('aria-label', 'Main navigation');
  for (const [id, label, path] of [
    ['map', 'Full map', '#map'],
    ['overview', 'Overview', '#overview'],
    ['list', 'List', '#list'],
    ['research', 'Research', '#research'],
    ['theorems', 'Theorems', '#theorems'],
    ['about', 'About', 'info/'],
    ['status', 'Status', 'status/']
  ]) {
    const link = document.createElement('a');
    link.id = 'view-' + id;
    link.href = root + path;
    link.textContent = label;
    if (id === page) link.setAttribute('aria-current', 'page');
    if (id === 'research') {
      const badge = document.createElement('b');
      badge.textContent = window.MAP_STATUS?.history?.at(-1)?.todoBonus ?? '';
      link.append(' ', badge);
    }
    nav.append(link);
  }
  header.append(nav);
})();

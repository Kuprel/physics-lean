/* The map updates the active tab as its hash changes. Other pages keep their own section selected. */
(() => {
  const header = document.querySelector('.site-header');
  const page = header.dataset.page;
  const root = page === 'map' ? '' : '../';
  const nav = document.createElement('nav');
  nav.className = 'views';
  nav.setAttribute('aria-label', 'Main navigation');
  const counts = window.MAP_STATUS?.history?.at(-1);
  const links = [
    ['map', 'Full map', '#map'],
    ['status', 'Status', 'status/'],
    ['overview', 'Overview', '#overview'],
    ['list', 'List', '#list'],
    ['proofs', 'Proof tasks', '#proofs', counts?.todoProofs],
    ['research', 'Unsolved', '#research', counts?.todoUnsolved],
    ['theorems', 'Theorems', '#theorems'],
    ['about', 'About', 'info/']
  ];
  // Keep the same reading order when the header wraps to two rows.
  const views = document.createElement('span'), work = document.createElement('span');
  nav.append(views, work);
  for (const [index, [id, label, path, count]] of links.entries()) {
    const link = document.createElement('a');
    link.id = 'view-' + id;
    link.href = root + path;
    link.textContent = label;
    if (id === page) link.setAttribute('aria-current', 'page');
    if (count != null) {
      const badge = document.createElement('b');
      badge.textContent = count;
      link.append(' ', badge);
    }
    (index < 4 ? views : work).append(link);
  }
  header.append(nav);
})();

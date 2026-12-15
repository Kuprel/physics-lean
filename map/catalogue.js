/* Browse the same claim IDs as the proof graph without making navigation links into premises. */
window.createCatalogue = function createCatalogue({ byId, kinds, esc, byPlace }) {
  const atlas = document.getElementById('atlas'), page = document.getElementById('catalogue');
  const branches = window.MAP_BRANCHES, tasks = window.MAP_TASKS, theorems = window.MAP_THEOREMS;
  const questions = tasks.filter(t => t.id), proofs = tasks.filter(t => !t.id);
  const proofSections = { critical: 'Critical Path', other: 'Other Solved' };
  const groups = (items, field = 'group') => [...new Set(items.map(t => t[field]).filter(Boolean))];
  const ranks = new Map(proofs.filter(t => t.section === proofSections.other).map((t, i) => [t, i + 1]));
  const totals = new Map(), related = new Map();
  for (const task of tasks) {
    // The node owns the question text. Nearby claims keep their research shortcuts.
    if (task.id) {
      const question = byId[task.id];
      if (!question) continue;
      question.x = task.text;
      question.question = task;
    }
    for (const id of task.id ? byId[task.id].related : [task.parent]) {
      if (!totals.has(id)) totals.set(id, { questions: 0, proofs: 0, tasks: [] });
      const entry = totals.get(id);
      entry[task.id ? 'questions' : 'proofs']++;
      entry.tasks.push(task);
    }
  }
  for (const n of Object.values(byId)) for (const id of n.related || []) {
    for (const [a, b] of [[id, n.id], [n.id, id]]) {
      if (!related.has(a)) related.set(a, []);
      related.get(a).push(b);
    }
  }
  const questionCount = id => totals.get(id)?.questions || 0;
  const proofCount = id => totals.get(id)?.proofs || 0;
  const tasksFor = id => totals.get(id)?.tasks || [];
  const plural = (count, label) => `${count} ${label}${count === 1 ? '' : 's'}`;
  const format = n => n.toLocaleString('en-US');
  const query = q => q.toLowerCase().trim().split(/\s+/).filter(Boolean);
  const match = (text, terms) => {
    const normalized = text.toLowerCase();
    return terms.every(word => normalized.includes(word));
  };
  const mapLink = id => `<a class="map-ref" href="#${id}" title="${esc(byId[id].t)}"><span class="sw ${byId[id].status}"></span>${esc(id)}</a>`;
  const taskLinks = id => {
    if (byId[id].k === 'op') return `<div class="task-links"><a class="question-link" href="#research/${id}">Read in Unsolved ↗</a></div>`;
    const t = totals.get(id);
    if (!t) return '';
    return '<div class="task-links">' +
      (t.questions ? `<a class="question-link" href="#research/${id}">${plural(t.questions, 'research question')} ↗</a>` : '') +
      (t.proofs ? `<a href="#proofs/${id}">${plural(t.proofs, 'proof task')} ↗</a>` : '') + '</div>';
  };

  // The overview is a subject index. Only the full graph draws proof arrows.
  function tile(id, label) {
    const n = byId[id], count = questionCount(id);
    const name = esc(label || n.l.replaceAll('|', ' '));
    const title = esc(`${n.t} · ${kinds[n.status]}`);
    return `<div class="landmark ${n.status}"><a class="claim" href="#${id}" title="${title}" aria-label="${title}">${name}</a>` +
      (count ? `<a class="question-count" href="#research/${id}" aria-label="${plural(count, 'research question')} for ${name}" title="${plural(count, 'research question')}">?${count > 1 ? ' ' + count : ''}</a>` : '') + '</div>';
  }
  function overview() {
    if (atlas.childElementCount) return;
    const axioms = prefix => Object.values(byId).filter(n => n.k === 'ax' && n.l.startsWith(prefix)).sort(byPlace)
      .map(n => `<a href="#${n.id}" title="${esc(n.t)}" aria-label="${esc(n.t)}"><b>${esc(n.l.split('|')[0])}</b>${esc(n.l.split('|').slice(1).join(' '))}</a>`).join('');
    const lanes = branches.map((branch, i) => {
      return `<section class="branch"><h3><span>${String(i + 1).padStart(2, '0')}</span>${esc(branch.title)}</h3>
        ${Object.entries(branch.landmarks).map(([id, label]) => tile(id, label)).join('')}
        <button aria-expanded="false" aria-controls="branch-results" aria-label="Expand ${esc(branch.title)}">
          <span>Show ${branch.more.length} more</span><span>Show less</span>
        </button></section>`;
    }).join('');
    const legend = [['strict', 'From axioms in Lean'], ['pr', 'Conditional'], ['ci', 'Cited'], ['as', 'Assumed'], ['op', 'Research']];
    const subjects = (view, title, items) => `<div class="frontier ${view}">
      <a href="#${view}"><span>${title}</span> <b>${items.length}</b></a>
      <div>${groups(items).map((g, i) => `<a href="#${view}/group-${i + 1}">${esc(g.replace(' from the nine axioms', ''))} <b>${items.filter(t => t.group === g).length}</b></a>`).join('')}
        ${view === 'proofs' ? `<a href="#proofs/other">Other Solved <b>${ranks.size}</b></a>` : ''}</div>
    </div>`;
    atlas.innerHTML = `<div class="atlas-inner">
      <div class="atlas-head"><h2>From nine axioms to physics</h2>
        <div class="atlas-key">${legend.map(([k, text]) => `<span title="${kinds[k]}"><i class="sw ${k}"></i>${text}</span>`).join('')}</div>
      </div>
      <div class="foundation">
        <a class="setting-link" href="#experimental-setting">The experimental setting</a>
        <div class="axiom-row"><div>${axioms('A')}</div><div>${axioms('S')}</div></div>
      </div>
      <div class="branches">${lanes}<section class="branch-results" id="branch-results" hidden></section></div>
      ${subjects('proofs', 'Proof tasks', proofs)}
      ${subjects('research', 'Unsolved', questions)}
      <div class="branches research-grid">${window.MAP_RESEARCH.map(g =>
        `<section class="branch"><h3>${esc(g.name)}</h3>${g.questions.map(q => tile(q.id)).join('')}</section>`).join('')}</div>
      <p class="atlas-foot">Select a result to trace its dependencies. A red question mark opens related research. <a href="?color=tasks#map">Show proof task counts on the graph</a>.</p>
    </div>`;
    const expansion = atlas.querySelector('.branch-results');
    const toggles = [...atlas.querySelectorAll('.branch button')];
    function expand(index) {
      const branch = branches[index];
      toggles.forEach((button, i) => {
        button.setAttribute('aria-expanded', i === index);
        button.setAttribute('aria-label', (i === index ? 'Collapse ' : 'Expand ') + branches[i].title);
      });
      expansion.hidden = !branch;
      if (!branch) return;
      // Put the results directly under the selected row at every breakpoint.
      expansion.style.setProperty('--desktop-row', Math.floor(index / 6) + 2);
      expansion.style.setProperty('--tablet-row', Math.floor(index / 3) + 2);
      expansion.style.setProperty('--phone-row', Math.floor(index / 2) + 2);
      const more = branch.more.map(id => byId[id]).sort(byPlace);
      expansion.innerHTML = `<div><h3>${esc(branch.title)}</h3><button type="button">Close ×</button></div>
        <div class="branch-grid">${more.map(n => tile(n.id)).join('')}</div>`;
      expansion.querySelector('button').onclick = () => { expand(-1); toggles[index].focus(); };
      const button = toggles[index];
      if (expansion.getBoundingClientRect().top > innerHeight - 190) button.scrollIntoView({ block: 'start' });
    }
    toggles.forEach((button, i) => button.addEventListener('click', () =>
      expand(button.getAttribute('aria-expanded') === 'true' ? -1 : i)));
  }

  const github = 'https://github.com/kuprel/physics-lean/blob/main/';
  function taskCard(t, focus) {
    const target = t.target ? `<a class="lean-target" href="${github}lean/UnsolvedTargets.lean#L${t.targetLine}" title="UnsolvedTargets.${esc(t.target)}" target="_blank" rel="noopener noreferrer">Lean statement ↗</a>` : '';
    const row = `<div class="entry-meta">${mapLink(t.parent)}${target}<a href="${github}TODO#L${t.line}" target="_blank" rel="noopener noreferrer">TODO ↗</a></div>`;
    if (!t.id) return `<article class="work-entry">${row}<p>${esc(t.text)}</p></article>`;
    return `<article class="work-entry question"><a class="permalink" href="#${t.id}">On map ↗</a>
      <details${focus ? ' open' : ''}><summary>${esc(t.title)}</summary><p>${esc(t.text)}</p></details>${row}</article>`;
  }
  function theoremRow([ref, line, steps, ids]) {
    const mod = ref.split(':')[0], url = `${github}lean/FromAxioms/${mod}.lean#L${line}`;
    const relation = steps < 0 ? 'Outside map' : !steps ? 'Named directly' : `Indirect · ${plural(steps, 'step')}`;
    return `<li><a href="${url}" target="_blank" rel="noopener noreferrer">${esc(ref)} ↗</a><span>${relation}</span>
      <div>${ids.map(mapLink).join('')}</div></li>`;
  }
  let prior = null;
  function catalogue(view, target) {
    const isIndex = view === 'theorems', isProof = view === 'proofs';
    const items = isIndex ? theorems : isProof ? proofs : questions;
    const labels = isIndex ? ['Named directly', 'Indirect only', 'Outside map'] : groups(items);
    const single = view === 'research' && questions.find(t => t.id === target);
    const topic = view === 'research' && Object.hasOwn(window.MAP_TOPICS, target) ? window.MAP_TOPICS[target] : null;
    const parent = topic || Object.hasOwn(byId, target) ? target : '';
    const part = isProof && /^(critical|other)(?:-(\d+))?$/.exec(target || '');
    const sectionName = part ? proofSections[part[1]] : '';
    const group = part?.[2] ? groups(items.filter(t => t.section === sectionName))[Number(part[2]) - 1]
      : !isIndex && /^group-\d+$/.test(target) ? labels[Number(target.slice(6)) - 1] : '';
    if (prior === view + '/' + target && !single) return;
    prior = view + '/' + target;
    const heading = isIndex ? 'Theorem explorer' : isProof ? 'Proof tasks' : 'Unsolved';
    const named = isIndex && items.filter(t => !t[2]).length, outside = isIndex && items.filter(t => t[2] < 0).length;
    const intro = isIndex
      ? `${format(named)} named directly · ${format(items.length - named - outside)} reached indirectly · ${format(outside)} outside the map. Each link opens the Lean source. The nearest boxes follow proof and statement references.`
      : isProof ? 'Critical Path starts with the inputs shared by both proofs of <a href="#conditional-area-bound">H</a>. Either the light-sheet route or the capture route suffices. <a href="#proofs/other">Other Solved</a> ranks further results by their likely usefulness for the open problems. <a href="?color=tasks#map">View task counts on the graph</a>.'
      : '<a href="#unsolved">See all open problems on the map</a>. Each title opens the full question. Its Lean statement specifies the target and the model inputs.';
    page.innerHTML = `<div class="directory">
      <div class="directory-head"><h2>${heading} <span>${format(items.length)}</span></h2></div>
      <p class="explain">${intro}</p>
      <div class="directory-tools"><input type="search" aria-label="Search ${heading.toLowerCase()}" placeholder="Search ${isIndex ? 'by theorem, module' : 'by text, ID'} or @MapID">
      ${isProof ? `<select class="todo-section" aria-label="TODO section"><option value="">Both sections</option>${Object.values(proofSections).map(s => `<option>${s}</option>`).join('')}</select>` : ''}
      <select class="category" aria-label="Filter ${heading.toLowerCase()}"><option value="">${isIndex ? 'All connections' : 'All subjects'}</option>${labels.map(l => `<option>${esc(l)}</option>`).join('')}</select>
      <span role="status"></span></div><div class="entries"></div></div>`;
    const input = page.querySelector('input'), select = page.querySelector('.category'), results = page.querySelector('.entries');
    const section = page.querySelector('.todo-section');
    if (section) section.value = sectionName;
    input.value = single ? single.id : parent ? '@' + parent : '';
    select.value = group || '';
    let limit = 100;
    function draw() {
      if (isProof) {
        select.hidden = section.value === proofSections.other;
        if (select.hidden) select.value = '';
      }
      const q = input.value.trim(), words = query(q);
      const id = q.startsWith('@') ? window.MapIds.searchId(q.slice(1)).toLowerCase() : '';
      const rows = items.filter(t => {
        if (section?.value && t.section !== section.value) return false;
        const category = isIndex ? labels[t[2] < 0 ? 2 : t[2] > 0 ? 1 : 0] : t.group;
        if (select.value && category !== select.value) return false;
        if (id) {
          if (topic && id === target) return topic.includes(t.id);
          const near = isIndex ? t[3] : t.id ? [t.id, ...byId[t.id].related] : [t.parent];
          return near.some(p => p.toLowerCase() === id);
        }
        if (single && q === single.id) return t.id === q;
        if (!words.length) return true;
        return match(isIndex ? `${t[0]} FromAxioms.${t[0].replace(':', '.')} ${t[3].join(' ')}` :
          [t.id, t.title, t.parent, byId[t.parent].t, t.group, t.target, t.text].join(' '), words);
      });
      page.querySelector('[role="status"]').textContent = `${format(rows.length)} of ${format(items.length)}`;
      let html = q || select.value || section?.value ? '<button class="reset-directory">Show all</button>' : '';
      if (!rows.length) html += '<p class="explain">No matches. Try a different term or clear the filters.</p>';
      else if (isIndex) {
        html += `<ul class="theorem-rows">${rows.slice(0, limit).map(theoremRow).join('')}</ul>`;
        if (limit < rows.length) html += `<button class="load-more">Show ${Math.min(rows.length - limit, 100)} more</button>`;
      } else {
        const tag = isProof ? 'h4' : 'h3';
        for (const name of groups(rows, 'section')) {
          const entries = rows.filter(t => t.section === name);
          if (isProof) html += `<h3 class="todo-heading">${esc(name)} <span>${entries.length}</span></h3>`;
          if (name === proofSections.other) {
            html += '<p class="explain">Most relevant first, with priority given to finite quantum systems and AdS/CFT. Ranks stay the same when you search.</p>';
            html += '<ol class="ranked-tasks">' + entries.map(t =>
              `<li value="${ranks.get(t)}">${taskCard(t)}</li>`).join('') + '</ol>';
            continue;
          }
          for (const group of groups(entries)) {
            const block = entries.filter(t => t.group === group);
            html += `<section><${tag}>${esc(group)} <span>${block.length}</span></${tag}><div class="work-items">${block.map(t => taskCard(t, single && t.id === target)).join('')}</div></section>`;
          }
        }
      }
      results.innerHTML = html;
    }
    function filter() {
      if (target) {
        history.replaceState(null, '', '#' + view);
        prior = view + '/';
      }
      page.scrollTop = 0;
      limit = 100;
      draw();
    }
    input.addEventListener('input', filter);
    section?.addEventListener('change', filter);
    select.addEventListener('change', filter);
    results.addEventListener('click', e => {
      if (e.target.matches('.reset-directory')) {
        input.value = ''; select.value = '';
        if (section) section.value = '';
        filter(); input.focus();
      }
      if (e.target.matches('.load-more')) { limit += 100; draw(); }
    });
    page.scrollTop = 0;
    draw();
  }
  return { overview, catalogue, taskLinks, questionCount, proofCount, tasksFor, related, questions, proofs };
};

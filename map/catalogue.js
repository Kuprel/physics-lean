/* Browse the same claim IDs as the proof graph without making navigation links into premises. */
window.createCatalogue = function createCatalogue({ byId, kinds, esc, byPlace }) {
  const atlas = document.getElementById('atlas'), page = document.getElementById('catalogue');
  const branches = window.MAP_BRANCHES, tasks = window.MAP_TASKS;
  const questions = tasks.filter(t => t.id), proofs = tasks.filter(t => !t.id);
  const proofSections = {
    ...(proofs.some(t => t.section === 'Critical Path') ? { critical: 'Critical Path' } : {}),
    assumptions: 'Assumptions', 'solved-pure': 'Solved Pure', solved: 'Solved'
  };
  const sectionTitle = name => ({ 'Solved Pure': 'Math Solved', Solved: 'Physics Solved' })[name] || name;
  const sections = Object.values(proofSections);
  const taskSections = new Map();
  const ranks = new Map();
  for (const name of sections) {
    proofs.filter(t => t.section === name).forEach((t, i) => ranks.set(t, i + 1));
  }
  const totals = new Map(), related = new Map();
  for (const task of tasks) {
    if (!taskSections.has(task.section)) {
      const key = task.id ? 'unsolved' : Object.keys(proofSections).find(k => proofSections[k] === task.section);
      taskSections.set(task.section, { url: '#' + (task.id ? 'research/' : 'proofs/') + key, count: 0 });
    }
    taskSections.get(task.section).count++;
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
      if (!related.get(a).includes(b)) related.get(a).push(b);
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
  const mapLink = id => `<a class="map-ref" href="#${id}" title="${esc(byId[id].t)}"><span class="sw ${byId[id].status}"></span>${esc(byId[id].code)} · ${esc(id)}</a>`;
  const pathLink = id => proofs.some(t => t.goals?.includes(id))
    ? `<a href="#proofs/${id}">Critical Path ↗</a>` : '';
  const taskLinks = id => {
    if (byId[id].k === 'op') return `<div class="task-links"><a class="question-link" href="#research/${id}">Read in Unsolved ↗</a>${pathLink(id)}</div>`;
    const t = totals.get(id);
    if (!t) return '';
    return '<div class="task-links">' +
      (t.questions ? `<a class="question-link" href="#research/${id}">${plural(t.questions, 'research question')} ↗</a>` : '') +
      (t.proofs ? `<a href="#proofs/${id}">${plural(t.proofs, 'proof task')} ↗</a>` : '') + '</div>';
  };

  // The overview is a subject index. Only the full graph draws proof arrows.
  function tile(id, label) {
    const n = byId[id], count = questionCount(id);
    const name = esc((n.code ? n.code + ' · ' : '') + (label || n.l.replaceAll('|', ' ')));
    const title = esc(`${n.t} · ${kinds[n.status]}`);
    return `<div class="landmark ${n.status}"><a class="claim" href="#${id}" title="${title}" aria-label="${title}">${name}</a>` +
      (count ? `<a class="question-count" href="#research/${id}" aria-label="${plural(count, 'research question')} for ${name}" title="${plural(count, 'research question')}">?${count > 1 ? ' ' + count : ''}</a>` : '') + '</div>';
  }
  function overview() {
    if (atlas.childElementCount) return;
    const numbered = (...kinds) => Object.values(byId).filter(n => kinds.includes(n.k))
      .sort((a, b) => parseInt(a.l.slice(1), 10) - parseInt(b.l.slice(1), 10));
    const group = (title, nodes, cols = nodes.length) =>
      `<h3>${title}</h3><div style="--columns:${cols}">${nodes.map(n =>
        `<a class="${n.k}" href="#${n.id}" title="${esc(n.t)}" aria-label="${esc(n.t)}"><b>${esc(n.l.split('|')[0])}</b>${esc(n.l.split('|').slice(1).join(' '))}</a>`).join('')}</div>`;
    const physical = numbered('ax');
    const lanes = branches.map((branch, i) => {
      return `<section class="branch"><h3><span>${String(i + 1).padStart(2, '0')}</span>${esc(branch.title)}</h3>
        ${Object.entries(branch.landmarks).map(([id, label]) => tile(id, label)).join('')}
        <button aria-expanded="false" aria-controls="branch-results" aria-label="Expand ${esc(branch.title)}">
          <span>Show ${branch.more.length} more</span><span>Show less</span>
        </button></section>`;
    }).join('');
    const legend = [['ax', 'Sources'], ['standard', 'Math'], ['strict', 'Physics'], ['pr', 'Other proofs'],
      ['ci', 'Cited'], ['as', 'Assumed'], ['op', 'Unsolved']];
    atlas.innerHTML = `<div class="atlas-inner">
      <div class="atlas-head"><h2>Mathematics and physical laws</h2>
        <div class="atlas-key">${legend.filter(([k]) => k === 'standard' || Object.values(byId).some(n => n.status === k)).map(([k, text]) => `<span title="${kinds[k]}"><i class="sw ${k}"></i>${text}</span>`).join('')}</div>
      </div>
      <div class="foundation">
        <div class="axiom-row">
          ${group('Math Axioms', numbered('logic'))}
          ${group('Constants', numbered('constant'))}
          ${group('Physics Axioms', physical, Math.ceil(physical.length / 2))}
        </div>
      </div>
      <div class="branches">${lanes}<section class="branch-results" id="branch-results" hidden></section></div>
      <nav class="frontier" aria-label="TODO sections">
        ${[...taskSections].map(([name, { url, count }]) =>
          `<a href="${url}">${esc(sectionTitle(name))} <b>${count}</b></a>`).join('')}
      </nav>
      <div class="branches research-grid">${window.MAP_RESEARCH.map(g =>
        `<section class="branch"><h3>${esc(g.name)}</h3>${g.questions.map(q => tile(q.id)).join('')}</section>`).join('')}</div>
      <p class="atlas-foot">Select a result to trace its dependencies. A red question mark opens related research.${proofs.length ? ' <a href="?color=tasks#map">Show proof task counts on the graph</a>.' : ''}</p>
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
      expansion.style.setProperty('--desktop-row', Math.floor(index / 5) + 2);
      expansion.style.setProperty('--tablet-row', Math.floor(index / 4) + 2);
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

  const { repo, lean, reader } = window.ProofLinks;
  // The TODO list can move independently of the checked proofs.
  const todo = repo + '/blob/main/todo.txt';
  const targetURL = t => reader(t.targetFile.slice(5, -5) + ':UnsolvedTargets.' + t.target);
  function proofText(t) {
    if (t.statements) return `<ul class="proof-parts">${t.statements.map(s => `<li>${esc(s)}</li>`).join('')}</ul>`;
    return t.parts ?
      (t.intro ? `<p>${esc(t.intro)}</p>` : '') +
      `<ol class="proof-parts">${t.parts.map(part =>
        `<li><strong>${esc(part.title)}</strong>${part.text ? `<p>${esc(part.text)}</p>` : ''}</li>`).join('')}</ol>` :
      `<p>${esc(t.text)}</p>`;
  }
  function taskCard(t, focus) {
    const target = t.target ? `<a class="lean-target" href="${esc(targetURL(t))}" title="UnsolvedTargets.${esc(t.target)}">Lean ${byId[t.id]?.complete ? 'statement' : 'condition'}</a>` : '';
    const bookmark = t.proofId ? `<a href="#proofs/${t.proofId}">${esc(t.proofId)}</a>` : '';
    const row = `<div class="entry-meta">${bookmark}${mapLink(t.parent)}${t.id ? pathLink(t.id) : ''}${target}<a href="${todo}#L${t.line}" target="_blank" rel="noopener noreferrer">TODO ↗</a></div>`;
    if (!t.id) {
      const goals = (t.goals || []).map(id =>
        `<a class="question-link" href="#research/${id}">→ ${esc(byId[id].t)}</a>`).join('');
      const extra = t.other ? `<div class="extra-tasks"><strong>Solved</strong> · outside the critical path${proofText(t.other)}</div>` : '';
      return `<article class="work-entry">${row}${proofText(t)}${goals ? `<div class="task-links">${goals}</div>` : ''}${extra}</article>`;
    }
    return `<article class="work-entry question"><a class="permalink" href="#${t.id}">On map ↗</a>
      <details${focus ? ' open' : ''}><summary>${esc(t.title)}</summary><p>${esc(t.text)}</p></details>${row}</article>`;
  }
  // Names remain searchable even when a result no longer has a numbered box.
  const { archived, theoremKey } = window.MapIds;
  const titles = new Map(Object.entries(archived).map(([id, [ref, title]]) => [theoremKey(ref), { id, title }]));
  for (const n of Object.values(byId)) if (n.mainProof) titles.set(theoremKey(n.mainProof), { id: n.id, title: n.t });
  // Few theorems have a title. Show it in a search, where it explains the match.
  function theoremRow([ref, line, steps, ids], searching) {
    const url = lean(ref.split(':')[0] + '.lean', line, window.MAP_THEOREM_AUDIT?.snapshot);
    const relation = steps < 0 ? 'No listed path' : !steps ? 'Named directly' : `Indirect · ${plural(steps, 'step')}`;
    const title = searching && titles.get(theoremKey(ref))?.title;
    return `<li><a href="${esc(url)}" target="_blank" rel="noopener noreferrer" title="View on GitHub">${title ? `<strong>${esc(title)}</strong>` : ''}${esc(ref)}</a><span>${relation}</span>
      <div>${ids.map(mapLink).join('')}<a href="${reader(ref)}">Read here</a></div></li>`;
  }
  let prior = null;
  // The graph needs the open questions immediately. Only the theorem
  // explorer needs the complete index. Share one request across hash changes.
  let loading = false, requested = null;
  function loadTheorems(target) {
    requested = target;
    if (loading) return;
    prior = null;
    loading = true;
    page.innerHTML = '<div class="directory"><p role="status">Loading the theorem index…</p></div>';
    const script = document.createElement('script');
    script.src = page.dataset.src;
    script.onload = script.onerror = () => {
      script.remove();
      loading = false;
      if (requested === null || page.hidden) return;
      if (Array.isArray(window.MAP_THEOREMS)) {
        catalogue('theorems', requested);
        return;
      }
      page.innerHTML = '<div class="directory"><p role="alert">The theorem index could not load.</p>' +
        '<button class="load-more">Try again</button></div>';
      page.querySelector('button').onclick = () => loadTheorems(requested);
    };
    document.head.append(script);
  }
  function catalogue(view, target) {
    const isIndex = view === 'theorems', isProof = view === 'proofs';
    if (isIndex && !window.MAP_THEOREMS) return loadTheorems(target);
    requested = null;
    const items = isIndex ? window.MAP_THEOREMS : isProof ? proofs : questions;
    const labels = isIndex ? ['Named directly', 'Indirect only', 'No listed path'] :
      isProof ? sections : [];
    const single = view === 'research' && questions.find(t => t.id === target);
    const topic = view === 'research' && Object.hasOwn(window.MAP_TOPICS, target) ? window.MAP_TOPICS[target] : null;
    const parent = topic || Object.hasOwn(byId, target) || (isIndex && Object.hasOwn(archived, target)) ? target : '';
    const part = isProof && /^(critical|assumptions|solved|solved-pure|other)(?:-(\d+))?$/.exec(target || '');
    const sectionName = part ? proofSections[part[1]] || proofSections.solved : '';
    if (prior === view + '/' + target && !single) return;
    prior = view + '/' + target;
    if (isProof && !proofs.length) {
      page.innerHTML = `<div class="directory">
        <div class="directory-head"><h2>Tasks <span>0</span></h2></div>
        <p class="explain">No proof tasks remain in TODO. <a href="#research">Browse the ${questions.length} unsolved problems</a>.</p></div>`;
      return;
    }
    const heading = isIndex ? 'Theorem explorer' : isProof ? 'Tasks' : 'Unsolved';
    const named = isIndex && items.filter(t => !t[2]).length, outside = isIndex && items.filter(t => t[2] < 0).length;
    const intro = isIndex
      ? `${format(named)} named directly · ${format(items.length - named - outside)} reached indirectly · ${format(outside)} with no listed path. Select a theorem to open its proof on GitHub. <a href="status/?premise=all#theorems">Filter by Lean axioms or numbered premises</a>.`
      : isProof ? '<a href="#proofs/solved-pure">Math Solved</a> and <a href="#proofs/solved">Physics Solved</a> list established results awaiting formalization in Lean. <a href="?color=tasks#map">View task counts on the graph</a>.'
      : 'Unsolved problems follow TODO order, starting with those closest to a solution given the current Lean proofs. <a href="#unsolved">Show them on the map</a>.';
    page.innerHTML = `<div class="directory">
      <div class="directory-head"><h2>${heading} <span>${format(items.length)}</span></h2></div>
      <p class="explain">${intro}</p>
      <div class="directory-tools"><input type="search" aria-label="Search ${heading.toLowerCase()}" placeholder="Search ${isIndex ? 'by title, theorem, module' : 'by text, ID'} or @MapID">
      ${labels.length ? `<select class="${isIndex ? 'category' : 'todo-section'}" aria-label="${isIndex ? 'Theorem connection' : 'TODO section'}">
        <option value="">${isIndex ? 'All connections' : 'All sections'}</option>${labels.map(l => `<option value="${esc(l)}">${esc(sectionTitle(l))}</option>`).join('')}</select>` : ''}
      <span role="status"></span></div><div class="entries"></div></div>`;
    const input = page.querySelector('input'), select = page.querySelector('select'), results = page.querySelector('.entries');
    if (select) select.value = sectionName;
    const proof = isProof && target && proofs.find(t => t.proofId === target);
    input.value = single?.id || proof?.proofId || (parent ? '@' + parent : '');
    let limit = 100;
    function draw() {
      const q = input.value.trim(), words = query(q);
      const code = window.MapIds.resultCode(q);
      const id = q.startsWith('@') ? (code ? window.MapIds.resolve(code, byId, {}) :
        window.MapIds.searchId(q.slice(1))).toLowerCase() : '';
      const oldId = isIndex && (id || window.MapIds.searchId(q.toLowerCase()));
      const exact = oldId && Object.hasOwn(archived, oldId) ? archived[oldId][0] : '';
      // In an individual section show just the work that belongs there.
      const otherOnly = isProof && select.value === proofSections.solved;
      const rows = items.map(t => {
        if (!isProof || !t.other || !select.value) return t;
        const { other, ...main } = t;
        return otherOnly ? { ...other, parent: t.parent, line: t.line, section: proofSections.solved, attached: true } : main;
      }).filter(t => {
        if (select?.value) {
          const label = isIndex ? labels[t[2] < 0 ? 2 : t[2] > 0 ? 1 : 0] : t.section;
          if (label !== select.value) return false;
        }
        if (exact) return theoremKey(t[0]) === theoremKey(exact);
        if (code && !id) {
          if (isIndex) return t[2] === 0 && t[3].some(key => byId[key].code === code);
          return byId[t.parent].code === code;
        }
        if (id) {
          if (topic && id === target) return topic.includes(t.id);
          const near = isIndex ? t[3] : t.id ? [t.id, ...byId[t.id].related] : [t.parent, t.proofId || '', ...(t.goals || [])];
          return near.some(p => p.toLowerCase() === id);
        }
        if (single && q === single.id) return t.id === q;
        if (!words.length) return true;
        const namedResult = isIndex && titles.get(theoremKey(t[0]));
        if (namedResult && match(namedResult.title + ' ' + namedResult.id.replaceAll('-', ' '), words)) return true;
        return match(isIndex ? `${t[0]} ${t[3].map(id => byId[id].code + ' ' + id).join(' ')}` :
          [t.id, t.proofId, t.goals, t.title, t.parent, byId[t.parent].t, t.section, t.target, t.text, t.other?.text].join(' '), words);
      });
      page.querySelector('[role="status"]').textContent = `${format(rows.length)} of ${format(items.length)}`;
      let html = q || select?.value ? '<button class="reset-directory">Show all</button>' : '';
      if (!rows.length && isProof && !q && select.value === proofSections.assumptions)
        html += '<p class="explain">No open assumptions are listed. See the <a href="status/#axioms">axioms and constants of each result</a>.</p>';
      else if (!rows.length) html += '<p class="explain">No matches. Try a different term or clear the filters.</p>';
      else if (isIndex) {
        html += `<ul class="theorem-rows">${rows.slice(0, limit).map(t => theoremRow(t, !!q)).join('')}</ul>`;
        if (limit < rows.length) html += `<button class="load-more">Show ${Math.min(rows.length - limit, 100)} more</button>`;
      } else if (isProof) {
        for (const name of sections) {
          const entries = rows.filter(t => t.section === name && !t.attached);
          if (!entries.length) continue;
          const counts = name === proofSections.assumptions
            ? plural(entries.length, 'task') + ' · ' +
              plural(new Set(entries.filter(t => byId[t.parent].k === 'as').map(t => t.parent)).size, 'distinct assumption')
            : entries.length;
          html += `<h3 class="todo-heading">${esc(sectionTitle(name))} <span>${counts}</span></h3>`;
          if (name === proofSections.assumptions)
            html += '<p class="explain">Assumptions required by the most results come first. Each result counts once, including indirect dependencies. The order matches the <a href="status/#ledger">Status table</a>.</p>';
          if (name === proofSections['solved-pure'] || name === proofSections.solved)
            html += '<p class="explain">Tasks are ordered by estimated effort to formalize in Lean, easiest first.</p>';
          html += '<ol class="ranked-tasks">' + entries.map(t =>
            `<li value="${ranks.get(t)}">${taskCard(t)}</li>`).join('') + '</ol>';
        }
        const attached = rows.filter(t => t.attached);
        if (attached.length) {
          html += `<h3 class="todo-heading">Solved under shared IDs <span>${attached.length}</span></h3>` +
            '<p class="explain">These tasks share a map ID with a Critical Path entry. They are outside the critical path.</p>' +
            attached.map(t => taskCard(t)).join('');
        }
      } else {
        html += `<div class="work-items">${rows.map(t => taskCard(t, single && t.id === target)).join('')}</div>`;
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
    select?.addEventListener('change', filter);
    results.addEventListener('click', e => {
      if (e.target.matches('.reset-directory')) {
        input.value = '';
        if (select) select.value = '';
        filter(); input.focus();
      }
      if (e.target.matches('.load-more')) { limit += 100; draw(); }
    });
    page.scrollTop = 0;
    draw();
  }
  return { overview, catalogue, taskLinks, questionCount, proofCount, tasksFor, targetURL, related, questions, proofs };
};

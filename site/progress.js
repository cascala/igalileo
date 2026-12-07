/* Learning progress, kept in this browser only (localStorage, no account).
 * A lesson counts as done when every code cell in it has run without an error, or when
 * the learner marks it done. A path is done when all its lessons are, optional ones aside; its prerequisites
 * are cleared when every prerequisite path is done. */
(function () {
  const KEY = 'galileo.progress.v1';
  let state = {};
  const load = () => { try { state = JSON.parse(localStorage.getItem(KEY) || '{}') || {}; } catch (e) { state = {}; } };
  const save = () => { try { localStorage.setItem(KEY, JSON.stringify(state)); } catch (e) { /* private window */ } };
  // lessons that moved: progress under the old id carries over, and old links still open them
  // (Foundations 4-10 of 7 Dec 2026 went back to 3-9 when "What Galileo can solve" moved to Start here)
  const RENAMED = { 'foundations/03-what-galileo-can-solve': 'what-galileo-can-solve' };
  ['functions-and-graphs', 'polynomials', 'trigonometry', 'complex-numbers', 'calculus', 'differential-equations', 'geometry-and-conics']
    .forEach((name, i) => { RENAMED[`foundations/${String(i + 4).padStart(2, '0')}-${name}`] = `foundations/0${i + 3}-${name}`; });
  const migrate = () => {
    let moved = false;
    for (const [from, to] of Object.entries(RENAMED)) if (state[from]) { if (!state[to]) state[to] = state[from]; delete state[from]; moved = true; }
    if (moved) save();
  };
  load();
  migrate();
  const id = l => (Array.isArray(l) ? l[1] : l.id);
  // an optional lesson ("... (optional)") is not needed to finish its path
  const optional = l => /\(optional\)$/.test(Array.isArray(l) ? l[0] : l.title);
  const P = {
    reload: () => { load(); migrate(); },
    renamed: old => RENAMED[old],
    optional,
    done: id => !!state[id],
    set(id, on) { if (on) state[id] = Date.now(); else delete state[id]; save(); },
    count: path => path.lessons.filter(l => P.done(id(l))).length,
    pathDone: path => {
      const needed = path.lessons.filter(l => !optional(l));
      return needed.length > 0 && needed.every(l => P.done(id(l)));
    },
    // prereqs: list of path objects
    cleared: prereqs => prereqs.every(P.pathDone),
    // a file to carry progress to another browser, and loading one (merged with what is here)
    toFile: () => JSON.stringify({ galileo: 'progress', version: 1, done: state }, null, 1),
    fromFile(text) {
      const d = JSON.parse(text);
      if (!d || d.galileo !== 'progress' || typeof d.done !== 'object') throw new Error('not a Galileo progress file');
      let added = 0;
      for (const [id, t] of Object.entries(d.done)) if (typeof id === 'string' && !state[id]) { state[id] = Number(t) || Date.now(); added++; }
      save();
      return added;
    },
  };
  window.GalileoProgress = P;
})();

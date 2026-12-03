/* Learning progress, kept in this browser only (localStorage, no account).
 * A lesson counts as done when every code cell in it has run without an error, or when
 * the learner marks it done. A path is done when all its lessons are; its prerequisites
 * are cleared when every prerequisite path is done. */
(function () {
  const KEY = 'galileo.progress.v1';
  let state = {};
  try { state = JSON.parse(localStorage.getItem(KEY) || '{}') || {}; } catch (e) { state = {}; }
  const save = () => { try { localStorage.setItem(KEY, JSON.stringify(state)); } catch (e) { /* private window */ } };
  const P = {
    done: id => !!state[id],
    set(id, on) { if (on) state[id] = Date.now(); else delete state[id]; save(); },
    count: path => path.lessons.filter(l => P.done(Array.isArray(l) ? l[1] : l.id)).length,
    pathDone: path => path.lessons.length > 0 && P.count(path) === path.lessons.length,
    // prereqs: list of path objects
    cleared: prereqs => prereqs.every(P.pathDone),
  };
  window.GalileoProgress = P;
})();

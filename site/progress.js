/* Learning progress, kept in this browser only (localStorage, no account).
 * A lesson counts as done when every code cell in it has run without an error, or when
 * the learner marks it done. A path is done when all its lessons are; its prerequisites
 * are cleared when every prerequisite path is done. */
(function () {
  const KEY = 'galileo.progress.v1';
  let state = {};
  const load = () => { try { state = JSON.parse(localStorage.getItem(KEY) || '{}') || {}; } catch (e) { state = {}; } };
  load();
  const save = () => { try { localStorage.setItem(KEY, JSON.stringify(state)); } catch (e) { /* private window */ } };
  const P = {
    reload: load,
    done: id => !!state[id],
    set(id, on) { if (on) state[id] = Date.now(); else delete state[id]; save(); },
    count: path => path.lessons.filter(l => P.done(Array.isArray(l) ? l[1] : l.id)).length,
    pathDone: path => path.lessons.length > 0 && P.count(path) === path.lessons.length,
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

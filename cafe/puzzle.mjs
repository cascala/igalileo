// Tonight's problem: the day's Galileo puzzle, read from the published daily page's post.json.
// Its "reveal" (the one-line answer) is kept for the house to say after midnight.
export function puzzleSource(template = 'https://cascala.github.io/igalileo/daily/{date}/') {
  return async date => {
    const url = template.replace('{date}', date.replace(/-/g, ''));
    const r = await fetch(url + 'post.json', { signal: AbortSignal.timeout(8000) });
    if (r.status === 404) return null;
    if (!r.ok) throw new Error(`${url}post.json: ${r.status}`);
    const p = await r.json();
    // Older pages have no "question": take the post's first line that asks something.
    const question = p.question || (p.bluesky || '').split('\n').map(s => s.trim()).find(s => s.endsWith('?'));
    // The reveal is written as a morning post; the house wants only the answer itself.
    const reveal = p.reveal ? p.reveal.replace(/^[^:\n]*answer:\s*/i, '').split('\n').filter(s => s.trim() && !/https?:/.test(s)).join('\n') : null;
    return question ? { date, question, topic: p.topic || null, reveal, url } : null;
  };
}

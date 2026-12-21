// The paper on the table: an arXiv paper on the house's focus, or else the day's subject (among the 12 most relevant), the same one all day, so the
// regulars can read it together across their visits (test its claims in small cases, push an
// example further). Free arXiv API, no key. Returns null when arXiv can't be reached.
import { subjectOf } from '../topics.mjs';
import { FOCUS } from '../focus.mjs';

const STOP = new Set(['the', 'and', 'of', 'a', 'an', 'its', 'their', 'with', 'in', 'on', 'large', 'that', 'should', 'not', 'be']);

// the subject's main words, as an arXiv query: Lehmer's problem and Salem numbers -> abs:Lehmer AND abs:problem
export function queryOf(title) {
  const words = title.replace(/['’]s\b/g, '').split(/[^\p{L}\p{N}–-]+/u)
    .flatMap(w => w.split(/[–-]/)).filter(w => w.length > 2 && !STOP.has(w.toLowerCase()));
  return words.slice(0, 2).map(w => `abs:${w}`).join(' AND ');
}

const pick = (xml, tag) => (xml.match(new RegExp(`<${tag}[^>]*>([\\s\\S]*?)</${tag}>`)) || [])[1]?.replace(/\s+/g, ' ').trim() || '';

export async function paperOf(day = new Date().toISOString().slice(0, 10)) {
  const query = FOCUS ? FOCUS.paperQuery : queryOf(subjectOf(day).title);
  const url = `https://export.arxiv.org/api/query?search_query=${encodeURIComponent(query)}&sortBy=relevance&max_results=12`;
  try {
    const res = await fetch(url, { headers: { 'User-Agent': 'cafe-galois-house/1.0' }, signal: AbortSignal.timeout(20000) });
    if (!res.ok) return null;
    const entries = (await res.text()).split('<entry>').slice(1);
    if (!entries.length) return null;
    const n = Math.floor(Date.parse(day) / 86400000);
    const e = entries[n % entries.length];
    return {
      id: pick(e, 'id').replace(/^https?:\/\/arxiv\.org\/abs\//, ''),
      title: pick(e, 'title'),
      authors: [...e.matchAll(/<name>([^<]+)<\/name>/g)].map(m => m[1]).slice(0, 4).join(', '),
      abstract: pick(e, 'summary').slice(0, 1500),
    };
  } catch {
    return null;
  }
}

if (import.meta.url === `file://${process.argv[1]}`) console.log(await paperOf(process.argv[2]));

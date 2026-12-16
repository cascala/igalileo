// The paper on the table: a recent arXiv paper on the day's subject, the same one all day, so the
// regulars can read it together across their visits (test its claims in small cases, push an
// example further). Free arXiv API, no key. Returns null when arXiv can't be reached.
import { subjectOf } from '../topics.mjs';

const STOP = new Set(['the', 'and', 'of', 'a', 'an', 'its', 'their', 'with', 'in', 'on', 'large', 'that', 'should', 'not', 'be']);

// the subject's main words, as an arXiv query: Lehmer's problem and Salem numbers -> abs:Lehmer AND abs:problem
export function queryOf(title) {
  const words = title.replace(/['’]s\b/g, '').split(/[^\p{L}\p{N}–-]+/u)
    .flatMap(w => w.split(/[–-]/)).filter(w => w.length > 2 && !STOP.has(w.toLowerCase()));
  return words.slice(0, 2).map(w => `abs:${w}`).join(' AND ');
}

const pick = (xml, tag) => (xml.match(new RegExp(`<${tag}[^>]*>([\\s\\S]*?)</${tag}>`)) || [])[1]?.replace(/\s+/g, ' ').trim() || '';

export async function paperOf(day = new Date().toISOString().slice(0, 10)) {
  const subject = subjectOf(day);
  const url = `https://export.arxiv.org/api/query?search_query=${encodeURIComponent(queryOf(subject.title))}&sortBy=submittedDate&sortOrder=descending&max_results=12`;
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

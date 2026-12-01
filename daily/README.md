# Daily puzzles

`puzzles.json` holds the puzzles. Each one is published at
`https://cascala.github.io/igalileo/daily/YYYYMMDD/` (such as `daily/20261207/`) once its status
is `"approved"` and its date has begun in UTC: the web site is rebuilt a few minutes after
midnight UTC, and until then the day's page does not exist. It is posted to Bluesky and
Threads at 9 AM New York time. The bank itself is public in this repository.

| Field | What it is |
| --- | --- |
| `id` | a short name, used for nothing but telling puzzles apart |
| `date` | `YYYY-MM-DD`, one puzzle per day |
| `status` | `"draft"` (not published) or `"approved"` |
| `topic` | Algebra, Number theory, Geometry, Calculus, Probability, Pictures, Physics, History or Analysis |
| `question` | the question, as plain text: it goes into the post and onto the page |
| `card` | the question as shown on the card, with `<i>` and `<sup>` (optional; `question` otherwise) |
| `hint` | one or two sentences under the question on the card and the page |
| `alt` | what the picture shows, for people who cannot see it |
| `picture` | Galileo entries; the last one shows the plot on the card |
| `answer` | Galileo entries that work out the answer; the link replays them in the playground |
| `expect` | pairs `[entry, value]`: the answer's entry must show exactly that value |

Check every puzzle (answers, expected values, pictures, post length):

    node lite/daily.mjs path/to/galileo.wasm daily/puzzles.json --check

See every card and post, drafts included:

    node lite/daily.mjs path/to/galileo.wasm daily/puzzles.json --preview out/

The web site build (`lite/build.sh`) runs the check and builds the published days. The
"Daily puzzle" workflow posts them: a dry run (the post in the job summary) until the
repository variable `DAILY_POST` is `on`. It needs the secrets `BLUESKY_HANDLE`,
`BLUESKY_APP_PASSWORD` and `THREADS_TOKEN`, and `SECRETS_PAT` so the Threads token (valid 60
days) is renewed and stored every Monday. Mastodon is optional (`MASTODON_TOKEN`).

# Classic papers

`papers.json` holds the classic papers: one landmark paper a week (Saturdays), its calculation
redone in Galileo. A day without an entry has no post. Each one is published at `https://cascala.github.io/igalileo/papers/YYYYMMDD/` on the
same rules as the puzzles, and posted at 1 PM New York time by the same workflow. Fields as
for the puzzles (`id`, `date`, `status`, `alt`, `picture`, `answer`, `expect`), plus:

| Field | What it is |
| --- | --- |
| `topic` | Relativity, Quantum gravity, Electromagnetics, Mechanics, Quantum or Mathematics |
| `title`, `authors`, `year`, `journal` | the paper; `journal` may hold `<i>` |
| `source` | a link to the paper or a translation |
| `question` | the paper's question in one sentence: it opens the calculation |
| `headline` | the page's heading; `card` is the card's shorter heading, with `<i>` (optional) |
| `summary` | what the paper found, for the post |
| `about` | short paragraphs for the page: who, what problem, why it mattered |
| `tags` | the Bluesky tags, when a paper needs others than the series' |
| `label` | a name in place of "Classic paper" for this entry, such as "New paper" (optional) |
| `live` | a date from which the page is public, when that is before `date` (optional; the post still goes out on `date`) |

    node lite/daily.mjs path/to/galileo.wasm daily/papers.json --check

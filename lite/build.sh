#!/usr/bin/env bash
# Build the static web site: landing page, playground, JupyterLite and the language
# reference (rendered from galileo docs/), into _site/.
#
#   lite/build.sh [path/to/galileo]
#
# The lessons (examples/) and the daily banks (daily/) come from the private repository
# cascala/galileo-content: GALILEO_CONTENT points at a checkout of it (default: ../galileo-content).
# Needs Rust (with the wasm32-unknown-unknown target), Node 20+ and Python 3.10+
# with lite/requirements.txt installed. Without a path, galileo is cloned.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT="$ROOT/_site"
WORK="$ROOT/lite/.work"
mkdir -p "$WORK"
CONTENT="$(cd "${GALILEO_CONTENT:-$ROOT/../galileo-content}" && pwd)"
export GALILEO_CONTENT="$CONTENT"

ENGINE="${1:-}"
if [ -z "$ENGINE" ]; then
  ENGINE="$WORK/galileo"
  if [ -d "$ENGINE/.git" ]; then git -C "$ENGINE" pull -q; else git clone -q --depth 1 https://github.com/cascala/galileo "$ENGINE"; fi
fi

ENGINE="$(cd "$ENGINE" && pwd)"
echo "== engine: WebAssembly"
(cd "$ENGINE" && cargo build --release --target wasm32-unknown-unknown --lib)
WASM="$ENGINE/target/wasm32-unknown-unknown/release/galileo_rs.wasm"

echo "== check: every example notebook runs in the WebAssembly engine"
(cd "$CONTENT" && node "$ROOT/lite/test-notebooks.mjs" "$WASM" examples/*.ipynb examples/*/*.ipynb)
echo "== check: clean code in the lessons (no retyped results, numbers used three times are named)"
node "$ROOT/lite/clean-code.mjs" "$CONTENT"
(cd "$ROOT/lite/kernel" && npm ci --no-audit --no-fund)
echo "== check: every daily puzzle's picture and answer run, give the expected answers, draw a card and keep their code clean"
node "$ROOT/lite/daily.mjs" "$WASM" "$CONTENT/daily/puzzles.json" --preview "$WORK/daily-preview"
node "$ROOT/lite/daily.mjs" "$WASM" "$CONTENT/daily/papers.json" --preview "$WORK/papers-preview"

echo "== JupyterLite kernel extension"
cp "$WASM" "$ROOT/lite/kernel/src/galileo.wasm"
(cd "$ROOT/lite/kernel" && PATH="$PWD/node_modules/.bin:$PATH" npm run build)

echo "== content"
python3 "$ROOT/lite/prepare.py" "$WORK/contents" "$ROOT/site/playground/lessons.json"
cp "$WASM" "$ROOT/site/playground/galileo.wasm"
# the landing page shows these results before its own engine has loaded
node "$ROOT/lite/landing.mjs" "$WASM" "$ROOT/site/landing/demos.json" "$ROOT/site/landing/baked.js"
# the playground's libraries are served from the site itself (no CDN)
NM="$ROOT/lite/kernel/node_modules"
VENDOR="$ROOT/site/playground/vendor"
rm -rf "$VENDOR" && mkdir -p "$VENDOR/katex"
cp -r "$NM/katex/dist/katex.min.js" "$NM/katex/dist/katex.min.css" "$NM/katex/dist/fonts" "$VENDOR/katex/"
cp "$NM/marked/marked.min.js" "$NM/plotly.js-dist-min/plotly.min.js" "$VENDOR/"
# galileo.js, for people's own pages: the engine and the same libraries next to it
EMBED="$ROOT/site/embed"
cp "$WASM" "$EMBED/galileo.wasm"
rm -rf "$EMBED/vendor" && cp -r "$VENDOR" "$EMBED/vendor"
# pages opened from disk (file://) cannot fetch; they load the engine as a script
python3 -c 'import base64,sys; sys.stdout.write("window.GALILEO_WASM_BASE64=\""+base64.b64encode(open(sys.argv[1],"rb").read()).decode()+"\";\n")' "$WASM" > "$EMBED/galileo.wasm.js"

echo "== site"
rm -rf "$OUT"
cp -r "$ROOT/site" "$OUT"
node "$ROOT/lite/static-navigation.mjs" "$OUT"
python3 "$ROOT/lite/prepare.py" --landing "$OUT/index.html" "$ROOT/site/playground/lessons.json"
(cd "$ROOT/lite" && jupyter lite build --no-sourcemaps --lite-dir . --contents "$WORK/contents" \
  --output-dir "$OUT/lab" --FederatedExtensionAddon.extra_labextensions_path=kernel/build/labextensions)
rm -f "$ROOT/lite/.jupyterlite.doit.db"
echo "== daily puzzles published so far: pages, cards and posts (cards need playwright-core)"
node "$ROOT/lite/daily.mjs" "$WASM" "$CONTENT/daily/puzzles.json" --site "$OUT/daily"
node "$ROOT/lite/daily.mjs" "$WASM" "$CONTENT/daily/papers.json" --site "$OUT/papers"
echo "== language reference, from the engine's docs/"
node "$ROOT/lite/reference.mjs" "$ENGINE" "$OUT"
echo "== lesson pages with their saved results, the search index and the sitemap"
node "$ROOT/lite/pages.mjs" "$ENGINE" "$OUT"
# the lesson pages hold the results now
rm -rf "$OUT/playground/saved" "$OUT/playground/lessons.json"
echo "== visitor counts (GoatCounter: no cookies, no personal data) on every page but the embed kit"
python3 - "$OUT" <<'PY'
import pathlib, sys
tag = '<script data-goatcounter="https://mathgalileo.goatcounter.com/count" async src="https://gc.zgo.at/count.js"></script>'
n = 0
for f in pathlib.Path(sys.argv[1]).rglob('*.html'):
    if 'embed' in f.parts:
        continue
    s = f.read_text(encoding='utf-8')
    if 'data-goatcounter' in s or '</head>' not in s:
        continue
    f.write_text(s.replace('</head>', tag + '\n</head>', 1), encoding='utf-8')
    n += 1
print(f'counter added to {n} pages')
PY
echo "== galileo-embed.zip, for offline use"
python3 "$ROOT/lite/embed_zip.py" "$OUT/embed"
touch "$OUT/.nojekyll"
du -sh "$OUT"

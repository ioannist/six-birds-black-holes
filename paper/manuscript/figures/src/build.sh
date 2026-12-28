#!/bin/sh
# Build every figure as a standalone vector PDF.
set -e
cd "$(dirname "$0")/.."
python3 -I src/extract.py
for f in src/fig*.tex; do
  b=$(basename "$f" .tex)
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build "$f" >/dev/null || { echo "build failed: $b"; tail -30 "build/$b.log"; exit 1; }
  cp "build/$b.pdf" "$b.pdf"
  echo "built $b.pdf"
done

#!/usr/bin/env bash
# Download the arXiv sources used by the referee audits into refs/<id>/.
#
#   ./fetch.sh            download what is missing
#   ./fetch.sh --force    download everything again
#
# * Versions are pinned: the line numbers in LOCATIONS.md refer to exactly these versions.
# * Idempotent: refs/<id>/.version records what is there; a matching entry is skipped.
# * Only text sources are kept. Nothing from the archives is ever executed.
# * One request every DELAY seconds, as arXiv asks of automated clients.
set -euo pipefail
export LC_ALL=C.UTF-8

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DELAY="${DELAY:-4}"
UA="Mozilla/5.0 (generic fetch)"
FORCE=0; [ "${1:-}" = "--force" ] && FORCE=1

PAPERS=(
  1505.07430v2   # Leclercq, Zapolsky
  1507.02253v2   # Zapolsky
  2404.05179v3   # Greene, Lobb
  2604.17116v1   # Greene, Lobb
  2005.09193v1   # Greene, Lobb
  2412.21057v5   # Asano, Ike
  2609.11598v3   # Asano, Ike
  2609.04918v1   # Li, Pan
  1810.09865v1   # Kislev, Shelukhin
  1808.09790v2   # Buhovsky, Humiliere, Seyfaddini (the correct id)
  1608.05749v1   # WRONG ID: Yi, Caramanis, Sanghavi, a machine-learning paper (see README.md)
  0708.4221v1    # Biran, Cornea
  2203.02613v1   # Chambers
  2301.01340v1   # Hugelmeyer
)

TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
fail=0; first=1

for full in "${PAPERS[@]}"; do
  id="${full%v*}"; out="$DIR/$id"
  if [ "$FORCE" = 0 ] && [ "$(cat "$out/.version" 2>/dev/null || true)" = "$full" ]; then
    echo "skip  $full"; continue
  fi
  [ "$first" = 1 ] || sleep "$DELAY"; first=0
  blob="$TMP/$id.blob"; new="$TMP/$id"; mkdir -p "$new"
  if ! curl -fsSL --retry 3 --retry-delay 10 -A "$UA" -o "$blob" "https://arxiv.org/e-print/$full"; then
    echo "FAIL  $full (download)"; fail=1; continue
  fi
  if head -c 5 "$blob" | grep -q '%PDF-'; then
    cp "$blob" "$new/source.pdf"; kind=pdf
  elif tar -tzf "$blob" >/dev/null 2>&1; then
    tar -xzf "$blob" -C "$new" --no-same-owner --no-same-permissions; kind=tar
  elif gzip -t < "$blob" 2>/dev/null; then
    gzip -dc < "$blob" > "$new/main.tex"; kind=single
  else
    echo "FAIL  $full (unknown format)"; fail=1; continue
  fi
  # keep regular text sources only: no links, no figures, no executable bits
  find "$new" ! -type f ! -type d -delete
  if [ "$kind" != pdf ]; then
    find "$new" -type f ! -iregex '.*\.\(tex\|ltx\|latex\|bbl\|bib\|bst\|sty\|cls\|clo\|def\|txt\)' -delete
  fi
  find "$new" -type f -exec chmod 644 {} +
  find "$new" -mindepth 1 -type d -empty -delete
  echo "$full" > "$new/.version"
  rm -rf "$out"; mv "$new" "$out"
  echo "ok    $full ($kind)"
done
exit "$fail"

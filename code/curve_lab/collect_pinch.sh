#!/bin/sh
# Re-run the Track B search: free runs, then restart chains locked in the even central
# sector.  About 15 minutes on 4 cores.  Writes data/pinch/best_*.txt and data/pinch.csv
# (run logs and rejected candidates stay in data/pinch/work, which git ignores).
cd "$(dirname "$0")" || exit 1
B=../square_finder/target/release/pinch
mkdir -p data/pinch/work
log() { sed -n 's/^seed \([0-9]*\).* n \([0-9]*\) best s_max\/inradius \([0-9.]*\).*/'"$1"',\1,\2,\3/p'; }
score() { head -1 "$1" | awk '{print $NF}'; }
echo mode,seed,n,ratio > data/pinch.csv
for s in 1 2 3; do $B $s 20000 8 2>&1 >/dev/null | log free >> data/pinch.csv & done; wait
for s in 4 5 6; do $B $s 12000 16 2>&1 >/dev/null | log free >> data/pinch.csv & done; wait
for s in 21 22 24; do (
  best=data/pinch/best_$s.txt; cand=data/pinch/work/cand_$s.txt; lg=data/pinch/work/$s.log
  $B $s 14000 12 --lock 2> $lg > $best
  for r in $(seq 1 18); do
    $B $((1000 * s + r)) 100000 $((12 + r)) $best --lock 2>> $lg > $cand
    if awk -v a="$(score $cand)" -v b="$(score $best)" 'BEGIN{exit !(a<b)}'; then cp $cand $best; fi
  done ) & done; wait
cat data/pinch/work/*.log | log locked >> data/pinch.csv

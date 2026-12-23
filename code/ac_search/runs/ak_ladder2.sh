#!/bin/bash
# Continuation of ak_ladder.sh after a worker restart killed the AK(3) cap-29 run:
# AK(4) part only (AK(3) cap 29 not re-run; see RESEARCH_LOG B3).
cd "$(dirname "$0")/.."
B=./target/release/ac_search
AK3=xyxYXY,xxxYYYY; AK4=xyxYXY,xxxxYYYYY
for cap in 25 26 27; do
  echo "== AK(4) trivial? cap $cap"; $B sublevel --src $AK4 --trivial --aut --uni --cap $cap --budget 60000000 2>&1 | grep -E "FOUND|NOT|final"
done
for cap in 25 26; do
  echo "== AK(4) ~ AK(3)? cap $cap"; $B sublevel --src $AK4 --tgt $AK3 --uni --cap $cap --budget 60000000 2>&1 | grep -E "FOUND|NOT|final"
done

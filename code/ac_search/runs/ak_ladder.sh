#!/bin/bash
# Unstabilised AK(3)/AK(4): one-directional sublevel exhaustion of the component of AK(n)
# (modulo signed generator permutations, valid for the trivialisation question only),
# testing whether any trivial presentation lies in it.
cd "$(dirname "$0")/.."
B=./target/release/ac_search
AK3=xyxYXY,xxxYYYY; AK4=xyxYXY,xxxxYYYYY
for cap in 25 26 27 28 29; do
  echo "== AK(3) trivial? cap $cap"; $B sublevel --src $AK3 --trivial --aut --uni --cap $cap --budget 400000000 2>&1 | grep -E "FOUND|NOT|final"
done
for cap in 25 26 27 28; do
  echo "== AK(4) trivial? cap $cap"; $B sublevel --src $AK4 --trivial --aut --uni --cap $cap --budget 400000000 2>&1 | grep -E "FOUND|NOT|final"
done
for cap in 25 27; do
  echo "== AK(4) ~ AK(3)? cap $cap"; $B sublevel --src $AK4 --tgt $AK3 --uni --cap $cap --budget 400000000 2>&1 | grep -E "FOUND|NOT|final"
done

#!/bin/bash
cd "$(dirname "$0")/.."
B=./target/release/ac_search
AK3=xyxYXY,xxxYYYY; AK4=xyxYXY,xxxxYYYYY
for cap in 28 29; do
  echo "== AK(4) trivial? cap $cap"; $B sublevel --src $AK4 --trivial --aut --uni --cap $cap --budget 80000000 2>&1 | grep -E "FOUND|NOT|final"
done
for cap in 27 28; do
  echo "== AK(4) ~ AK(3)? cap $cap"; $B sublevel --src $AK4 --tgt $AK3 --uni --cap $cap --budget 80000000 2>&1 | grep -E "FOUND|NOT|final"
done

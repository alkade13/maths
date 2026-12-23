#!/bin/bash
# Benchmark / regression suite for ac_search.  Usage: ./bench.sh  (after cargo build --release)
# AK(2) is the regression test (must be FOUND); AK(3), AK(4), P1, P2 are frontier instances
# (expected NOT FOUND within these caps: that is the point of the benchmark).
cd "$(dirname "$0")"
B=./target/release/ac_search
AK3=xyxYXY,xxxYYYY; AK4=xyxYXY,xxxxYYYYY
P1=XyyxYYY,XXXYxxy; P2=XyyxYYY,XXXYxxY; P3=XyyyxYYYY,Xyxxy; P4=XyyyxYYYY,XYxxY
run() {
  name=$1; shift
  s=$(date +%s.%N)
  out=$($B "$@" 2>&1 | grep -E "^FOUND|^NOT FOUND|^final" | tr '\n' ' ')
  e=$(date +%s.%N)
  printf "%-46s %8.2fs  %s\n" "$name" "$(echo "$e - $s" | bc)" "$out"
}
run "AK(2) trivialise [greedy, aut]"            greedy   --src xyxYXY,xxYYY --trivial --aut --cap 20
run "AK(2) trivialise [sublevel, aut]"          sublevel --src xyxYXY,xxYYY --trivial --aut --cap 20
run "MS(3,y^-1x^2y^-1) ~ AK(3) [sublevel]"      sublevel --src $P4 --tgt $AK3 --uni --cap 26
run "MS(3,yx^2y) ~ AK(3) [sublevel]"            sublevel --src $P3 --tgt $AK3 --uni --cap 26
run "AK(3) trivialise? [greedy, aut, 5M]"       greedy   --src $AK3 --trivial --aut --cap 25 --budget 5000000
run "AK(3) trivialise? [sublevel, aut, cap 23]" sublevel --src $AK3 --trivial --aut --uni --cap 23
run "AK(4) trivialise? [greedy, aut, 5M]"       greedy   --src $AK4 --trivial --aut --cap 27 --budget 5000000
run "AK(4) ~ AK(3)? [sublevel, cap 23]"         sublevel --src $AK4 --tgt $AK3 --uni --cap 23
run "P1 -> {AK(3),P2}? [sublevel, cap 24]"      sublevel --src $P1 --tgt $AK3 --tgt $P2 --uni --cap 24
run "P2 -> {AK(3),P1}? [sublevel, cap 24]"      sublevel --src $P2 --tgt $AK3 --tgt $P1 --uni --cap 24

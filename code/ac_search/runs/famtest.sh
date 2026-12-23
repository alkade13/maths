#!/bin/bash
# usage: famtest.sh NAME n w cap budget
cd /home/user/maths/code/ac_search
B=./target/release/ac_search; S=${S:-runs/paths}
name=$1; n=$2; w=$3; cap=$4; bud=$5
p() { printf "$1%.0s" $(seq $2); }
r0="X$(p y $n)x$(p Y $((n+1)))"; r1=$(python3 -c "from pysearch import reduce; print(reduce('X'+'$w'))")
ak="xyxYXY,$(p x $n)$(p Y $((n+1)))"
out=$(timeout 3000 $B sublevel --src $r0,$r1 --tgt $ak --uni --cap $cap --budget $bud --out $S/fam_${name}_$n.path 2>&1 | grep -E "FOUND|NOT" | tail -1)
echo "$name n=$n w=$w cap=$cap :: $out"

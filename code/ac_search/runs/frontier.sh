#!/bin/bash
# Frontier exhaustion runs (one-directional sublevel components). See RESEARCH_LOG.md.
B=./target/release/ac_search
P1=XyyxYYY,XXXYxxy; P2=XyyxYYY,XXXYxxY; AK3=xyxYXY,xxxYYYY
$B sublevel --src $P2 --tgt $AK3 --tgt $P1 --uni --cap 28 --budget 170000000 --out runs/P2_uni_cap28.path > runs/P2_uni_cap28.log 2>&1
$B sublevel --src $P1 --tgt $AK3 --tgt $P2 --uni --cap 30 --budget 190000000 --out runs/P1_uni_cap30.path > runs/P1_uni_cap30.log 2>&1

#!/bin/bash
# fixed words G1 = yyXYxY, G2 = YxYXYY (AK(n)-equivalent at n = 3, 4, 5): test n = 6
cd "$(dirname "$0")/.."
export RAYON_NUM_THREADS=2
runs/famtest.sh G2 6 YxYXYY 31 40000000
runs/famtest.sh G1 6 yyXYxY 31 40000000

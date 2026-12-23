#!/bin/bash
# n-dependent sweep words AK(n)-equivalent at n = 3, 4, 5: test n = 6
cd "$(dirname "$0")/.."
export RAYON_NUM_THREADS=2
for spec in "F2 XYYYYYxy" "F1 XyyyyyxY" "F4 XYxyyyyyy" "F5 yXyyyyyxY"; do
  set -- $spec; runs/famtest.sh $1 6 $2 32 80000000
done

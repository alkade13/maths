#!/bin/bash
# n-dependent sweep words AK(n)-equivalent at n=3,4: test n=5
export RAYON_NUM_THREADS=2
/tmp/claude-0/s/059424513820/scratchpad/famtest.sh F1 5 XyyyyxY 30 40000000
/tmp/claude-0/s/059424513820/scratchpad/famtest.sh F2 5 XYYYYxy 30 40000000
/tmp/claude-0/s/059424513820/scratchpad/famtest.sh F3 5 XyxYYYYY 30 40000000
/tmp/claude-0/s/059424513820/scratchpad/famtest.sh F4 5 XYxyyyyy 30 40000000
/tmp/claude-0/s/059424513820/scratchpad/famtest.sh F5 5 yXyyyyxY 30 40000000
/tmp/claude-0/s/059424513820/scratchpad/famtest.sh G1 5 yyXYxY 30 40000000
/tmp/claude-0/s/059424513820/scratchpad/famtest.sh G2 5 YxYXYY 30 40000000

#!/bin/bash
# Re-verify every JSON certificate with the independent verifier; writes certificates/VERIFIER_LOG.txt
cd "$(dirname "$0")/.."
find certificates -name '*.json' -not -path '*/invariants/*' | sort | xargs python3 code/verifier.py | tee certificates/VERIFIER_LOG.txt
grep -c '^PASS' certificates/VERIFIER_LOG.txt; ! grep -q '^FAIL' certificates/VERIFIER_LOG.txt

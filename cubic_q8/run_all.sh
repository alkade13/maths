#!/usr/bin/env bash
# Reproduce every computation quoted in README.md.  Needs gcc and python3 (no other dependencies).
# Takes about 5 minutes on 4 cores; the genus-6 search (6.4e9 candidates) dominates.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="${1:-$here/out}"; mkdir -p "$out"; cd "$out"
for p in iso g3 spec add32; do gcc -O3 -march=native -o "$p" "$here/$p.c"; done

echo "== hand-checkable invariants (point counts, flexes, lines, C_9 / Fermat structure)"
python3 "$here/verify.py"
echo; echo "== brute force over PGL_3(F_64): automorphisms and isomorphisms"
./iso
echo; echo "== genus 3: all y^3 = c f(x), f monic squarefree quartic over F_64"
./g3 && python3 "$here/classify3.py" g3_maximal.txt
echo; echo "== genus spectrum searches (positive controls t1u, t3u first)"
for c in t1u t3u g2a g2b g4a g4b g4c g4d g5a g5b; do ./spec "$c" > "spec_$c.txt"; done
for c in g6a g6b g6c; do
  for s in 0 1 2 3; do ./spec "$c" $((16*s)) $((16*s+16)) > "spec_${c}_$s.txt" & done; wait
done
echo "recount mismatches: $(cat spec_*.txt | grep -c MISMATCH || true)"
echo; echo "== q = 32: additive branch polynomials, and the two degree-16 models"
./add32
python3 "$here/extra.py"

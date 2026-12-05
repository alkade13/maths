"""Exactly certify every configuration listed as 'MINIMAL n=.. m=.. degs=.. edges=[...]' in a file."""
import sys, ast
from itertools import product
from certify_forbidden import certificate
ok_all = True
for line in open(sys.argv[1]):
    if not line.strip().startswith("MINIMAL"): continue
    n = int(line.split("n=")[1].split()[0])
    E = ast.literal_eval(line.split("edges=")[1].strip())
    kinds = {}
    for mids in product(*E):
        if len(set(mids)) < len(mids): continue
        c = certificate(n, E, mids)
        k = c[0] if c else "UNCERTIFIED"
        kinds[k] = kinds.get(k, 0) + 1
    if "UNCERTIFIED" in kinds: ok_all = False
    print(f"n={n} m={len(E)}: {kinds}", flush=True)
print("ALL CERTIFIED" if ok_all else "SOME UNCERTIFIED")

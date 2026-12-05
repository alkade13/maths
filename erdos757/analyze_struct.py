"""Analyze a periodic structure: sparsity/linearity on deep truncations, which certified forbidden configurations it
contains (sub-hypergraph search on a truncation), realizability, and a minimal forcing set for the first coincidence."""
import sys, ast, random
import networkx as nx
from networkx.algorithms import isomorphism
from fractions import Fraction as F
from periodic_tools import parse, truncation, sparse_ok, linear_ok, realize
from verify45 import is45_fast

def load_forbidden(path="data/forbidden_configs.txt"):
    out = []
    for line in open(path):
        if line.startswith("MINIMAL"):
            n = int(line.split("n=")[1].split()[0]); E = ast.literal_eval(line.split("edges=")[1].strip())
            out.append((n, E))
    return out

def contains(host_edges, pat_edges):
    """sub-hypergraph (not nec. induced) containment via backtracking over edges."""
    inc = {}
    for k, e in enumerate(host_edges):
        for v in e: inc.setdefault(v, []).append(k)
    order = [pat_edges[0]]; rest = list(pat_edges[1:])
    while rest:
        for i, e in enumerate(rest):
            if any(set(e) & set(f) for f in order): order.append(e); rest.pop(i); break
        else: order.append(rest.pop(0))
    import itertools
    def rec(k, mp, used):
        if k == len(order): return True
        pe = order[k]
        anchor = next((mp[v] for v in pe if v in mp), None)
        cands = inc.get(anchor, []) if anchor is not None else range(len(host_edges))
        for he in cands:
            H = host_edges[he]
            for perm in itertools.permutations(H):
                ok = True; new = []
                for pv, hv in zip(pe, perm):
                    if pv in mp:
                        if mp[pv] != hv: ok = False; break
                    elif hv in used: ok = False; break
                    else: mp[pv] = hv; used.add(hv); new.append(pv)
                if ok and rec(k + 1, mp, used): return True
                for pv in new: used.discard(mp[pv]); del mp[pv]
        return False
    return rec(0, {}, set())

if __name__ == "__main__":
    s = sys.argv[1]
    p, E = parse(s)
    for L in (5, 7):
        V, edges, R = truncation(p, E, L)
        print(f"L={L}: linear={linear_ok(edges)} sparse={sparse_ok(V, edges)}")
    V, edges, R = truncation(p, E, 4)
    forb = load_forbidden()
    hits = [i for i, (n, Ef) in enumerate(forb) if contains(edges, Ef)]
    print("contains certified forbidden configs (indices in data/forbidden_configs.txt):", hits)
    val = realize(p, E, 2)
    pts = list(val.values())
    from collections import Counter
    c = Counter(pts)
    d = [(k, [kk for kk, vv in val.items() if vv == k]) for k, n in c.items() if n > 1]
    print("coincidences in generic 2-level realization:", [x[1] for x in d][:6])
    if len(set(pts)) == len(pts):
        print("(4,5):", is45_fast(pts)[0])

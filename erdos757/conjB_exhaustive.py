"""Exhaustive check of Conjecture B (9*tau <= 3n + m) and exact alpha_min(n) over ALL combinatorial types of
3-AP hypergraphs of (4,5)-sets with n <= NMAX points (every such hypergraph is linear + hereditarily sparse,
hence appears in the enumeration; we test realizability only where needed)."""
import sys, pickle, os
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from enum_configs import extensions, sparse_ok, canon_graph, realizable
from verify45 import max_indep

def main(NMAX):
    levels = {1: [[]]}
    for n in range(2, NMAX + 1):
        buckets = {}
        for E in levels[n - 1]:
            for E2 in extensions(n - 1, E):
                if len(E2) > n - 2 or not sparse_ok(n, E2): continue
                G = canon_graph(n, E2)
                h = nx.weisfeiler_lehman_graph_hash(G, node_attr='t', iterations=4)
                lst = buckets.setdefault(h, [])
                nm = lambda a, b: a['t'] == b['t']
                if any(GraphMatcher(G, H, node_match=nm).is_isomorphic() for (_, H) in lst): continue
                lst.append((E2, G))
        levels[n] = [E for lst in buckets.values() for (E, G) in lst]
        # sort by alpha ascending, find min alpha among realizable; check conj B for all realizable with f>0
        data = []
        for E in levels[n]:
            a, _ = max_indep(n, [tuple(e) for e in E]) if E else (n, [])
            f = 9 * (n - a) - 3 * n - len(E)
            data.append((a, f, E))
        viol = [(a, f, E) for (a, f, E) in data if f > 0]
        viol_real = [(a, f, E) for (a, f, E) in viol if realizable(n, E) is not None]
        amin = None
        for a, f, E in sorted(data, key=lambda t: t[0]):
            if realizable(n, E) is not None:
                amin = (a, f, E); break
        fmax_real = None
        for a, f, E in sorted(data, key=lambda t: -t[1]):
            if realizable(n, E) is not None:
                fmax_real = (f, a, E); break
        print(f"n={n}: types={len(levels[n])}  abstract violators of 9tau<=3n+m: {len(viol)}  realizable violators: {len(viol_real)}"
              f"  exact alpha_min={amin[0]} (ceil((5n+2)/9)={-(-(5*n+2)//9)})  max f over realizable={fmax_real[0]}  attained by m={len(fmax_real[2])} {fmax_real[2]}", flush=True)
        for a, f, E in viol_real:
            print("   REALIZABLE VIOLATOR:", a, f, E, flush=True)
    pickle.dump(levels, open(f"runs/levels_{NMAX}.pkl", "wb"))

if __name__ == "__main__":
    main(int(sys.argv[1]))

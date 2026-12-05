"""Enumerate linear, hereditarily (|S|-2)-sparse 3-graphs on n<=NMAX vertices up to isomorphism (vertex-by-vertex
augmentation), test realizability as 3-AP hypergraphs of (4,5)-sets, and list the MINIMAL non-realizable ones.
Realizability of (H, orientation): generic point of {x : 2x_b = x_a + x_c for each edge} is a (4,5)-set.
Positive answers are rigorous (mod-p certificate); negative answers are exact when the solution space is
2-dimensional (tight case) and hold with probability ~1-1e-15 otherwise."""
import sys, random, itertools
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
P = (1 << 61) - 1

def canon_graph(n, E):
    G = nx.Graph()
    G.add_nodes_from(range(n), t=0)
    for k, e in enumerate(E):
        G.add_node(('e', k), t=1)
        for v in e:
            G.add_edge(v, ('e', k))
    return G

def sparse_ok(n, E):
    m = len(E)
    for e0 in range(m):
        lst = []
        for k, e in enumerate(E):
            lst += [e] * (3 if k == e0 else 1)
        match = [-1] * n
        def aug(i, seen):
            for v in lst[i]:
                if v in seen: continue
                seen.add(v)
                if match[v] < 0 or aug(match[v], seen):
                    match[v] = i; return True
            return False
        for i in range(len(lst)):
            if not aug(i, set()): return False
    return True

def solve_generic(n, E, mids):
    """Return generic solution mod P (free vertices random), or None if singular."""
    midset = set(mids)
    unk = [v for v in range(n) if v in midset]
    pos = {v: i for i, v in enumerate(unk)}
    fv = {v: random.randrange(P) for v in range(n) if v not in midset}
    m = len(unk)
    A = [[0] * (m + 1) for _ in range(m)]
    for e, b in zip(E, mids):
        r = pos[b]
        A[r][r] = (A[r][r] + 2) % P
        for v in e:
            if v == b: continue
            if v in pos: A[r][pos[v]] = (A[r][pos[v]] - 1) % P
            else: A[r][m] = (A[r][m] + fv[v]) % P
    for c in range(m):
        pr = next((r for r in range(c, m) if A[r][c]), None)
        if pr is None: return None
        A[c], A[pr] = A[pr], A[c]
        iv = pow(A[c][c], P - 2, P)
        A[c] = [x * iv % P for x in A[c]]
        for r in range(m):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [(x - f * y) % P for x, y in zip(A[r], A[c])]
    x = [0] * n
    for v in range(n):
        x[v] = A[pos[v]][m] if v in pos else fv[v]
    return x

def is45_mod(x):
    n = len(x)
    if len(set(x)) < n: return False
    sums = {}
    for i in range(n):
        for j in range(i + 1, n):
            s = (x[i] + x[j]) % P
            if s in sums: return False
            sums[s] = (i, j)
    aps = []
    for b in range(n):
        d = 2 * x[b] % P
        if d in sums: aps.append((sums[d][0], b, sums[d][1]))
    seen = set()
    for (a, b, c) in aps:
        for pr in ((min(a, b), max(a, b)), (min(a, c), max(a, c)), (min(b, c), max(b, c))):
            if pr in seen: return False
            seen.add(pr)
    return True

def realizable(n, E):
    for mids in itertools.product(*E):
        if len(set(mids)) < len(mids): continue
        for _ in range(2):
            x = solve_generic(n, E, mids)
            if x is not None and is45_mod(x):
                return mids
    return None

def extensions(n, E):
    """Add vertex n with new edges {n,a,b}: pairs pairwise disjoint and not already covered."""
    covered = set()
    for e in E:
        for a, b in itertools.combinations(sorted(e), 2): covered.add((a, b))
    pairs = [pr for pr in itertools.combinations(range(n), 2) if pr not in covered]
    out = []
    def rec(start, chosen, used):
        out.append(list(chosen))
        for i in range(start, len(pairs)):
            a, b = pairs[i]
            if a in used or b in used: continue
            chosen.append((a, b)); rec(i + 1, chosen, used | {a, b}); chosen.pop()
    rec(0, [], frozenset())
    res = []
    for ch in out:
        E2 = E + [tuple(sorted((a, b, n))) for (a, b) in ch]
        res.append(E2)
    return res

def main(NMAX):
    levels = {1: [[]]}
    nonreal_all = []
    for n in range(2, NMAX + 1):
        buckets = {}
        cnt = 0
        for E in levels[n - 1]:
            for E2 in extensions(n - 1, E):
                if len(E2) > n - 2: continue
                if not sparse_ok(n, E2): continue
                G = canon_graph(n, E2)
                h = nx.weisfeiler_lehman_graph_hash(G, node_attr='t', iterations=4)
                lst = buckets.setdefault(h, [])
                nm = lambda a, b: a['t'] == b['t']
                if any(GraphMatcher(G, H, node_match=nm).is_isomorphic() for (_, H) in lst): continue
                lst.append((E2, G)); cnt += 1
        levels[n] = [E for lst in buckets.values() for (E, G) in lst]
        # realizability; minimal non-realizable: all single-edge deletions realizable (vertex deletions follow)
        nr = []
        for E in levels[n]:
            if not E: continue
            if realizable(n, E) is None:
                minimal = all(realizable(n, [f for f in E if f != e]) is not None for e in E)
                nr.append((E, minimal))
        tight = sum(1 for E in levels[n] if len(E) == n - 2)
        print(f"n={n}: {len(levels[n])} sparse linear 3-graphs (tight: {tight}); non-realizable: {len(nr)}; minimal non-realizable: {sum(1 for _, mm in nr if mm)}", flush=True)
        for E, mm in nr:
            if mm:
                degs = sorted((sum(v in e for e in E) for v in range(n)), reverse=True)
                print(f"   MINIMAL n={n} m={len(E)} degs={degs} edges={E}", flush=True)
        nonreal_all += nr

if __name__ == "__main__":
    main(int(sys.argv[1]))

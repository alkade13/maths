"""Exact verification utilities for Erdos #757 ((4,5)-sets and Sidon subsets)."""
from fractions import Fraction as F
from itertools import combinations
import sys

def is45_bruteforce(A):
    A = sorted(A)
    for q in combinations(A, 4):
        d = {abs(x - y) for x, y in combinations(q, 2)}
        if len(d) < 5:
            return False, q
    return True, None

def is45_fast(A):
    """(4,5) <=> distinct, all pair sums x_i+x_j (i<j) distinct, and 3-AP hypergraph linear."""
    A = sorted(A)
    n = len(A)
    if len(set(A)) != n:
        return False, "dup"
    sums = {}
    for i in range(n):
        for j in range(i + 1, n):
            s = A[i] + A[j]
            if s in sums:
                return False, ("quad", sums[s], (i, j))
            sums[s] = (i, j)
    aps = three_aps(A)
    pairs = {}
    for e in aps:
        for p in combinations(sorted(e), 2):
            if p in pairs:
                return False, ("nonlinear", pairs[p], e)
            pairs[p] = e
    return True, aps

def three_aps(A):
    A = sorted(A)
    idx = {x: i for i, x in enumerate(A)}
    out = []
    for i in range(len(A)):
        for j in range(i + 1, len(A)):
            m = (A[i] + A[j]) / 2 if not isinstance(A[i], int) else F(A[i] + A[j], 2)
            if m in idx:
                out.append((i, idx[m], j))
    return out

def max_indep(n, edges):
    """Exact maximum independent set of a 3-uniform hypergraph on vertices 0..n-1 (bitmask B&B)."""
    emask = [sum(1 << v for v in e) for e in edges]
    inc = [[] for _ in range(n)]
    for k, e in enumerate(edges):
        for v in e:
            inc[v].append(k)
    best = [0, 0]
    order = sorted(range(n), key=lambda v: -len(inc[v]))
    def rec(pos, chosen, cnt):
        if cnt + (n - pos) <= best[0]:
            return
        if pos == n:
            best[0], best[1] = cnt, chosen
            return
        v = order[pos]
        ok = True
        nc = chosen | (1 << v)
        for k in inc[v]:
            if emask[k] & nc == emask[k]:
                ok = False
                break
        if ok:
            rec(pos + 1, nc, cnt + 1)
        rec(pos + 1, chosen, cnt)
    rec(0, 0, 0)
    return best[0], [v for v in range(n) if best[1] >> v & 1]

def sidon_number(A):
    A = sorted(A)
    ok, aps = is45_fast(A)
    assert ok
    return max_indep(len(A), aps)

if __name__ == "__main__":
    O = [0, 49, 75, 83, 98, 101, 117, 119, 121, 159, 269]
    print("O brute (4,5):", is45_bruteforce(O)[0], " fast:", is45_fast(O)[0])
    aps = three_aps(O)
    print("3-APs:", [tuple(O[i] for i in e) for e in aps])
    print("alpha(O) =", max_indep(len(O), aps))
    phi = lambda x: F(101) + F(18) * F(x) / 269
    S = [F(x) for x in O]
    cur = [F(x) for x in O]
    for K in range(2, 9):
        cur = [phi(x) for x in cur]
        S = sorted(set(S) | set(cur))
        ok, aps = is45_fast(S)
        a = max_indep(len(S), aps)[0] if ok else None
        bf = is45_bruteforce(S)[0] if len(S) <= 40 else "skip"
        print(f"K={K} |S|={len(S)} m={len(aps) if ok else '-'} (4,5)={ok} brute={bf} alpha={a} ratio={a/len(S) if a else None:.5f}")

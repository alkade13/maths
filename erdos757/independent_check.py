"""Independent brute-force check (no hypergraph reasoning): (4,5)-property over all 4-subsets, and the
largest Sidon subset by exhaustive search over subsets (all pairwise sums a+b, a<=b, distinct)."""
from itertools import combinations
import sys

def is45(A):
    return all(len({abs(x - y) for x, y in combinations(q, 2)}) >= 5 for q in combinations(A, 4))

def is_sidon(B):
    s = set()
    for i in range(len(B)):
        for j in range(i, len(B)):
            t = B[i] + B[j]
            if t in s:
                return False
            s.add(t)
    return True

def largest_sidon(A):
    A = sorted(A)
    for k in range(len(A), 0, -1):
        for B in combinations(A, k):
            if is_sidon(B):
                return k, B
    return 0, ()

for name, A in [("O (11 pts)", [0, 49, 75, 83, 98, 101, 117, 119, 121, 159, 269]),
                ("T (14 pts)", [0, 105, 158, 210, 262, 316, 498, 524, 527, 838, 1054, 1414, 1584, 2330])]:
    k, B = largest_sidon(A)
    print(f"{name}: (4,5)={is45(A)}  largest Sidon subset size={k}  e.g. {B}  ratio={k}/{len(A)}")

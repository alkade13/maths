"""Exact realization of a maximal pair-structure "2:a,c 3:a,c ..." (vertices 0,1 fixed at 0 and 1)."""
from fractions import Fraction as F
from verify45 import is45_fast, max_indep, three_aps
from periodic_tools import solve

def parse_pairs(n, s):
    pa = {}
    for tok in s.split():
        v, rest = tok.split(':')
        if rest == 'F':
            continue
        a, c = rest.split(',')
        pa[int(v)] = (int(a), int(c))
    return pa

def realize_pairs(n, pa, free_vals=None):
    """vertices not in pa are free: 0->0, 1->1, others -> given/generic values."""
    import random
    fixed = {0: F(0), 1: F(1)}
    for v in range(2, n):
        if v not in pa:
            fixed[v] = F(free_vals[v]) if free_vals and v in free_vals else F(random.randint(1, 10**9), 10**9 + 7)
    unk = [v for v in range(n) if v not in fixed]
    pos = {v: i for i, v in enumerate(unk)}
    m = len(unk)
    A = [[F(0)] * m for _ in range(m)]; b = [F(0)] * m
    for v in unk:
        r = pos[v]; A[r][r] += 2
        for u in pa[v]:
            if u in pos: A[r][pos[u]] -= 1
            else: b[r] += fixed[u]
    y = solve(A, b) if m else []
    x = [None] * n
    for v in range(n):
        x[v] = fixed[v] if v in fixed else y[pos[v]]
    return x

"""Try to extend the tight 14-point set T by 2 points (each completing a 3-AP with two points of T or with each other)
so that alpha increases by at most 1 -> would violate Conjecture B (9tau <= 3n+m)."""
from fractions import Fraction as F
from itertools import combinations
from verify45 import is45_fast, max_indep

T = [0, 105, 158, 210, 262, 316, 498, 524, 527, 838, 1054, 1414, 1584, 2330]
ok, aps = is45_fast(T)
n = len(T)
# all maximum independent sets of H(T)
emask = [sum(1 << v for v in e) for e in aps]
maxsets = []
for S in range(1 << n):
    if bin(S).count('1') != 8: continue
    if all(S & em != em for em in emask): maxsets.append(S)
print("alpha(T)=8; number of maximum independent sets:", len(maxsets))
# candidate new points: completing a 3-AP with two points of T
cands = set()
for a, b in combinations(T, 2):
    for w in (F(a + b, 2), F(2 * a - b), F(2 * b - a)):
        if w not in T: cands.add(w)
cands = sorted(cands)
valid1 = [w for w in cands if is45_fast(T + [w])[0]]
print("single valid extensions:", len(valid1), "of", len(cands))
best = None
cnt = 0
for w1, w2 in combinations(valid1, 2):
    S = T + [w1, w2]
    ok2, aps2 = is45_fast(S)
    if not ok2: continue
    cnt += 1
    a2, _ = max_indep(len(S), aps2)
    if best is None or a2 < best[0]:
        best = (a2, w1, w2, len(aps2))
    if a2 <= 9:
        print("FOUND alpha", a2, "with", w1, w2, "m=", len(aps2))
# also: w2 completing a 3-AP with w1 and a point of T
for w1 in valid1:
    for t in T:
        for w2 in (F(w1 + t, 2), 2 * w1 - t, 2 * t - w1):
            if w2 in T or w2 == w1: continue
            S = T + [w1, w2]
            ok2, aps2 = is45_fast(S)
            if not ok2: continue
            cnt += 1
            a2, _ = max_indep(len(S), aps2)
            if a2 < best[0]: best = (a2, w1, w2, len(aps2))
            if a2 <= 9: print("FOUND alpha", a2, "with", w1, w2)
print("valid 16-point extensions tested:", cnt, " minimum alpha:", best)

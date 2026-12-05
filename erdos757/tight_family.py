"""Check the 14-point set with alpha=8 and try to attach O-chains to get alpha=(5n+2)/9 for n=14+9K."""
from fractions import Fraction as F
from struct_tools import parse_pairs, realize_pairs
from verify45 import is45_fast, max_indep, three_aps
import itertools

T_str = "2:4,0 3:4,13 4:8,11 5:11,0 6:0,7 7:5,12 8:2,9 9:10,1 10:8,6 11:2,6 12:0,3 13:8,1"
n = 14
x = realize_pairs(n, parse_pairs(n, T_str))
lo, hi = min(x), max(x)
den = 1
for v in x:
    den = den * v.denominator // __import__('math').gcd(den, v.denominator)
T = sorted(int((v - lo) * den) for v in x)
from math import gcd
g = 0
for v in T: g = gcd(g, v)
T = [v // g for v in T]
ok, aps = is45_fast(T)
a, I = max_indep(n, aps)
print("T =", T)
print("(4,5):", ok, " m =", len(aps), " alpha =", a, " 9tau-3n-m =", 9 * (n - a) - 3 * n - len(aps))

O = [0, 49, 75, 83, 98, 101, 117, 119, 121, 159, 269]
def attach_chain(base, u, v, K):
    """Map O's (0,269) onto (u,v) and continue the self-similar chain phi(x)=101+18x/269 inside."""
    pts = set(F(p) for p in base)
    cur = [F(p) for p in O]
    for j in range(K):
        # affine map sending 0->u, 269->v applied to phi^j(O)
        pts |= {F(u) + (F(v) - F(u)) * c / 269 for c in cur}
        cur = [F(101) + F(18) * c / 269 for c in cur]
    return sorted(pts)

idx = {p: i for i, p in enumerate(T)}
results = []
for (u, v) in itertools.permutations(T, 2):
    # need alpha(T - {u,v}) <= 7 for the potential argument
    rest = [p for p in T if p not in (u, v)]
    okr, apr = is45_fast(rest)
    ar, _ = max_indep(len(rest), apr)
    if ar > 7:
        continue
    S = attach_chain(T, u, v, 1)
    if len(S) != n + 9:
        continue
    ok1, aps1 = is45_fast(S)
    if not ok1:
        continue
    a1, _ = max_indep(len(S), aps1)
    results.append((u, v, a1))
    print(f"pair ({u},{v}): alpha(T-uv)={ar}; T+1 copy: n={len(S)} (4,5)=True alpha={a1} (target {(5*len(S)+2)//9 if (5*len(S)+2)%9==0 else (5*len(S)+2)/9})")
print(len(results), "valid attachments")

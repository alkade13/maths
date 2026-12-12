"""Hand-checkable verifications for the q = 8 cubic exception (pure Python, ~10 s).
new   C1 : y^3 = x^4 + x          (branch set F_4 u {inf} = P^1(F_4))
trace C2 : y^3 = x^4 + x^2 + x    (= Tr_{F_8/F_2}(x); branch set ker Tr u {inf})
"""
from collections import Counter
from fractions import Fraction
from gf import GF

f_new   = lambda F, x: F.pw(x, 4) ^ x
f_trace = lambda F, x: F.pw(x, 4) ^ F.pw(x, 2) ^ x
CURVES = [('new  ', f_new), ('trace', f_trace)]

def npoints(F, f):  # smooth projective model: affine points + the single point (0:1:0)
    return 1 + sum(1 for x in F.els() for y in F.els() if F.pw(y, 3) == f(F, x))

print('1. Point counts over F_{2^k}, k=1..6, and L-polynomial over F_2')
for name, f in CURVES:
    N = [npoints(GF(k), f) for k in range(1, 7)]
    S = [None] + [2**k + 1 - N[k-1] for k in range(1, 7)]
    e = [Fraction(1)]
    for k in range(1, 4):
        e.append(sum((-1)**(i-1) * e[k-i] * S[i] for i in range(1, k+1)) / k)
    a = [int((-1)**k * e[k]) for k in range(4)]
    print(f'   {name}: N = {N};  L(T) = {a + [2*a[2], 4*a[1], 8]}  (1+8T^6: every alpha^6 = -8, maximal over F_64; 64+1+2*3*8 = 113)')

F = GF(6); E = F.els()
w = F.exp[21]                      # primitive cube root of unity, F_4 = {0,1,w,w^2}
F4 = {0, 1, w, F.mul(w, w)}
kerTr = {x for x in E if f_trace(F, x) == 0}
print('\n2. Branch sets: roots of x^4+x =', sorted(x for x in E if f_new(F, x) == 0) == sorted(F4) and 'F_4',
      '; roots of x^4+x^2+x lie in F_8:', all(F.pw(x, 8) == x for x in kerTr))
print('   cross-ratios of 4 branch points: new ->', sorted({F.log[F.mul(a, F.inv(b))] % 21 == 0 for a in F4 - {0} for b in F4 - {0} if a != b}),
      '(in F_4);  trace ->', sorted({F.log[F.mul(a, F.inv(b))] % 21 == 0 for a in kerTr - {0} for b in kerTr - {0} if a != b}),
      '(not in F_4): branch sets not PGL_2-equivalent')

print('\n3. Flexes (tangent at (a,b): x=a+b^2 t, y=b+t gives t^2(b+t+b^8t^2) [new], t^2(b+b^4+t+b^8t^2) [trace])')
def tangent_mult(f, a, b):
    # multiplicity at t=0 of G(t) = F(a+b^2 t, b+t) with F = y^3 + f(x), computed by evaluating the polynomial in t
    # via its coefficients: expand by interpolation over F_64 (degree 4 in t)
    pts = list(range(5)); vals = []
    for t in pts:
        x = a ^ F.mul(F.mul(b, b), t); y = b ^ t
        vals.append(F.pw(y, 3) ^ f(F, x))
    # Lagrange -> coefficients
    coeff = [0]*5
    for i, ti in enumerate(pts):
        num = [1]; den = 1
        for j, tj in enumerate(pts):
            if j == i: continue
            num = [ (num[k-1] if k > 0 else 0) ^ F.mul(tj, num[k] if k < len(num) else 0) for k in range(len(num)+1)]
            den = F.mul(den, ti ^ tj)
        s = F.mul(vals[i], F.inv(den))
        for k in range(5): coeff[k] ^= F.mul(s, num[k])
    return next(k for k in range(5) if coeff[k])
for name, f in CURVES:
    m = Counter(tangent_mult(f, x, y) for x in E for y in E if F.pw(y, 3) == f(F, x))
    print(f'   {name}: affine tangent multiplicities {dict(m)} + hyperflex (0:1:0)  ->  {m[3] + m[4] + 1} flexes')
print('   (all flexes are F_64-rational: their coordinates lie in F_4 resp. F_8 x F_4; projective linear maps preserve flexes)')

print('\n4. Lines of P^2(F_64) by number of F_64-points of the curve on them')
LINES = [(x, y, 1) for x in E for y in E] + [(x, 1, 0) for x in E] + [(1, 0, 0)]
for name, f in CURVES:
    P = [(x, y, 1) for x in E for y in E if F.pw(y, 3) == f(F, x)] + [(0, 1, 0)]
    h = Counter(sum(1 for p in P if (F.mul(l[0], p[0]) ^ F.mul(l[1], p[1]) ^ F.mul(l[2], p[2])) == 0) for l in LINES)
    print(f'   {name}: {sorted(h.items())}')

print('\n5. C_9-structure of the new curve: u = y^3/x = x^3+1 satisfies y^9 = u^3 (u+1) (a quotient of X^9+Y^9=1 via u=X^9, y=X^3 Y)')
ok2 = all(F.pw(y, 9) == F.mul(F.pw(u, 3), u ^ 1)
          for x in E for y in E if x and F.pw(y, 3) == f_new(F, x) for u in [F.mul(F.pw(y, 3), F.inv(x))])
print('   identity y^9 = u^3(u+1) with u = y^3/x holds at every affine point with x != 0:', ok2,
      '; u = x^3 + 1 there:', all(F.mul(F.pw(y, 3), F.inv(x)) == F.pw(x, 3) ^ 1 for x in E for y in E if x and F.pw(y, 3) == f_new(F, x)))
FermatPts = sum(1 for X in E for Y in E if F.pw(X, 9) ^ F.pw(Y, 9) == 1)
print('   affine points of X^9+Y^9=1 over F_64:', FermatPts, '(+9 at infinity = 513 = 64+1+2*28*8: maximal, genus 28)')

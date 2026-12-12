from gf import GF
F = GF(6); E = range(64); L = F.log
def ev(f, x):  # f = [a0..a4]
    v = 0
    for c in reversed(f): v = F.mul(v, x) ^ c
    return v
import sys
rows = [tuple(map(int, l.split())) for l in open(sys.argv[1] if len(sys.argv) > 1 else 'g3_maximal.txt')]
items = set()
for c,a3,a2,a1,a0 in rows:
    f = [a0,a1,a2,a3,1]; R = frozenset(x for x in E if ev(f,x) == 0)
    assert len(R) == 4, "a maximal curve with non-split f!"
    items.add((R, L[c] % 3))
print('maximal pairs:', len(items), '; all quartics split over F_64')
def act(R, cc, a, b):  # substitute x -> a x + b : new roots (r - b)/a, twist c*a^4
    Rn = frozenset(F.mul(r ^ b, F.inv(a)) for r in R)
    return Rn, (cc + 4*L[a]) % 3
seen = set(); orbits = []
for it in sorted(items, key=lambda t: (sorted(t[0]), t[1])):
    if it in seen: continue
    orb = {act(*it, a, b) for a in range(1,64) for b in E}
    assert orb <= items
    seen |= orb; orbits.append((it, len(orb)))
F4 = frozenset([0,1,F.exp[21],F.exp[42]])
F8 = {0} | {F.exp[9*i] for i in range(7)}
def is_affine_subspace(R):
    r0 = next(iter(R)); S = {r ^ r0 for r in R}
    return all((s ^ t) in S for s in S for t in S)
for (R, cc), size in orbits:
    stab = 4032 // size
    print(f'orbit size {size:4d}, |stabilizer in AGL1(F64)| = {stab:2d}, |Aut| from normalizer = {3*stab},',
          'roots form F2-affine plane:', is_affine_subspace(R),
          '| contains F_4-translate:', any(frozenset(F.mul(a, r) ^ b for r in F4) == R for a in range(1,64) for b in E),
          '| inside an F_8-translate-scaling:', any({F.mul(a, r ^ b) for r in R} <= F8 for a in range(1,64) for b in E))

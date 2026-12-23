"""Counts of squares near a capped germ, by type and sign, for several caps: a test of the local index.

For a polygonal arc c(s) and s < t let g(s,t) = (f(a + i(b-a)), f(b + i(b-a))), a = c(s), b = c(t), f < 0 on the left.
Every inscribed square gives 3, 2 or 1 zeros of g (type I, II, III).  The sum of the local degrees over the squares near a
capped germ must be -W, whatever the cap.  All squares are enumerated exactly (../square_finder); signs are signs of exact
determinants evaluated in floating point (their relative size is reported and is never close to 0).

    python3 local_index.py        -> data/local_index.json
"""
import cmath, json, math, os, random, subprocess, sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from germ import Germ, index_W

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "..", "square_finder", "target", "release", "square_finder")
WORK = os.path.join(HERE, "data", "work")
TYPE = {1: "I", 0: "II", -1: "III"}


def squares(P, tag, scale=2e7, min_side=0):
    """Exact enumeration.  Returns [(type, [edge], [vertex], zeros)], zeros = list of (sign, |det|/scale)."""
    os.makedirs(WORK, exist_ok=True)
    m = max(max(abs(z.real), abs(z.imag)) for z in P)
    Q = [(round(z.real / m * scale), round(z.imag / m * scale)) for z in P]
    path = os.path.join(WORK, tag + ".txt")
    open(path, "w").writelines("%d %d\n" % q for q in Q)
    r = json.loads(subprocess.run([BIN, path, "--json", "--top", "10000000", "--threads", "1", "--min-side", str(min_side)],
                                  capture_output=True, text=True, check=True).stdout)
    assert r["simple"] and r["num_families"] == 0 and len(r["squares"]) == r["num_squares"], (tag, r["simple"], r["num_families"])
    Z, n, out = [complex(*q) for q in Q], len(Q), []
    area = sum((Z[i].conjugate() * Z[(i + 1) % n]).imag for i in range(n))
    for s in r["squares"]:
        t = [float(F(x)) for x in s["t"]]
        d = [Z[(e + 1) % n] - Z[e] for e in s["edges"]]
        v = [Z[e] + x * w for e, x, w in zip(s["edges"], t, d)]
        if ((v[1] - v[0]).conjugate() * (v[2] - v[1])).imag < 0: v, d, t, ed = v[::-1], d[::-1], t[::-1], s["edges"][::-1]
        else: ed = s["edges"]
        pos, zeros = [e + x for e, x in zip(ed, t)], []
        for i in range(4):
            j, k, l = (i + 1) % 4, (i + 2) % 4, (i + 3) % 4
            if pos[i] < pos[j]:
                ta, tb, nc, nd = d[i] / abs(d[i]), d[j] / abs(d[j]), -1j * d[k] / abs(d[k]), -1j * d[l] / abs(d[l])
                dot = lambda n_, w: (n_.conjugate() * w).real
                det = dot(nd, (1 - 1j) * ta) * dot(nc, (1 + 1j) * tb) - dot(nd, 1j * tb) * dot(nc, -1j * ta)
                zeros.append((1 if det > 0 else -1, abs(det)))
        out.append((TYPE[{3: 1, 2: 0, 1: -1}[len(zeros)]], ed, [w * m / scale for w in v], zeros, pos))
    return out, r


def tally(L):
    c = {k: sum(q[0] == k for q in L) for k in ("I", "II", "III")}
    c["signed"] = sum(z[0] for q in L for z in q[3])
    c["signed by type"] = [sum(z[0] for q in L if q[0] == k for z in q[3]) for k in ("I", "II", "III")]
    c["min |det|"] = round(min((z[1] for q in L for z in q[3]), default=9), 6)
    return c


def signed_action(P, q):
    """For a type I square with vertices p1 < p2 < p3 < p4 in time: area(p1->p2, closed through the centre) + area(p3->p4, ...)."""
    X = lambda u, v: (u.conjugate() * v).imag / 2
    o = sorted(range(4), key=lambda i: q[4][i]); v = [q[2][i] for i in o]; pos = [q[4][i] for i in o]; c = sum(v) / 4; a = 0
    for i in (0, 2):
        w = [v[i]] + P[int(pos[i]) + 1:int(pos[i + 1]) + 1] + [v[i + 1], c]
        a += sum(X(w[k], w[(k + 1) % len(w)]) for k in range(len(w)))
    return a


# ---------------------------------------------------------------- polygonal logarithmic germs
CAPS = {"chord": [], "through 0": [0j], "bent": [.4 + .3j, -.3 + .2j]}


def spiral_germ(mu, om, K, cap, reverse=False):
    """Closed polygon: arm 1 down to |mu|^(K-1), cap, arm 2 back, arc outside.  reverse: the arc goes round the other side
    of the plane, so that the curve bounds the other sector."""
    r = mu ** (K - 1)
    p0, p1 = cmath.phase(om / mu), cmath.phase(1 / mu)
    span = (p1 - p0) % (2 * math.pi) - (2 * math.pi if reverse else 0)
    arc = [1.25 * cmath.exp(1j * (p0 + s / 9 * span)) for s in range(1, 9)]
    return [mu ** k for k in range(K)] + [z * r for z in cap] + [om * mu ** k for k in range(K - 1, -1, -1)] + [om / mu] + arc + [1 / mu]


def germ_job(a):
    name, mu, om, K, cap, rev = a
    m, o = complex(*map(float, mu)), complex(*map(float, om))
    P = spiral_germ(m, o, K, CAPS[cap], rev)
    if rev: P = P[::-1]
    sq, r = squares(P, "germ_%s_%d_%s_%d" % (name, K, cap.replace(" ", ""), rev))
    cut = abs(m) ** (K / 2)
    size = [max(map(abs, q[2])) for q in sq]
    near, far = [q for q, x in zip(sq, size) if x < cut], [q for q, x in zip(sq, size) if x >= cut]
    gap = (max([x for x in size if x < cut], default=0), min([x for x in size if x >= cut], default=9))
    return dict(germ=name, turns=K, cap=cap, reversed=rev, near=tally(near), far=tally(far), total_type_I=tally(sq)["I"],
                scale_gap=[float("%.2g" % (gap[0] / abs(m) ** (K - 1))), float("%.2g" % (gap[1] / abs(m) ** (K - 1)))])


# ---------------------------------------------------------------- coils inserted in a straight line
def line_coil(psi, N, cap, per=20, seed=1, law="fermat"):
    """Line with a coil of radius 1: arm in at angle pi + u, arm out at angle pi + psi + u, 0 <= u <= 2 pi N."""
    rnd, U, m = random.Random(seed), 2 * math.pi * N, int(N * per)
    rad = (lambda x: math.sqrt(1 - .97 * x)) if law == "fermat" else (lambda x: 1 - .8 * x)
    jit = lambda: 1 + 1e-4 * rnd.uniform(-1, 1)
    arm = lambda p: [rad(k / m) * jit() * cmath.exp(1j * (math.pi + p + U * k / m)) for k in range(m + 1)]
    A, B = arm(0), arm(psi)
    r, e = rad(1), cmath.exp(1j * (math.pi + U))
    mid = {"chord": [], "through 0": [r * 1e-3 * (1 + 2j)], "S": [r * e * z for z in (.55 - .5j, .1 - .45j, -.2 + .4j)], "bump": [r * e * z for z in (.3 + .35j, -.1 - .3j)]}[cap]
    p = math.pi + psi; n = max(2, int(abs(2 * math.pi - p) * 4))
    out = [1.12 * cmath.exp(1j * (p + (2 * math.pi - p) * j / n)) for j in range(n)] if abs(psi - math.pi) > 1e-9 else []
    return [-9 + 0j] + A + mid + B[::-1] + out + [9 + 0j, 2.3 + 23j]


def coil_job(a):
    law, deg, N, cap = a
    P = line_coil(math.radians(deg), N, cap, law=law)
    sq, r = squares(P, "coil_%s_%d_%s_%s" % (law, deg, N, cap.replace(" ", "")))
    n = len(P); far = {n - 1, n - 2}                                   # the two long edges
    near = [q for q in sq if not far & set(q[1])]
    ac = [signed_action(P, q) for q in near if q[0] == "I"]
    return dict(law=law, psi_deg=deg, turns=N, cap=cap, vertices=n, near=tally(near), far=tally([q for q in sq if far & set(q[1])]),
                type_I_action_positive=sum(x > 0 for x in ac), type_I_action_negative=sum(x < 0 for x in ac))


def action_example():
    """The number of near type I squares with positive action is not even for this arc, although a straight segment has none:
    this count depends on the cap even modulo 2."""
    cap = [-.2 + .7j, -.2 - .7j, .9 - .5j, .6j, .1 + 1j, 1 + .2j]
    P = [-9 + 0j, -1.2 + 0j] + cap + [1.2 + 0j, 9 + 0j, 2.3 + 23j]
    sq, r = squares(P, "action"); n = len(P)
    near = [q for q in sq if not {n - 1, n - 2} & set(q[1])]
    return dict(cap=[[z.real, z.imag] for z in cap], near=tally(near), actions=sorted(round(signed_action(P, q), 4) for q in near if q[0] == "I"))


MU, OM, SYM = (F(15, 17), F(5, 17)), (F(-4, 5), F(3, 5)), (F(-1), F(0))

if __name__ == "__main__":
    G = [("sink", MU, OM, K, c, rev) for K in (30, 44) for c in CAPS for rev in (False, True)] + \
        [("symmetric", MU, SYM, 30, c, False) for c in CAPS]
    L = [("fermat", d, N, c) for d in (180, 150, 120, 90, 60) for N in (1.5, 3) for c in ("chord", "S")] + \
        [("fermat", 180, 6, c) for c in ("chord", "through 0", "S", "bump")] + [("linear", d, 2.5, c) for d in (180, 100) for c in ("chord", "bump")]
    with ProcessPoolExecutor(4) as ex:
        g, l = ex.map(germ_job, G), ex.map(coil_job, L)
        g, l = list(g), list(l)
    W = {n: index_W(Germ(MU, o)) for n, o in (("sink", OM), ("symmetric", SYM))}
    print("exact W:", W)
    ok = True
    for r in g:
        w = W[r["germ"]] * (-1 if r["reversed"] else 1)
        r["W"] = w; good = r["near"]["signed"] == -w if not r["reversed"] else r["near"]["signed"] == -w
        ok &= r["near"]["signed"] == -w and (r["near"]["I"] + r["near"]["III"] - w) % 2 == 0 and r["total_type_I"] % 2 == 1
        print(r)
    for r in l:
        ok &= r["near"]["signed"] == 0 and all(r["near"][k] % 2 == 0 for k in ("I", "II", "III"))
        print(r)
    ex = action_example(); print("positive action is not invariant:", ex)
    ok &= sum(x > 0 for x in ex["actions"]) % 2 == 1 and ex["near"]["I"] % 2 == 0 and ex["near"]["signed"] == 0
    json.dump(dict(exact_W=W, germs=g, coils=l, action_example=ex), open(os.path.join(HERE, "data", "local_index.json"), "w"), indent=1)
    print("PASS" if ok else "FAIL"); sys.exit(not ok)

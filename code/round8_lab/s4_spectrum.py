"""Squares of the labyrinth gamma and of its prunings: actions (modulo the enclosed area, distance to 0, as a fraction of it) and sides.

Curves (closed integer polygons with vertices on the curves):
  gamma      data points; full = the target curve with half the step
  cut e      polygonal truncation: every coil is cut by a radial segment at the depth where the level curve delta = 1e-e ends
  level e    Phi((1-1e-e) e^{it})
  one j e    Phi(r(t) e^{it}) with r(t) -> 1 except on the interval of t that belongs to coil j, where r = 1 - 1e-e: only coil j is pruned;
             and the truncation of coil j alone
ALL squares of each polygon are enumerated exactly (square_finder).  Which of them are squares of the curves?
  * gamma and the truncations consist of pieces with formulas (ellipse, segments, spirals): Newton from the square of the polygon, then
    Krawczyk's test in ball arithmetic.  A certified square is a square of the smooth curve.  The others are called artefacts (not a proof).
  * level curves: Newton and Krawczyk for z(t) = Phi((1-delta) e^{it}) itself.  The enclosure of the derivative on a box uses Koebe's
    distortion theorem, no interval evaluation of the 2000 maps.  Also two sampling densities.
  * waves: the number of quiet squares (action near 0) near a tip of a level curve depends on the step of the zipper, because the walls of the zipper
    domain have waves of about 1e-4.  So this number says nothing about conformal pruning.
Exact: the squares of the polygons and their actions.  Certified: what Krawczyk's test accepts.  Floating point: the rest.
usage: s4_spectrum.py [gamma | compare | depths | one | certify E [N] | tip E | waves | all]
time with the cache of s4_levels.py: gamma 5 s, compare 25 s, depths 25 s, one 10 s, certify E and tip E stop after 55 s, save their results
and continue at the next call.  Levels used: 80, 90, ..., 220 (`s4_levels.py cache E`), and optional with half the step 100, 140, 180, 220 (`cache E 2`)."""
from collections import Counter
from fractions import Fraction as Fr
from flint import arb_mat
import s4_levels as S
from s4_levels import *
from controls import finder, Poly                      # round7_lab

TINY, BIG, LOUD = .2, 1.2, .01               # side; action as a fraction of the area
MAIN = (100, 140, 180, 220)
DENS = 4e-3                                   # partner tolerance for two sampling densities.  The first choice 4e-4 was smaller than the shift caused by the
                                              # sampling (sagitta of the edges of the body: 4e-4; gamma itself fails it for 13 % of its squares).


# ------------------------------------------------------------------ polygons with labels: (piece, u at the start, u at the end)
def cut_polygon(xs):
    """gamma with finger j cut at depth xs[j] (None: not cut) by a radial segment.  Returns the polygon, the labels and the list of pieces."""
    pieces, Pp, lab = list(LAB().pieces), [], []
    for i, q in enumerate(LAB().pieces):
        j = q["j"]; idx = [n for n, x in enumerate(S.EDGE) if x[0] == i]; t = None if j is None or xs[j] is None else LAB().turn_at(j, xs[j])
        if t is None: Pp += [S.P[n] for n in idx]; lab += [S.EDGE[n] for n in idx]; continue
        f = LAB().fingers[j]; assert t > 0
        if q["kind"] == "L": Pp += [S.P[n] for n in idx]; lab += [S.EDGE[n] for n in idx]
        elif q["kind"] == "S":
            uc = t / f.T if not q["rev"] else 1 - t / f.T
            for n in idx:
                _, a, b = S.EDGE[n]
                if not q["rev"]:
                    if b < uc - 1e-3 * (b - a) or a < uc <= b: Pp.append(S.P[n]); lab.append((i, a, min(b, uc)))
                elif a <= uc < b: Pp.append(ipt(q["f"](uc))); lab.append((i, uc, b))
                elif a > uc: Pp.append(S.P[n]); lab.append((i, a, b))
        else:
            e0 = [r["e"] for r in LAB().pieces if r["j"] == j and r["kind"] == "S"]; pieces.append(dict(kind="T", j=j, t=t, e0=e0[0], e1=e0[1], f=lambda u, f=f, t=t, e0=e0: f.spiral(t, e0[0] + u * (e0[1] - e0[0]))))
            for k in range(2): Pp.append(ipt(pieces[-1]["f"](k / 2))); lab.append((len(pieces) - 1, k / 2, (k + 1) / 2))
    return Pp, lab, pieces


def LAB(): return S.LAB


def tips(e):
    """Depth of the level curve in the three fingers."""
    ts, Q, _ = level(e); out = []
    for j, f in enumerate(LAB().fingers): v = max(x for x in (LAB().locate(j, complex(*q) / SCALE) for q in Q) if x is not None); out.append(v)
    return [None if v > LAB().depth(j) - .02 else v for j, v in enumerate(out)]


# ------------------------------------------------------------------ squares
class Spec:
    def __init__(s, name, P):
        s.name, s.P = name, dedupe(P); s.rep = finder(s.P); s.pol = Poly(s.P); s.sq = []
        if not s.rep["simple"]: raise ArithmeticError(name + ": polygon not simple")
        for q in s.rep["squares"]:
            a = float(s.pol.action(q)); v = [complex(float(x), float(y)) / SCALE for x, y in s.pol.vertices(q)]
            s.sq.append(dict(side=q["side"] / SCALE, act=min(a, 1 - a), v=v, e=q["edges"], t=q["t"], where="".join(sorted(place(z) for z in v))))

    def sel(s, lo=0, hi=9, loud=0): return [q for q in s.sq if lo <= q["side"] < hi and q["act"] > loud]

    def row(s):
        t, m, b = s.sel(0, TINY), s.sel(TINY, BIG), s.sel(BIG); mx = lambda l: max((q["act"] for q in l), default=0); c = lambda a: sum(q["act"] > a for q in m)
        return "%-24s %5d %6d | %6d %4d %.4f | %5d %5d %5d %5d  %.4f %.4f | %3d %.3f" % (s.name, len(s.P), len(s.sq), len(t), sum(q["act"] > LOUD for q in t), mx(t), len(m), c(.01), c(.03), c(.06), mx(m), min((q["side"] for q in m if q["act"] > LOUD), default=0), len(b), s.rep["s_max_over_diam"] * s.rep["diam"] / SCALE)


HEAD = "     %-24s %5s %6s | %6s %4s %6s | %5s %5s %5s %5s  %6s %6s | %3s %s\n     %-24s %5s %6s | %18s | %36s | %s" % ("curve", "n", "all", "number", ">.01", "max A", "numb.", ">.01", ">.03", ">.06", "max A", "min side", "no.", "s_max", "", "", "", "side < %.1f" % TINY, "%.1f <= side < %.1f, action > ..." % (TINY, BIG), "side >= %.1f" % BIG)


def place(z):
    """B body, 0,1,2 finger."""
    if (z.real / LAB().body[0]) ** 2 + (z.imag / LAB().body[1]) ** 2 < 1 + 1e-6: return "B"
    return str(min(range(len(LAB().fingers)), key=lambda j: abs(z - LAB().fingers[j].c) - .3 if abs(z - LAB().fingers[j].c) < .3 else polyline_dist(z, [LAB().middle(j, 0)[0], LAB().middle(j, LAB().mouth(j))[0]])))


def key(q, tol): c = sum(q["v"]) / 4; return c, q["side"], q["act"]


def match(A, B, tol=2e-3):
    """Pairs of squares of A and B whose vertex sets agree within tol; returns the unmatched ones of A and of B."""
    B = list(B); C = np.array([sum(q["v"]) / 4 for q in B]) if B else np.zeros(0); used = np.zeros(len(B), bool); ra = []
    for q in A:
        c = sum(q["v"]) / 4; k = [i for i in np.nonzero((abs(C - c) < 2 * tol) & ~used)[0]] if len(B) else []
        d = [(min(max(abs(q["v"][m] - B[i]["v"][(m + r) % 4]) for m in range(4)) for r in range(4)), i) for i in k]
        if d and min(d)[0] < tol: used[min(d)[1]] = True
        else: ra.append(q)
    return ra, [q for i, q in enumerate(B) if not used[i]]


# ------------------------------------------------------------------ Krawczyk on pieces with formulas
class Smooth:
    """The pieces of gamma or of a truncation as functions of balls.  The double precision parameters are exact numbers here."""
    def __init__(s, pieces): s.p = pieces; s.n = len(pieces)

    def cis(s, x): si, co = x.sin_cos(); return acb(co, si)

    def __call__(s, i, u):
        q = s.p[i]; k = q["kind"]
        if k == "B": A, B = map(arb, LAB().body); a0, a1 = q["a"]; w = arb(a1) - a0; a = a0 + w * u; si, co = a.sin_cos(); return acb(A * co, B * si), acb(-A * si * w, B * co * w)
        f = LAB().fingers[q["j"]]; c, uu = acb(f.c.real, f.c.imag), acb(f.u.real, f.u.imag)
        if k == "L": z = c + (arb(f.R) + q["e"]) * s.cis(arb(f.th)); d = arb(q["d"]); return (z - d * (1 - u) * uu, d * uu) if not q["rev"] else (z - d * u * uu, -d * uu)
        if k == "S":
            T = arb(f.T); t = T * (1 - u) if q["rev"] else T * u; w = 2 * arb.pi() * f.s; e = s.cis(arb(f.th) + w * t); r = arb(f.R) - arb(f.p) * t + q["e"]; D = (acb(-arb(f.p), r * w)) * e * T
            return c + r * e, -D if q["rev"] else D
        t = q.get("t", f.T); e0, e1 = (q["e0"], q["e1"]) if "e0" in q else (f.s * f.h / 2, -f.s * f.h / 2)
        e = s.cis(arb(f.th) + 2 * arb.pi() * f.s * arb(t)); d = arb(e1) - e0; return c + (arb(f.R) - arb(f.p) * t + e0 + d * u) * e, d * e

    def newton(s, idx, u):
        """Double precision Newton with change of piece, then 200 bits.  Returns pieces, parameters or None."""
        idx, u = list(idx), list(u)
        for it in range(60):
            v, d = zip(*(((lambda r: (cx(r[0]), cx(r[1])))(s(i, arb(x)))) for i, x in zip(idx, u))); F, J = equations(v, d)
            try: x = np.linalg.solve(np.array(J), np.array(F))
            except np.linalg.LinAlgError: return None
            m = max(abs(a * abs(b)) for a, b in zip(x, d)); g = min(1, .02 / m) if m > 0 else 1; u = [a - g * b for a, b in zip(u, x)]
            for k in range(4):
                L = abs(d[k])
                if u[k] < 0: i = (idx[k] - 1) % s.n if s.chain is None else s.chain[idx[k]][0]; over = u[k] * L; idx[k] = i; u[k] = 1 + over / abs(cx(s(i, arb(1))[1]))
                elif u[k] > 1: i = (idx[k] + 1) % s.n if s.chain is None else s.chain[idx[k]][1]; over = (u[k] - 1) * L; idx[k] = i; u[k] = over / abs(cx(s(i, arb(0))[1]))
            if m < 1e-13: return idx, u
        return None
    chain = None


def equations(v, d):
    F = [v[3].real - v[0].real + v[1].imag - v[0].imag, v[2].real - v[1].real - v[3].real + v[0].real, v[3].imag - v[0].imag - v[1].real + v[0].real, v[2].imag - v[1].imag - v[3].imag + v[0].imag]
    x, y = [t.real for t in d], [t.imag for t in d]
    return F, [[-x[0] - y[0], y[1], 0, x[3]], [x[0], -x[1], x[2], -x[3]], [-y[0] + x[0], -x[1], 0, y[3]], [y[0], -y[1], y[2], -y[3]]]


def certify(fun, idx, u, rad=1e-9, bits=200):
    """Newton with 200 bits and Krawczyk's test on the box u +- rad (which must stay in (0,1)).  True: exactly one square in the box, side > 0."""
    with prec(bits):
        u = [arb(x) for x in u]
        for _ in range(6):
            v, d = zip(*(fun(i, x) for i, x in zip(idx, u))); F, J = equations(v, d)
            try: x = arb_mat([[arb(a) for a in r] for r in J]).solve(arb_mat([[f] for f in F]))
            except ZeroDivisionError: return None
            u = [(a - x[k, 0]).mid() for k, a in enumerate(u)]
            if not all(a.is_finite() for a in u): return None
        X = [arb(a, rad) for a in u]
        if not all(x > 0 and x < 1 for x in X): return None
        v, d = zip(*(fun(i, x) for i, x in zip(idx, u))); F, J0 = equations(v, d); vb, db = zip(*(fun(i, x) for i, x in zip(idx, X))); _, J = equations(vb, db)
        try: Y = np.linalg.inv(np.array([[fl(arb(a)) for a in r] for r in J0]))
        except np.linalg.LinAlgError: return None
        for i in range(4):
            y = [arb(float(a)) for a in Y[i]]; k = -sum(y[j] * F[j] for j in range(4))
            for l in range(4): k += ((1 if i == l else 0) - sum(y[j] * J[j][l] for j in range(4))) * arb(0, rad)
            if not (k > -rad and k < rad): return None
        s2 = abs2(vb[1] - vb[0]); return (u, [cx(z) for z in v], math.sqrt(fl(s2))) if s2 > 0 else None


REFUSED = Counter()                                   # reasons in real_squares


def real_squares(spec, lab, pieces, sel):
    """Which squares of the polygon lead to a certified square of the smooth curve?  Returns the list of distinct certified squares (with the action
    of the polygon square they come from) and the number of polygon squares that lead to none."""
    fun = Smooth(pieces); order = []                       # order of the pieces along the curve
    for i, _, _ in lab:
        if not order or order[-1] != i: order.append(i)
    if order[0] == order[-1]: order.pop()
    fun.chain = {p: (order[k - 1], order[(k + 1) % len(order)]) for k, p in enumerate(order)}; fun.n = len(pieces); found, none = {}, 0
    for q in sel:
        L = [lab[e] for e in q["e"]]; r = fun.newton([a[0] for a in L], [a[1] + float(Fr(t)) * (a[2] - a[1]) for a, t in zip(L, q["t"])])
        c = r and min(abs(cx(fun(i, arb(x))[0]) - cx(fun(k, arb(y))[0])) for (i, x), (k, y) in [((r[0][0], r[1][0]), (r[0][1], r[1][1]))]) > 1e-4 and (certify(fun, *r) or certify(fun, *r, rad=1e-12, bits=300))
        if not c: none += 1; REFUSED["Newton" if not r else "test or collapsed"] += 1; continue
        m = sum(c[1]) / 4; k = min((tuple(sorted((round(z.real, 7), round(z.imag, 7)) for z in c[1])),)); found.setdefault(k, dict(side=c[2], act=q["act"], v=c[1], where=q["where"], from_=[])); found[k]["from_"].append(q)
    return list(found.values()), none


# ------------------------------------------------------------------ parts
def show(L): return ", ".join("%s: %d" % x for x in Counter(q["where"] for q in L).most_common(9))


def gamma_part():
    print("\ngamma: all squares, and which are squares of the smooth target curve"); t0 = time.time(); P, E = S.P, S.EDGE; A = Spec("gamma, step h/2", P); P2, E2 = LAB().data(2); B = Spec("full: step h/4", P2); print(HEAD); print("     " + A.row()); print("     " + B.row())
    loud = A.sel(0, 9, LOUD); print("     loud squares (action > .01 area) by place (B body, 0 1 2 coils with corridor): " + show(loud)); F, none = real_squares(A, E, LAB().pieces, loud)
    F2, none2 = real_squares(B, E2, LAB().pieces, B.sel(0, 9, LOUD)); same = lambda X: {tuple(sorted((round(z.real, 6), round(z.imag, 6)) for z in q["v"])) for q in X}; ka, kb = same(F), same(F2)
    print("     step h/2: %d loud squares of the polygon lead to %d different certified squares of the smooth curve, %d lead to none; step h/4: %d, %d, %d; certified squares common to both: %d" % (len(loud), len(F), none, len(B.sel(0, 9, LOUD)), len(F2), none2, len(ka & kb)))
    check(len(F) > .9 * len(loud) and len(ka & kb) > .95 * max(len(ka), len(kb)), "the loud squares are real: at least %.1f %% of them are certified on the smooth curve, for both densities" % (100 * min(len(F) / len(loud), len(F2) / len(B.sel(0, 9, LOUD)))))
    quiet = [q for q in A.sel(0, TINY) if q["act"] <= LOUD]; rng = random.Random(1); sm = rng.sample(quiet, 400); F3, none3 = real_squares(A, E, LAB().pieces, sm); q2 = [q for q in B.sel(0, TINY) if q["act"] <= LOUD]
    print("     quiet squares of side < %.1f: %d with step h/2, %d with step h/4; of a sample of 400, %d lead to a certified square (%d different, sides %s)" % (TINY, len(quiet), len(q2), 400 - none3, len(F3), "-" if not F3 else "%.3f..%.3f" % (min(q["side"] for q in F3), max(q["side"] for q in F3))))
    check(len(F3) < 40 and len(q2) > 1.5 * len(quiet), "the quiet tiny squares are mostly artefacts of the sampling: their number grows with the density")
    # negative control: Krawczyk must reject a wrong place
    fun = Smooth(LAB().pieces); q = F[0]["from_"][0]; L = [E[e] for e in q["e"]]; idx, u = fun.newton([a[0] for a in L], [a[1] + float(Fr(t)) * (a[2] - a[1]) for a, t in zip(L, q["t"])]); fun2 = lambda i, x: (lambda r: (r[0] + (acb(1e-3) if i == idx[0] and x.rad() > 0 else 0), r[1]))(fun(i, x)); c = certify(fun, idx, u)
    bad = box_test(fun, idx, [c[0][0] + arb(1e-6)] + c[0][1:]); check(box_test(fun, idx, c[0]) and not bad, "negative control: Krawczyk's test rejects a box next to a certified square"); print("     (%.0f s)" % (time.time() - t0))


def box_test(fun, idx, u, rad=1e-9):
    with prec(200):
        X = [arb(a.mid(), rad) for a in u]; v, d = zip(*(fun(i, x) for i, x in zip(idx, u))); F, J0 = equations(v, d); _, J = equations(*zip(*(fun(i, x) for i, x in zip(idx, X)))); Y = np.linalg.inv(np.array([[fl(arb(a)) for a in r] for r in J0]))
        for i in range(4):
            y = [arb(float(a)) for a in Y[i]]; k = -sum(y[j] * F[j] for j in range(4))
            for l in range(4): k += ((1 if i == l else 0) - sum(y[j] * J[j][l] for j in range(4))) * arb(0, rad)
            if not (k > -rad and k < rad): return False
        return True


def compare_part(es=MAIN):
    print("\nTruncations and level curves of the same depth"); t0 = time.time(); print(HEAD); full = Spec("gamma", S.P); print("     " + full.row()); rows, quiet, dens, seen, odd = [], [0, 0], 0, 0, [len(full.sq) % 2]
    for e in es:
        xs = tips(e); Pc, lab, pieces = cut_polygon(xs); C = Spec("cut   %d" % e, Pc); ts, Q, _ = level(e); L = Spec("level %d" % e, Q); print("     " + C.row() + "   turns " + " ".join("all" if x is None else "%.2f" % LAB().turn_at(j, x) for j, x in enumerate(xs))); print("     " + L.row())
        odd += [len(C.sq) % 2, len(L.sq) % 2]; a, b = C.sel(0, BIG, LOUD), L.sel(0, BIG, LOUD); ra, rb = match(a, b); f1, _ = match(a, full.sel(0, BIG, LOUD)); f2, _ = match(b, full.sel(0, BIG, LOUD)); F, none = real_squares(C, lab, pieces, a); tq = [LAB().middle(j, x)[0] for j, x in enumerate(xs) if x is not None]; near = lambda q: min((abs(z - t) for z in q["v"] for t in tq), default=9)
        print("       loud: common to both %d, only on the truncation %d, only on the level curve %d (distance of their vertices to a tip: %s);  not on gamma: %d and %d;  certified on the smooth truncated curve: %d, artefacts %d" % (len(a) - len(ra), len(ra), len(rb), "at most %.1f h" % (max(near(q) for q in ra + rb) / .025) if ra or rb else "-", len(f1), len(f2), len(F), none))
        qa, qb = [[q for q in X.sel(0, TINY) if near(q) < .05] for X in (C, L)]; rows.append((len(a), len(b), len(ra), len(rb), len(f1), len(f2), len(qa), len(qb), max((near(q) for q in ra + rb), default=0)))
        G, bad = real_squares(C, lab, pieces, qa); quiet[0] += len(G); quiet[1] += len(qa)
        print("       side < %.1f and a vertex within 2h of a tip: %d on the truncated polygon (%d lead to none, the others to %d different certified squares of the smooth truncated curve, sides %s, action <= %.4f); %d on the level polygon" % (TINY, len(qa), bad, len(G), "-" if not G else "%.4f..%.4f" % (min(q["side"] for q in G), max(q["side"] for q in G)), max([q["act"] for q in G], default=0), len(qb)))
        if os.path.exists(os.path.join(OUT, "full_%s_2.lev.pkl" % e)):
            L2 = Spec("level %d, half step" % e, level(e, 2)[1]); c = L2.sel(0, BIG, LOUD); u, v = match(b, c, DENS); u4, v4 = match(b, c, 4e-4); nq = lambda X: len(X.sel(0, TINY)) - len(X.sel(0, TINY, LOUD)); print("     " + L2.row())
            print("       loud squares with the two samplings: %d and %d, without a partner within %.0e: %d and %d (within 4e-4: %d and %d); quiet ones of side < %.1f: %d and %d" % (len(b), len(c), DENS, len(u), len(v), len(u4), len(v4), TINY, nq(L), nq(L2))); dens = max(dens, (len(u) + len(v)) / len(b)); seen += 1
    d = max(abs(r[0] - r[1]) / r[0] for r in rows); check(d < .1, "the numbers of loud squares of a truncation and of the level curve of the same depth differ by at most %.1f %%" % (100 * d)); check(max(r[8] for r in rows) < .1, "the squares that are on one of the two only have a vertex within %.1f h of a tip" % (max(r[8] for r in rows) / .025))
    check(all(odd), "every one of these generic polygons has an odd number of squares (a known theorem; sanity check of the enumeration)")
    if seen:
        a, b = full.sel(0, BIG, LOUD), Spec("full", LAB().data(2)[0]).sel(0, BIG, LOUD); u, v = match(a, b, DENS); u4, v4 = match(a, b, 4e-4)
        print("       calibration, gamma with steps h/2 and h/4 (the same certified squares, see part gamma): %d and %d loud, without a partner within %.0e: %d and %d (within 4e-4: %d and %d)" % (len(a), len(b), DENS, len(u), len(v), len(u4), len(v4)))
        check(dens < .02, "two sampling densities of the level curves (%d levels): at most %.1f %% of the loud squares have no partner within %.0e" % (seen, 100 * dens, DENS))
    new = sum(r[4] for r in rows), sum(r[5] for r in rows); print("     loud squares that gamma does not have (tolerance 2e-3), all depths together: %d on the truncations, %d on the level curves" % new)
    print("     (%.0f s)" % (time.time() - t0))


def depths_part():
    print("\nLoud squares (action > .01 area, side < %.1f) for many depths; `new`: no square of gamma within 2e-3 (within .01)" % BIG); t0 = time.time(); r = []; g = Spec("gamma", S.P).sel(0, BIG, LOUD)
    for e in range(80, 221, 10):
        xs = tips(e)
        if min(9 if x is None else LAB().turn_at(j, x) for j, x in enumerate(xs)) <= .02: continue
        A = Spec("cut", cut_polygon(xs)[0]); B = Spec("level", level(e)[1]); f = lambda X: (len(X.sel(0, BIG, .01)), len(X.sel(0, BIG, .03)), len(X.sel(0, TINY, .01)), len(match(X.sel(0, BIG, LOUD), g)[0]), len(match(X.sel(0, BIG, LOUD), g, .01)[0])); r.append((e, f(A), f(B)))
        print("     1e-%-3d turns %-16s cut: %4d loud, %4d with action > .03, %2d of side < .2, new %2d (%2d)   level: %4d, %4d, %2d, new %2d (%2d)" % (e, " ".join("all" if x is None else "%.2f" % LAB().turn_at(j, x) for j, x in enumerate(xs)), *f(A), *f(B)))
    a, b = [sum(x[k][0] for x in r) for k in (1, 2)]; m = max(abs(x[1][0] - x[2][0]) for x in r); more = sum(x[1][0] > x[2][0] for x in r), sum(x[1][0] < x[2][0] for x in r); print("     totals: truncation %d, level curves %d; the truncation has more %d times, the level curve %d times; largest difference %d.  New: %d (%d) on the truncations, %d (%d) on the level curves" % (a, b, *more, m, *[sum(x[k][i] for x in r) for k in (1, 2) for i in (3, 4)]))
    check(abs(a - b) < .03 * a, "over all depths the two prunings have the same number of loud squares within %.1f %%" % (100 * abs(a - b) / a)); print("     (%.0f s)" % (time.time() - t0))


def one_part():
    print("\nOnly one coil is pruned: Phi(r(t) e^{it}), and the truncation of this coil alone"); print(HEAD); full = Spec("gamma", S.P); print("     " + full.row()); t0 = time.time(); ok = True; e = 100; xs = tips(e); ts, Q, _ = level(e); w = 0; T = S.T
    for j in range(3):
        a, b = index_of(j, .35, 0), index_of(j, .35, 1); inside = [q for t, q in zip(ts, Q) if T[a - 1] < t < T[b - 1]]; M = Spec("one %d %d" % (j, e), S.P[:a + 1] + inside + S.P[b:]); C = Spec("cut %d alone" % j, cut_polygon([xs[i] if i == j else None for i in range(3)])[0]); print("     " + C.row()); print("     " + M.row())
        # the function r(t): log10(1-r) goes linearly from -e at depth .35 to -(e+200) at the mouth; the curve is within one unit of gamma there
        k0 = index_of(j, .02, 0)
        for k in range(k0, a, 5):
            lam = (a - k) / (a - k0)
            with prec(S.Z.bits): z, eta = S.Z.polar(T[k - 1], ten(e + 200 * lam)); w = max(w, math.dist(ipt(cx(z)), S.P[k]))
        la, lb = C.sel(0, BIG, LOUD), M.sel(0, BIG, LOUD); ra, rb = match(la, lb); f = full.sel(0, BIG, LOUD); n1, n2 = len(match(la, f)[0]), len(match(lb, f)[0]); print("       loud: common %d, only truncation %d, only conformal %d; not on gamma: %d and %d; of those of gamma %d and %d are left" % (len(la) - len(ra), len(ra), len(rb), n1, n2, len(la) - n1, len(lb) - n2)); ok &= abs(len(la) - len(lb)) <= .05 * len(la) + 4
    check(w <= 1, "in the transition zone Phi(r(t) e^{it}) and gamma have the same integer points (difference at most %.0f unit of 3e-8), so the polygon is a sample of this curve" % w); check(ok, "pruning one coil conformally or by a cut leaves the same number of loud squares up to a few"); print("     (%.0f s)" % (time.time() - t0))


# ------------------------------------------------------------------ Krawczyk on a level curve
class LevelPiece:
    """z_i(u) = Phi((1-delta) e^{2 pi i t}), t = t_i + u (t_{i+1}-t_i), and dz/du.
    Point values: error of z as in Zipper.error.  The derivative is a product of N derivatives g_j', computed at points that are within hyperbolic
    distance eta of the exact ones.  For univalent analytic g on H |g''/g'| Im w <= 3 (Koebe); for g_1, which has a pole, |g_1''/g_1'| Im w
    <= 1 + 4 |z-z_1|/|z_1-z_0| < 400 here.  So the relative error of the derivative is at most e^{(3N+2000) eta}-1.
    Boxes |u'-u| <= rho: with r = |zeta'-zeta|/(1-|zeta|) <= 2 pi (t_{i+1}-t_i) rho/delta < 1/8 Koebe's theorem for Phi on the disc of radius
    1-|zeta| about zeta gives |Phi'(zeta')/Phi'(zeta)-1| <= (1+r)/(1-r)^3-1 <= 8r, and with the factor zeta' the relative change is <= 9r."""
    def __init__(s, Z, ts, delta): s.Z, s.ts, s.d, s.n = Z, ts, delta, len(ts)

    def step(s, i): return (s.ts[i + 1] if i + 1 < s.n else arb(1)) - s.ts[i]

    def at(s, i, u, tol):
        t = (s.ts[i] + s.step(i) * u).mid(); u = (t - s.ts[i]) / s.step(i); z, eta, D = s.Z.polar(t, s.d, tol=tol, deriv=True); e = arb(s.Z.error(z, eta)).upper()
        D = D * times_i(acb(2 * t).exp_pi_i() * (1 - s.d)) * 2 * arb.pi() * s.step(i); k = (abs(D) * arb((3 * s.Z.n + 2000) * eta).expm1()).upper()
        return z + acb(arb(0, e), arb(0, e)), D + acb(arb(0, k), arb(0, k)), u.mid()

    def square(s, idx, u, shift=0):
        """Newton and Krawczyk from a square of the polygon.  Returns vertices, side, size of the box; or None.  shift: negative control, the box is
        moved by this multiple of its radius in one parameter."""
        idx, u = list(idx), [arb(x) for x in u]; s.why = ""
        def no(why): s.why = why                                              # returns None; the reason is kept
        # near a tip dz/dt is about 1/delta, so t itself needs log2(1/delta) bits more than z
        with prec(s.Z.bits + 1100):
            for it in range(40):
                w = [s.at(i, x, 1e-18) for i, x in zip(idx, u)]; F, J = equations([a[0] for a in w], [a[1] for a in w])
                try: x = arb_mat([[arb(a).mid() for a in r] for r in J]).solve(arb_mat([[f.mid()] for f in F]))
                except ZeroDivisionError: return no("Newton: singular")
                size = [abs(fl(x[k, 0] * abs(w[k][1]))) for k in range(4)]; m = max(size)
                if not m < 1e9: return no("Newton: singular")
                g = min(1.0, .01 / m) if m > 0 else 1.0; u = [(a - g * x[k, 0]).mid() for k, a in enumerate(u)]
                for k in range(4):
                    L = abs(w[k][1])
                    if u[k] < 0: over = u[k] * L; idx[k] = (idx[k] - 1) % s.n; u[k] = (1 + over / abs(s.at(idx[k], arb(1) - arb(2) ** -40, 1e-6)[1])).mid()
                    elif u[k] > 1: over = (u[k] - 1) * L; idx[k] = (idx[k] + 1) % s.n; u[k] = (over / abs(s.at(idx[k], arb(2) ** -40, 1e-6)[1])).mid()
                if m < 1e-13: break
            else: return no("Newton: no convergence")
            if any(abs(cx(w[a][0]) - cx(w[b][0])) < 1e-6 for a in range(4) for b in range(a)): return no("Newton: collapses to a point")
            for fac in (1e-3, 1e-6, 1e-9) if not shift else (1e-3,):                     # smaller boxes for nearly singular systems
                r = s.test(idx, u, w, fac, shift)
                if isinstance(r, tuple): return r
            return no(r)

    def test(s, idx, u, w, fac, shift):
        """Krawczyk's test on a box of radius fac * min(delta/step * |dz/du|) (in z).  Returns the square or the reason of the failure."""
        sg = min(fl(s.d / (2 * arb.pi() * s.step(i)) * abs(a[1])) for i, a in zip(idx, w)) * fac
        if not sg > 1e-280: return "deep"
        tol = sg * 1e-15
        for _ in range(9):
            w = [s.at(i, x, tol) for i, x in zip(idx, u)]; F, J = equations([a[0] for a in w], [a[1] for a in w]); x = arb_mat([[arb(a).mid() for a in r] for r in J]).solve(arb_mat([[f.mid()] for f in F]))
            m = max(abs(x[k, 0] * abs(w[k][1])) for k in range(4))
            if m < sg * 1e-6: break
            u = [(a - x[k, 0]).mid() for k, a in enumerate(u)]
        else: return "TEST: refinement stalls"
        rho = [(arb(sg) / abs(a[1])).mid() for a in w]
        if shift: u[0] = (u[0] + shift * rho[0]).mid(); w[0] = s.at(idx[0], u[0], tol); F, J = equations([a[0] for a in w], [a[1] for a in w])
        if not all(a[2] - p > 0 and a[2] + p < 1 for a, p in zip(w, rho)): return "TEST: box meets the end of an edge"
        r = [(2 * arb.pi() * s.step(i) * p / s.d).upper() for i, p in zip(idx, rho)]; db = []; zb = []
        if not all(q < arb(1) / 8 for q in r): return "TEST: box too large"
        for a, q, p in zip(w, r, rho): e = (abs(a[1]) * 9 * q).upper(); db.append(a[1] + acb(arb(0, e), arb(0, e))); e = ((abs(a[1]) * (1 + 9 * q)) * p).upper(); zb.append(a[0] + acb(arb(0, e), arb(0, e)))
        _, JB = equations(zb, db); JB = [[arb(JB[i][j]) * rho[j] for j in range(4)] for i in range(4)]
        try: Y = arb_mat([[a.mid() for a in q] for q in JB]).inv()
        except ZeroDivisionError: return "TEST: singular"
        Y = [[Y[i, j].mid() for j in range(4)] for i in range(4)]
        for i in range(4):
            k = -sum(Y[i][j] * F[j] for j in range(4))
            for l in range(4): k += ((1 if i == l else 0) - sum(Y[i][j] * JB[j][l] for j in range(4))) * arb(0, 1)
            if not (k > -1 and k < 1): return "TEST: Krawczyk"
        s2 = abs2(zb[1] - zb[0]); return ([cx(a[0]) for a in w], math.sqrt(fl(s2)), sg) if s2 > 0 else "TEST: side"


def certify_part(e=100, number=40, limit=55):
    print("\nSquares of the level curve delta = 1e-%d itself: Krawczyk's test for z(t) = Phi((1-delta) e^{it})" % e); t0 = time.time(); ts, Q, _ = level(e); L = Spec("level %d" % e, Q); xs = tips(e); tq = [LAB().middle(j, x)[0] for j, x in enumerate(xs) if x is not None]
    near = lambda q: min(abs(z - t) for z in q["v"] for t in tq); assert len(L.P) == len(Q); lp = LevelPiece(S.Z, ts, ten(e)); full = Spec("gamma", S.P); loud = L.sel(0, BIG, LOUD); new, _ = match(loud, full.sel(0, BIG, LOUD))
    tiny = [q for q in L.sel(0, TINY) if near(q) < .05]; rnd = random.Random(1); rest = [q for q in loud if all(q is not n for n in new)]; job = [("loud, not on gamma", new), ("loud, also on gamma (sample)", rnd.sample(rest, min(len(rest), number // 2))), ("side < %.1f, near a tip (sample)" % TINY, rnd.sample(tiny, min(len(tiny), number // 3)))]; res = []
    path = os.path.join(OUT, "cert_%d.json" % e); R = json.load(open(path)) if os.path.exists(path) else {}; K = lambda q: repr((q["e"], q["t"]))
    for name, qs in job:
        for q in qs:
            if K(q) in R: continue
            if time.time() - t0 > limit: break
            r = lp.square(q["e"], [float(Fr(t)) for t in q["t"]]); R[K(q)] = lp.why if r is None else dict(v=sorted((round(z.real, 7), round(z.imag, 7)) for z in r[0]), box=math.log10(r[2])); json.dump(R, open(path, "w"))
        done = [R[K(q)] for q in qs if K(q) in R]; good = [r for r in done if isinstance(r, dict)]; why = Counter(r for r in done if isinstance(r, str)); res.append((len(qs), len(done), len(good)))
        print("     %-34s %3d squares of the polygon, %3d tried: %3d lead to a certified square of the level curve (%d different)%s, none: %d%s" % (name, len(qs), len(done), len(good), len({repr(r["v"]) for r in good}), "" if not good else ", radius of the boxes down to 1e%.0f" % min(r["box"] for r in good), len(done) - len(good), " (%s)" % ", ".join("%s: %d" % x for x in why.items()) if why else ""), flush=True)
    q = job[0][1][0]; a = [float(Fr(t)) for t in q["t"]]; check(lp.square(q["e"], a) is not None and lp.square(q["e"], a, shift=5) is None, "negative control: a box moved by 5 radii is rejected")
    good, tried = res[0][2] + res[1][2], res[0][1] + res[1][1]; check(good == tried > 0, "every loud square of the level polygon that was tried is a square of the level curve (certified for the zipper domain): %d of %d" % (good, tried))
    check(all(a == b for a, b, _ in res), "all squares of the list have been tried (otherwise run this part again)"); print("     (%.0f s)" % (time.time() - t0))


def tip_part(e=140, limit=55):
    """All squares of side < TINY with a vertex within 2h of a tip: how many are squares of the smooth truncated curve, of the level curve?  Results are
    saved after every square (S4_OUT/tip_E.json), so that the part can be continued."""
    print("\nSquares of side < %.1f near the tips, depth 1e-%d, all of them" % (TINY, e)); t0 = time.time(); ts, Q, _ = level(e); xs = tips(e); tq = [LAB().middle(j, x)[0] for j, x in enumerate(xs) if x is not None]; near = lambda q: min(abs(z - t) for z in q["v"] for t in tq)
    Pc, lab, pieces = cut_polygon(xs); C = [q for q in Spec("cut", Pc).sel(0, TINY) if near(q) < .05]; REFUSED.clear(); G, bad = real_squares(None, lab, pieces, C); ref = dict(REFUSED); L = [q for q in Spec("level", Q).sel(0, TINY) if near(q) < .05]; lp = LevelPiece(S.Z, ts, ten(e))
    path = os.path.join(OUT, "tip_%d.json" % e); R = json.load(open(path)) if os.path.exists(path) else {}
    for q in L:
        k = repr((q["e"], q["t"]))
        if k in R: continue
        if time.time() - t0 > limit: break
        r = lp.square(q["e"], [float(Fr(t)) for t in q["t"]]); R[k] = lp.why if r is None else dict(v=sorted((round(z.real, 7), round(z.imag, 7)) for z in r[0]), side=r[1], act=q["act"]); json.dump(R, open(path, "w"))
    done = [R[k] for k in (repr((q["e"], q["t"])) for q in L) if k in R]; D = {repr(r["v"]): r for r in done if isinstance(r, dict)}; info = lambda X: "-" if not X else "sides %.4f..%.4f, action <= %.4f" % (min(q["side"] for q in X), max(q["side"] for q in X), max(q["act"] for q in X))
    print("     truncation: %d on the polygon, %d without a certified square (%s), the others lead to %d different certified squares (%s)" % (len(C), bad, ", ".join("%s: %d" % x for x in ref.items()), len(G), info(G)))
    why = Counter(r for r in done if isinstance(r, str)); print("     level curve: %d on the polygon, %d treated so far: %d without a certified square (%s), the others lead to %d different certified squares (%s)" % (len(L), len(done), sum(why.values()), ", ".join("%s: %d" % x for x in why.most_common()) or "-", len(D), info(list(D.values()))))
    loud = [r for q in L if q["act"] > LOUD for r in [R.get(repr((q["e"], q["t"])))] if r]; check(all(isinstance(r, dict) for r in loud), "the %d loud ones among them are all certified" % len(loud)); check(not any(k.startswith("TEST") for k in why), "whenever Newton converged, the test accepted")
    check(len(done) == len(L), "all squares of the level polygon near the tips have been treated (otherwise run this part again)"); print("     (%.0f s)" % (time.time() - t0))


def waves_part(e=120, turns=1.5, limit=80):
    """Are the quiet squares near the tip a property of the level curves, or of the waves (about 1e-4) of the zipper curve between data points?
    One finger with 1 (tip in the first turn) or 1.5 turns (tip beyond one turn); zipper domains with steps h/2 and h/4, same target curve, same delta."""
    print("\nQuiet squares near the tip of ONE finger with %g turns, delta = 1e-%d, zipper domains with steps h/2 and h/4 of the same target curve" % (turns, e)); t0 = time.time(); keep = S.LAB, S.P, S.EDGE, S.Z, S.T; path = os.path.join(OUT, "waves_%d.json" % e); R = json.load(open(path)) if os.path.exists(path) else {}; out, full = {}, True
    for ds in (.5, .25):
        S.LAB = Labyrinth((1.0, .9), [Finger(1.75 + .1j, .25, .05, .025, turns, 1, -1.5)], ds, .06); S.P, S.EDGE = S.LAB.data(); S.Z = Zipper(S.P, bits=600 if turns == 1 else 800, key="one%g" % ds if turns == 1 else "one%g_%g" % (turns, ds)); S.T = S.Z.angles(); d = ten(e); ts, Q, _ = level_curve(S.Z, S.T, lambda t: d, .032 * ds, "one%g_%d" % (ds, e))
        x = max(v for v in (S.LAB.locate(0, complex(*q) / SCALE) for q in Q) if v is not None); tip = S.LAB.middle(0, x)[0]; near = lambda q: min(abs(z - tip) for z in q["v"]); Pc, lab, pieces = cut_polygon([x]); C = [q for q in Spec("cut", Pc).sel(0, TINY) if near(q) < .05]; G, _ = real_squares(None, lab, pieces, C)
        L = [q for q in Spec("level", Q).sel(0, TINY) if near(q) < .05]; lp = LevelPiece(S.Z, ts, d)
        for q in L:
            k = repr((ds, q["e"], q["t"]))
            if k in R: continue
            if time.time() - t0 > limit: full = False; break
            r = lp.square(q["e"], [float(Fr(t)) for t in q["t"]]); R[k] = lp.why if r is None else dict(v=sorted((round(z.real, 7), round(z.imag, 7)) for z in r[0]), side=r[1]); json.dump(R, open(path, "w"))
        done = [R[k] for k in (repr((ds, q["e"], q["t"])) for q in L) if k in R]; D = list({repr(r["v"]): r for r in done if isinstance(r, dict)}.values()); out[ds] = G, D
        print("     step %-5s tip at turn %.3f; truncation: %d on the polygon, %d different certified; level curve: %d on the polygon, %d tried, %d different certified, sides %s" % ("h*%g:" % ds, S.LAB.turn_at(0, x), len(C), len(G), len(L), len(done), len(D), "-" if not D else "%.5f..%.5f" % (min(r["side"] for r in D), max(r["side"] for r in D))), flush=True)
    S.LAB, S.P, S.EDGE, S.Z, S.T = keep; pts = lambda r: [complex(*z) for z in r["v"]] if not isinstance(r["v"][0], complex) else r["v"]; dist = lambda p, q: max(min(abs(a - b) for b in pts(q)) for a in pts(p))
    for name, k in (("truncation", 0), ("level curve", 1)):
        a, b = out[.5][k], out[.25][k]; m = [sum(any(dist(p, q) < tol for q in b) for p in a) for tol in (2e-4, 1e-3, 4e-3)]; print("     %-12s certified squares for step h/2: %d; with a partner for step h/4 within 2e-4, 1e-3, 4e-3: %d, %d, %d (for step h/4 there are %d)" % (name, len(a), *m, len(b)))
    check(full, "all squares have been tried (otherwise run this part again)"); print("     (%.0f s)" % (time.time() - t0))


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"; S.setup()
    if part in ("gamma", "all"): gamma_part()
    if part in ("compare", "all"): compare_part()
    if part in ("depths", "all"): depths_part()
    if part in ("one", "all"): one_part()
    if part in ("certify", "all"): certify_part(*map(int, sys.argv[2:4] or [100]))
    if part in ("waves", "all"): waves_part(60, 1.0); waves_part(); waves_part(140)
    if part in ("tip", "all"): tip_part(int(sys.argv[2]) if len(sys.argv) > 2 else 140)
    finish()

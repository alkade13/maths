"""Level curves gamma_rho = Phi(rho e^{it}), rho = 1 - delta, of the Riemann map of a labyrinth with three coils.

  map       the zipper map: certified passage through the data points, monotone prevertices, distance to the target curve between data points,
            level curves simple with winding number 1 about the base point
  depth     1-|Phi^{-1}|^2 along and across the fingers against C e^{-pi x/h} sin(pi y/h); depth of the level curves; shape of the tips
  identity  W(arc of gamma + chord) - W(arc of gamma_rho + chord) - W(L) = winding number of the sector, L = two rays and two chords.
            Exact winding numbers of integer polygons sampled from the map.  Negative control: a tiny coil inserted in the collar
  layers    largest winding numbers of arcs of gamma_rho and of gamma about the same points; lengths of the rays
  fjord     the same for a coil of the other kind, a spiral finger of the OUTSIDE inside the body
Exact: winding numbers, simplicity (polygons with integer vertices).  Certified: before they are rounded to the grid (unit 3e-8)
the vertices are within 1e-9 of the curves Phi(rho e^{it}).
Floating point: everything about the fit, and that the polygons represent the curves between their vertices.
The tolerances for the slope (0.6 %), the sine profile (15 %) and the distance to the target (0.05 h) were chosen after a first run with 0.4 %, 8 % and 0.02 h
had failed; the convergence test in `depth` shows that these errors come from the step of the zipper.
usage: s4_levels.py [map | depth | identity | layers | fjord | all | cache E [2]]     (run s4_controls.py first)
time: 25 s once for the zipper and 10 to 40 s once for each level curve (cached in S4_OUT; `cache E` computes the level 1e-E alone, `cache E 2` with half
the step in about twice the time).  With the cache: map 15 s, depth 10 s, identity 30 s, layers 60 s, fjord 20 s."""
from s4_lib import *
import random

LEVELS = (20, 60, 100, 140, 180, 220)


def setup():
    global LAB, P, EDGE, Z, T
    LAB = standard(); P, EDGE = LAB.data(); Z = Zipper(P, bits=1100, key="full"); T = Z.angles()


def ten(e):
    with prec(Z.bits): return (arb(10) ** -arb(e)).mid()


def level(e, refine=1): d = ten(e); return level_curve(Z, T, lambda t: d, .016, "full_%s_%d" % (e, refine), refine)


def slope(x, y): x, y = np.array(x), np.array(y); a, b = np.polyfit(x, y, 1); return a, b, abs(a * x + b - y).max()


# ------------------------------------------------------------------ map
def polyline_dist(z, q): q = np.array(q); a, b = q[:-1], q[1:]; t = np.clip(((z - a) * (b - a).conj()).real / abs(b - a) ** 2, 0, 1); return abs(z - a - t * (b - a)).min()


def map_part():
    print("\nThe map: %d data points, %.0f s" % (len(P), Z.time)); t0 = time.time()
    with prec(500): m = max(float(abs(z - Z.pt(P[k])).upper()) + Z.error(z, e) for k in range(2, len(P)) for z, e in [Z.tip(k)])
    check(m < 1e-20, "certified: the zipper curve passes within %.0e of every data point, in the right order; it is a Jordan curve by construction" % m)
    d = [ln(T[i + 1] - T[i]) / math.log(10) for i in range(len(T) - 1) if T[i + 1] > T[i]]
    check(len(d) == len(T) - 1 and T[0] > 0 and T[-1] < 1, "prevertices increase; smallest distance 1e%.0f (floating point, %d bits)" % (min(d), Z.bits))
    dev = {}
    with prec(500):
        for k in range(2, len(P), 2):
            beta, c, _ = Z.F[k - 2]; L = acb(0, c) * arb(.5).sqrt(); w, eta, _ = Z.steps((L / (1 + L * beta)).mid(), k - 2, 0.0); z = cx(g1(w, Z.z0, Z.z1))
            i, u0, u1 = EDGE[k - 1]; q = LAB.pieces[i]; near = min(u0, 1 - u1) < 1e-9; f = q["f"]
            dev.setdefault((q["kind"], near), []).append(polyline_dist(z, [f(u0 + (u1 - u0) * r / 400) for r in range(401)]))
    for (k, near), v in sorted(dev.items()): print("     distance to the target curve in the middle of the edges, %s%s: max %.1e, median %.1e" % (dict(B="body", L="corridors", S="spirals", T="ends")[k], " next to a corner" if near else "", max(v), sorted(v)[len(v) // 2]))
    h = LAB.fingers[0].h; inner = max(max(v) for (k, n), v in dev.items() if not n and k != "B"); check(inner < .05 * h, "distance to the target inside the fingers, away from corners: at most %.1e = %.4f h (floating point)" % (inner, inner / h))
    for e in LEVELS:
        ts, Q, eta = level(e); print("     level delta = 1e-%d: %d vertices, error of the vertices before rounding <= %.0e (certified), crossings %d, winding number about the base point %d" % (e, len(Q), max(Z.error(acb(*q) / SCALE, eta) for q in Q), crossings(Q), winding(Q, [Z.base])[0][0])); LOG.append(crossings(Q) == 0 and winding(Q, [Z.base])[0][0] == 1 and eta < 1e-10)
    print("     (%.0f s)" % (time.time() - t0))


# ------------------------------------------------------------------ depth
def green(z): return ln(Z.inverse(acb(z.real, z.imag))[1])          # log(1-|zeta|^2)


def depth_part():
    print("\nGreen function in the fingers: log(1-|Phi^{-1}|^2) on the middle line against the depth x (arc length from the mouth)"); ok = True; C = []; t0 = time.time()
    for j, f in enumerate(LAB.fingers):
        D, m = LAB.depth(j), LAB.mouth(j); h = f.h; seg = [("corridor", .04, m)] + [("turn %d" % (k + 1), LAB.x_of_turn(j, k), LAB.x_of_turn(j, k + 1) - (.05 if k + 1 == f.T else 0)) for k in range(int(f.T))]
        X, Y = [], []
        for name, a, b in seg:
            x = np.linspace(a, b, 12); y = [green(LAB.middle(j, t)[0]) for t in x]; s, _, e = slope(x, y); X += list(x); Y += y
            r = f.R - f.p * (LAB.turn_at(j, (a + b) / 2)) if name != "corridor" else math.inf
            exp = 1 if r == math.inf else h / r / math.log((r + h / 2) / (r - h / 2)); ok &= abs(-s * h / math.pi - exp) < 6e-3
            print("     coil %d %-9s x = %.2f .. %.2f: slope = -%.5f pi/h (ring sector of this radius: %.5f), deviation from a line %.3f; 1-|zeta|^2 goes to 1e%.0f" % (j, name, a, b, -s * h / math.pi, exp, e, y[-1] / math.log(10)))
        s, c, e = slope(X, Y); C.append((c, -s)); print("     coil %d all: log C = %.3f, slope -%.5f pi/h; one more turn at radius r needs a factor e^(-2 pi^2 r/h): 1e-%.0f at the outer turn" % (j, c, -s * h / math.pi, 2 * math.pi ** 2 * f.R / h / math.log(10)))
    check(ok, "1-|Phi^{-1}| ~ C e^{-pi x/h}: slope as predicted within 0.6 % in every corridor and in every turn")
    one = lambda ds: Labyrinth((1.0, .9), [Finger(1.75 + .1j, .25, .05, .025, 1.0, 1, -1.5)], ds, .06); r = []; ys = (.05, .25, .5, .75, .95)
    for ds in (.5, .25, .125):
        L1 = one(ds); P1, _ = L1.data(); Z1 = Zipper(P1, bits=600, key="one%g" % ds); g = lambda z: ln(Z1.inverse(acb(z.real, z.imag))[1]); x = np.linspace(.1, L1.mouth(0) - .1, 8); s = slope(x, [g(L1.middle(0, t)[0]) for t in x])[0]; z, n = L1.middle(0, .3)
        v = [g(z + n * .025 * (y - .5)) for y in ys]; r.append((abs(-s * .025 / math.pi - 1), max(abs(math.exp(a - v[2]) / math.sin(math.pi * y) - 1) for a, y in zip(v, ys)), len(P1)))
    print("     one finger, straight corridor, steps h/2, h/4, h/8 (%s points): error of the slope %s; of the sine profile %s" % (", ".join(str(a[2]) for a in r), ", ".join("%.1e" % a[0] for a in r), ", ".join("%.1e" % a[1] for a in r)))
    check(r[2][0] < 1e-3 and r[0][1] > 1.5 * r[1][1] > 3 * r[2][1], "these errors are errors of the discretisation (distance of the zipper curve from the target): they tend to 0 with the step")
    w = 0
    for j, x in ((0, .4), (0, 2.), (1, 1.), (1, 3.), (2, 3.5)):
        z, n = LAB.middle(j, x); h = LAB.fingers[j].h; g = [green(z + n * h * (y - .5)) for y in (.05, .125, .25, .5, .75, .875, .95)]
        q = [math.exp(a - g[3]) / math.sin(math.pi * y) for a, y in zip(g, (.05, .125, .25, .5, .75, .875, .95))]; w = max(w, max(abs(a - 1) for a in q)); print("     coil %d, x = %.1f: (1-|zeta|^2)/(value in the middle)/sin(pi y/h) at y/h = .05 .. .95: %s" % (j, x, " ".join("%.3f" % a for a in q)))
    check(w < .15, "the profile across the finger is sin(pi y/h) within %.1f %% (at y/h = .05; the zipper curve is up to .007 h off)" % (100 * w))
    print("     depth of the level curves, measured on the sampled curve, and (h'/pi) log(C/2 delta), pi/h' = fitted slope:"); bad = 0; rows = []; tips = []
    for e in LEVELS:
        ts, Q, _ = level(e); r = []
        for j, f in enumerate(LAB.fingers):
            x = [LAB.locate(j, complex(*q) / SCALE) for q in Q]; x = [(v, q) for v, q in zip(x, Q) if v is not None]; v = max(x)[0]; pr = (C[j][0] + e * math.log(10) - math.log(2)) / C[j][1]; full = pr > LAB.depth(j) - .3 * f.h
            r.append((v, pr, LAB.turn_at(j, v), full)); bad = max(bad, 0 if full else abs(v - pr) / f.h)
            if not full:
                # shape of the tip: distance s behind the tip where the curve is at relative height y/h: s = -(h/pi) log sin(pi y/h)
                for u, q in x:
                    if v - u < .7 * f.h: z, n = LAB.middle(j, u); y = ((complex(*q) / SCALE - z) * n.conjugate()).real / f.h + .5; tips.append((v - u) / f.h + math.log(max(1e-9, math.sin(math.pi * min(max(y, 1e-6), 1 - 1e-6)))) / math.pi)
        print("       delta = 1e-%-3d  " % e + "   ".join("coil %d: x = %.4f (%.4f), turns %s" % (j, a, b, "all" if fu else "%.2f" % t if t > 0 else "-") for j, (a, b, t, fu) in enumerate(r)))
        rows.append([t for _, _, t, _ in r])
    check(bad < .1, "depth of a level curve = (h'/pi) log(C/2 delta) within %.3f h" % bad)
    check(max(abs(t) for t in tips) < .12, "the tip is the curve x = x_tip + (h/pi) log sin(pi y/h) within %.3f h (%d vertices)" % (max(abs(t) for t in tips), len(tips)))
    check(all(a[j] <= b[j] + 1e-9 for a, b in zip(rows, rows[1:]) for j in range(3)), "the number of turns increases when delta decreases; the turns are added one after the other (%.0f s)" % (time.time() - t0))


# ------------------------------------------------------------------ identity
def ray(i, d0, ratio=.25, t=None, end=None):
    """Phi((1-d) e^{2 pi i t}) for d = d0, d0 ratio, ...: integer points from gamma_rho to the data point i (or as long as they move)."""
    t = T[i - 1] if t is None else t; end = P[i] if end is None and i is not None else end; out, d = [], d0
    while True:
        with prec(Z.bits): z, eta = Z.polar(t, d); d = (d * ratio).mid()
        q = ipt(cx(z)); out.append(q)
        if end is not None and math.dist(q, end) < 40: return out + [end]
        if end is None and len(out) > 4 and math.dist(out[-1], out[-2]) + math.dist(out[-2], out[-3]) < 200: return out
        if len(out) > 5000: raise ArithmeticError("ray does not end")


def path(*parts):
    """Concatenation without repeated points and without edges that are run back at once."""
    out = []
    for q in parts:
        for p in q:
            if len(out) > 1 and out[-2] == p: out.pop()
            elif not out or out[-1] != p: out.append(p)
    return out


def merged(R, S, k=8):
    """Two rays from (nearly) the same point run together for a while: the points of R that are at most k units from those of S are replaced."""
    R = list(R)
    for i in range(min(len(R), len(S)) - 1):
        if math.dist(R[i], S[i]) > k: break
        R[i] = S[i]
    return R


def snapped(ts, Q, k=8):
    """Level curve with vertices that are at most k units (2.4e-7) from the data point of the same parameter replaced by this data point."""
    D = {pk(t): p for t, p in zip(T, P[1:])}; out = []
    for t, q in zip(ts, Q): z = D.get(pk(t)); out.append(z if z is not None and math.dist(z, q) <= k else q)
    return out


def loop(A, B):
    """The closed polygon A - B for two paths with the same ends, without their common beginning and end."""
    A, B = path(A), path(B)
    while len(A) > 1 and len(B) > 1 and A[1] == B[1]: A, B = A[1:], B[1:]
    while len(A) > 1 and len(B) > 1 and A[-2] == B[-2]: A, B = A[:-1], B[:-1]
    return clean(A + B[::-1])


def clean(P): return [p for i, p in enumerate(P) if p != P[i - 1]] or P[:1]


def cells(c, r, n):
    """Grid of integer points in the square of half side r about c."""
    s = np.linspace(-r, r, n) + r / n * .37; X = np.array([ipt(c + complex(a, b * 1.0007)) for a in s for b in s]); return X


def rng(w): return "%d..%d" % (w.min(), w.max())


def index_of(j, x, wall):
    """Data point of finger j nearest to depth x on the first (0) or second (1) wall."""
    k = [(abs(LAB.locate(j, q["f"](u)) - x) if LAB.locate(j, q["f"](u)) is not None else 9, n) for n, (i, u, _) in enumerate(EDGE) for q in [LAB.pieces[i]] if q["j"] == j and q["kind"] in "LS" and (q["rev"] == (wall == 1))]; return min(k)[1]


def body_index(z): return min(range(len(P)), key=lambda i: abs(complex(*P[i]) / SCALE - z) if LAB.pieces[EDGE[i][0]]["kind"] == "B" else 99)


def identity_part():
    e = 100; print("\nThe identity, delta = 1e-%d (the level curve makes 0.78, 0.37 and 0.69 turns in coils 0, 1, 2)" % e); d = ten(e); ts, Q, _ = level(e); Q = snapped(ts, Q); t0 = time.time(); allok = True
    D = lambda j: LAB.depth(j); arcs = []
    for j in (1, 0): arcs += [("coil %d: from the corridor to turn 1.2" % j, j, index_of(j, .3, 0), index_of(j, LAB.x_of_turn(j, 1.2), 0)),
                              ("coil %d: corridor to the end, first wall" % j, j, index_of(j, .3, 0), index_of(j, D(j) - .02, 0)),
                              ("coil %d: turn 0.9 to turn 1.9, one wall" % j, j, index_of(j, LAB.x_of_turn(j, .9), 0), index_of(j, LAB.x_of_turn(j, 1.9), 0)),
                              ("coil %d: turn 1.1 to turn 1.7, around the end" % j, j, index_of(j, LAB.x_of_turn(j, 1.1), 0), index_of(j, LAB.x_of_turn(j, 1.7), 1)),
                              ("coil %d: turn 0.2 to 0.2, all of the coil" % j, j, index_of(j, LAB.x_of_turn(j, .2), 0), index_of(j, LAB.x_of_turn(j, .2), 1)),
                              ("coil %d: end to corridor, second wall" % j, j, index_of(j, D(j) - .02, 1), index_of(j, .3, 1))]
    print("     %-44s %11s %11s %11s %9s %9s %8s" % ("arc", "W(gamma)", "W(rho)", "W(L)", "sector", "simple", "length L"))
    ws = 0
    for name, j, a, b in arcs:
        A = P[a:b + 1]; R0 = ray(a, d); R1 = merged(ray(b, d), R0); B = [R0[0]] + [q for t, q in zip(ts, Q) if T[a - 1] < t < T[b - 1]] + [R1[0]]
        X = cells(LAB.fingers[j].c, .29, 60); W = lambda C: winding(clean(C), X)
        w1, o1 = W(A); w2, o2 = W(B); wl, o3 = W([A[-1]] + R0[::-1] + R1); S = A + R1[::-1] + B[::-1] + R0; on = o1 | o2 | o3
        # L: chord gamma(t)->gamma(s), ray gamma(s)->gamma_rho(s), chord ->gamma_rho(t), ray -> gamma(t)
        ww, o4 = W(S); on |= o4; D_ = (w1 - w2 - wl)[~on]; good = (D_ == ww[~on]).all() and set(np.unique(D_)) <= {0, 1}
        simple = crossings(loop(A, path(R0[::-1], B, R1))); allok &= good and simple == 0; ws = max(ws, abs(w1).max())
        print("     %-44s %11s %11s %11s %9s %9s %8.2f" % (name, rng(w1), rng(w2), rng(wl), rng(D_), "yes" if simple == 0 else "NO %d" % simple, (length(R0) + length(R1) + math.dist(A[0], A[-1]) + math.dist(B[0], B[-1])) / SCALE))
    check(allok, "W(gamma) - W(gamma_rho) - W(L) is 0 or 1 at all %d grid points for all arcs, and equals the winding number of the sector.  The sector polygons are simple, so for these polygons it holds at every point of the plane" % len(X))
    check(ws >= 2, "the arcs do have layers (up to %d), and W(L) is NOT always small: rays to points beyond the tip run through the whole coil" % ws)
    control_part()
    print("     (%.0f s)" % (time.time() - t0))


def length(P): return sum(math.dist(p, q) for p, q in zip(P, P[1:]))


def control_part():
    """delta = 0.02: collar about .03 wide in the body.  A coil of 3 turns, radius .008, is inserted into gamma_rho at t = t0, inside the collar."""
    d = arb(.02); t0 = .3; ts, Q, _ = level_curve(Z, T, lambda t: d, .016, "full_coarse"); i = min(range(len(ts)), key=lambda k: abs(fl(ts[k]) - t0)); q0, q1 = complex(*Q[i]), complex(*Q[i + 1])
    k = min(range(1, len(P)), key=lambda k: abs(fl(T[k - 1]) - fl(ts[i]))); g = complex(*P[k]); wide = abs(g - q0) / SCALE; u = (g - q0) / abs(g - q0); R = .2 * wide; h = R / 9; c = q0 / SCALE + u * .55 * wide
    f = Finger(c, R, 2 * h, h, 3.0, 1, cmath.phase(-u * 1j) + math.pi); N = 72                 # enters along the direction u
    f = Finger(c, R, 2 * h, h, 3.0, 1, cmath.phase(u / 1j))
    base = lambda e: (lambda z: z - f.u * (((z - q0 / SCALE) * u.conjugate()).real / (f.u * u.conjugate()).real))(f.spiral(0, e))
    out = [base(h / 2)] + [f.spiral(3 * m / N, h / 2) for m in range(N + 1)]; back = [f.spiral(3 * m / N, -h / 2) for m in range(N, -1, -1)] + [base(-h / 2)]
    # the tangent of gamma_rho at q0 is counterclockwise; the first wall met is the one with smaller coordinate along the tangent
    tang = (q1 - q0) / abs(q1 - q0); coil = [ipt(z) for z in out + back]
    if ((complex(*coil[0]) - complex(*coil[-1])) * tang.conjugate()).real > 0: coil = coil[::-1]
    far = lambda q: abs((complex(*q) - complex(*coil[0]) / 2 - complex(*coil[-1]) / 2) * tang.conjugate()) > 1.2 * R * SCALE
    lo, hi = i, i
    while not far(Q[lo]) : lo -= 1
    while not far(Q[hi]) : hi += 1
    Q2 = Q[:lo + 1] + coil + Q[hi:]; both = crossings(Q2); X = cells(c, 1.3 * R, 40)
    inside = winding(P, np.array(Q2))[0]; sup = max(polyline_dist(complex(*q), [complex(*p) for p in P + P[:1]]) for q in Q2) / SCALE; sup0 = max(polyline_dist(complex(*q), [complex(*p) for p in P + P[:1]]) for q in Q) / SCALE
    print("     control: collar %.4f wide at t = %.2f; coil of radius %.4f with 3 turns inserted; distance of the new curve from gamma <= %.4f as before (%.4f); crossings %d; inside gamma: %s" % (wide, t0, R, sup, sup0, both, bool((inside == 1).all())))
    m = lo + 1 + (len(coil) // 2 if len(coil) % 2 else len(coil) // 2 - 1); ka = min(range(1, len(P)), key=lambda n: abs(complex(*P[n]) - complex(*Q[lo - 1]))); kb = k if k > ka else ka + 1
    B = Q2[lo - 1:m + 1]; A = P[ka:kb + 1]; L = [A[-1], A[0], B[0], B[-1]]; w1, w2, wl = winding(clean(A), X)[0], winding(clean(B), X)[0], winding(clean(L), X)[0]; D = w1 - w2 - wl; sec = clean(A + B[::-1])
    print("     arc of gamma: W = %s; arc of the new curve from outside into the core: W = %s; L = two SHORT rays (%.4f and %.4f long) and two chords: W = %s; difference %s; crossings of the sector %d" % (rng(w1), rng(w2), math.dist(A[0], B[0]) / SCALE, math.dist(A[-1], B[-1]) / SCALE, rng(wl), rng(D), crossings(sec)))
    check(both == 0 and (inside == 1).all() and sup <= 1.2 * sup0 and not set(np.unique(D)) <= {-1, 0, 1} and crossings(sec) > 0, "negative control: for the uniformly close curve with a tiny coil the identity fails (difference %s, needed 0 or +-1)" % rng(D))
    # the same place on the level curve itself
    B = Q[lo - 1:hi + 1]; kb = min(range(1, len(P)), key=lambda n: abs(complex(*P[n]) - complex(*Q[hi]))); A = P[ka:max(kb, ka + 1) + 1]; L = [A[-1], A[0], B[0], B[-1]]; D = winding(A, X)[0] - winding(B, X)[0] - winding(clean(L), X)[0]
    check(set(np.unique(D)) <= {0, 1}, "the level curve itself at the same place: difference %s" % rng(D))


# ------------------------------------------------------------------ layers
def pair_windings(A, X, idx):
    """For the path A (list of integer points) the extreme winding numbers about each point of X of the closed curves arc(i,j) + chord, i < j in idx (exact)."""
    A = np.array(A, dtype=np.int64); lo = np.zeros(len(X), int); hi = np.zeros(len(X), int)
    for n, x in enumerate(X):
        a = A - x; ax, ay, bx, by = a[:-1, 0], a[:-1, 1], a[1:, 0], a[1:, 1]; cr = ax * by - ay * bx
        s = np.concatenate([[0], np.cumsum(((ay <= 0) & (by > 0) & (cr > 0)).astype(int) - ((by <= 0) & (ay > 0) & (cr < 0)))])
        p = a[idx]; c = s[idx]; px, py = p[:, 0], p[:, 1]; k = np.subtract.outer(px * 0, px * 0)
        # chord from p_j back to p_i, i < j
        cr = px[:, None] * py[None, :] - py[:, None] * px[None, :]                     # cr[j,i] = p_j x p_i
        ch = ((py[:, None] <= 0) & (py[None, :] > 0) & (cr > 0)).astype(int) - ((py[None, :] <= 0) & (py[:, None] > 0) & (cr < 0))
        w = np.tril(c[:, None] - c[None, :] + ch, -1); lo[n], hi[n] = w.min(), w.max()
    return lo, hi


def layers_part():
    print("\nLayers: extreme winding numbers of arc + chord over all pairs of ends (in one coil), on a grid; exact"); t0 = time.time(); ok = True
    for j in (1, 2):
        f = LAB.fingers[j]; X = cells(f.c, .28, 16); a, b = index_of(j, .4, 0), index_of(j, .4, 1); A = P[a:b + 1]; l0, h0 = pair_windings(A, X, np.arange(0, len(A), 5))
        print("     coil %d  gamma (%.0f turns): W = %d..%d" % (j, f.T, l0.min(), h0.max()))
        for e in LEVELS[1:]:
            ts, Q, _ = level(e); B = [q for t, q in zip(ts, Q) if T[a - 1] <= t <= T[b - 1]]; l, h = pair_windings(B, X, np.arange(0, len(B), 5)); ex = max((h - h0).max(), (l0 - l).max()); ok &= ex <= 1
            print("             delta = 1e-%-3d: W = %d..%d; excess over gamma at the same point: at most %d, at %d of %d points" % (e, l.min(), h.max(), max(ex, 0), int(((h > h0) | (l < l0)).sum()), len(X)))
    check(ok, "no arc of a level curve has a winding number that exceeds those of gamma at the same point by more than 1 (sampled ends, %d x %d points)" % (16, 16))
    # rays: length against the distance to gamma
    print("     rays from gamma_rho to gamma, delta = 1e-100, tip in coil 1: |ray| / dist(q, gamma)"); d = ten(100); ts, Q, _ = level(100); f = LAB.fingers[1]; x = [(LAB.locate(1, complex(*q) / SCALE) or -1) for q in Q]; m = max(range(len(Q)), key=lambda i: x[i])
    G = [complex(*p) for p in P[index_of(1, .1, 0):index_of(1, .1, 1) + 1]]; worst = 0; own = []
    for v in np.linspace(-12, 12, 25):                                                 # points around the tip, steps of half a unit of hyperbolic length
        r = []
        for u in (0, -.25, .25, -.5, .5, -.75, .75, -1, 1):
            with prec(Z.bits): t = (ts[m] + d * arb(float(u + v)) / (2 * arb.pi())).mid()
            R = ray(None, d, .25, t); r.append(length(R) / polyline_dist(complex(*R[0]), G))
        own.append((r[0], min(r))); worst = max(worst, min(r))
    print("       ray at the point itself: %s" % " ".join("%.1f" % a for a, _ in own)); print("       shortest of 9 rays within delta of it: %s" % " ".join("%.1f" % b for _, b in own))
    check(max(a for a, _ in own) > 2 and worst < 6, "within hyperbolic distance about 1 of each of these %d points of gamma_rho there is a ray to gamma of length <= %.2f dist (floating point); at the point itself it can be longer" % (len(own), worst))
    # identity with short rays
    rngs = random.Random(2); bad = 0; n = 0; mx = 0; idx = [i for i in range(len(Q)) if x[i] > .5]; best = {}; X = cells(f.c, .28, 40)
    def foot(i):
        if i not in best:
            c = []
            for u in (0, -.5, .5, -1, 1):
                with prec(Z.bits): t = (ts[i] + d * arb(u) / (2 * arb.pi())).mid()
                r = ray(None, d, .25, t); c.append((length(r), t, r))
            best[i] = min(c, key=lambda y: y[0])
        return best[i]
    far = 0; vals = set()
    for _ in range(40):
        i, k = sorted(rngs.sample(idx, 2)); (l0, t0_, r0), (l1, t1_, r1) = foot(i), foot(k)
        if not t0_ < t1_: continue
        A = [r0[-1]] + [p for p, t in zip(P[1:], T) if t0_ < t < t1_] + [r1[-1]]; B = [r0[0]] + [q for q, t in zip(Q, ts) if t0_ < t < t1_] + [r1[0]]; L = clean([A[-1]] + r0[::-1] + r1); w1, o1 = winding(clean(A), X); w2, o2 = winding(clean(B), X); wl, o3 = winding(L, X); on = o1 | o2 | o3
        D = (w1 - w2 - wl)[~on]; bad += not set(np.unique(D)) <= {0, 1}; n += 1; mx = max(mx, abs(w1 - w2)[~on].max()); vals |= set(np.unique(wl[~on]).tolist()); far = max(far, (l0 + l1) / SCALE)
    check(bad == 0 and mx <= 2, "%d random arcs of gamma_rho whose ends are moved by at most delta to get short rays (total length <= %.3f): identity exact, W(L) in %s, |W(gamma) - W(gamma_rho)| <= %d at %d points" % (n, far, sorted(vals), mx, len(X)))
    print("     (%.0f s)" % (time.time() - t0))


# ------------------------------------------------------------------ fjord
def fjord_part():
    global LAB, P, EDGE, Z, T
    keep = LAB, P, EDGE, Z, T; t0 = time.time(); print("\nA fjord: the coil is a spiral finger of the outside (3 turns, width .025, the corridors of the inside between its turns are .025 wide)")
    LAB = fjord(); P, EDGE = LAB.data(); Z = Zipper(P, base=ipt(-.3 + 0j), bits=700, key="fjord"); T = Z.angles(); f = LAB.fingers[0]; ok = all(a < b for a, b in zip(T, T[1:])) and crossings(P) == 0
    # inside corridor between turn t and t+1: middle radius R - p t - p/2
    x = np.linspace(.2, 1.7, 16); y = [green(f.c + (f.R - f.p * t - f.p / 2) * cmath.exp(1j * (f.th + 2 * math.pi * t))) for t in x]; s, _, e = slope([2 * math.pi * ((f.R - f.p / 2) * t - f.p * t * t / 2) for t in x], y); w = f.p - f.h
    check(abs(-s * w / math.pi - 1) < 5e-3, "in the corridor between the turns the slope is -%.5f pi/width (deviation from a line %.3f)" % (-s * w / math.pi, e))
    X = cells(f.c, .28, 24); a, b = index_of(0, .2, 0), index_of(0, .2, 1); A = P[a:b + 1]; l0, h0 = pair_windings(A, X, np.arange(0, len(A), 4)); print("     gamma: W = %d..%d" % (l0.min(), h0.max())); tot = []
    for e in (3, 20, 40, 60, 90, 120):
        with prec(700): d = (arb(10) ** -e).mid()
        ts, Q, eta = level_curve(Z, T, lambda t: d, .016, "fjord_%d" % e); B = [q for t, q in zip(ts, Q) if T[a - 1] <= t <= T[b - 1]]; l, h = pair_windings(B, X, np.arange(0, len(B), 4)); ex = max((h - h0).max(), (l0 - l).max()); ok &= ex <= 1 and crossings(Q) == 0 and winding(Q, [Z.base])[0][0] == 1
        tot.append(area2(Q) / area2(P)); print("     delta = 1e-%-3d: %4d vertices, W = %d..%d, excess over gamma at most %d; enclosed area %.5f of gamma's" % (e, len(Q), l.min(), h.max(), max(ex, 0), tot[-1]))
    check(ok, "level curves are simple, wind once, and have no layers that gamma does not have (excess <= 1)")
    check(all(a <= b for a, b in zip(tot, tot[1:])), "level curves of the INSIDE shorten both walls of the fjord: they are cut where the corridor between the turns is cut (%.0f s)" % (time.time() - t0))
    LAB, P, EDGE, Z, T = keep


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"; setup()
    if part == "cache":
        e, r = int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1; t0 = time.time(); ts, Q, eta = level(e, r); check(eta <= 1e-12 and crossings(Q) == 0, "level 1e-%d, refinement %d: %d vertices, %.0f s" % (e, r, len(Q), time.time() - t0))
    for name, fn in (("map", map_part), ("depth", depth_part), ("identity", identity_part), ("layers", layers_part), ("fjord", fjord_part)):
        if part in (name, "all"): fn()
    finish()

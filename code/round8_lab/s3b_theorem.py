"""s3b_theorem: thin rings that are not round without ANY square, for all numbers of turns at once (Arb, 128 bits; reduction: s3b_lib.py).

CERTIFIED for each line (e, q, W0, L0) of CASES: for every real N >= 1 and p > 0 such that 1 + q p N > 0 (tau increases on [0, N]), W = tau(N) <= W0 and W^2 <= L0 p, the arm
     P(x) = (H(th) - tau + i H'(th)) e^{i th},  H = 1 - (e/15) cos 4 th,  th = 2 pi x,  tau = p x + q p^2 x^2/2,  0 <= x <= N
(N turns that are parallel curves of the convex curve Gamma_e, not a circle; the gap grows by q p^2 per turn) contains no inscribed square of
any size.  W is about pN: so for every N there are such arms, for example p = L0/(2 N^2) for large N.
The inequalities are checked on closed boxes; the reduction to them is the proof in the header of s3b_lib.py.
modes: cases | refuse (hypotheses that must fail) | limits (largest certified L0 against the leading order law) | all
controls: circle, ellipse, 42-gon (round 7); the level function, its Taylor coefficients and equation (2) against direct evaluation;
NaN and infinite balls in the data must lead to a refusal."""
import random, sys, time
from s3b_lib import *

RES = dict(nth=128, nw=64, nlam=12, nt=2)
CASES = [("3/10", "-1/2", "1/100", "2/5"), ("3/10", "1/2", "1/100", "2/5"), ("3/10", "2", "1/100", "3/2"), ("3/10", "-1/2", "1/20", "3/20"), ("3/10", "2", "1/1000", "8/5"),
         ("3/100", "-1", "1/100", "9/10"), ("3/100", "1/2", "1/100", "3"), ("3/100", "2", "1/100", "17/10"), ("3/5", "-1/2", "1/1000", "3/40"), ("1/100", "1/2", "1/100", "7/2"),
         ("3/10", "7/4", "1/2000", "9/5"), ("3/100", "19/20", "1/2000", "12"), ("1/1000", "99/100", "1/100000", "150")]


def foot(G, v, th):
    """angle and depth of the point v (Newton, 128 bits, not rigorous)"""
    for _ in range(60):
        s, c = th.sin_cos(); re, im = v[0] * c + v[1] * s, v[1] * c - v[0] * s; th = (th + (im - G.H1(th)) / (re + G.rho(th) - G.H(th))).mid()
    s, c = th.sin_cos(); return th, G.H(th) - (v[0] * c + v[1] * s)


def own_controls():
    ok = controls(); rng = random.Random(5); a = b = c = True
    for _ in range(25):
        e, q = rng.choice(("0.3", "0.03", "0.6")), rng.choice(("-0.5", "2", "0.5", "-1")); G, L = Gamma(e), Leaves(q)
        th, t, p, w, de = arb(rng.random() * 6), arb(rng.random() * .02), arb(rng.random() * .01), arb(rng.random() * 3), arb(.004 + .01 * rng.random())
        s, co = th.sin_cos(); x, y = G.H(th) - t, G.H1(th); P = (x * co - y * s, x * s + y * co)
        def Phi(r, w):                                             # F(v) - p y(v) at v = P + r e(w), relative to the point P
            u = th + PI() / 2 + w; f, d = foot(G, (P[0] + r * u.cos(), P[1] + r * u.sin()), th); return L.f(d) - L.f(t) - p * (f - th) / (2 * PI())
        j = jets(G, L, th, t, w, p, 16); a &= bool(abs(Phi(de, w) - sum((x * de ** k for k, x in enumerate(j)), Z)) < arb("1e-20"))
        U = Uniform(e, q, "0.02", 1, verbose=False); U.loc(); r, mu, Y, yT, f1, g = U.local(th, t)
        A2 = 2 * (j[2] - jets(G, L, th, t, w + PI() / 2, p, 2)[2]); b &= bool(abs(A2 + mu * (2 * w).cos() + p * (yT * (2 * w).cos() + 2 * Y / r * (2 * w).sin())) < arb("1e-28"))
        # equation (2): side direction al from the first sum = 0 (secant method), then the alternating sum against E of Uniform.two
        def sums(al):
            z = [Phi(de, al + PI() / 4), Phi(-de, al + PI() / 4), Phi(de, al - PI() / 4), Phi(-de, al - PI() / 4)]; return z[0] - z[1] + z[2] - z[3], z[0] + z[1] - z[2] - z[3]
        x0, x1 = Z, arb("0.01")
        for _ in range(12):
            y0, y1 = sums(x0)[0], sums(x1)[0]
            if bool(abs(y1) < arb("1e-34")): break
            x0, x1 = x1, (x1 - y1 * (x1 - x0) / (y1 - y0)).mid()
        j1, j2 = jets(G, L, th, t, x1 + PI() / 4, p, 16), jets(G, L, th, t, x1 - PI() / 4, p, 16); lam = 2 * de * de / p; r2 = arb(2).sqrt(); cs = x1.cos()
        B3 = sum(((j1[k] + j2[k]) * de ** (k - 3) for k in range(3, 17, 2)), Z); B4 = sum(((j1[k] - j2[k]) * de ** (k - 4) for k in range(4, 17, 2)), Z)
        E = Y * (cs * cs * g + x1.sin() ** 2 / r) + p * (Y * cs - B3 * lam / (2 * r2)) / f1 * cs * yT - lam / (2 * r2) * cs * (g + 1 / r) * B3 + lam / 2 * B4
        c &= bool(abs(E - sums(x1)[1] / (2 * de * de * p)) < arb("1e-14"))
    print("control: level function against its Taylor series: %s; second order formula: %s; equation (2) against direct evaluation: %s" % (a, b, c), flush=True)
    return ok and a and b and c


def nan_control():
    """no NaN and no infinite ball may lead to an exclusion.  (1) the predicates that accept a box in s3b_lib.py and s3b_direct.py; (2) maxima go
    through fin(); (3) both programs refuse if a NaN or an infinite ball is put into the curve, the level function or the remainder bounds"""
    import s3b_direct as D
    ok = True; one = arb(1)
    for x in (arb("nan"), one / box(-1, 1)):
        ok &= x.contains(0) and x.overlaps(one) and one.overlaps(x) and not one.contains_interior(x) and not bool(abs(x) < one) and not bool(x > 0) and not bool(x < 0) and not x.is_finite() and not x.union(one).is_finite()
        try: amax(x); ok = False
        except ArithmeticError: pass
    a = ok; bad = arb("nan"); c = ("3/10", "-1/2", "1/100", "1/10"); r = [Uniform(*c, verbose=False).run()]       # the clean run is accepted
    for x in (bad, one / box(-1, 1)):
        for what in ("rho", "rho1", "H", "f1", "ratio", "taylor", "R3", "R4", "R5", "R6"):
            u = Uniform(*c, verbose=False)
            if what in ("rho", "rho1", "H"): g = getattr(u.G, what); setattr(u.G, what, lambda th, g=g: g(th) * x if isinstance(th, arb) else g(th))
            elif what == "taylor": u.L.taylor = lambda t, K: [Z] + [x] * K
            elif what[0] == "R":
                old = u.rem
                def rem(old=old, u=u, k=int(what[1])): v = old(); u.R[k] = x; return v
                u.rem = rem
            else: setattr(u.L, what, lambda t: x)
            r.append(u.run() is False)
        class Arm(D.SupportArm):
            def __call__(s, y): v = super().__call__(y); return (v[0] * x, v[1]) if s.on and float(y.coeffs()[0].rad()) > 0 else v
        arm = Arm("3/10", "-1/2", "1/200"); arm.on = False; d = D.Direct(arm, 3, "3/200", "3/10"); d.key = 0; g = [arb(k) for k in (0, 0, 1, 2)]; w = arb(1) / 256
        good = d.box(g, one / 3, one / 3 + w, 5) is True; arm.on = True; r.append(good and d.box(g, one / 3, one / 3 + w, 5) is None and not d.same_turn())
    print("control: NaN and infinite balls: predicates fail safe %s; clean run accepted %s; %d of %d runs with such a ball in the data are refused" % (a, r[0], sum(r[1:]), len(r) - 1), flush=True); return ok and all(r)


def cases():
    ok = True
    for c in CASES:
        t = time.time(); u = Uniform(*c, **RES); r = u.run(); ok &= r; q, W, L0 = float(Q(c[1])), Q(c[2]), Q(c[3]); a = law(c[0], c[1])
        n = float(L0) / float(W) * (1 - abs(q) * float(W)); print("     %.1f s; leading order law: two-level %.3f, centred %.3f.  E.g. N = %d, 1000, 10^6 turns with p = %.2e, %.2e, %.2e"
              % (time.time() - t, *a, int(n), float(W) / int(n) * (1 + max(0, -q) * float(W)), .98 * float(L0) / 1e6, .98 * float(L0) / 1e12) if n >= 1000 / 990 else "", flush=True)
    return ok


def refuse():
    ok = True; print("must be refused:")
    for e, q, W, L0, why in (("3/10", "0", "1/1000", "1/1000", "constant gap: squares by thm:parallel"), ("3/10", "1", "1/1000", "1/1000", "q in [min kappa, max kappa]: prop:secondorder"),
                             ("3/10", "10/13", "1/1000", "1/1000", "q = min kappa"), ("3/10", "-1/2", "1/1000", "11/20", "above the two-level threshold 0.546"),
                             ("3/10", "2", "1/1000", "33/20", "above the centred threshold 1.625"), ("0", "0", "1/1000", "1/1000", "circle, constant gap: square-free by thm:phase, but not by this criterion"),
                             ("99/100", "-1/2", "1/100", "1/100", "radius of curvature close to 0"), ("3/10", "-1/2", "1/3", "2/5", "ring too thick")):
        u = Uniform(e, q, W, L0, verbose=False, **RES); r = not u.run(); ok &= r; print("  e = %s q = %s W0 = %s L0 = %s (%s): refused %s: %s" % (e, q, W, L0, why, r, {k: x for k, x in u.msg.items() if isinstance(x, str)}), flush=True)
    return ok


def limits():
    print("largest certified L0 (bisection) and the leading order law  min(24|q| min y_s/|(kappa^2)_s|, 2/max|kappa - q|)")
    for e, q in (("3/10", "-1/2"), ("3/10", "1/2"), ("3/10", "2"), ("3/10", "-4/5"), ("3/10", "7/4"), ("3/100", "-1"), ("3/100", "1/2"), ("3/5", "-1/2")):
        a = law(e, q); lo, hi = 0., 1.05 * min(a)
        for _ in range(6):
            m = (lo + hi) / 2
            if Uniform(e, q, "1/2000", "%.6f" % m, verbose=False, nth=64, nw=32, nlam=12, nt=1).run(): lo = m
            else: hi = m
        print("  e = %s q = %s W0 = 1/2000: certified for L0 = %.4f; law: two-level %.4f, centred %.4f" % (e, q, lo, *a), flush=True)
    return True


if __name__ == "__main__":
    m = sys.argv[1] if len(sys.argv) > 1 else "all"; ok = own_controls(); ok &= nan_control()
    if m in ("cases", "all"): ok &= cases()
    if m in ("refuse", "all"): ok &= refuse()
    if m in ("limits",): ok &= limits()
    finish(ok)

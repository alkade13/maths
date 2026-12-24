"""Stage 3.1: thin rings near a curve Gamma that is not a circle, with gaps that CHANGE from turn to turn (floating point scan, not certified).

Arm z(x) = X(x) + tau n(x), 0 <= x <= T turns, tau = p (Theta + q p Theta^2 / 2), Theta(x) = s/l (constant speed): the gap between
neighbouring turns grows by q p^2 per turn.  Gamma: support function 1 - (e/15) cos 4x, radius of curvature 1 + e cos 4x, kappa in
[1/(1+e), 1/(1-e)].  For every choice of turns (m0 = 0, m1, m2, m3) the squares with v0, v1, v3 on the arm form one family with
parameter u = place of v0; D(u) is the defect of v2.  Small squares: m2 = m1 + m3; centred squares: x_k = u + k/4 + m_k.
A square of the given kind exists if D changes its sign, and none was found if it does not.  This is how the hypotheses of
thm:parallel and prop:secondorder are tested:
  q = 0                             squares of type (0,0,j,j)            (thm:parallel)
  min kappa < q < max kappa         squares of type (0,1,2,1) etc.       (prop:secondorder)
  q outside, |q| >> p               no sign change at all: a thin ring that is not round and shows no square.
  q = 3p and q = p/10               none, squares: the condition |g(s+l) - g(s)| <= eps p^3 of thm:parallel(1) has the right order (added by the referee)
controls: circle with q = 0 and q = 1/2: none, as thm:phase(2) says.
Then cor:foliation: leaves F = y given by t = y - m(s) y^2/2 near the same Gamma, arms of constant speed in F, starting on Gamma:
  m not constant                    squares between neighbouring turns, after a few turns
  m = 1, constant speed of F - F^2/2  squares between the turns 0 and j if j is large, none if j is small
  m = 1, constant speed of F        here the gap changes by q p^2 per turn with q = -1: squares only if j^2 p is large
Exit code 0 only if the scan agrees with these statements."""
import itertools, math, sys
import numpy as np


class Ring:
    def __init__(s, e, p, q, T): s.e, s.p, s.q, s.T = e, p, q, T

    def z(s, x):
        """position, tangent and normal data at x turns (numpy)"""
        t = 2 * np.pi * x; e = s.e; H, H1 = 1 - e / 15 * np.cos(4 * t), 4 * e / 15 * np.sin(4 * t); rho = 1 + e * np.cos(4 * t)
        th = x + e * np.sin(4 * t) / (8 * np.pi); dth = 1 + e * np.cos(4 * t)        # Theta and dTheta/dx (the mean of rho is 1)
        E = np.exp(1j * t); tau = s.p * (th + s.q * s.p * th * th / 2); dtau = s.p * (1 + s.q * s.p * th) * dth
        return (H + 1j * H1 - tau) * E, ((rho - tau) * 1j * 2 * np.pi - dtau) * E, -E

    def family(s, u, m, centred):
        """x1, x2, x3 and D for the arrays u; m = (m1, m2, m3)"""
        v0 = s.z(u)[0]; p = s.p
        if centred: a, b, c = u + .25 + m[0], u + .75 + m[2], u + .5 + m[1]
        else: a, b, c = u + m[0] + m[2] * p / 6, u + m[2] - m[0] * p / 6, u + m[1] + (m[2] - m[0]) * p / 6
        for _ in range(30):                               # v3 = v0 + i (v1 - v0)
            z1, d1, _n = s.z(a); z3, d3, _n = s.z(b); f = v0 + 1j * (z1 - v0) - z3; A, B = 1j * d1, -d3
            det = A.real * B.imag - A.imag * B.real
            a = a + (-f.real * B.imag + B.real * f.imag) / det; b = b + (-A.real * f.imag + A.imag * f.real) / det
        z1 = s.z(a)[0]; v2 = z1 + 1j * (z1 - v0); D = 0 * u
        for _ in range(30):                               # v2 = z(c) + D n
            z, d, n = s.z(c); T = -1j * n; f = v2 - z; c = c + (f / T).real / (d / T).real
        z, _d, n = s.z(c); return a, c, b, ((v2 - z) / n).real

    def scan(s, n=3000):
        """types with a sign change of D, for all small and centred types; smallest |D|/p^4 seen"""
        K = int(math.ceil(s.T)); u = np.linspace(0, s.T, n); out = {"small": {}, "centred": {}}; small = (np.inf, None); tested = 0
        for kind in out:
            for m in itertools.product(range(-K, K + 1), repeat=3):
                if kind == "small" and (m[1] != m[0] + m[2] or m[0] == m[2] == 0): continue
                if max(0, *m) - min(0, *m) > s.T: continue
                a, c, b, D = s.family(u, m, kind == "centred")
                ok = np.all([(x >= 0) & (x <= s.T) for x in (a, b, c)], axis=0) & np.isfinite(D)
                if kind == "small": ok &= np.abs(a - u - m[0]) < .2
                if ok.sum() < 2: continue
                tested += 1; g = ok[:-1] & ok[1:]; k = int((g & (D[:-1] * D[1:] < 0)).sum()); d = np.abs(D[ok]).min() / s.p ** 4
                if d < small[0]: small = (d, (kind, m))
                if k: out[kind][m] = k
        return out, small, tested


class Leaves(Ring):
    """tau = y - m y^2/2, m = c + e1 cos 4x, with y = p Theta, or y - c y^2/2 = p Theta up to third order (tilde)"""
    def __init__(s, e, p, T, c, e1, tilde): s.e, s.p, s.T, s.c, s.e1, s.tilde, s.q = e, p, T, c, e1, tilde, 0

    def z(s, x):
        t = 2 * np.pi * x; e = s.e; H, H1 = 1 - e / 15 * np.cos(4 * t), 4 * e / 15 * np.sin(4 * t); rho = 1 + e * np.cos(4 * t)
        y, dy = s.p * (x + e * np.sin(4 * t) / (8 * np.pi)), s.p * (1 + e * np.cos(4 * t)); m, dm = s.c + s.e1 * np.cos(4 * t), -8 * np.pi * s.e1 * np.sin(4 * t)
        if s.tilde: y, dy = y + s.c * y * y / 2, dy * (1 + s.c * y)
        tau = y - m * y * y / 2; dtau = dy * (1 - m * y) - dm * y * y / 2; E = np.exp(1j * t)
        return (H + 1j * H1 - tau) * E, ((rho - tau) * 1j * 2 * np.pi - dtau) * E, -E

    def changes(s, i, j):
        """sign changes of D_j on turn i"""
        D = s.family(np.linspace(i, i + 1, 3001), (0, j, j), False)[3]; return int((D[:-1] * D[1:] < 0).sum())


def run_foliation():
    ok = True
    for c, e1 in ((0, 1.), (1, .2)):
        r = [Leaves(.1, .002, 12, c, e1, False).changes(i, 1) for i in range(10)]; g = all(r[3:]); ok &= g
        print("leaves with m = %d + %.1f cos 4x, p = 0.002: sign changes of D_1 on the turns 0 ... 9: %s %s" % (c, e1, r, g), flush=True)
    J = (1, 3, 30, 60, 200, 400)
    for tilde, need in ((True, lambda j: j >= 30), (False, lambda j: j >= 400)):
        r = [Leaves(.1, .002 if j < 10 else 1e-4, 1e4, 1, 0, tilde).changes(0, j) for j in J]; g = all((k > 0) == need(j) for j, k in zip(J, r)); ok &= g
        print("leaves with m = 1, constant speed of %s: sign changes of D_j on turn 0 for j = %s (p = 0.002 for j < 10, else 0.0001): %s %s" % ("F - F^2/2" if tilde else "F", J, r, g), flush=True)
    return ok


def run():
    ok = True; T = 3.2
    for e, p, q, want in ((0, .005, 0, "none"), (0, .005, .5, "none"), (.1, .005, 0, "parallel"), (.3, .005, 0, "parallel"), (.1, .005, 1., "second"), (.3, .005, .9, "second"),
                          (.1, .005, .5, "none"), (.1, .005, -.5, "none"), (.1, .005, 2., "none"), (.3, .005, .5, "none"), (.3, .005, -.5, "none"), (.3, .02, .5, "none"), (.3, .02, -.5, "none"),
                          (.1, .005, .015, "none"), (.1, .02, .06, "none"), (.1, .005, .0005, "parallel"), (.1, .02, .002, "parallel")):   # growth 3 p^3 and p^3/10 per turn
        out, small, tested = Ring(e, p, q, T).scan(); sm = sorted(out["small"].items()); par = [m for m, _ in sm if m[0] == 0 or m[2] == 0 or abs(m[0]) == abs(m[2])]
        if want == "none": g = not sm and not out["centred"]
        elif want == "parallel": g = any(m[0] == 0 or m[2] == 0 for m, _ in sm)
        else: g = any(abs(m[0]) == abs(m[2]) for m, _ in sm)
        ok &= g
        print("e = %.1f p = %.3f q = %7.4f (kappa in [%.3f, %.3f]), T = %.1f turns: types %d; small types with sign changes %s; centred %s; min |D|/p^4 = %.1e %s  [expected %s] %s" % (
            e, p, q, 1 / (1 + e), 1 / (1 - e), T, tested, [(0,) + m for m, _ in sm][:6], len(out["centred"]), *small, want, g), flush=True)
    return ok


if __name__ == "__main__":
    r = run(); r &= run_foliation(); print("PASS" if r else "FAIL"); sys.exit(0 if r else 1)

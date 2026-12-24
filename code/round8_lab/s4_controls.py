"""Controls of the conformal map (s4_lib.Zipper) and of the exact polygon tools.  To be run before s4_levels.py and s4_spectrum.py.

Positive: unit disc (Phi = rotation), ellipse (Phi^{-1} = theta_1/theta_4 (arcsin(z/c)/pi), nome ((A-B)/(A+B))^2; Szego), rectangle 1 x 12
(Phi^{-1} by the Jacobi function sn; crowding e^{-12 pi}); the certified error eta against a computation with more digits; winding numbers of
polygons with known answer; agreement with round7_lab.
Negative (each must fail): the ellipse formula with a wrong axis; one changed parameter c_k; too few bits; a figure eight; a curve with a loop.
Method: Arb.  Known formulas are evaluated with 200 bits.  The discretisation errors printed here are measured, not certified.
usage: s4_controls.py          time: 20 s"""
from s4_lib import *


def circle(n, A=1.0, B=1.0): return [ipt(complex(A * math.cos(2 * math.pi * k / n), B * math.sin(2 * math.pi * k / n))) for k in range(n)]


def theta(z, tau): return z.modular_theta(z, tau) if False else acb.modular_theta(z, tau)


def ellipse_inverse(z, A, B):
    """Phi^{-1} for the ellipse x^2/A^2 + y^2/B^2 < 1."""
    q = ((A - B) / (A + B)) ** 2; tau = acb(0, -arb(q).log() / arb.pi()); t = theta((acb(z) / arb(A * A - B * B).sqrt()).asin() / arb.pi(), tau); return t[0] / t[3]


def rect_H(z, a):
    """Rectangle (-1/2,1/2) x (0,a) -> H, a multiple of sn."""
    t = theta(acb(z), acb(0, 2 * arb(a))); return t[0] / t[3]


def depth_formula(w, w0): return 4 * w.imag * w0.imag / abs2(w - w0.conjugate())


def errors(Z, exact, points):
    """max |zeta - e^{i alpha} exact(z)| (alpha from the first point) and the largest relative error of 1 - |zeta|^2."""
    r = []
    for z in points:
        ze, d, res, eta = Z.inverse(acb(z.real, z.imag)); e = exact(z); r.append((cx(ze), fl(d), cx(e), 1 - fl(abs2(e))))
    u = r[0][0] / r[0][2]; u /= abs(u); return max(abs(a - u * c) for a, b, c, d in r), max(abs(b / d - 1) for a, b, c, d in r)


def main():
    t0 = time.time(); print("Conformal map")
    with prec(200):
        pts = [.3 + .1j, -.5 + .2j, .1 - .8j, .7j, -.95 + 0j, .6 - .6j]
        e = [errors(Zipper(circle(n), bits=300), lambda z: acb(z.real, z.imag), pts) for n in (50, 100, 200)]
        check(e[2][0] < 1e-6 and e[0][0] > 4 * e[2][0], "disc: error of Phi^{-1} with 50, 100, 200 points: %s" % "  ".join("%.1e" % x[0] for x in e))
        A, B = 2.0, 1.2; f = lambda z: ellipse_inverse(acb(z.real, z.imag), A, B); pts = [z * 1.15 for z in pts] + [1.9 + .1j, -1.2 + .85j]
        bd = max(abs(abs(cx(f(complex(A * math.cos(t), B * math.sin(t))))) - 1) for t in (.3, 1.1, 2.9, 4.4))
        ZE = [Zipper(circle(n, A, B), bits=300) for n in (100, 200, 400)]; e = [errors(Z, f, pts) for Z in ZE]
        check(bd < 1e-12 and e[2][0] < 2e-6 and e[2][1] < 1e-4 and e[0][0] > 4 * e[2][0], "ellipse 2:1.2 against the theta formula, 100, 200, 400 points: %s; relative error of 1-|zeta|^2: %.1e" % ("  ".join("%.1e" % x[0] for x in e), e[2][1]))
        bad = errors(ZE[2], lambda z: ellipse_inverse(acb(z.real, z.imag), A, 1.25), pts); check(bad[0] > 1e-3, "negative control: the formula for the axis 1.25 does not fit: error %.1e" % bad[0])
        T = ZE[2].angles(); mono = all(T[i] < T[i + 1] for i in range(len(T) - 1)) and T[0] > 0 and T[-1] < 1
        tip = max(float(abs(z - ZE[2].pt(ZE[2].pts[k])).upper()) + ZE[2].error(z, e) for k in range(2, 400) for z, e in [ZE[2].tip(k)]); check(mono and tip < 1e-20, "ellipse: prevertices increase; the curve passes within %.0e of all data points (certified)" % tip)
        # rectangle: crowding
        a = 12; step = [48, 24]; ee = []
        for m in step[::-1]:
            hz = 1 / m; side = lambda p, q: [p + (q - p) * k / round(abs(q - p) / hz) for k in range(round(abs(q - p) / hz))]
            P = side(-.5 + 0j, .5 + 0j) + side(.5 + 0j, .5 + a * 1j) + side(.5 + a * 1j, -.5 + a * 1j) + side(-.5 + a * 1j, -.5 + 0j)
            P = P[m - 1:] + P[:m - 1]; Z = Zipper([ipt(z / 4) for z in P], base=ipt(.5j / 4), bits=500)
            w0 = rect_H(acb(0, .5), a); rel = []
            for y in (1, 3, 6, 9, 11, 11.75):
                d = Z.inverse(acb(0, arb(y) / 4))[1]; d0 = depth_formula(rect_H(acb(0, y), a), w0); rel.append((ln(d), ln(d0)))
            ee.append(rel)
        err = [max(abs(x - y) for x, y in r) for r in ee]; sl = (ee[1][3][0] - ee[1][1][0]) / 6 / math.pi
        check(err[1] < .02 and err[1] < .7 * err[0] and abs(sl + 1) < 2e-3, "rectangle 1 x 12 against sn: largest error of log(1-|zeta|^2) with 24 and 48 points per unit: %.1e, %.1e (values down to e^%.1f); slope per width/pi: %.5f" % (err[0], err[1], ee[1][-1][0], sl))
        # one changed parameter
        Z = ZE[0]; keep = Z.F[40]; c = keep[1] * arb(1.01); Z.F[40] = (keep[0], c.mid(), c.mid() ** 2)
        off = max(abs(cx(Z.tip(k)[0] - Z.pt(Z.pts[k]))) for k in range(2, 100)); Z.F[40] = keep; good = max(abs(cx(Z.tip(k)[0] - Z.pt(Z.pts[k]))) for k in range(2, 100))
        check(off > 1e-6 > good, "negative control: one parameter c_k changed by 1%%: the curve misses data points by %.1e (before: %.0e)" % (off, good))
    # certified error against more digits
    Z = Zipper(ZE[2].pts, bits=400); worst = 0; ok = True; sizes = []
    for k in range(12):
        t, d = (arb(2 * k + 1) / 25).mid(), arb(2) ** (-3 * k - 1); Z.hint = 60 + 3 * k; z, eta = Z.polar(t, d, tol=1e-3); Z.hint = 380; y, e2 = Z.polar(t, d)
        err = abs(cx(z - y)); b = Z.error(z, eta); ok &= err <= b + 1e-15; sizes.append((err, b))
    check(ok, "certified error: 12 values with about 60 to 100 bits differ from 380-bit values by less than the bound (bounds %.0e to %.0e)" % (min(e for _, e in sizes), max(e for _, e in sizes)))
    P, _ = standard(T=(.5, .5, .5), ds=1.).data(); lowbits = True
    try: T = Zipper(P, bits=120).angles(); lowbits = all(T[i] < T[i + 1] for i in range(len(T) - 1))
    except (ArithmeticError, ZeroDivisionError): lowbits = False
    T = Zipper(P, bits=500).angles(); check(not lowbits and all(T[i] < T[i + 1] for i in range(len(T) - 1)), "negative control: a small labyrinth needs more than 120 bits (prevertices not monotone); with 500 bits they are, smallest distance 1e%d" % (min(ln(T[i + 1] - T[i]) for i in range(len(T) - 1)) / math.log(10)))

    print("Polygon tools (exact)")
    sp = [ipt(complex(.1 + .01 * k / 12, 0) * cmath.exp(2j * math.pi * k / 12)) for k in range(61)]          # five turns, closed by a chord: not simple
    w, on = winding(sp, [(0, 0), ipt(.5 + 0j), sp[7]]); check(list(w[:2]) == [5, 0] and list(on) == [False, False, True] and crossings(sp) > 0, "five turns of a spiral and a chord: winding number 5 about 0, 0 far away, a vertex is recognised as on the curve; not simple")
    sq = [(0, 0), (4, 0), (4, 4), (0, 4)]; eight = [(0, 0), (4, 4), (4, 0), (0, 4)]; back = [(0, 0), (6, 0), (3, 0), (3, 5)]
    check(crossings(sq) == 0 and crossings(eight) == 1 and crossings(back) > 0 and winding(sq, [(1, 1)])[0][0] == 1 and winding(sq[::-1], [(1, 1)])[0][0] == -1, "square simple, figure eight not, folded edge not; orientation of the winding number")
    from controls import winding as wold, pinching, finder, Poly
    Q = pinching(); rng = np.random.default_rng(1); X = rng.integers(-3 * 10 ** 6, 3 * 10 ** 6, (300, 2)); w, _ = winding(Q, X)
    check(all(int(a) == wold(Q, tuple(map(int, x))) for a, x in zip(w, X)) and crossings(Q) == 0 and finder(Q)["simple"] and area2(Q) == Poly(Q).area2, "same winding numbers, area and simplicity as round7_lab for the 42-gon (300 points)")
    print("time %.0f s" % (time.time() - t0)); finish()


if __name__ == "__main__": main()

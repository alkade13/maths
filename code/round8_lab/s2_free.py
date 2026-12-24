"""s2_free: certified absence of inscribed squares of every size on two interleaved constant-speed arms (see s2_lib.py).

python3 s2_free.py range N s0 l1 l2     no square for ALL lam = wN/R in [l1, l2] (Arb, 128 bits); return code 0 iff certified
python3 s2_free.py map N s0 l1 l2       the complement of the windows with squares: every gap between the (floating point) windows is
                                        certified up to a margin of 1e-5 + 5 % of the neighbouring window, and one certified square per window
python3 s2_free.py large                single values of lam for many turns: N = 16, 24 (s0 = 1/2)     ~100 s
python3 s2_free.py controls             controls only: the exclusion must refuse at certified squares; one-arm comparison with round 7
Time: range N = 8: 20-60 s, map: 40-110 s, N = 12: 60-120 s for [0.05, threshold]."""
import sys, time
from s2_lib import *
import s2_squares as X


def own_controls():
    ok = controls()
    # the exclusion refuses rings with a certified square, at the right level vector
    for N, s0 in ((8, "1/2"), (4, "1/3"), (4, "1/4")):
        a, b, kind, e, S, lam, z = X.first(N, s0)[0]; f = Rings(Q(lam) / N ** 2, Q(lam) / N ** 2, N, s0, minwidth=1e-6); r = f.run()
        hit = any(t[0][0] == kind and tuple(Fr(x) for x in t[0][1:]) == e for t in f.left)
        c = not r and hit and z is not None; ok &= c
        print("control: N = %d, s0 = %s, lam = %s: certified square, exclusion refuses exactly there: %s (unresolved %s)" % (N, s0, lam[:12], c, f.left[:2]), flush=True)
    # one arm (s0 = 0) against round 7: free at 1.98, squares at 2
    f = Rings(Q("1.98") / 64, Q("1.98") / 64, 8, 0); g = Rings(Q(2) / 64, Q(2) / 64, 8, 0); c = f.run() and not g.run()
    print("control: one arm, N = 8: free at lam = 1.98, refused at lam = 2 (round 7):", c, flush=True); return ok and c


def mode_map(N, s0, l1, l2):
    N, l1, l2 = int(N), float(l1), float(l2); ws = []
    for a, b, kind, e, S in windows(N, s0, l2 * 1.02, l1 * .98):
        w = X.exact_window(kind, e, N, s0, a, b)
        if w and w[1] > l1 and w[0] < l2: ws.append((*w, kind, e))
    ws.sort(); ok = True; x = l1; tot = 0; un = []
    for a, b, kind, e in ws:
        if un and a <= un[-1][1]: un[-1] = (un[-1][0], max(un[-1][1], b), un[-1][2] + [(kind, e)])
        else: un.append((a, b, [(kind, e)]))
    for a, b, c in un + [(l2, None, None)]:
        m = 1e-5 + .05 * (b - a if b else 0); hi = a - m if c else l2
        if hi > x:
            r, bad = free_range(N, s0, "%.9f" % x, "%.9f" % hi, minwidth=2e-6); ok &= r; tot += hi - x if r else 0
        if c is None: break
        z = None
        for kind, e in c:
            if z is None: z = X.certified_in(kind, e, N, s0, "%.15f" % ((a + b) / 2))
        print("   window [%.9f, %.9f] %s: certified square at the midpoint: %s" % (a, b, [(k, X.fmt(e)) for k, e in c][:2], z and [round(t, 5) for t in z[0]]), flush=True); ok &= z is not None
        x = b + m
    print("N = %d, s0 = %s, [%s, %s]: %d windows with squares; certified free length %.6f of %.6f" % (N, s0, l1, l2, len(un), tot, l2 - l1)); return ok


def mode_large():
    ok = True
    for N, ls in ((16, ("0.1", "1", "1.85")), (24, ("0.1", "1", "1.9"))):
        v = level_vectors(N, "1/2")
        for l in ls:
            t = time.time(); f = Rings(Q(l) / N ** 2, Q(l) / N ** 2, N, "1/2", vectors=v); r = f.run(); ok &= r
            print("N = %d, s0 = 1/2, lam = %s (w/R = %.5f): NO square of any size: %s; (*) excludes %d of %d level vectors, boxes %d, %.0f s"
                  % (N, l, float(Q(l)) / N, r, f.quick, len(v), f.boxes, time.time() - t), flush=True)
    return ok


if __name__ == "__main__":
    a = sys.argv[1:] or ["controls"]; ok = own_controls()
    if a[0] == "range": ok = free_range(int(a[1]), a[2], a[3], a[4])[0] and ok
    elif a[0] == "map": ok = mode_map(*a[1:5]) and ok
    elif a[0] == "large": ok = mode_large() and ok
    finish(ok)

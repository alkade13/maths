"""Exact certificates for square sinks.

For Gaussian rationals mu, om the polygonal germ with vertices mu^k (incoming arm) and om mu^k (outgoing arm), k in Z, is
invariant under z -> mu z.  In exact rational arithmetic this script decides whether the germ is simple, lists all inscribed
squares modulo mu, and computes the local index W (germ.py).  A germ with no square and W odd is a square sink.
Second table: index W_r of the first sink for rectangles a, b, b + r i(b-a), a + r i(b-a), a before b, and for r near 1 the
number of inscribed rectangles with side ratio r or 1/r modulo mu.

    python3 sinks.py        -> data/sinks.json
"""
import json, os, sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from germ import Germ, NotCertified, cm, index_W, rectangles

GERMS = [(("15/17", "5/17"), ("-4/5", "3/5")), (("14/15", "1/5"), ("-4/5", "3/5")), (("15/17", "5/17"), ("-4/5", "-3/5")),
         (("15/17", "5/17"), ("-1", "0")), (("1/2", "1/4"), ("-4/5", "3/5"))]
RATIOS = [F(k, 20) for k in range(6, 41)]
LISTED = [F(4, 5), F(17, 20), F(9, 10), F(19, 20), F(97, 100), F(103, 100), F(21, 20), F(11, 10), F(23, 20), F(6, 5)]


def W(g):
    """W does not depend on the path; try other end points if the first path passes too close to a corner or the core."""
    for s0, t0 in ((F(1, 3), F(1, 3)), (F(1, 7), F(2, 5)), (F(3, 5), F(1, 9)), (F(5, 6), F(4, 7)), (F(2, 9), F(8, 9)), (F(5, 11), F(1, 5))):
        try: return index_W(g, s0, t0, depth=32)
        except NotCertified as e: err = e
    raise err


def distinct(g):
    """Number of rectangles modulo multiplication by powers of mu (each is found several times)."""
    keys = set()
    for q in rectangles(g):
        k = min(v[0][1] for v in q); m = g.pw(-k)
        keys.add(frozenset((round(float(z[0]), 9), round(float(z[1]), 9)) for z in (cm(v[1], m) for v in q)))
    return len(keys)


def job(x):
    (mu, om), r, count = x
    g = Germ(mu, om, F(r))
    d = dict(mu=mu, omega=om, ratio=str(r), a=round(g.a, 4), psi=round(g.psi, 4))
    for key, f in (("simple", g.simple), ("W", lambda: W(g)), ("rectangles_mod_mu", lambda: distinct(g) if count else None)):
        try: d[key] = f()
        except NotCertified as e: d[key] = "undecided: %s" % e
    return d


if __name__ == "__main__":
    jobs = [(g, 1, True) for g in GERMS] + [(GERMS[0], r, False) for r in RATIOS] + [(GERMS[0], r, True) for r in LISTED]
    with ProcessPoolExecutor(4) as ex: R = list(ex.map(job, jobs))
    for d in R: print(d, flush=True)
    n = len(GERMS)
    s = [d for d in R[:n]]
    ok = all(d["simple"] is True and d["rectangles_mod_mu"] == 0 for d in s) and [d["W"] for d in s] == [1, 1, -1, 0, 0]
    json.dump(dict(germs=R[:n], ratios=R[n:]), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "sinks.json"), "w"), indent=1)
    print("PASS" if ok else "FAIL"); sys.exit(not ok)

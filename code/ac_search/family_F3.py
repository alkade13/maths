#!/usr/bin/env python3
"""Parametric certificate generator for

   MS(n, x^-1 y x y^-n) = <x,y | x^-1 y^n x y^-(n+1), x^-2 y x y^-n>  ~AC  AK(n),   n >= 3.

Found by the MS sweep (n = 3, 4) and confirmed by direct search (n = 5).  The engine paths
for n = 3, 4, 5 (6n canonical steps) pass through MS(n, w_2) exactly after 3n - 3 steps,
where w_2 = y^-2 x^-1 y x y; from there they coincide with family_msB.py.  This script
writes the 3n - 3 step prefix for general n as canonical states, expands it to elementary
moves with emit_cert.bridge (independent orbit keys), lands exactly on the initial
presentation of family_msB, and appends the 12n + 28 moves of that template.

  family_F3.py N [OUT.json]
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from emit_cert import apply, bridge, match_exact  # noqa: E402
import family_msB  # noqa: E402


def P(c, k):
    return c * k


def prefix_states(n):
    A = "x" + P("y", n + 1) + "X" + P("Y", n)            # first relator, canonical form
    B = "xyX" + P("Y", n) + "Xy"
    s = [("xx" + P("y", n) + "XY", A), ("xx" + P("y", n) + "XY", B), ("xxYXYXy", B),
         ("xyXyX" + P("Y", n - 1), B), ("xyXyX" + P("Y", n - 1), A)]
    for j in range(1, n - 1):
        s.append(("x" + P("y", n) + "XYx" + P("Y", j), A))
        s.append(("xyX" + P("Y", n - j) + "Xy", A))
        if j < n - 2:
            s.append(("xyX" + P("y", j + 1) + "X" + P("Y", n - 1), A))
    return s


def prefix_bridge(n):
    """Prefix moves obtained by bridging the canonical prefix path (slow; reference)."""
    init = ["X" + P("y", n) + "x" + P("Y", n + 1), "XXyx" + P("Y", n)]
    cur, mv = bridge(prefix_states(n), init, False)
    return mv + match_exact(list(cur), family_msB.cert(n)["initial"])


def prefix_moves(n):
    """The same prefix as an explicit uniform template: 16n - 22 moves (n >= 4)."""
    m = [["AC1", 1], ["AC2", 0, 1, "R"], ["AC1", 1], ["AC3", 0, "x"], ["AC2", 1, 0, "R"],
         ["AC3", 1, "x"], ["AC2", 1, 0, "R"], ["AC3", 1, "XYx"], ["AC3", 0, P("Y", n)],
         ["AC1", 1], ["AC2", 0, 1, "R"], ["AC1", 1], ["AC3", 0, "xyX"]]
    for j in range(1, n - 1):
        m += [["AC3", 1, "X"], ["AC3", 0, "YXy"], ["AC2", 1, 0, "R"], ["AC3", 1, P("Y", n - 1) + "xy"],
              ["AC3", 1, "X"], ["AC3", 0, P("y", n - j) + "x" + P("Y", n)],
              ["AC1", 0], ["AC2", 1, 0, "R"], ["AC1", 0], ["AC3", 1, P("Y", n) + "X" + P("y", j)]]
        if j < n - 2:
            m += [["AC3", 1, "x"]] + ([["AC3", 0, P("y", j - 1)]] if j > 1 else []) + \
                 [["AC1", 0], ["AC2", 1, 0, "R"], ["AC1", 0], ["AC3", 1, P("Y", n - j) + "Xy"]]
    m += [["AC1", 0], ["AC3", 0, "X" + P("y", n - 2)], ["AC1", 1], ["AC3", 1, "Xyx"]]
    return m


def moves_for(n):
    assert n >= 3
    init = ["X" + P("y", n) + "x" + P("Y", n + 1), "XXyx" + P("Y", n)]
    mv = prefix_moves(n)
    assert apply(init, mv) == family_msB.cert(n)["initial"]
    return init, mv + family_msB.moves_for(n)


def cert(n):
    init, mv = moves_for(n)
    return {"kind": "moves", "name": "MS(%d, x^-1 y x y^-%d) ~AC AK(%d)" % (n, n, n),
            "generators": "xy", "initial": init,
            "target": ["xyxYXY", P("x", n) + P("Y", n + 1)],
            "target_match": "exact", "claimed_class": "AC", "moves": mv}


if __name__ == "__main__":
    n = int(sys.argv[1])
    c = cert(n)
    out = open(sys.argv[2], "w") if len(sys.argv) > 2 else sys.stdout
    json.dump(c, out)

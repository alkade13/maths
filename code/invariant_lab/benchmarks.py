"""Benchmark rank-2 presentations (words over x,y; X,Y inverses).

`trivial_group=True` entries present the trivial group; a few non-trivial controls are
included to check that the invariant harness can separate *anything at all*.
"""


def AK(n):
    return ("AK(%d)" % n, ["xyxYXY", "x" * n + "Y" * (n + 1)], True)


def MS(n, w, label=None):
    return (label or "MS(%d,%s)" % (n, w), ["X" + "y" * n + "x" + "Y" * (n + 1), reduce("X" + w)], True)


def reduce(w):
    out = []
    for c in w:
        if out and out[-1] == c.swapcase():
            out.pop()
        else:
            out.append(c)
    return "".join(out)


BENCHMARKS = [
    ("trivial", ["x", "y"], True),
    AK(2), AK(3), AK(4), AK(5),
    # the six length-14 Miller-Schupp hard cases (Shehper et al. 2024, Carreras 2026)
    MS(2, "XXYxxy", "P1=MS(2,x^-2y^-1x^2y)"),
    MS(2, "XXYxxY", "P2=MS(2,x^-2y^-1x^2y^-1)"),
    MS(3, "yxxy", "P3=MS(3,yx^2y)"),
    MS(3, "YxxY", "P4=MS(3,y^-1x^2y^-1)"),
    MS(2, "yxxyXX", "P5=MS(2,yx^2yx^-2)"),
    MS(2, "yxxYXX", "P6=MS(2,yx^2y^-1x^-2)"),
    MS(4, "YxxY"), MS(5, "YxxY"),
    MS(3, "YXyxy", "MS(3,w1)~AK(3)"),
    # non-trivial controls
    ("SL(2,5)=<x,y|(xy)^2=x^3=y^5>", ["xyxyXXX", "xxxYYYYY"], False),
    ("Z/2 x Z/3", ["xx", "yyy"], False),
    ("<x,y|x^5,y> = Z/5", ["xxxxx", "y"], False),
]

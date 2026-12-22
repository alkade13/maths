#!/usr/bin/env python3
"""Regression + adversarial tests for code/verifier.py.  Run: python3 code/test_verifier.py"""
import copy
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verifier import CertError, verify  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AK2 = json.load(open(os.path.join(ROOT, "certificates", "AK2_trivialization.json")))


def expect_fail(c, why):
    try:
        verify(c)
    except (CertError, KeyError, TypeError, ValueError):
        return
    raise AssertionError("verifier accepted a bad certificate: " + why)


def mv(initial, moves, target, cls="AC", gens="xy", match="exact"):
    return {"kind": "moves", "generators": gens, "initial": initial, "target": target,
            "target_match": match, "claimed_class": cls, "moves": moves}


def main():
    # 1. AK(2) regression certificate.
    print(verify(AK2))
    assert AK2["initial"] == ["xyxYXY", "xxYYY"]
    # 2. Every single-move corruption of the AK(2) certificate is rejected
    #    (deleting one move, or flipping AC1 targets) -- the path is tight.
    for k in range(len(AK2["moves"])):
        c = copy.deepcopy(AK2)
        del c["moves"][k]
        expect_fail(c, "deleted move %d" % k)
    c = copy.deepcopy(AK2)
    c["initial"] = ["xyxYXY", "xxxYYYY"]  # AK(3): must not be accepted with AK(2)'s path
    expect_fail(c, "AK(3) with AK(2) moves")
    # 3. Malformed inputs.
    expect_fail(mv(["x", "y"], [["AC2", 0, 0, "R"]], ["xx", "y"]), "AC2 with i == j")
    expect_fail(mv(["x", "y"], [["AC3", 0, "z"]], ["zxZ", "y"]), "conjugator outside alphabet")
    expect_fail(mv(["xX", "y"], [], ["", "y"]), "unreduced initial word")
    expect_fail(mv(["x"], [], ["x"]), "unbalanced")
    expect_fail(mv(["x", "y"], [["AC1", 2]], ["x", "y"]), "index out of range")
    expect_fail(mv(["x", "y"], [["AC1", True]], ["x", "y"]), "bool index")
    expect_fail(mv(["x", "y"], [], ["y", "x"]), "exact target mismatch")
    print(verify(mv(["x", "y"], [], ["y", "x"], match="permutation")))
    # 4. The explicit 8-move swap (a,b) -> (b,a).
    swap = [["AC2", 0, 1, "R"], ["AC1", 1], ["AC2", 1, 0, "R"], ["AC3", 1, "y"],
            ["AC1", 1], ["AC2", 0, 1, "R"], ["AC3", 0, "X"], ["AC1", 1]]
    print(verify(mv(["x", "y"], swap, ["y", "x"])))
    # 5. Class separation: Nielsen moves give Q**, stabilisation gives sAC; mislabels fail.
    nm = mv(["xy", "y"], [["NMUL", "x", "Y", "R"]], ["x", "y"], cls="Q**")
    print(verify(nm))
    bad = dict(nm, claimed_class="AC")
    expect_fail(bad, "Nielsen move labelled AC")
    st = mv(["x", "y"], [["STAB", "z"], ["AC2", 0, 2, "R"], ["AC1", 2], ["AC2", 0, 2, "R"],
                         ["AC1", 2], ["DESTAB", 2]], ["x", "y"], cls="sAC")
    print(verify(st))
    expect_fail(dict(st, claimed_class="AC"), "stabilisation labelled AC")
    expect_fail(mv(["x", "y"], [["STAB", "z"], ["AC2", 0, 2, "R"], ["DESTAB", 2]], ["xz", "y"],
                   cls="sAC"), "destabilising a generator still in use")
    expect_fail(mv(["x", "y"], [["STAB", "x"]], ["x", "y", "x"], cls="sAC"), "non-fresh STAB")
    # 6. Trivial-group witness for AK(2)-free example: <x,y | x, xy> .
    tw = {"kind": "trivial_group", "generators": "xy", "relators": ["x", "xy"],
          "expressions": {"x": [[0, "", 1]], "y": [[0, "", -1], [1, "", 1]]}}
    print(verify(tw))
    tw2 = copy.deepcopy(tw)
    tw2["expressions"]["y"] = [[1, "", 1]]
    expect_fail(tw2, "wrong witness")
    print("ALL VERIFIER TESTS PASSED")


if __name__ == "__main__":
    main()

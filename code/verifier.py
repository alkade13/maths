#!/usr/bin/env python3
"""Minimal independent verifier for Andrews-Curtis move certificates (stdlib only).

Words are strings over generator letters; lowercase = generator, UPPERCASE = inverse.
Every word is freely reduced after every move. Relator indices are 0-based.

Certificate (kind "moves"):
  {"kind": "moves", "generators": "xy", "initial": [...], "target": [...],
   "target_match": "exact" | "permutation", "claimed_class": "AC" | "Q**" | "sAC" | "sQ**",
   "moves": [...], "states": optional list of states after each move (cross-checked)}
 Moves:
  ["AC1", i]            r_i <- r_i^-1
  ["AC2", i, j, "R"]    r_i <- r_i r_j      (i != j);  "L": r_i <- r_j r_i
  ["AC3", i, g]         r_i <- g r_i g^-1   (g any word over the current generators)
  ["STAB", z]           new generator z, new relator z                       (AC4, sAC only)
  ["DESTAB", k]         relator k is a single generator letter g, absent from all
                        other relators: delete g and relator k               (AC4, sAC only)
  ["NINV", a]           Nielsen: substitute a -> a^-1 in all relators       (Q** only)
  ["NMUL", a, b, s]     Nielsen: a -> a b (s="R") or a -> b a (s="L"), b a letter of a
                        different generator, either case                     (Q** only)
Triviality witness (kind "trivial_group"):
  {"kind": "trivial_group", "generators": "xy", "relators": [...],
   "expressions": {"x": [[k, g, e], ...], ...}}  asserting x == prod g r_k^e g^-1 in F,
  which proves every generator lies in the normal closure, i.e. the group is trivial.
Usage: verifier.py CERT.json [CERT2.json ...]   (exit status 0 iff all pass)
"""
import json
import sys


class CertError(Exception):
    pass


def inv(w):
    return w[::-1].swapcase()


def reduce(w):
    out = []
    for c in w:
        if out and out[-1] == c.swapcase():
            out.pop()
        else:
            out.append(c)
    return "".join(out)


def check_word(w, gens):
    if not isinstance(w, str) or any(c.lower() not in gens or not c.isalpha() for c in w):
        raise CertError("illegal word %r over generators %r" % (w, gens))
    return reduce(w)


def check_index(i, rels):
    if not isinstance(i, int) or isinstance(i, bool) or not 0 <= i < len(rels):
        raise CertError("bad relator index %r" % (i,))
    return i


def substitute(w, a, image):
    """Apply the endomorphism a -> image (other generators fixed) to word w."""
    return reduce("".join(image if c == a else inv(image) if c == a.upper() else c for c in w))


def apply_move(m, gens, rels, used):
    op = m[0] if isinstance(m, list) and m else None
    if op == "AC1" and len(m) == 2:
        i = check_index(m[1], rels)
        rels[i] = inv(rels[i])
    elif op == "AC2" and len(m) == 4:
        i, j = check_index(m[1], rels), check_index(m[2], rels)
        if i == j or m[3] not in ("L", "R"):
            raise CertError("AC2 needs i != j and side L/R: %r" % (m,))
        rels[i] = reduce(rels[i] + rels[j] if m[3] == "R" else rels[j] + rels[i])
    elif op == "AC3" and len(m) == 3:
        i, g = check_index(m[1], rels), check_word(m[2], gens)
        rels[i] = reduce(g + rels[i] + inv(g))
    elif op == "STAB" and len(m) == 2:
        z = m[1]
        if not (isinstance(z, str) and len(z) == 1 and z.isalpha() and z.islower() and z not in gens):
            raise CertError("STAB needs a fresh lowercase letter: %r" % (m,))
        gens += z
        rels.append(z)
        used.add("AC4")
    elif op == "DESTAB" and len(m) == 2:
        k = check_index(m[1], rels)
        g = rels[k]
        if len(g) != 1 or not g.islower():
            raise CertError("DESTAB relator must be a single generator letter: %r" % (g,))
        if any(g in r.lower() for t, r in enumerate(rels) if t != k):
            raise CertError("DESTAB generator %r still occurs in another relator" % g)
        del rels[k]
        gens = gens.replace(g, "")
        used.add("AC4")
    elif op == "NINV" and len(m) == 2 and isinstance(m[1], str) and m[1] in gens and len(m[1]) == 1:
        rels[:] = [substitute(r, m[1], m[1].upper()) for r in rels]
        used.add("NIELSEN")
    elif op == "NMUL" and len(m) == 4 and isinstance(m[1], str) and m[1] in gens and len(m[1]) == 1:
        a, b, s = m[1], m[2], m[3]
        if not (isinstance(b, str) and len(b) == 1 and b.lower() in gens and b.lower() != a and s in ("L", "R")):
            raise CertError("bad NMUL %r" % (m,))
        rels[:] = [substitute(r, a, a + b if s == "R" else b + a) for r in rels]
        used.add("NIELSEN")
    else:
        raise CertError("unknown or malformed move %r" % (m,))
    return gens


def move_class(used):
    return {frozenset(): "AC", frozenset({"NIELSEN"}): "Q**", frozenset({"AC4"}): "sAC"}.get(
        frozenset(used), "sQ**")


def verify_moves(c):
    gens = c["generators"]
    if not (isinstance(gens, str) and gens.isalpha() and gens.islower() and len(set(gens)) == len(gens)):
        raise CertError("bad generator string")
    rels = [check_word(w, gens) for w in c["initial"]]
    if len(rels) != len(gens):
        raise CertError("initial presentation is not balanced")
    if [reduce(w) for w in c["initial"]] != list(c["initial"]):
        raise CertError("initial relators must be given freely reduced")
    states, used, lengths = c.get("states"), set(), [sum(map(len, rels))]
    if states is not None and len(states) != len(c["moves"]):
        raise CertError("states list length mismatch")
    for step, m in enumerate(c["moves"]):
        try:
            gens = apply_move(m, gens, rels, used)
        except CertError as e:
            raise CertError("move %d: %s" % (step, e))
        if len(rels) != len(gens):
            raise CertError("move %d: presentation unbalanced" % step)
        if states is not None and list(states[step]) != rels:
            raise CertError("move %d: state mismatch %r != %r" % (step, rels, states[step]))
        lengths.append(sum(map(len, rels)))
    target = [check_word(w, gens) for w in c["target"]]
    mode = c.get("target_match", "exact")
    if mode == "exact":
        ok = rels == target
    elif mode == "permutation":
        ok = sorted(rels) == sorted(target)
    else:
        raise CertError("bad target_match")
    if not ok:
        raise CertError("final state %r does not match target %r (%s)" % (rels, target, mode))
    cls = move_class(used)
    if c.get("claimed_class") != cls:
        raise CertError("claimed class %r but moves used give %r" % (c.get("claimed_class"), cls))
    return "%s certificate OK: %d moves, final generators %r, peak total length %d" % (
        cls, len(c["moves"]), gens, max(lengths))


def verify_trivial_group(c):
    gens = c["generators"]
    rels = [check_word(w, gens) for w in c["relators"]]
    if sorted(c["expressions"]) != sorted(gens):
        raise CertError("need one expression per generator")
    for x, terms in c["expressions"].items():
        acc = ""
        for k, g, e in terms:
            if e not in (1, -1):
                raise CertError("exponent must be +-1")
            r = rels[check_index(k, rels)]
            g = check_word(g, gens)
            acc = reduce(acc + g + (r if e == 1 else inv(r)) + inv(g))
        if acc != x:
            raise CertError("expression for %r reduces to %r" % (x, acc))
    return "trivial-group witness OK: %d generators in normal closure of %d relators" % (
        len(gens), len(rels))


def verify(c):
    kind = c.get("kind")
    if kind == "moves":
        return verify_moves(c)
    if kind == "trivial_group":
        return verify_trivial_group(c)
    raise CertError("unknown certificate kind %r" % (kind,))


def main(paths):
    bad = 0
    for p in paths:
        try:
            with open(p) as f:
                print("PASS %s: %s" % (p, verify(json.load(f))))
        except (CertError, KeyError, TypeError, ValueError) as e:
            bad += 1
            print("FAIL %s: %s: %s" % (p, type(e).__name__, e))
    return 1 if bad or not paths else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

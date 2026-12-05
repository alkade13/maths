# Erdős Problem #757: (4,5)-sets and Sidon subsets (working notes, Dec 2026)

**Problem.** A finite set A ⊂ ℝ is a *(4,5)-set* if every 4 of its points span at least 5 distinct distances.
Find the largest c such that every finite (4,5)-set A contains a Sidon subset of size ≥ c|A|.

**Bounds as given in the handoff:** 9/17 ≤ c ≤ 5/9. The lower bound is attributed to Ma–Tang (arXiv:2602.23282, via a Henning–Yeo
transversal bound). The upper bound is attributed to an Oct 2026 reader submission (self-similar chain built from the
11-point set O). *I could not fetch erdosproblems.com or arXiv from this environment, so the literature attributions and
the exact hypotheses of the Henning–Yeo bound are **unverified** here.* Everything below was checked computationally in this repo.

## 1. Basic reductions (checked)

All distance coincidences inside a 4-set a<b<c<d are equalities of differences. Two differences that share a point give
a 3-AP. Two differences on disjoint pairs give an additive quadruple a+d=b+c, and a quadruple always produces *two*
coincidences. Hence:

* A is a (4,5)-set ⇔ the points are distinct, **all pair sums x_i+x_j (i<j) are distinct**, and the 3-AP hypergraph H(A) is
  **linear** (no two 3-APs share 2 points). (`verify45.is45_fast`; cross-checked against brute force.)
* In a (4,5)-set, Sidon ⇔ 3-AP-free. So the largest Sidon subset size is α(H(A)), the independence number of H(A).
* Midpoints of 3-APs are pairwise distinct, and min A and max A are never midpoints. So e(H[S]) ≤ |S|−2 for every S ⊆ A
  (*hereditary sparsity*).
* Every combinatorial type is generically realizable or not at all. Consider the solution space of the equations
  2x_b = x_a + x_c; a generic point of it satisfies exactly the implied relations. This turns realizability into exact
  linear algebra. Mod-p arithmetic gives **rigorous positive certificates**: a nonzero determinant mod p means every
  rational coincidence would also show up mod p.

## 2. The 5/9 construction (verified exactly)

O = {0,49,75,83,98,101,117,119,121,159,269}, φ(x) = 101 + 18x/269, S_K = ⋃_{j<K} φ^j(O).

* O is a (4,5)-set with exactly the 9 listed 3-APs, and α(O) = 7. This was confirmed by brute force over subsets in
  `independent_check.py`.
* S_2, S_3, S_4 (20, 29, 38 points) are (4,5)-sets with α = 12, 17, 22, so α(S_K) = 5K+2. The mod-p check holds up to K=12,
  in both orientations of φ.
* The transfer matrix is M[s,t] = 5 − [s≠00] + [t≠00], exactly as in the handoff. Its max cycle mean is 5 per 9 points,
  so α/n → 5/9.

## 3. New findings in this session

### 3a. Pure hypergraph properties cannot prove c ≥ 5/9

An abstract periodic search over linear, hereditarily (|S|−2)-sparse 3-graphs found a 2-point-glued periodic structure
with independence ratio **6/11 < 5/9**. Its period is 11 vertices, and sparsity and linearity were verified on
truncations of 3–6 periods:

```
0:^5,.9 1:.5,.4 2:.6,.0 3:.0,^1 4:.8,.3 5:.7,.8 6:.9,.8 7:.10,.6 8:.10,.0 9:.2,.7 10:.2,.3
```

Notation: vertex v of each level is the midpoint of the listed pair; `^u` is vertex u of the previous level, `.u` is the
same level. An independent exact computation (`src/mis_file`) gives α = 14, 20, 26 on 2, 3, 4 periods (n = 24, 35, 46),
confirming +6 per 11 vertices. The surplus 9τ−3n−m goes −4, −3, −2 and grows by 1 per period. This structure is
**not realizable**: x6 = x8 = x9 is forced. A minimal forcing set (`forced.py`) is exactly
a copy of AG(2,3) minus two points. So any proof of c ≥ 5/9 (or even c > 6/11) **must use real-line realizability**, not
just linearity and sparsity.

### 3b. Forbidden configurations, rigorously certified

`enum_configs.py` enumerates all linear, hereditarily sparse 3-graphs on ≤ 10 vertices up to isomorphism: 1, 2, 2, 3, 6,
12, 26, 107, 686 for n = 2..10. It then tests realizability for every midpoint orientation. `certify_forbidden.py` turns
each negative answer into an **exact certificate**: for every orientation with distinct midpoints, it gives a forbidden
relation (a coincidence, an additive quadruple, or two 3-APs in a 4-set) lying in the ℚ-row-space of the 3-AP equations.

The **minimal** configurations (on ≤ 10 vertices) that never occur in the 3-AP hypergraph of a (4,5)-set:

| n | m | description | edges |
|---|---|---|---|
| 7 | 5 | AG(2,3) minus 2 points | (0,1,4) (0,2,5) (1,3,5) (0,3,6) (2,4,6) |
| 8 | 6 | two 3-stars on the same 6 points, pairings forming a 6-cycle | (0,1,6) (2,3,6) (4,5,6) (0,2,7) (1,4,7) (3,5,7) |
| 9 | 7 | degrees 3⁶1³ | (0,1,6) (2,3,6) (0,2,7) (1,4,7) (0,5,8) (1,2,8) (6,7,8) |
| 9 | 6 | 3×3 grid (rows + columns), not tight | (0,1,6) (2,3,6) (0,4,7) (2,5,7) (1,5,8) (3,4,8) |
| 10 | 8 | two Pasch configurations sharing a pair (each Pasch alone *is* realizable) | (0,1,8) (2,3,8) (4,5,8) (6,7,8) (0,2,9) (1,3,9) (4,6,9) (5,7,9) |
| 10 | 8 | degrees 4,3⁵,2,1³ | (0,1,7) (2,3,7) (0,2,8) (1,3,8) (4,7,8) (0,3,9) (1,5,9) (6,7,9) |
| 10 | 8 | degrees 3⁴2⁶ (a) | (0,1,6) (0,2,7) (1,3,7) (0,3,8) (2,4,8) (5,6,8) (2,6,9) (4,5,9) |
| 10 | 8 | degrees 3⁴2⁶ (b) | (0,1,6) (0,2,7) (1,3,7) (0,4,8) (2,3,8) (5,6,8) (2,6,9) (4,5,9) |
| 10 | 7 | degrees 3,2⁹ | (0,1,6) (0,2,7) (1,3,7) (0,4,8) (2,5,8) (3,5,9) (4,6,9) |

Up to n = 7 only AG(2,3)−2 is excluded. The Pasch configuration and the Fano plane minus two lines are realizable.
On **n = 11** there are 11 further minimal ones, all tight (9 edges). That makes **20 certified minimal forbidden
configurations** on ≤ 11 vertices, listed in `data/forbidden_configs.txt`; `python3 certify_file.py data/forbidden_configs.txt`
re-certifies all of them.

### 3c. A sharp conjecture that would settle the problem

Combining all exact small examples gives the strongest linear inequality consistent with the data:

> **Conjecture B.** For every (4,5)-set, 9·τ(H) ≤ 3n + m, where τ = n − α. Equivalently α ≥ (5n+2)/9, since m ≤ n−2.

This would give **c = 5/9**. Evidence so far:

* **Exhaustive for n ≤ 11** (`conjB_exhaustive.py`). Every 3-AP hypergraph of a (4,5)-set is linear and hereditarily
  sparse, so it appears among the enumerated types: 1, 2, 2, 3, 6, 12, 26, 107, 686, 7853 types for n = 2..11. No
  *realizable* type violates 9τ ≤ 3n+m. The only *abstract* violator is AG(2,3)−2, which is non-realizable. The exact
  values are α_min(n) = 2,2,3,4,4,5,5,6,6,7 for n = 2..11, equal to ⌈(5n+2)/9⌉ except n = 5. Caveat: for n ≤ 15 the integer
  bound ⌈(5n+2)/9⌉ coincides with the Ma–Tang bound ⌈(9n+6)/17⌉. **The first sizes where Conjecture B says more are
  n = 16, 18, 20, 22** (α ≥ 10, 11, 12, 13 versus 9, 10, 11, 12).
* Annealing upper bounds on α_min(n) for n = 12, 13, 14, 16, 18, 20 are 7, 8, 8, 10, 11, 12. All equal ⌈(5n+2)/9⌉, including
  the informative cases n = 16, 18, 20.
* At n = 16, a Conjecture B counterexample is any set with α = 9. None was found in 22 realizable restarts, nor in 50
  restarts of the *abstract* search (linear + sparse only, AG(2,3)−2 allowed). Every valid 2-point extension of the tight
  set T (1,768 of them, `extend_T.py`) has α ≥ 10.
* The bound is attained with equality by the 14-point set below, and is sharp for S_K.
* It holds with slack on S_K (slack 6). It fails on AG(2,3)−2, which is non-realizable.

T = {0,105,158,210,262,316,498,524,527,838,1054,1414,1584,2330}: a (4,5)-set with 12 3-APs, α = 8 (ratio 4/7), and
9τ = 3n + m exactly.

For comparison, the form 18τ ≤ 5n+3m (Henning–Yeo's form with 17 replaced by 18) would also give 5/9, but T violates it.

> **Conjecture B′ (purely combinatorial).** Let F be the 20 certified configurations in `data/forbidden_configs.txt`.
> Let H be a linear 3-graph with e(S) ≤ |S|−2 for all S ⊆ V(H) and no sub-configuration isomorphic to a member of F.
> Then 9τ(H) ≤ 3n + m.

B′ implies B, and hence c = 5/9: an AP hypergraph containing a certified configuration would force a forbidden relation.

**Forbidding AG(2,3)−2 alone is not enough.** In a controlled comparison at p = 11 (k = 2), each arm ran as two
15-minute runs with identical annealing parameters (`11 2 seed 60000 0.05 0.002 100000 5`). The table counts restarts that reached ratio 6/11:

| search (abstract: linear + sparse on 5-period truncation) | restarts reaching 6/11 |
|---|---|
| unrestricted | 32 / 312 and 33 / 310 (≈ 10%) |
| AG(2,3)−2-free | 1 / 299 and 5 / 304 (≈ 1%) |

The AG-free 6/11 structures are sparse and linear on 7-period truncations. Each contains the n = 8
configuration "two 3-stars on the same six points" (`analyze_struct.py`), and none is realizable. Each 6/11 structure has
surplus 9τ−3n−m growing by +1 per period, so it violates the inequality on large truncations. The class therefore needs
at least AG(2,3)−2 and the crossing 3-stars forbidden. See §3e for the run with the n ≤ 10 configurations forbidden.

### 3d. Upper-bound searches (no improvement on 5/9)

* **Finite sets cannot be tested near 5/9 at small n.** Two reasons:
  * S_K has α − 5n/9 = +8/9 of pure boundary overhead (−1/9 at the start, +1 at the end).
  * A finite set below 5/9 needs a structure with asymptotic density below 5/9. An O-ring with two edges removed still
    has α ≥ 5n/9.

  Seeded searches from S_2 plus 2 points reached α = 13, not the 12 needed.
* **2-point-glued maximal gadgets** (transfer 4×4). A gadget with p new points only allows cycle means in {integers}/{1..4}.
  So p = 10 or 11 can never tie 5/9: such a gadget beats it outright (11/20 or 6/11) or loses (≥ 0.575). Realizable
  searches found best ratios of 0.600 (p=10), 0.591 (p=11), 0.583 (p=12) and 0.615 (p=13). p = 9 reliably rediscovers the
  O-chain. A second p = 9 representation found has the same periodic degree sequence (4,3⁷,2).
* **k-point interfaces (k = 3, 4)**: non-maximal gadgets, which escape the handoff's "no 3-point gluing" argument.
  Realizable penalty search for p = 10–13 gave nothing ≤ 5/9.
* **Seeded local search**: from the doubled O-chain (p = 18), 16 restarts never went below 5/9. Seeded from the abstract
  6/11 structure (p = 11), 780+ restarts could not repair it below 0.591.

These are heuristic searches; they are evidence, not proofs.

### 3e. Forbidding the certified configurations removes the 6/11 family (heuristic evidence)

`src/sa_perabs_F.c` (built as `sa_perabs_F3`) runs the same abstract periodic search as §3c. It also rejects any structure
whose 3-period truncation contains one of the 9 certified configurations with n ≤ 10 (the `CONFIGS` table in
`certify_forbidden.py`). It does not yet check the 11 configurations with n = 11. The matcher prunes on degrees, which
makes it about 5× faster. The parameters were the same as the controls: p = 11, k = 2, `11 2 seed 60000 0.05 0.002 100000
5 1`, four 40-minute runs, seeds 701–704.

| search | restarts reaching 6/11 | best ratio |
|---|---|---|
| unrestricted | 65 / 622 (10.5%) | 6/11 |
| AG(2,3)−2-free | 6 / 603 (1.0%) | 6/11 |
| F-free (9 configurations) | **0 / 280** | 13/22 ≈ 0.591 |

Each restart uses the same annealing schedule, so per-restart rates are comparable. Against the unrestricted rate, 0/280
is decisive. Against the AG-free rate it is only suggestive: at 1%, about 2.8 hits would be expected, and P(0) ≈ 0.06.
This is the abstract (realizability-free) class closest to Conjecture B′. The best value found, 13/22, is the same value
the realizable p = 11 gadget searches reach (§3d), and it is above 5/9. That fits B′: once the certified configurations are
excluded, the combinatorial class may already be no better than the realizable one. To strengthen this, forbid all 20
configurations, check longer truncations, and run k = 3 and p = 12–14.

### 3f. Attempt to settle c: what was tried after the handoff, and where it stands

**Status: c is not determined. The bounds remain 9/17 ≤ c ≤ 5/9.** Everything below is either rigorous (marked) or
computational evidence.

**(i) The two-forest picture (rigorous, elementary).** Sort A. Each interior point b that is a midpoint has a left parent
L(b) < b and a right parent R(b) > b with b − L(b) = R(b) − b. The parent maps L and R each define a forest, F_L and F_R.
A set I is Sidon (3-AP-free) ⇔ no b ∈ I has both parents in I ⇔ V∖I *dominates* every b ∈ I via a parent. Any
independent set of the forest F_R is therefore Sidon, which gives α ≥ (n+1)/2 at once. Reaching 5/9 needs both forests
and the metric (next item).

**(ii) Betweenness alone allows 6/11 < 5/9 (rigorous).** Consider the class of *ordered* linear 3-graphs in which each
vertex is the middle element of at most one edge. Hereditary sparsity is automatic in this class. The three AG-free
abstract 6/11 periodic structures of §3c all lie in it. Each has an exact similarity-periodic betweenness order
x(j,u) = λ^j·y_u with λ = 1/20, so it is orderable for every truncation length (`explore/periodic_order2.py`; ties
between vertices with no common edge are broken arbitrarily). Hence **any proof of c ≥ 5/9 must use the exact-midpoint
(metric) constraints, not just the order structure**. That is exactly what the certified forbidden configurations of §3b
encode.

**(iii) A stronger, fractional form of Conjecture B.** Since 3n + m = Σ_v (3 + d(v)/3), Conjecture B says
τ ≤ Σ_v (1/3 + d(v)/27). Consider the stronger statement *B_frac*: some probability distribution on Sidon subsets I
satisfies P(v ∈ I) ≥ 2/3 − d(v)/27 for every v. By LP duality this is a weighted statement: α_w ≥ Σ w_v(2/3 − d(v)/27)
for all weights w ≥ 0. Such weighted statements are usually better induction hypotheses. LP checks (`explore/bfrac.py`,
`explore/bfrac_all.py`) gave:

| structure | B_frac |
|---|---|
| O | holds, scale 1.052 |
| T | holds with **equality** (scale 1.000) |
| S_2 | holds, scale 1.028 |
| S_3 | holds, scale 1.019 |
| all realizable types with n ≤ 11 | holds |

The only failures with n ≤ 11 are abstract (non-realizable) types containing AG(2,3)−2, with scale 0.973.

**(iv) Branching gluings do not help (exact DP for O).** O admits 2-point gluings at almost every pair of its points:
108 ordered pairs give a (4,5) union with no cross 3-APs (`explore/branch_O.py`). An exact DP over chains and binary
trees of O-copies (`explore/tree_dp.py`) gave:
* Among all single-pair chains, the minimum is the known pair (101,119): S_K with α = 5D+2, i.e. 19/34 at D = 30.
* Every binary tree is worse: the best ratio at depth 9 is 2684/4601 ≈ 0.583. Leaves are a constant fraction of a tree,
  and they are unconstrained.

**(v) Exhaustive SAT search with exact certification (`explore/sat45*.py`).**
* *Model.* Points are labelled in real order, with a variable e[a,b,c] for each potential 3-AP a<b<c. The solver
  enforces "each b is the midpoint of at most one triple" and linearity. These make hereditary sparsity automatic.
* *α ≤ a.* Every (a+1)-subset must contain an edge.
* *Lazy cuts, each certified in exact rational arithmetic:*
  * order cores (no strictly increasing solution; Gordan certificate);
  * forced additive quadruples;
  * closure implications (core ⇒ the forced 3-AP is an edge).
* *Up-front strengthening:* all certified 2-edge order cores (16,744 for n=16, 35,700 for n=18, 69,768 for n=20) and
  reflection symmetry breaking.
* *Validation.* The model reproduces α_min for n ≤ 11, and the SAT answers come with exact witnesses re-checked by
  `verify45`.

Results:

| n | Sidon number excluded | result | time |
|---|---|---|---|
| 12 | ≤ 6 | UNSAT | 1.6 s |
| 13 | ≤ 7 | UNSAT | 124 s |
| 14 | ≤ 7 | UNSAT | 365 s |
| 15 | ≤ 8 | not finished | > 1 h |
| 16 | ≤ 9 (first case where B is stronger than Ma–Tang) | not finished | > 3 h monolithic; m=14 and m=13 cases (with Ma–Tang degree bounds) > 1.5 h each |

Together with the exhaustive enumeration for n ≤ 11, these runs independently verify α ≥ ⌈(5n+2)/9⌉ for n ≤ 14,
without using Henning–Yeo or Ma–Tang. Up to n = 14 the purely combinatorial ordered constraints already give UNSAT, with
no metric cuts needed. The n = 15 and n = 16 instances are much harder for the solver. Outputs are in `runs/sat/`
(not committed). Those sizes
are covered by Ma–Tang anyway. n = 16 is the first size where Conjecture B says more.

## 4. Search tools (`src/`, C, mod 2^61−1)

* `sa_gen`: annealing over finite (4,5)-structures (free vertices allowed), minimizing α.
* `sa_conjB`: the same with greedy edge removal; maximizes 9τ−3n−m (Conjecture B counterexample search).
* `sa_gadget`, `sa_absgad`: 2-point-glued gadget chains (realizable or abstract), scored by the exact 4×4 transfer matrix
  max-cycle-mean.
* `sa_perabs`, `sa_perabs_ag`, `sa_perabs_F`: abstract periodic structures with interface size k (2^k-state transfer
  matrix, Karp max-cycle-mean). Optionally forbids AG(2,3)−2 or all certified configurations.
* `sa_perreal`, `sa_perpen`: realizable periodic structures (generic interface values, level-by-level solve mod p). The
  second moves through non-realizable states with a penalty and reports only certified realizable ones; it can be seeded.

Python: `verify45.py` (exact checks), `periodic_tools.py`, `struct_tools.py`, `forced.py`, `enum_configs.py`,
`certify_forbidden.py`, `certify_file.py`, `conjB_exhaustive.py`, `minimal_nonreal_11.py`, `extend_T.py`, `ag23.py`,
`independent_check.py`, `src/mis_file.c` (exact α of an edge list).

Build: `cd src && for f in sa_*.c mis_file.c; do gcc -O2 -march=native -o ${f%.c} $f -lm; done`.

## 5. Suggested next steps

1. **Attack Conjecture B′ (or B) by minimal-counterexample/discharging**, using the 20 certified forbidden
   configurations. The class is closed under deleting vertices and edges, and n, m, τ are additive over components. So a
   minimal counterexample H is connected and has no isolated vertex. Two more reductions follow:
   * *Vertex reduction.* For a vertex a, let d = d(a), and let i = i(a) be the number of degree-1 vertices whose edge
     contains a. Deleting a and those vertices gives τ(H) ≤ τ(H″)+1, hence 9τ ≤ 3n + m + 6 − 3i − d. So in a minimal
     counterexample **d(a) + 3·i(a) ≤ 5 for every vertex**. Consequences:
     * Δ ≤ 5;
     * no edge contains two degree-1 vertices;
     * an edge containing a degree-1 vertex has both other vertices of degree ≤ 2.
   * Sparsity gives average degree < 3. The real work is in degree-2/3 configurations; that is where the forbidden
     configurations, and AG(2,3)−2-freeness, have to enter.
2. **Push the exhaustive check to n = 16.** The order-labelled SAT model of §3f(v) is sound and validated, but plain
   CaDiCaL did not finish n = 16 (α ≤ 9) within about 2 CPU-hours, even when split by m. Options:
   * finer cube-and-conquer (lookahead cubes, many cores);
   * DRAT proof logging, so the UNSAT certificate can be checked;
   * the induction trick: if α_min(15) = 9, then every 15-point subset of a 16-point counterexample is extremal, so one
     can extend the (hopefully few) extremal 15-point sets by one point.
3. **Try to prove B_frac (§3f(iii)) in its weighted form.** It holds on every realizable example tested, and with
   equality on T. A weighted hypothesis allows reductions (deleting a vertex, shifting its weight to its neighbours) that
   the unweighted B does not.
4. **Use the metric, not just the order.** By §3f(ii), betweenness plus injective midpoints allows 6/11. A proof must use
   exact midpoints, e.g. through the certified forbidden configurations or the harmonic description of maximal sets:
   every interior point is the average of its two parents, so positions are harmonic-measure values.
5. **Verify the literature**: the exact hypotheses of Henning–Yeo's 17τ ≤ 5n+3m (AG(2,3)−2-free as components or as
   sub-hypergraphs?), and whether Ma–Tang's 14-point set is T.

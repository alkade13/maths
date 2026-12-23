# Research log — Andrews–Curtis conjecture (AC / sAC)

Chronological lab notebook.  Every positive move claim below is backed by a JSON certificate
in `certificates/` that passes `code/verifier.py` (see `certificates/VERIFIER_LOG.txt`);
the starred (★) ones are additionally re-checked by the Lean kernel
(`formal/AndrewsCurtis/Certificates.lean`).  Nothing here resolves AC or sAC.

Conventions: words over `x, y`, capitals are inverses (`X = x⁻¹`).
`AK(n) = ⟨x,y | xyxY XY, xⁿY^{n+1}⟩`,
`MS(n,w) = ⟨x,y | X yⁿ x Y^{n+1}, X w⟩` (equivalent by inversion/rotation to the mission's
`x w⁻¹` form).  The six length-14 hard Miller–Schupp cases are
P1 = MS(2, XXYxxy), P2 = MS(2, XXYxxY), P3 = MS(3, yxxy), P4 = MS(3, YxxY),
P5 = MS(2, yxxyXX), P6 = MS(2, yxxYXX).

---

## Day 0 (2026-12-22) — state of the art and setup

**Literature check (web search; arxiv.org reachable, export.arxiv.org and terrytao.wordpress.com
blocked by the sandbox proxy).**

* Unstabilised AK(3) is still open (Carreras, arXiv:2607.23611, Jul 2026; ProofAtlas tracker).
  AK(3) is stably AC-trivial (Shehper et al. arXiv:2408.15332; Lisitsa arXiv:2501.18601).
* Carreras 2026 certified MS(3,yx²y) ~ AK(3), MS(3,y⁻¹x²y⁻¹) ~ AK(3), P1 ~ P6, P5 ~ P2, and
  showed that in the canonical GS-substitution graph, any path joining P1 or P2 to AK(3) or
  to each other has bottleneck (max total length) ≥ 27.
* Shehper et al. Theorem B: MS(1,w) trivial ∀w; MS(n, y⁻¹xyx⁻¹) trivial ∀n;
  MS(n, y⁻ᵏx⁻¹yxy) ~ AK(n) ∀k (with MMS02).  AK(n) has a length-(n+11) representative.
* A SAIR/Caltech AC challenge closed on 2026-11-30; I could not read the organisers' pages
  (blocked host), so results announced there, if any, are **not** reflected in this log.

**Infrastructure built (in this order, as required).**

1. `code/verifier.py` (195 lines, stdlib only).  Parses raw generator strings; checks every
   AC1/AC2/AC3 step with explicit free reduction; AC4 (`STAB`/`DESTAB`) and Nielsen
   (`NINV`/`NMUL`) moves are accepted only if the certificate declares class `sAC`/`Q**`, and
   the verifier recomputes the class from the moves used (strict separation).  Also checks
   trivial-group witnesses (each generator as a product of conjugates of relators).
2. `code/test_verifier.py`: AK(2) regression + adversarial tests: deleting any single move of
   the AK(2) certificate is rejected (29/29), AK(3) with AK(2)'s moves rejected, malformed
   moves rejected, Nielsen/stabilisation moves mislabelled as AC rejected, destabilising a
   generator still in use rejected.  **All pass.**
3. AK(2) regression (`certificates/AK2_trivialization.json` ★): 29 elementary moves, peak
   total length 16, found by the pure-Python reference search `code/ac_search/pysearch.py`
   (30 expansions) and independently by the Rust engine (greedy and sublevel modes).

**Rust engine `code/ac_search`.**  States = pairs of cyclic words modulo rotation, relator
inversion and swap (all AC-realisable), packed in a `u128`; optional quotient by the 8
signed generator permutations (**only** for trivialisation questions, since AC-triviality is
Aut(F₂)-invariant but AC-equivalence between two presentations is not — the engine refuses
`--aut` together with `--tgt`).  Moves = all *rotation products*
`rᵢ ← cycred(rot(rᵢ,a)·rot(rⱼ^{±1},b))`, a superset of the cancelling-junction GS moves.
Modes: greedy best-first; multi-source bottleneck (minimax) search; one-directional
(`--uni`) sublevel-component exhaustion.  Paths are expanded to elementary moves by
`emit_cert.py`, which recomputes orbit keys independently of the Rust canonicaliser.

*Cross-validation against published numbers.*
* MS(3,y⁻¹x²y⁻¹) ~ AK(3) and MS(3,yx²y) ~ AK(3) found in 0.2 s / 1.2 s with bottleneck
  **19** — matching Carreras' exact GS minimax value d_GS(MS(3,yx²y),AK(3)) = 19 (★ both).
* Sublevel components at total length ≤ 24: P1 → 140,796 states, P2 → 174,512.
  Carreras (GS graph, same energy bound): 135,892 and 168,304.  Ours are slightly larger, as
  they must be for a superset of moves — consistent.

---

## Track B — frontier trivialisation and structure

### B1. Uniform certificates: MS(n, y⁻¹x²y⁻¹) ~_AC AK(n) for all n ≥ 2  (PROVED; KNOWN RESULT)

**Correction (Day 1).**  I first logged this as a new family.  It is not: the relator
x⁻¹·y⁻¹x²y⁻¹ = XYxxY is, after inversion and a cyclic permutation (one AC1 and one AC3),
equal to x⁻¹·w₀ = XXyxy with w₀ = x⁻¹yxy, i.e. the k = 0 member of the family
w_k = y⁻ᵏx⁻¹yxy of Shehper et al. (arXiv:2408.15332, Theorem 6 + Prop. 5 [MMS02]:
MS(n, w_k) ~_AC AK(n) for all n, k).  I had read that theorem but compared words without
reducing modulo rotation+inversion.  `code/ac_search/sweep_report.py` now performs this
check mechanically for every sweep entry.  What remains genuinely ours is the *form* of the
proof: an explicit, uniform, elementary 4n+14-move certificate (Shehper et al. argue by
relator substitution), checked by the verifier for n = 2..60 and formalised for all n in Lean.

*How it was found.*  The engine's shortest paths MS(n,YxxY) → AK(n) for n = 2..6 had
n+2 canonical steps with visibly uniform shape (the AK braid relator xyxYXY appears after 3
steps; then the second relator "walks" one letter per step).  Extracted template
(`code/ac_search/family_ms_ak.py`), 4n+14 elementary moves:

| stage | r₀ | r₁ |
|---|---|---|
| start | X yⁿ x Y^{n+1} | X Y x x Y |
| M1 (AC3,AC2,AC3) | Y^{n+1} X yⁿ x | x² Y^{n+2} X y^{n-1} |
| M2 (6 moves) | x Y^{n+1} X yⁿ | Y X y^{n-1} x Yⁿ x |
| M3 (5 moves) | Y X y x y X | x Yⁿ x Y X y^{n-1} |
| M4 (5 moves) + rotate r₀ | y x y X Y X | y^{n-2} x Yⁿ x² Y X |
| walk, n−2 times: r₁ ← y⁻¹(r₁ r₀⁻¹)y | y x y X Y X | y^{m-1} x Yⁿ x^{k+1} Y X |
| finish (AC3, AC1) | x y x Y X Y | xⁿ Y^{n+1} |

Walk identity: with B = yxyXYX, `y⁻¹ · (y^{m}·x·Z·x^{k}·YX) · B⁻¹ · y = y^{m-1}·x·Z·x^{k+1}·YX`.

*Verification.*  (i) `code/verifier.py` passes the generated certificate for **every
n = 2..60**; certificates for n = 2..8, 10, 20 are stored in `certificates/family_ms_ak/`.
(ii) **Lean**: `AC.ms_equiv_ak_grp` proves the statement for all n in an arbitrary group
(`formal/AndrewsCurtis/Family.lean`), and `AC.ms_equiv_ak` transfers it to the free group F₂
with all conjugators in F₂ (`Checker.lean`).  Axioms: `propext`, `Quot.sound` only.
(iii) Kernel-checked concrete instances n = 2, 3, 4, 8 ★.

*Corollary* (Lean `AC.ms2_YxxY_trivial`): MS(2, y⁻¹x²y⁻¹) is AC-trivial — again known
(Shehper et al. Theorem B(iii), k = 0); here with a kernel-checked certificate.

### B1′. Uniform certificates for the k = 2 member: MS(n, yxyx⁻¹y⁻²) ~_AC AK(n), n ≥ 3  (KNOWN RESULT)

Found by the sweep (B4): MS(n, yxyXYY) ~ AK(n) for n = 3..6 with 3n+3 canonical steps and
bottleneck 4n+5.  The relator XyxyXYY is a rotation of XYYXyxy = x⁻¹·w₂, so this is again
Shehper et al.'s family (k = 2).  I wrote the canonical path down for general n
(a 3n+3-state list, one line per phase), expanded it with `emit_cert.bridge`, and read off a
uniform elementary template: `code/ac_search/family_msB.py`, **12n + 28 moves**, peak total
length ≈ 6n+9.  Verifier: **PASS for every n = 3..80**; certificates n = 3..8, 10, 20 in
`certificates/family_msB/`; n = 3, 4 kernel-checked ★.  The template has one irregular
conjugator (last step of phase E) which a first draft got wrong — the verifier rejected all
78 generated certificates until fixed (logged as a failure; the engine-derived certificates
were correct).  **Lean**: `AC.msB_equiv_ak_grp` / `AC.msB_equiv_ak`
(`formal/AndrewsCurtis/Family2.lean`) prove the template for all n ≥ 3 (three induction lemmas
`loopB`, `loopD`, `loopE` for the three n-dependent loops; consecutive conjugations merged).

### B1″. A family found by the sweep: MS(n, x⁻¹yxy⁻ⁿ) ~_AC AK(n) for all n ≥ 3  (PROVED; new as far as I know)

`MS(n, x⁻¹yxy⁻ⁿ) = ⟨x,y | x⁻¹yⁿxy⁻⁽ⁿ⁺¹⁾, x⁻²yxy⁻ⁿ⟩`; the word w = XyxYⁿ depends on n.

*How it was found.*  The sweep (B4) reported MS(3, XyxYYY) ~ AK(3) and MS(4, XyxYYYY) ~ AK(4).
A direct search at n = 5 (`runs/family_n5.log`) also succeeded.  The engine paths for
n = 3, 4, 5 have 6n canonical steps (18, 24, 30), bottleneck 4n+5, and — this is the key
observation — they pass **exactly** through MS(n, w₂) after 3n − 3 steps, then follow the
B1′ path.  I wrote the 3n − 3-step prefix for general n (`family_F3.prefix_states`), expanded it
with the bridge for n = 3..33, and read off a uniform elementary prefix template of 16n − 22
moves (`family_F3.prefix_moves`, identical to the bridge output for all n = 3..33).
Full certificate: prefix + B1′ = **28n + 6 moves**; verifier **PASS for every n = 3..80**;
`certificates/family_F3/` holds n = 3..8, 10, 20.

*Lean.*  `AC.msF3_equiv_ak_grp` (any group) and `AC.msF3_equiv_ak` (F₂, conjugators in F₂)
prove the statement for **all n ≥ 4** (`formal/AndrewsCurtis/Family3.lean`; loop lemma
`iterF`/`loopF` treats y^d, y^i, y as commuting atoms); n = 3 is the kernel-checked certificate
`AC.Certificates.MS3_XyxYYY_equiv_AK3`.  Axioms: propext, Quot.sound.

*Structure (found after the proof).*  The prefix states (xyXY^{n-j}Xy, A), j = 1..n−2, are
exactly MS(n, w_{n−j}).  So after a 6-step head the prefix runs down Shehper et al.'s Theorem 6
chain MS(n,w_{n−1}) → … → MS(n,w₂), one uniform block per step — `iterF` in Lean is an
elementary-move form of their step w_k → w_{k−1}.  The genuinely new link is only
MS(n, x⁻¹yxy⁻ⁿ) ~ MS(n, w_{n−1}) (6 canonical steps); with [SFLL]+[MMS02] that already implies
the theorem.  (The F2 paths at n = 5, 6 run down the same chain, from w_{n−1}.)

*Novelty.*  w = x⁻¹yxy⁻ⁿ is not, up to rotation/inversion of x⁻¹w, any w_k or w*, nor Carreras'
P3; `sweep_report.py` checks this mechanically.  I found no statement of this family in the
sources I could read (Shehper et al. 2024, Carreras 2026, Lisitsa 2025); the reduction to w₂
is short enough (3n − 3 rotation-product steps) that it may be known to experts.

*Other n-dependent words.*  The sweep's AK-equivalences at both n = 3 and n = 4 include four
more n-dependent words: F1 = Xy^{n-1}xY, F2 = XY^{n-1}xy, F4 = XYxyⁿ, F5 = yXy^{n-1}xY.  All
four are also AK(5)-equivalent (`runs/family_n5.log`: 37/35/35/41 canonical steps,
bottlenecks 28/25/28/28); F1, F4, F5 paths pass through a common state (xyXY²Xyⁿ⁺², xyⁿXYⁿ⁺¹)
and the F2 path through F3's relator, so they are probably reducible to F3/w₂ — **not**
templated or proved for general n.  n = 6 runs (`runs/family_n6*.log`): F2 FOUND (43 steps,
bottleneck 29, certificate `certificates/new/MS6_XYYYYYxy_equiv_AK6.json`); G2 = YxYXYY FOUND
(36 steps, bottleneck 31; `MS6_YxYXYY_equiv_AK6.json`) — so G2 holds for n = 3..6; G1 = yyXYxY
NOT found at cap 31 / 4·10⁷ states; F1, F4, F5 at n = 6 not run to completion (worker restart).

*Did the mirror family generalise?*  MS(n, yx²y) ~ AK(n) holds for **n = 2, 3, 4**
(certificates `certificates/new/MS2_yxxy_equiv_AK2.json`, `MS4_yxxy_equiv_AK4.json`: 58 and
176 moves; engine bottlenecks 15, 19, 24; 13/18/41 canonical steps).  n = 5: **not found**
(sublevel search exhausted a 60M-state budget at cap 32).  No uniform template: canonical
path lengths 13, 18, 41 are not affine in n.  Open whether the family is uniform.

### B2. The MS(2) blocks vs AK(3): sublevel exhaustion (COMPUTER-ASSISTED, engine-relative)

One-directional component exhaustion (`--uni`): all states reachable from the source through
states of total length ≤ C, testing membership of the targets.

| source | targets | cap C | states in component | result |
|---|---|---|---|---|
| P1 = MS(2,x⁻²y⁻¹x²y) | AK(3), P2 | 24 | 140,796 | not reached |
| P1 | AK(3), P2 | 26 | 864,908 | not reached |
| P1 | AK(3), P2 | 27 | 2,350,516 | not reached |
| P1 | AK(3), P2 | 28 | 5,445,188 | not reached |
| P1 | AK(3), P2 | 29 | 18,008,264 | not reached |
| P1 | AK(3), P2 | **30** | **42,453,812** | **not reached** |
| P2 = MS(2,x⁻²y⁻¹x²y⁻¹) | AK(3), P1 | **28** | **15,040,328** | **not reached** |

Logs: `code/ac_search/runs/P1_uni_cap30.log`, `P2_uni_cap28.log` (wall time 990 s / 289 s,
4 cores).  **Consequence**: every rotation-product path from P1 to AK(3) or to P2 passes
through a presentation of total length ≥ 31; from P2 to AK(3) or P1, ≥ 29.  Since (as far as
I can tell from Carreras' description) GS substitution moves are special rotation products,
this strengthens the published GS bounds (≥ 27) to ≥ 31 / ≥ 29 in a strictly larger graph.
**Not** an AC-inequivalence statement: elementary AC paths may use conjugators that are not
rotations, and may climb arbitrarily high.

*Failure note.*  The first attempt ran a *bidirectional* search with AK(3) as a second
source; AK(3)'s side is ~10× larger (64M discovered states at level 25) and would have
exhausted RAM at cap 28.  Killed; the one-directional formulation answers the same
question exactly and is far cheaper.

### B3. AK(3) and AK(4) unstabilised

One-directional sublevel exhaustion (`runs/ak_ladder*.sh/.log`), states modulo
rotation/inversion/swap **and** signed generator permutations (legitimate for the question
"is a trivial presentation reachable", since AC-triviality is Aut(F₂)-invariant).  All runs
exhausted the component well inside the state budget (so "not found" is exact for the
rotation-product graph):

| source | target | cap | component size | result |
|---|---|---|---|---|
| AK(3) | trivial | 23 / 25 / 26 / 27 / 28 | 111,069 / 691,947 / 1,284,411 / 4,646,370 / **8,650,489** | not reached |
| AK(3) | trivial | 29 | — | run killed by a worker restart; not repeated |
| AK(4) | trivial | 25 / 26 / 27 / 28 / 29 | 120,659 / 261,299 / 1,022,404 / 2,066,893 / **7,497,167** | not reached |
| AK(4) | AK(3) (no aut quotient) | 23 / 25 / 26 / 27 / 28 | 57,024 / 963,824 / 2,088,260 / 8,174,660 / **16,528,836** | not reached |

Greedy best-first (5M budget): AK(3) and AK(4) not trivialised (`runs/bench.txt`).
**Meaning:** any unstabilised AC-trivialisation of AK(3) by rotation-product moves must pass
through a presentation of total length ≥ 29 (AK(4): ≥ 30), and any AK(4)→AK(3) path through
≥ 29.  Nothing about elementary AC paths with non-rotation conjugators, and nothing about sAC
(AK(3) is known to be stably trivial).  This is consistent with, and modestly extends, the
published negative searches (Havas–Ramsay, Shehper et al.: relator length ≤ 20 per relator).


### B4. Miller–Schupp sweep (n ≤ 7, |w| ≤ 7)

`code/ac_search/ms_sweep.py`: 171 words per n (Shehper et al. report 170; the extra word is
a deduplication-convention difference that I did not track down).  Per instance: greedy
trivialisation (aut-canonical, cap L+14, 400k states), else one-directional AK(n)
equivalence search (cap L+6, 3M states).  Every T/AK claim is re-verified by `verifier.py`
before being recorded.  **Results (complete, 7 × 171 = 1197 instances):**

| n | AC-trivialised (T) | ~AC AK(n) | not covered by [SFLL]/[Car26] | unresolved | unresolved but known ~AK(n) |
|---|---|---|---|---|---|
| 1 | 171 | 0 | – | 0 | 0 |
| 2 | 139 | 0 | – | 32 | 0 |
| 3 | 101 | 34 | 26 | 36 | 0 |
| 4 | 77 | 17 | 12 | 77 | 2 |
| 5 | 49 | 5 | 2 | 117 | 4 |
| 6 | 35 | 1 | 0 | 135 | 6 |
| 7 | 19 | 1 | 0 | 151 | 7 |

Totals: 591 trivialisations, 58 AK-equivalences, all with certificates
(`certificates/ms_sweep/`, 649 files, all PASS).  For comparison Shehper et al.'s greedy search
solved 533 (different move set, 10⁶-node budget) — indicative only.  "Unresolved" means budget
exhausted, nothing more: 19 unresolved entries are known ~AK(n) (w_k family), so the sweep's
AK-search is clearly incomplete at n ≥ 4.  Coverage classification: `sweep_report.py`.
The 40 uncovered AK-equivalences led to B1″ (F3) and to the F1/F2/F4/F5/G1/G2 evidence.

*Failure note.*  The first sweep run crashed on MS(1, xyXY): the emitted certificate ended
at the state (Y, yXY) — the relator X·w reduced to the *non-cyclically-reduced* word yXY,
and the finishing routine assumed cyclically reduced relators.  The verifier rejected the
certificate (as designed).  Fixed in `pysearch.finish` (conjugate to cyclic reduction first)
and re-run from scratch.

---

## Track A — invariants

Mandatory gate for every candidate I: (a) algebraic proof of AC1–AC3 invariance (AC4
separately); (b) ≥ 10,000 randomised AC walks from (x,y), AK(2), AK(3), P1 with zero drift;
(c) a candidate P* must come with a trivial-group proof.  No candidate reached (c).

### A1. |det| of the exponent-sum matrix — INVARIANT, COLLAPSES
Proof: AC1 negates a row, AC2 adds one row to another, AC3 does not change exponent sums.
Lean: `AC.detAbs_path` (all of AC1–AC3), `AC.detAbs_trivial = AC.detAbs_AK3 = 1`.
Collapse: for any presentation of a perfect group the matrix is unimodular.  Also Tietze-
and AC4-invariant (it is |H₁| when finite), so it is useless by design.  Stress test: zero
drift over 203,356 walk states.

### A2. Finite-quotient AC-orbit signatures — INVARIANT, COLLAPSES on all benchmarks
For finite G: compute the partition of G×G into AC-orbits (union–find over AC1, AC2 both
sides, AC3 by generators of G); I_G(P) = #{φ ∈ Hom(F₂,G) : orbit(φr₀,φr₁) ≠ orbit(φx,φy)}.
Invariance: φ transports every AC move of F₂-tuples to an AC move of G-tuples.  Groups: S₃,
A₄, S₄, SL(2,3), A₅, S₅, SL(2,5), PSL(2,7), PSL(2,11) (orbit counts on G²: 3,3,4,4,2,3,3,2,2).
Result (`certificates/invariants/invariant_table.json`): **I_G = 0 for every trivial-group
benchmark** (AK(2..5), P1–P6, MS(4,5;YxxY), MS(3,w₁)); non-trivial controls are detected
(e.g. the balanced presentation ⟨x,y | (xy)²=x³, x³=y⁵⟩ of SL(2,5): 120 mismatches in A₅,
480 in SL(2,5), 2640 in PSL(2,11)), so the harness has teeth.  Stress test: zero drift
over 203,356 states (12 random φ per group per state); the non-invariant control "total
length" drifted in 10,000/10,000 walks (`certificates/invariants/stress_10000_walks.txt`).
Why it collapses: Borovik–Lubotzky–Myasnikov — in finite groups AC-classes of normally
generating tuples are governed by abelian data; for trivial-group presentations all
exponent matrices are unimodular.  Finite quotients can never obstruct (as Carreras also
notes).

### A3. Free nilpotent class-2 quotient — COLLAPSES (argument)
Image of a normally generating pair in H = F₂/γ₃F₂ (Heisenberg): abelian parts form a basis
of Z²; AC2/AC1 realise GL₂(Z) on the abelian part up to central corrections; conjugating a
relator whose abelian image is primitive by a suitable generator shifts its central
coordinate by ±1, so all central coordinates can be cleared.  Hence every normally
generating pair of H is AC-equivalent in H to (x,y): no information.  (Higher nilpotent
classes: same conclusion is known for free nilpotent groups; not re-proved here.)

### A4. No-go remarks (why the obvious families cannot work)
* Anything depending only on the normal closure N of the relators is constant (N = F).
* Anything depending only on the homotopy (or simple-homotopy) type of the presentation
  complex is constant: every balanced trivial-group presentation complex is contractible
  (Whitehead torsion vanishes over the trivial group).
* 4-manifold invariants of thickenings: AC moves induce 3-deformations, whose 4-dimensional
  thickenings are diffeomorphic; but for the AK family the thickened homotopy balls/spheres
  are known to be standard (Gompf 1991), so 4-manifold invariants cannot separate AK(n).
  I did not attempt to compute Floer/Khovanov-type invariants: no candidate with a proof of
  AC3 invariance that is *not* also a homotopy invariant was identified.
* Relation-module invariants: N/[N,N] = F^{ab} with the basis given by the relator images;
  AC acts through GL₂(Z) — collapses to A1.

### A5. What a working obstruction would need (summary of lessons)
It must be (i) sensitive to the *tuple*, not to N; (ii) not a homotopy invariant of K_P;
(iii) not factor through any finite or nilpotent quotient.  Natural candidates are
AC-orbit invariants for *infinite* quotients G of F₂ in which both AK(3)'s image and (x,y)
normally generate — e.g. the braid group B₃ = ⟨x,y | xyx = yxy⟩, where AK(n) maps to
(1, xⁿy⁻⁽ⁿ⁺¹⁾).  Deciding AC-orbits in B₃² is itself a hard problem; I did not get beyond
formulating it (open, recorded as next step).

---

## Next steps (if continuing)
1. Push P1/P2 exhaustion to cap 32–34 with a disk-backed or Bloom-filtered state set
   (component growth ≈ ×2.4 per unit of length; cap 32 needs ≈ 250M states).
2. Extract templates for F2 = XY^{n-1}xy (its paths at n = 5, 6 also run down the w_k
   chain, so it should reduce like F3) and for the fixed word G2 = YxYXYY (n = 3..6), then
   formalise them in Lean as in Family2/Family3.  Decide G1 = yyXYxY at n = 6 with a
   larger budget.
2′. Push the AK(3) trivialisation exhaustion to cap ≥ 29 (≈ 2× states per unit of length:
   cap 30 ≈ 35M states — feasible on this hardware in one uninterrupted run).
3. sAC: produce a fully explicit, verifier-checked rank-3 stabilised trivialisation of AK(3)
   (the published routes go through presentations whose stable triviality is cited, not
   written out as moves).
4. Track A: AC-orbit invariants in B₃ and in PSL(2,ℤ[1/p]) quotients; first test whether
   (1, x³y⁻⁴) and (xyxY XY-image, …) can even be distinguished by small-cancellation or
   quasi-morphism (Brooks counting) data that is AC3-stable.

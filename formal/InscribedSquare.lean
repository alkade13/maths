module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

/-!
# Inscribed squares in planar Jordan curves

Definitions and machine-checked lemmas used in `paper/manuscript.tex`.  The plane is `ℝ × ℝ`;
its Mathlib metric is the sup metric, which has the Euclidean topology, and Euclidean squared
distance is `sqd`.  The square peg problem itself (`Toeplitz`) is only *stated*: it is open.

Not formalised (proved on paper only): the mod-2 transversality count behind Theorem A, and the
Floer-theoretic input of Theorem C.  Brouwer's theorem is not in Mathlib; `robust_zero` takes it as
an explicit hypothesis `BrouwerBox`.
-/

@[expose] public section

open Filter Topology Set

namespace InscribedSquare

abbrev Plane := ℝ × ℝ

/-- The parameter circle `ℝ / ℤ`. -/
abbrev T := AddCircle (1 : ℝ)

/-- A Jordan curve: a continuous injective map from the circle to the plane. -/
structure JordanCurve where
  toFun : T → Plane
  continuous' : Continuous toFun
  injective' : Function.Injective toFun

/-- Euclidean squared distance. -/
def sqd (p q : Plane) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- `A B C D` are, in counter-clockwise order, the vertices of a non-degenerate square:
`B = A + (u,v)`, and `C`, `D` are obtained by adding the rotated vector `(-v,u)`. -/
def IsSquare4 (A B C D : Plane) : Prop :=
  ∃ u v : ℝ, (u, v) ≠ (0, 0) ∧ B = (A.1 + u, A.2 + v) ∧
    C = (A.1 + u - v, A.2 + v + u) ∧ D = (A.1 - v, A.2 + u)

/-- The set `S` contains the four vertices of a non-degenerate square. -/
def InscribesSquare (S : Set Plane) : Prop :=
  ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, ∃ D ∈ S, IsSquare4 A B C D

/-- Toeplitz's conjecture (open; stated, not proved). -/
def Toeplitz : Prop := ∀ γ : JordanCurve, InscribesSquare (range γ.toFun)

/-! ### Elementary geometry of squares -/

theorem sqd_nonneg (p q : Plane) : 0 ≤ sqd p q := by unfold sqd; positivity

theorem sqd_comm (p q : Plane) : sqd p q = sqd q p := by unfold sqd; ring

theorem sqd_eq_zero {p q : Plane} : sqd p q = 0 ↔ p = q := by
  unfold sqd
  constructor
  · intro h
    have h1 : p.1 - q.1 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have h2 : p.2 - q.2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    exact Prod.ext (by linarith) (by linarith)
  · rintro rfl; ring

theorem sqd_pos {p q : Plane} (h : p ≠ q) : 0 < sqd p q :=
  lt_of_le_of_ne (sqd_nonneg p q) fun e => h (sqd_eq_zero.1 e.symm)

/-- Metric description: all sides equal `ℓ`, both diagonals `2ℓ` (squared lengths), `ℓ > 0`. -/
theorem IsSquare4.metric {A B C D : Plane} (h : IsSquare4 A B C D) :
    0 < sqd A B ∧ sqd B C = sqd A B ∧ sqd C D = sqd A B ∧ sqd D A = sqd A B ∧
      sqd A C = 2 * sqd A B ∧ sqd B D = 2 * sqd A B := by
  obtain ⟨u, v, hne, rfl, rfl, rfl⟩ := h
  refine ⟨sqd_pos ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    apply hne
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    simp only at h1 h2
    exact Prod.ext (by simp; linarith) (by simp; linarith)
  all_goals simp only [sqd]; ring

/-- The four vertices are pairwise distinct. -/
theorem IsSquare4.distinct {A B C D : Plane} (h : IsSquare4 A B C D) :
    A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h.metric
  have key : ∀ {p q : Plane}, 0 < sqd p q → p ≠ q := fun hp e => by
    rw [sqd_eq_zero.2 e] at hp; exact lt_irrefl _ hp
  exact ⟨key h0, key (by linarith), key (by rw [sqd_comm]; linarith), key (by linarith),
    key (by linarith), key (by linarith)⟩

/-- A right isosceles completion: a set symmetric about `0` containing `p ≠ 0` and its
quarter-turn inscribes a square (the algebraic half of the Nielsen--Wright theorem). -/
theorem inscribes_of_symmetric {S : Set Plane} (hS : ∀ p ∈ S, (-p.1, -p.2) ∈ S) {p : Plane}
    (hp : p ∈ S) (hq : (-p.2, p.1) ∈ S) (h0 : p ≠ (0, 0)) : InscribesSquare S := by
  refine ⟨p, hp, _, hq, _, hS p hp, _, hS _ hq, -p.2 - p.1, p.1 - p.2, ?_, ?_, ?_, ?_⟩
  · intro h
    apply h0
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    exact Prod.ext (by simp; linarith) (by simp; linarith)
  all_goals exact Prod.ext (by simp only; ring) (by simp only; ring)

/-! ### Special trapezoids and the constant `√2` (Theorem A) -/

/-- Convex isosceles trapezoid with three equal sides `|AB| = |BC| = |CD| > 0`, equal diagonals and
`D - A = k (C - B)`.  `k = 1` is a square; `0 < k < 1` is Matschke's special trapezoid (its
"crossed" variant, `k < 0`, is excluded by taking `k > 0`). -/
def IsTrap (k : ℝ) (A B C D : Plane) : Prop :=
  0 < k ∧ B ≠ C ∧ D.1 - A.1 = k * (C.1 - B.1) ∧ D.2 - A.2 = k * (C.2 - B.2) ∧
    sqd A B = sqd B C ∧ sqd C D = sqd B C ∧ sqd A C = sqd B D

theorem IsTrap.base {k : ℝ} {A B C D : Plane} (h : IsTrap k A B C D) :
    sqd A D = k ^ 2 * sqd B C := by
  obtain ⟨-, -, h1, h2, -⟩ := h
  have : sqd A D = (D.1 - A.1) ^ 2 + (D.2 - A.2) ^ 2 := by unfold sqd; ring
  rw [this, h1, h2]; unfold sqd; ring

/-- Ptolemy for special trapezoids: `|AC|² = |BD|² = a² + ab` with `a = |BC|`, `b = |AD| = k a`. -/
theorem IsTrap.diagonals {k : ℝ} {A B C D : Plane} (h : IsTrap k A B C D) :
    sqd A C = (1 + k) * sqd B C ∧ sqd B D = (1 + k) * sqd B C := by
  obtain ⟨hk, -, h1, h2, h3, -, h5⟩ := h
  have e1 : D.1 = A.1 + k * (C.1 - B.1) := by linarith
  have e2 : D.2 = A.2 + k * (C.2 - B.2) := by linarith
  have key : (1 + k) * (sqd A C - (1 + k) * sqd B C) = 0 := by
    unfold sqd at *
    rw [e1, e2] at h5
    linear_combination h5 + (1 + k) * h3
  have hz : sqd A C - (1 + k) * sqd B C = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · exact h
  exact ⟨by linarith, by linarith⟩

/-- **Constant `√2`.** In a special trapezoid (`k < 1`) the diagonal exceeds `√2` times the short
base, so it cannot sit in an arc whose diameter is at most `√2` times the distance of its ends. -/
theorem IsTrap.sqrt_two_lt {k : ℝ} (hk1 : k < 1) {A B C D : Plane} (h : IsTrap k A B C D) :
    2 * sqd A D < sqd A C := by
  have hk := h.1
  have hpos := sqd_pos h.2.1
  rw [h.base, h.diagonals.1]
  have : 2 * k ^ 2 < 1 + k := by nlinarith
  nlinarith

theorem no_trap_of_bounded_turning {A B C D : Plane} (hdiam : sqd A C ≤ 2 * sqd A D) {k : ℝ}
    (hk1 : k < 1) : ¬ IsTrap k A B C D := fun h => absurd (h.sqrt_two_lt hk1) (not_lt.2 hdiam)

/-- **Constant `3`.** The broken line `A B C D` is more than `3 |AD|` long (squared: each of the three
equal sides exceeds the base). -/
theorem IsTrap.base_lt_side {k : ℝ} (hk1 : k < 1) {A B C D : Plane} (h : IsTrap k A B C D) :
    sqd A D < sqd A B ∧ sqd A D < sqd B C ∧ sqd A D < sqd C D := by
  have hk := h.1
  have hpos := sqd_pos h.2.1
  have hb := h.base
  have : k ^ 2 < 1 := by nlinarith
  have h1 : sqd A D < sqd B C := by rw [hb]; nlinarith
  obtain ⟨-, -, -, -, h3, h4, -⟩ := h
  exact ⟨by linarith, h1, by linarith⟩

/-- The end `k = 1` of the trapezoid family consists of squares. -/
theorem trap_one_isSquare {A B C D : Plane} (h : IsTrap 1 A B C D) :
    IsSquare4 A B C D ∨ IsSquare4 D C B A := by
  have hd := h.diagonals.1
  have hpos := sqd_pos h.2.1
  obtain ⟨-, -, h1, h2, h3, -, -⟩ := h
  unfold sqd at *
  -- x = B - A, y = C - B : x ⟂ y and |x| = |y|, hence y = ± J x
  set x1 := B.1 - A.1 with hx1
  set x2 := B.2 - A.2 with hx2
  set y1 := C.1 - B.1 with hy1
  set y2 := C.2 - B.2 with hy2
  have hn : x1 ^ 2 + x2 ^ 2 = y1 ^ 2 + y2 ^ 2 := by rw [hx1, hx2, hy1, hy2]; linarith
  have ho : x1 * y1 + x2 * y2 = 0 := by rw [hx1, hx2, hy1, hy2]; nlinarith
  have hy0 : 0 < y1 ^ 2 + y2 ^ 2 := by rw [hy1, hy2]; linarith
  have hfac : (y1 + x2) * (y1 - x2) = 0 ∧ (y2 - x1) * (y2 + x1) = 0 ∧
      (y1 + x2) * (y2 + x1) = 0 ∧ (y1 - x2) * (y2 - x1) = 0 := by
    have hs : (x1 * y2 - x2 * y1) ^ 2 = (y1 ^ 2 + y2 ^ 2) ^ 2 := by
      have : (x1 * y2 - x2 * y1) ^ 2 + (x1 * y1 + x2 * y2) ^ 2
          = (x1 ^ 2 + x2 ^ 2) * (y1 ^ 2 + y2 ^ 2) := by ring
      rw [ho, hn] at this; nlinarith
    have a1 : (y1 ^ 2 + y2 ^ 2) * (y1 ^ 2 - x2 ^ 2) = 0 := by
      linear_combination (-(y1 ^ 2)) * hn + (x1 * y1 - x2 * y2) * ho
    have a2 : (y1 ^ 2 + y2 ^ 2) * (y1 * y2 + x1 * x2) = 0 := by
      linear_combination (y1 * y2) * hn * (-1) + (x1 * y2 + x2 * y1) * ho
    have b1 : y1 ^ 2 - x2 ^ 2 = 0 := (mul_eq_zero.1 a1).resolve_left hy0.ne'
    have b2 : y1 * y2 + x1 * x2 = 0 := (mul_eq_zero.1 a2).resolve_left hy0.ne'
    refine ⟨by linear_combination b1, by linear_combination hn * (-1) - b1, ?_, ?_⟩
    · linear_combination b2 + ho
    · linear_combination b2 - ho
  have e1 : D.1 = A.1 + y1 := by linarith
  have e2 : D.2 = A.2 + y2 := by linarith
  have eC1 : C.1 = A.1 + x1 + y1 := by rw [hx1, hy1]; ring
  have eC2 : C.2 = A.2 + x2 + y2 := by rw [hx2, hy2]; ring
  have eB1 : B.1 = A.1 + x1 := by rw [hx1]; ring
  have eB2 : B.2 = A.2 + x2 := by rw [hx2]; ring
  have hx0 : (x1, x2) ≠ (0, 0) := by
    intro h; have p := congrArg Prod.fst h; have q := congrArg Prod.snd h
    simp only at p q; rw [p, q] at hn; nlinarith
  by_cases hc : y1 + x2 = 0 ∧ y2 - x1 = 0
  · left
    refine ⟨x1, x2, hx0, ?_, ?_, ?_⟩ <;> ext <;> simp only <;> linarith [hc.1, hc.2]
  · right
    have hc' : y1 - x2 = 0 ∧ y2 + x1 = 0 := by
      obtain ⟨f1, f2, f3, f4⟩ := hfac
      by_cases p : y1 + x2 = 0
      · have q : y2 - x1 ≠ 0 := fun q => hc ⟨p, q⟩
        exact ⟨(mul_eq_zero.1 f4).resolve_right q, (mul_eq_zero.1 f2).resolve_left q⟩
      · exact ⟨(mul_eq_zero.1 f1).resolve_left p, (mul_eq_zero.1 f3).resolve_left p⟩
    refine ⟨x1, x2, hx0, ?_, ?_, ?_⟩ <;> ext <;> simp only <;> linarith [hc'.1, hc'.2]

/-! ### Squares around a disc (sector lemma) -/

/-- If `Z` lies on the segment `A B` and both ends are at distance `≥ r` from `Z`, then
`|AB| ≥ 2 r`. -/
theorem side_through_centre {A B Z : Plane} {r t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hZ : Z = (A.1 + t * (B.1 - A.1), A.2 + t * (B.2 - A.2)))
    (hA : r ^ 2 ≤ sqd A Z) (hB : r ^ 2 ≤ sqd B Z) : (2 * r) ^ 2 ≤ sqd A B := by
  have h1 : sqd A Z = t ^ 2 * sqd A B := by rw [hZ]; unfold sqd; ring
  have h2 : sqd B Z = (1 - t) ^ 2 * sqd A B := by rw [hZ]; unfold sqd; ring
  rw [h1] at hA; rw [h2] at hB
  have h0 := sqd_nonneg A B
  rcases le_total t (1 / 2) with h | h
  · have : t ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  · have : (1 - t) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith

/-- If `Z` lies in the closed square `A B C D` and every vertex is at distance `≥ r` from `Z`, then
the side is at least `√2 r`. -/
theorem side_of_central {A B C D Z : Plane} {r s t : ℝ} (h : IsSquare4 A B C D)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hZ : Z = (A.1 + s * (B.1 - A.1) + t * (D.1 - A.1), A.2 + s * (B.2 - A.2) + t * (D.2 - A.2)))
    (hA : r ^ 2 ≤ sqd A Z) (hB : r ^ 2 ≤ sqd B Z) (hC : r ^ 2 ≤ sqd C Z) (hD : r ^ 2 ≤ sqd D Z) :
    2 * r ^ 2 ≤ sqd A B := by
  obtain ⟨u, v, -, rfl, rfl, rfl⟩ := h
  have e : sqd A (A.1 + u, A.2 + v) = u ^ 2 + v ^ 2 := by unfold sqd; ring
  have eA : sqd A Z = (s ^ 2 + t ^ 2) * (u ^ 2 + v ^ 2) := by rw [hZ]; unfold sqd; ring
  have eB : sqd (A.1 + u, A.2 + v) Z = ((1 - s) ^ 2 + t ^ 2) * (u ^ 2 + v ^ 2) := by
    rw [hZ]; unfold sqd; ring
  have eC : sqd (A.1 + u - v, A.2 + v + u) Z = ((1 - s) ^ 2 + (1 - t) ^ 2) * (u ^ 2 + v ^ 2) := by
    rw [hZ]; unfold sqd; ring
  have eD : sqd (A.1 - v, A.2 + u) Z = (s ^ 2 + (1 - t) ^ 2) * (u ^ 2 + v ^ 2) := by
    rw [hZ]; unfold sqd; ring
  rw [e]; rw [eA] at hA; rw [eB] at hB; rw [eC] at hC; rw [eD] at hD
  have hL : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  rcases le_total s (1 / 2) with h1 | h1 <;> rcases le_total t (1 / 2) with h2 | h2
  · have : s ^ 2 + t ^ 2 ≤ 1 / 2 := by nlinarith
    nlinarith
  · have : s ^ 2 + (1 - t) ^ 2 ≤ 1 / 2 := by nlinarith
    nlinarith
  · have : (1 - s) ^ 2 + t ^ 2 ≤ 1 / 2 := by nlinarith
    nlinarith
  · have : (1 - s) ^ 2 + (1 - t) ^ 2 ≤ 1 / 2 := by nlinarith
    nlinarith

/-! ### Non-collapsing limits -/

theorem continuous_sqd : Continuous fun p : Plane × Plane => sqd p.1 p.2 := by
  unfold sqd; fun_prop

/-- Injectivity modulus: points of a Jordan curve whose parameters are `≥ δ` apart are a definite
distance apart. -/
theorem JordanCurve.modulus_pos (γ : JordanCurve) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > 0, ∀ s t : T, δ ≤ dist s t → m ≤ sqd (γ.toFun s) (γ.toFun t) := by
  let K : Set (T × T) := {p | δ ≤ dist p.1 p.2}
  have hK : IsCompact K := (isClosed_le continuous_const (by fun_prop)).isCompact
  have hc : Continuous fun p : T × T => sqd (γ.toFun p.1) (γ.toFun p.2) :=
    continuous_sqd.comp ((γ.continuous'.comp continuous_fst).prodMk (γ.continuous'.comp continuous_snd))
  rcases K.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun s t hst => ?_⟩
    have : (s, t) ∈ K := hst
    rw [h] at this; exact absurd this (Set.notMem_empty _)
  · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn h hc.continuousOn
    refine ⟨_, sqd_pos (p := γ.toFun p.1) (q := γ.toFun p.2) ?_, fun s t hst => hmin (a := (s, t)) hst⟩
    intro e
    have : p.1 = p.2 := γ.injective' e
    have hp' : δ ≤ dist p.1 p.2 := hp
    rw [this, dist_self] at hp'; linarith

/-- Being a counter-clockwise square with squared side `≥ δ > 0` is a closed condition. -/
theorem isSquare4_of_tendsto {A B C D : ℕ → Plane} {a b c d : Plane}
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b)) (hC : Tendsto C atTop (𝓝 c))
    (hD : Tendsto D atTop (𝓝 d)) {δ : ℝ} (hδ : 0 < δ)
    (hS : ∀ k, IsSquare4 (A k) (B k) (C k) (D k)) (hs : ∀ k, δ ≤ sqd (A k) (B k)) :
    IsSquare4 a b c d ∧ δ ≤ sqd a b := by
  have hlb : δ ≤ sqd a b :=
    ge_of_tendsto' ((continuous_sqd.tendsto (a, b)).comp (hA.prodMk_nhds hB)) hs
  have a1 := (continuous_fst.tendsto a).comp hA
  have a2 := (continuous_snd.tendsto a).comp hA
  have b1 := (continuous_fst.tendsto b).comp hB
  have b2 := (continuous_snd.tendsto b).comp hB
  have hC1 : c.1 = b.1 - (b.2 - a.2) := by
    refine tendsto_nhds_unique ((continuous_fst.tendsto c).comp hC)
      ((b1.sub (b2.sub a2)).congr fun k => ?_)
    obtain ⟨u, v, -, h1, h2, -⟩ := hS k
    simp only [Function.comp, h1, h2]; ring
  have hC2 : c.2 = b.2 + (b.1 - a.1) := by
    refine tendsto_nhds_unique ((continuous_snd.tendsto c).comp hC)
      ((b2.add (b1.sub a1)).congr fun k => ?_)
    obtain ⟨u, v, -, h1, h2, -⟩ := hS k
    simp only [Function.comp, h1, h2]; ring
  have hD1 : d.1 = a.1 - (b.2 - a.2) := by
    refine tendsto_nhds_unique ((continuous_fst.tendsto d).comp hD)
      ((a1.sub (b2.sub a2)).congr fun k => ?_)
    obtain ⟨u, v, -, h1, -, h3⟩ := hS k
    simp only [Function.comp, h1, h3]; ring
  have hD2 : d.2 = a.2 + (b.1 - a.1) := by
    refine tendsto_nhds_unique ((continuous_snd.tendsto d).comp hD)
      ((a2.add (b1.sub a1)).congr fun k => ?_)
    obtain ⟨u, v, -, h1, -, h3⟩ := hS k
    simp only [Function.comp, h1, h3]; ring
  refine ⟨⟨b.1 - a.1, b.2 - a.2, ?_, ?_, ?_, ?_⟩, hlb⟩
  · intro h
    have h1 : b.1 - a.1 = 0 := congrArg Prod.fst h
    have h2 : b.2 - a.2 = 0 := congrArg Prod.snd h
    have h3 : sqd a b = (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by unfold sqd; ring
    rw [h3, h1, h2] at hlb
    linarith
  · exact Prod.ext (by simp) (by simp)
  · exact Prod.ext (by simp only; rw [hC1]; ring) (by simp only; rw [hC2]; ring)
  · exact Prod.ext hD1 hD2

/-- **No collapse ⇒ a square in the limit.**  If continuous loops `γₖ → γ` uniformly and every `γₖ`
carries a square of squared side `≥ δ > 0`, then so does `γ`. -/
theorem square_of_limit {γ : T → Plane} (hγ : Continuous γ) {g : ℕ → T → Plane}
    (hlim : TendstoUniformly g γ atTop) {δ : ℝ} (hδ : 0 < δ)
    (hsq : ∀ k, ∃ a b c d : T, IsSquare4 (g k a) (g k b) (g k c) (g k d) ∧
      δ ≤ sqd (g k a) (g k b)) :
    ∃ a b c d : T, IsSquare4 (γ a) (γ b) (γ c) (γ d) ∧ δ ≤ sqd (γ a) (γ b) := by
  choose a b c d hS hside using hsq
  obtain ⟨⟨x, y, z, w⟩, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq (fun k => (a k, b k, c k, d k))
  have conv : ∀ {f : ℕ → T} {y : T}, Tendsto (fun k => f (φ k)) atTop (𝓝 y) →
      Tendsto (fun k => g (φ k) (f (φ k))) atTop (𝓝 (γ y)) := by
    intro f y hf
    have hu : TendstoUniformly (fun k => g (φ k)) γ atTop := fun U hU =>
      hφ.tendsto_atTop.eventually (hlim U hU)
    exact hu.tendsto_comp hγ.continuousAt hf
  obtain ⟨h1, h'⟩ := Prod.tendsto_iff _ _ |>.1 hx
  obtain ⟨h2, h''⟩ := Prod.tendsto_iff _ _ |>.1 h'
  obtain ⟨h3, h4⟩ := Prod.tendsto_iff _ _ |>.1 h''
  exact ⟨x, y, z, w, isSquare4_of_tendsto (conv h1) (conv h2) (conv h3) (conv h4) hδ
    (fun k => hS (φ k)) (fun k => hside (φ k))⟩

/-- **Reduction of Toeplitz's conjecture to a quantitative statement.**  If every Jordan curve is a
uniform limit of loops whose squares do not collapse, then the conjecture holds. -/
theorem toeplitz_of_noncollapsing
    (h : ∀ γ : JordanCurve, ∃ (g : ℕ → T → Plane) (δ : ℝ), 0 < δ ∧
      TendstoUniformly g γ.toFun atTop ∧
      ∀ k, ∃ a b c d : T, IsSquare4 (g k a) (g k b) (g k c) (g k d) ∧ δ ≤ sqd (g k a) (g k b)) :
    Toeplitz := by
  intro γ
  obtain ⟨g, δ, hδ, hlim, hsq⟩ := h γ
  obtain ⟨a, b, c, d, hS, -⟩ := square_of_limit γ.continuous' hlim hδ hsq
  exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, _, ⟨c, rfl⟩, _, ⟨d, rfl⟩, hS⟩

/-! ### Robust squares (Theorem B), conditional on Brouwer's theorem -/

/-- Brouwer's fixed point theorem for boxes in `ℝⁿ` (classical; a hypothesis here). -/
def BrouwerBox (n : ℕ) : Prop :=
  ∀ (lo hi : Fin n → ℝ), (∀ i, lo i ≤ hi i) → ∀ f : (Fin n → ℝ) → (Fin n → ℝ),
    ContinuousOn f (Icc lo hi) → MapsTo f (Icc lo hi) (Icc lo hi) → ∃ x ∈ Icc lo hi, f x = x

/-- A transversal zero `t₀` of an affine system `L (t - t₀)` survives every continuous perturbation
`e` with `|(W e(t))ᵢ| ≤ ρᵢ` on the box of radii `ρ`, where `L W = 1`. -/
theorem robust_zero {n : ℕ} (hB : BrouwerBox n)
    (L W : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (hLW : ∀ y, L (W y) = y)
    (hW : Continuous W) (t₀ ρ : Fin n → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (e : (Fin n → ℝ) → (Fin n → ℝ)) (he : ContinuousOn e (Icc (t₀ - ρ) (t₀ + ρ)))
    (hb : ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), ∀ i, |W (e t) i| ≤ ρ i) :
    ∃ t ∈ Icc (t₀ - ρ) (t₀ + ρ), L (t - t₀) + e t = 0 := by
  obtain ⟨t, ht, hfix⟩ := hB (t₀ - ρ) (t₀ + ρ)
    (fun i => by simp only [Pi.sub_apply, Pi.add_apply]; linarith [hρ i])
    (fun t => t₀ - W (e t)) (continuousOn_const.sub (hW.comp_continuousOn he)) (by
      intro t ht
      have := hb t ht
      constructor <;> intro i <;> simp only [Pi.sub_apply, Pi.add_apply] <;>
        linarith [abs_le.1 (this i)])
  refine ⟨t, ht, ?_⟩
  have h1 : W (e t) = t₀ - t := by
    have h : t₀ - W (e t) = t := hfix
    exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.1 h).symm
  have h2 : t - t₀ = -W (e t) := by rw [h1, neg_sub]
  rw [h2, map_neg, hLW, neg_add_cancel]

end InscribedSquare

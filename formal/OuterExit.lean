module

public import StripGap
public import NonRoundRing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Closing a round packet at its outer or inner end

Lemmas `lem:cx-square`, `lem:cx-four`, Proposition `prop:cx-return` and Theorems `thm:cx-fermat`, `thm:cx-corridor` of the manuscript.
A level of a path in `ℂ \ {0}` is a continuous argument (`IsLevel`).

A. Squares with prescribed moduli.
* `square_of_moduli` (1): the square whose vertices have the squared moduli `x₀, x₁, x₁ + x₃ - x₀, x₃` (British flag) and the arguments `θ₀ + b_k`.
* `delta_sign` (2): `δ = b₂ - b₁ - b₃` satisfies `|δ| < π/2` and has the sign of `(x₀ - M)(x₁ - x₃)`, also after multiplication of `ξ` by a
  positive number.
* `abs_ba_le`, `beta_lt_pi` (3): `|b_k| ≤ β_κ < π`.  `norm_xi_le`, `ratio_bound` (4): the ratio `3 + 2√2`.

B. Four paths.
* `four_paths`: Lemma `lem:cx-four`, for paths on arbitrary parameter intervals.  `common_zero`: its topological part.

C. Fermat packets.
* `first_return`: Proposition `prop:cx-return`.  Its last statement is `xi_le_of_annulus` with `ratio_bound`.
* `packet_closed`: the common core of both parts of the theorem, for paths with a level.
* `fermat_outer`, `fermat_inner`: Theorem `thm:cx-fermat` (1), (2), for the two arcs `± √(c u) e^{iu}` and an arbitrary exit arc.
  `fermat_outer_jordan`, `fermat_inner_jordan`: the same for a Jordan curve that contains these arcs.
* `exists_level`, `IsLevel.sub_const`: every path in `ℂ \ {0}` has a level, unique up to a multiple of `2 π`.

D. `corridor`, `corridor_annulus`: Theorem `thm:cx-corridor`; the second one contains its last statement.

Witnesses: `wit` is an explicit closed path (two opposite Fermat arcs with `100 ≤ |z|² ≤ 100 + 10 π`, closed by half circles) and `witCurve` the
Jordan curve.  `witness_outer`, `witness_inner` and the examples show that it satisfies all hypotheses of the results of C and D.  There are separate
examples for A and B.

Differences from the text.
* The text uses the mapping degree for `lem:cx-four`.  Here the Poincaré--Miranda theorem is applied to `E + N (|h₁| + |h₂| + |h₃|)(2s - 1)`, `N` large.
* The text shows with the Jordan curve theorem that the offset `ϖ` of the second arm is `± π`.  This is not proved here and not needed: `ϖ` is any
  odd multiple of `π`, and if `ϖ ≥ 7 π`, the reversed path, rotated by `π`, is used.
* In `first_return` neither the monotonicity of `θ` on the first arc nor its length `≥ 7 π` is assumed.

Assumed: Brouwer's fixed point theorem for boxes in `ℝ⁴` (`BrouwerBox 4`, a typed hypothesis).

Not formalized: Corollary `cor:cx-dich`, Lemma `lem:cx-tube`, Theorems `thm:cx-far` and `thm:cx-rough`, Corollaries `cor:cx-wide` and `cor:cx-annulus`,
and the remarks on sharpness.
No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Set
open Complex (I)

namespace InscribedSquare.OuterExit

open Nonround (SqC)

/-! ### A. Squares with prescribed moduli (Lemma `lem:cx-square`) -/

/-- The number `ξ = ((x₀ - M) - (i/2)(x₁ - x₃)) / M` with `M = (x₁ + x₃)/2`. -/
noncomputable def xi (x₀ x₁ x₃ : ℝ) : ℂ := ⟨(x₀ - (x₁ + x₃) / 2) / ((x₁ + x₃) / 2), -((x₁ - x₃) / 2) / ((x₁ + x₃) / 2)⟩

/-- The solution `x = ξ / (1 + √(1 - |ξ|²))` of `ξ = 2 x / (1 + |x|²)` with `|x| < 1`. -/
noncomputable def half (ξ : ℂ) : ℂ := ((1 / (1 + √(1 - ‖ξ‖ ^ 2)) : ℝ) : ℂ) * ξ

/-- The angles `g_k = arg (1 + i^k x)`. -/
noncomputable def ga (x : ℂ) (k : Fin 4) : ℝ := (1 + I ^ (k : ℕ) * x).arg

/-- The angles `b_k = g_k - g_0` of the vertices of the square, seen from `0` and relative to the vertex `z₀`. -/
noncomputable def ba (ξ : ℂ) (k : Fin 4) : ℝ := ga (half ξ) k - ga (half ξ) 0

/-- The bound `β_κ = 2 arcsin (κ / (1 + √(1 - κ²)))` for `|b_k|`. -/
noncomputable def beta (κ : ℝ) : ℝ := 2 * Real.arcsin (κ / (1 + √(1 - κ ^ 2)))

/-- `ξ min(1, κ/|ξ|)`, written without a case distinction at `ξ = 0`. -/
noncomputable def clamp (κ : ℝ) (ξ : ℂ) : ℂ := ((κ / max κ ‖ξ‖ : ℝ) : ℂ) * ξ

theorem ba_zero (ξ : ℂ) : ba ξ 0 = 0 := sub_self _

theorem half_zero : half 0 = 0 := by simp [half]

theorem half_eq_zero {ξ : ℂ} : half ξ = 0 ↔ ξ = 0 := by
  have : (1 / (1 + √(1 - ‖ξ‖ ^ 2)) : ℝ) ≠ 0 := by positivity
  simp only [half, mul_eq_zero, Complex.ofReal_eq_zero, this, false_or]

theorem norm_half (ξ : ℂ) : ‖half ξ‖ = ‖ξ‖ / (1 + √(1 - ‖ξ‖ ^ 2)) := by
  rw [half, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring

theorem norm_half_le {ξ : ℂ} {κ : ℝ} (h : ‖ξ‖ ≤ κ) : ‖half ξ‖ ≤ κ / (1 + √(1 - κ ^ 2)) := by
  have h0 := norm_nonneg ξ
  rw [norm_half]
  have h1 : √(1 - κ ^ 2) ≤ √(1 - ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  exact div_le_div₀ (h0.trans h) h (by positivity) (by linarith)

theorem ratio_lt {κ : ℝ} (h1 : κ < 1) : κ / (1 + √(1 - κ ^ 2)) < 1 := by
  rw [div_lt_one (by positivity)]
  linarith [Real.sqrt_nonneg (1 - κ ^ 2)]

theorem norm_half_lt {ξ : ℂ} (h : ‖ξ‖ < 1) : ‖half ξ‖ < 1 := (norm_half_le le_rfl).trans_lt (ratio_lt h)

/-- (3), second half: `β_κ < π`. -/
theorem beta_lt_pi {κ : ℝ} (h1 : κ < 1) : beta κ < Real.pi := by
  have : Real.arcsin (κ / (1 + √(1 - κ ^ 2))) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 (ratio_lt h1)
  unfold beta; linarith

theorem beta_nonneg {κ : ℝ} (h0 : 0 ≤ κ) : 0 ≤ beta κ := by
  have : 0 ≤ Real.arcsin (κ / (1 + √(1 - κ ^ 2))) := Real.arcsin_nonneg.2 (by positivity)
  unfold beta; linarith

theorem norm_I_pow_mul (k : ℕ) (x : ℂ) : ‖I ^ k * x‖ = ‖x‖ := by simp

theorem re_pos {y : ℂ} (h : ‖y‖ < 1) : 0 < (1 + y).re := by
  have := (abs_le.1 (Complex.abs_re_le_norm y)).1
  simp only [Complex.add_re, Complex.one_re]; linarith

/-- `|arg (1 + y)| ≤ arcsin |y|`. -/
theorem abs_arg_le {y : ℂ} (h : ‖y‖ < 1) : |(1 + y).arg| ≤ Real.arcsin ‖y‖ := by
  have hp := re_pos h
  have h1 : |(1 + y).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hp)
  have h2 : (1 + y) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
  have h3 : 0 < ‖1 + y‖ := norm_pos_iff.2 h2
  have h0 := norm_nonneg y
  have e1 : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have e2 : ‖1 + y‖ ^ 2 = (1 + y.re) ^ 2 + y.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h4 : |y.im| ≤ ‖y‖ * ‖1 + y‖ := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, e2, e1]
    nlinarith [sq_nonneg (y.re + (y.re ^ 2 + y.im ^ 2))]
  have h5 : |Real.sin (1 + y).arg| ≤ ‖y‖ := by
    rw [Complex.sin_arg, abs_div, abs_of_pos h3, div_le_iff₀ h3]
    simpa using h4
  have h6 := abs_lt.1 h1
  rw [abs_le] at h5 ⊢
  constructor
  · rw [← Real.arcsin_neg, Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]; exact h5.1
  · rw [Real.le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ ⟨by linarith, h.le⟩]; exact h5.2

/-- `|g_k| < π/2`. -/
theorem abs_ga_lt {x : ℂ} (h : ‖x‖ < 1) (k : Fin 4) : |ga x k| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_pos (by rwa [norm_I_pow_mul])))

/-- (3): `|b_k| ≤ β_κ` if `|ξ| ≤ κ < 1`. -/
theorem abs_ba_le {ξ : ℂ} {κ : ℝ} (h : ‖ξ‖ ≤ κ) (h1 : κ < 1) (k : Fin 4) : |ba ξ k| ≤ beta κ := by
  have h2 : ∀ k, |ga (half ξ) k| ≤ Real.arcsin (κ / (1 + √(1 - κ ^ 2))) := fun k => by
    have h3 : ‖I ^ (k : ℕ) * half ξ‖ = ‖half ξ‖ := norm_I_pow_mul _ _
    refine (abs_arg_le (by rw [h3]; exact norm_half_lt (h.trans_lt h1))).trans ?_
    rw [h3]; exact Real.monotone_arcsin (norm_half_le h)
  have h3 := abs_le.1 (h2 k)
  have h4 := abs_le.1 (h2 0)
  unfold ba beta
  rw [abs_le]; constructor <;> linarith

theorem ga_one (x : ℂ) : ga x 1 = (1 + I * x).arg := by simp [ga]
theorem ga_two (x : ℂ) : ga x 2 = (1 - x).arg := by simp [ga, sub_eq_add_neg]
theorem ga_three (x : ℂ) : ga x 3 = (1 - I * x).arg := by
  simp only [ga]
  have : I ^ ((3 : Fin 4) : ℕ) = -I := by simp [pow_succ]
  rw [this]; congr 1; ring

/-- (2) for `x`: `δ = g₀ + g₂ - g₁ - g₃` satisfies `|δ| < π/2` and has the sign of `- Re x · Im x`. -/
theorem delta_aux {x : ℂ} (h : ‖x‖ < 1) :
    |ga x 0 + ga x 2 - ga x 1 - ga x 3| < Real.pi / 2 ∧
    (0 < ga x 0 + ga x 2 - ga x 1 - ga x 3 ↔ x.re * x.im < 0) ∧ (ga x 0 + ga x 2 - ga x 1 - ga x 3 < 0 ↔ 0 < x.re * x.im) := by
  have g0 : ga x 0 = (1 + x).arg := by simp [ga]
  have b := fun k => abs_lt.1 (abs_ga_lt h k)
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3
  have ne : ∀ y : ℂ, ‖y‖ < 1 → 1 + y ≠ 0 := fun y hy h0 => by have := re_pos hy; rw [h0] at this; simp at this
  have n0 := ne x h
  have n2 : 1 - x ≠ 0 := by rw [sub_eq_add_neg]; exact ne _ (by rwa [norm_neg])
  have n1 : 1 + I * x ≠ 0 := ne _ (by simpa using h)
  have n3 : 1 - I * x ≠ 0 := by rw [sub_eq_add_neg]; exact ne _ (by simpa using h)
  have w1 : ‖x * x‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg x]
  have pm : 0 < (1 - x * x).re := by rw [sub_eq_add_neg]; exact re_pos (by rwa [norm_neg])
  have pp : 0 < (1 + x * x).re := re_pos w1
  have nm : (1 - x * x) ≠ 0 := fun h0 => by rw [h0] at pm; simp at pm
  have np : (1 + x * x) ≠ 0 := fun h0 => by rw [h0] at pp; simp at pp
  have am := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl pm))
  have ap := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl pp))
  rw [ga_one] at *; rw [ga_two] at *; rw [ga_three] at *; rw [g0] at *
  have e1 : (1 + x).arg + (1 - x).arg = (1 - x * x).arg := by
    rw [← (Complex.arg_mul_eq_add_arg_iff n0 n2).2 ⟨by linarith, by linarith⟩]; congr 1; ring
  have e2 : (1 + I * x).arg + (1 - I * x).arg = (1 + x * x).arg := by
    rw [← (Complex.arg_mul_eq_add_arg_iff n1 n3).2 ⟨by linarith, by linarith⟩]; congr 1
    linear_combination (-x * x) * Complex.I_sq
  have e3 : ((starRingEnd ℂ) (1 + x * x)).arg = -(1 + x * x).arg := by
    rw [Complex.arg_conj, ite_eq_right]; intro h0; linarith [Real.pi_pos]
  have nc : (starRingEnd ℂ) (1 + x * x) ≠ 0 := (map_ne_zero _).2 np
  have e4 : (1 + x).arg + (1 - x).arg - (1 + I * x).arg - (1 - I * x).arg = ((1 - x * x) * (starRingEnd ℂ) (1 + x * x)).arg := by
    rw [(Complex.arg_mul_eq_add_arg_iff nm nc).2 (by rw [e3]; exact ⟨by linarith, by linarith⟩), e3]; linarith
  set P := (1 - x * x) * (starRingEnd ℂ) (1 + x * x) with hP
  have hn : x.re ^ 2 + x.im ^ 2 < 1 := by
    have : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg x]
  have r1 : 0 < P.re := by
    have : P.re = 1 - (x.re ^ 2 + x.im ^ 2) ^ 2 := by rw [hP]; simp; ring
    rw [this]; nlinarith [sq_nonneg x.re, sq_nonneg x.im]
  have r2 : P.im = -4 * (x.re * x.im) := by rw [hP]; simp; ring
  rw [e4]
  have h5 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl r1)
  refine ⟨h5, ?_, ?_⟩
  · constructor
    · intro h0
      by_contra hc
      have : P.im ≤ 0 := by rw [r2]; linarith
      rcases this.lt_or_eq with h6 | h6
      · linarith [Complex.arg_neg_iff.2 h6]
      · rw [Complex.arg_eq_zero_iff.2 ⟨r1.le, h6⟩] at h0; exact lt_irrefl _ h0
    · intro h0
      have h6 : 0 < P.im := by rw [r2]; linarith
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h6.le) fun h7 => ?_
      have := (Complex.arg_eq_zero_iff.1 h7.symm).2; linarith
  · rw [Complex.arg_neg_iff, r2]; constructor <;> intro h0 <;> linarith

theorem xi_re_im (x₀ x₁ x₃ : ℝ) : (xi x₀ x₁ x₃).re * (xi x₀ x₁ x₃).im = -((x₀ - (x₁ + x₃) / 2) * (x₁ - x₃)) * (1 / 2 * ((x₁ + x₃) / 2)⁻¹ ^ 2) := by
  simp only [xi]; ring

theorem norm_clamp_le {κ : ℝ} (h : 0 < κ) (ξ : ℂ) : ‖clamp κ ξ‖ ≤ κ := by
  have h1 : 0 < max κ ‖ξ‖ := lt_max_of_lt_left h
  rw [clamp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ h1]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) h.le

theorem clamp_eq {κ : ℝ} (h : 0 < κ) {ξ : ℂ} (h1 : ‖ξ‖ ≤ κ) : clamp κ ξ = ξ := by
  rw [clamp, max_eq_left h1, div_self h.ne']; simp

/-- (2): `δ = b₂ - b₁ - b₃` satisfies `|δ| < π/2` and has the sign of `(x₀ - M)(x₁ - x₃)`. Here `ξ` is multiplied by any positive number `r`
with `|r ξ| < 1`. -/
theorem delta_sign {x₀ x₁ x₃ r : ℝ} (hM : 0 < x₁ + x₃) (hr : 0 < r) (h : ‖(r : ℂ) * xi x₀ x₁ x₃‖ < 1) :
    let δ := ba ((r : ℂ) * xi x₀ x₁ x₃) 2 - ba ((r : ℂ) * xi x₀ x₁ x₃) 1 - ba ((r : ℂ) * xi x₀ x₁ x₃) 3
    |δ| < Real.pi / 2 ∧ (0 < δ ↔ 0 < (x₀ - (x₁ + x₃) / 2) * (x₁ - x₃)) ∧ (δ < 0 ↔ (x₀ - (x₁ + x₃) / 2) * (x₁ - x₃) < 0) := by
  intro δ
  set ξ := (r : ℂ) * xi x₀ x₁ x₃ with hξ
  have e : δ = ga (half ξ) 0 + ga (half ξ) 2 - ga (half ξ) 1 - ga (half ξ) 3 := by simp only [δ, ba]; ring
  obtain ⟨h1, h2, h3⟩ := delta_aux (norm_half_lt h)
  rw [← e] at h1 h2 h3
  obtain ⟨q, hq, e2⟩ : ∃ q > 0, (half ξ).re * (half ξ).im = -((x₀ - (x₁ + x₃) / 2) * (x₁ - x₃)) * q := by
    refine ⟨(1 / (1 + √(1 - ‖ξ‖ ^ 2)) * r) ^ 2 * (1 / 2 * ((x₁ + x₃) / 2)⁻¹ ^ 2), by positivity, ?_⟩
    have : half ξ = ((1 / (1 + √(1 - ‖ξ‖ ^ 2)) * r : ℝ) : ℂ) * xi x₀ x₁ x₃ := by rw [half]; nth_rw 2 [hξ]; push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination (1 / (1 + √(1 - ‖ξ‖ ^ 2)) * r) ^ 2 * xi_re_im x₀ x₁ x₃
  rw [e2] at h2 h3
  refine ⟨h1, h2.trans ?_, h3.trans ?_⟩
  · constructor <;> intro h0
    · by_contra hc; nlinarith
    · nlinarith
  · constructor <;> intro h0
    · by_contra hc; nlinarith
    · nlinarith

/-- The squared moduli `x₀, x₁, x₁ + x₃ - x₀, x₃` of the vertices. The third one is the British flag relation. -/
def moduli (x₀ x₁ x₃ : ℝ) : Fin 4 → ℝ := ![x₀, x₁, x₁ + x₃ - x₀, x₃]

/-- (1): if `|ξ| < 1`, the four points with the squared moduli `x₀, x₁, x₁ + x₃ - x₀, x₃` and the arguments `θ₀ + b_k` are the vertices
`m + i^k v` of a square with `|v| < |m|`; it is a point only if `ξ = 0`. The squared moduli are positive. -/
theorem square_of_moduli {x₀ x₁ x₃ : ℝ} (hM : 0 < x₁ + x₃) (h : ‖xi x₀ x₁ x₃‖ < 1) (θ₀ : ℝ) :
    ∃ m v : ℂ, ‖v‖ < ‖m‖ ∧ (v = 0 ↔ xi x₀ x₁ x₃ = 0) ∧ ∀ k : Fin 4, 0 < moduli x₀ x₁ x₃ k ∧
      m + I ^ (k : ℕ) * v = (√(moduli x₀ x₁ x₃ k) : ℂ) * Complex.exp ((θ₀ + ba (xi x₀ x₁ x₃) k : ℝ) * I) := by
  set ξ := xi x₀ x₁ x₃ with hξ
  set M := (x₁ + x₃) / 2 with hMd
  have M0 : 0 < M := by positivity
  set s := √(1 - ‖ξ‖ ^ 2) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = 1 - ‖ξ‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg ξ])
  set x := half ξ with hx
  have xq : x = ((1 / (1 + s) : ℝ) : ℂ) * ξ := rfl
  have x1 : ‖x‖ < 1 := norm_half_lt h
  have nx : 1 + ‖x‖ ^ 2 = 2 / (1 + s) := by
    rw [hx, norm_half, ← hs, div_pow]; field_simp; nlinarith
  have key : ∀ k : Fin 4, M * (1 + s) / 2 * ‖1 + I ^ (k : ℕ) * x‖ ^ 2 = moduli x₀ x₁ x₃ k := fun k => by
    have e1 : ‖1 + I ^ (k : ℕ) * x‖ ^ 2 = 2 / (1 + s) * (1 + (I ^ (k : ℕ) * ξ).re) := by
      have : ‖1 + I ^ (k : ℕ) * x‖ ^ 2 = 1 + ‖I ^ (k : ℕ) * x‖ ^ 2 + 2 * (I ^ (k : ℕ) * x).re := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]; ring
      have e2 : I ^ (k : ℕ) * x = ((1 / (1 + s) : ℝ) : ℂ) * (I ^ (k : ℕ) * ξ) := by rw [xq]; ring
      rw [this, norm_I_pow_mul, nx, e2, Complex.re_ofReal_mul]; ring
    have e3 : M * (1 + s) / 2 * ‖1 + I ^ (k : ℕ) * x‖ ^ 2 = M * (1 + (I ^ (k : ℕ) * ξ).re) := by
      rw [e1]; have : 1 + s ≠ 0 := by positivity
      field_simp
    rw [e3]
    fin_cases k <;> simp [moduli, hξ, xi, pow_succ, ← hMd] <;> field_simp <;> rw [hMd] <;> ring
  have pos : ∀ k : Fin 4, 0 < moduli x₀ x₁ x₃ k := fun k => by
    rw [← key k]
    have : 0 < ‖1 + I ^ (k : ℕ) * x‖ := norm_pos_iff.2 fun h0 => by
      have := re_pos (y := I ^ (k : ℕ) * x) (by rwa [norm_I_pow_mul]); rw [h0] at this; simp at this
    positivity
  have μ0 : 0 < M * (1 + s) / 2 := by positivity
  set m : ℂ := (√(M * (1 + s) / 2) : ℂ) * Complex.exp ((θ₀ - ga x 0 : ℝ) * I) with hm
  have nm : 0 < ‖m‖ := by
    rw [hm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    exact norm_pos_iff.2 (Real.sqrt_pos.2 μ0).ne'
  refine ⟨m, x * m, ?_, ?_, fun k => ⟨pos k, ?_⟩⟩
  · rw [norm_mul]; nlinarith
  · rw [mul_eq_zero, or_iff_left (norm_pos_iff.1 nm)]; exact half_eq_zero
  · have e1 : m + I ^ (k : ℕ) * (x * m) = m * (1 + I ^ (k : ℕ) * x) := by ring
    have e2 : (1 + I ^ (k : ℕ) * x) = (‖1 + I ^ (k : ℕ) * x‖ : ℂ) * Complex.exp ((ga x k : ℝ) * I) :=
      (Complex.norm_mul_exp_arg_mul_I _).symm
    have e3 : √(moduli x₀ x₁ x₃ k) = √(M * (1 + s) / 2) * ‖1 + I ^ (k : ℕ) * x‖ := by
      rw [← key k, Real.sqrt_mul μ0.le, Real.sqrt_sq (norm_nonneg _)]
    have e4 : ((θ₀ + ba ξ k : ℝ) : ℂ) * I = ((θ₀ - ga x 0 : ℝ) : ℂ) * I + ((ga x k : ℝ) : ℂ) * I := by
      simp only [ba, ← hx]; push_cast; ring
    rw [e1, e2, e3, e4, Complex.exp_add, hm]; push_cast; ring

/-- The points `m + i^k v`, `v ≠ 0`, are the vertices of a square in counter-clockwise order. -/
theorem sqC_of_center {m v : ℂ} (hv : v ≠ 0) {z : Fin 4 → ℂ} (h : ∀ k : Fin 4, z k = m + I ^ (k : ℕ) * v) : SqC (z 0) (z 1) (z 2) (z 3) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul] at h0 h1 h2
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [e3] at h3
  refine ⟨fun e => hv ?_, ?_, ?_⟩
  · rw [h0, h1] at e
    have : (I - 1) * v = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h5 | h5
    · have := congrArg Complex.im h5; simp at this
    · exact h5
  · rw [h0, h1, h2]; ring
  · rw [h0, h1, h3]; linear_combination (I * v - v) * Complex.I_sq

/-- (4): if `x₀, x₁, x₃` and `x₂ = x₁ + x₃ - x₀` are in `[r, R]`, then `|ξ| ≤ √2 (R - r)/(R + r)`. -/
theorem norm_xi_le {x₀ x₁ x₃ r R : ℝ} (hr : 0 < r) (h0 : x₀ ∈ Icc r R) (h1 : x₁ ∈ Icc r R) (h3 : x₃ ∈ Icc r R)
    (h2 : x₁ + x₃ - x₀ ∈ Icc r R) : ‖xi x₀ x₁ x₃‖ ≤ √2 * ((R - r) / (R + r)) := by
  have rR : r ≤ R := h0.1.trans h0.2
  set M := (x₁ + x₃) / 2 with hM
  have M0 : 0 < M := by linarith [h1.1, h3.1]
  have Q : ∀ y, |y| ≤ M - r → |y| ≤ R - M → |y / M| ≤ (R - r) / (R + r) := fun y a b => by
    rw [abs_div, abs_of_pos M0, div_le_div_iff₀ M0 (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left a (hr.le.trans rR), mul_le_mul_of_nonneg_left b hr.le]
  have q1 : |(xi x₀ x₁ x₃).re| ≤ (R - r) / (R + r) := Q (x₀ - M) (abs_le.2 ⟨by linarith [h0.1, h2.2, h2.1], by linarith [h0.1, h2.2, h2.1]⟩)
    (abs_le.2 ⟨by linarith [h0.1, h2.2, h2.1], by linarith [h0.2, h2.2, h2.1]⟩)
  have q2 : |(xi x₀ x₁ x₃).im| ≤ (R - r) / (R + r) := Q (-((x₁ - x₃) / 2))
    (abs_le.2 ⟨by linarith [h1.1, h1.2, h3.1, h3.2], by linarith [h1.1, h1.2, h3.1, h3.2]⟩)
    (abs_le.2 ⟨by linarith [h1.1, h1.2, h3.1, h3.2], by linarith [h1.1, h1.2, h3.1, h3.2]⟩)
  have q0 : 0 ≤ (R - r) / (R + r) := (abs_nonneg _).trans q1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt zero_le_two, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_le_sq' (by linarith [(abs_le.1 q1).1]) (abs_le.1 q1).2, sq_le_sq' (by linarith [(abs_le.1 q2).1]) (abs_le.1 q2).2]

/-- (4), second half: `√2 (R - r)/(R + r) < 1` if `R < (3 + 2√2) r`. -/
theorem ratio_bound {r R : ℝ} (hr : 0 < r) (rR : r ≤ R) (h : R < (3 + 2 * √2) * r) : √2 * ((R - r) / (R + r)) < 1 := by
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have s1 : 1 < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  rw [← mul_div_assoc, div_lt_one (by linarith)]
  nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 s1)]

/-! ### B. Four paths (Lemma `lem:cx-four`) -/

/-- A continuous function that is negative at the zeros of `S ≥ 0` is at most `N S`. -/
theorem le_mul_of_neg {α : Type*} [TopologicalSpace α] [T2Space α] {K : Set α} (hK : IsCompact K) {S E : α → ℝ} (cS : ContinuousOn S K)
    (cE : ContinuousOn E K) (hS : ∀ u ∈ K, 0 ≤ S u) (h : ∀ u ∈ K, S u = 0 → E u < 0) : ∃ N, 0 ≤ N ∧ ∀ u ∈ K, E u ≤ N * S u := by
  have cK : IsCompact (K ∩ E ⁻¹' Ici 0) := hK.of_isClosed_subset (cE.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici) inter_subset_left
  rcases (K ∩ E ⁻¹' Ici 0).eq_empty_or_nonempty with he | hne
  · refine ⟨0, le_rfl, fun u hu => ?_⟩
    rw [zero_mul]
    by_contra hc
    have : u ∈ K ∩ E ⁻¹' Ici 0 := ⟨hu, (not_le.1 hc).le⟩
    rw [he] at this; exact this
  · obtain ⟨u₀, hu₀, hmin⟩ := cK.exists_isMinOn hne (cS.mono inter_subset_left)
    obtain ⟨u₁, hu₁, hmax⟩ := cK.exists_isMaxOn hne (cE.mono inter_subset_left)
    have m0 : 0 < S u₀ := lt_of_le_of_ne (hS _ hu₀.1) fun h0 => absurd (h _ hu₀.1 h0.symm) (not_lt.2 hu₀.2)
    have E0 : 0 ≤ E u₁ := hu₁.2
    refine ⟨E u₁ / S u₀, by positivity, fun u hu => ?_⟩
    rcases lt_or_ge (E u) 0 with h1 | h1
    · exact h1.le.trans (mul_nonneg (by positivity) (hS u hu))
    · have h2 : S u₀ ≤ S u := hmin ⟨hu, h1⟩
      have h3 : E u ≤ E u₁ := hmax ⟨hu, h1⟩
      calc E u ≤ E u₁ := h3
        _ = E u₁ / S u₀ * S u₀ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The topological part of the four paths lemma.** On the unit cube of `ℝ⁴` let `h 0, h 1, h 2` have the signs of the Poincaré--Miranda theorem
in the last three coordinates. If `E < 0` at their common zeros with `u 0 = 0` and `E > 0` at their common zeros with `u 0 = 1`, then
`h 0, h 1, h 2, E` have a common zero. (The text uses the degree; here the Poincaré--Miranda theorem is applied to
`E + N (|h 0| + |h 1| + |h 2|) (2 u 0 - 1)` with a large number `N`.) -/
theorem common_zero (hB : BrouwerBox 4) {h : Fin 3 → (Fin 4 → ℝ) → ℝ} {E : (Fin 4 → ℝ) → ℝ} (ch : ∀ k, ContinuousOn (h k) (Icc 0 1))
    (cE : ContinuousOn E (Icc 0 1)) (h0 : ∀ u ∈ Icc (0 : Fin 4 → ℝ) 1, ∀ k, u k.succ = 0 → h k u ≤ 0)
    (h1 : ∀ u ∈ Icc (0 : Fin 4 → ℝ) 1, ∀ k, u k.succ = 1 → 0 ≤ h k u)
    (e0 : ∀ u ∈ Icc (0 : Fin 4 → ℝ) 1, (∀ k, h k u = 0) → u 0 = 0 → E u < 0)
    (e1 : ∀ u ∈ Icc (0 : Fin 4 → ℝ) 1, (∀ k, h k u = 0) → u 0 = 1 → 0 < E u) :
    ∃ u ∈ Icc (0 : Fin 4 → ℝ) 1, (∀ k, h k u = 0) ∧ E u = 0 := by
  let S : (Fin 4 → ℝ) → ℝ := fun u => ∑ k, |h k u|
  have cS : ContinuousOn S (Icc 0 1) := continuousOn_finsetSum _ fun k _ => (ch k).abs
  have S0 : ∀ u, 0 ≤ S u := fun u => Finset.sum_nonneg fun k _ => abs_nonneg _
  have Sz : ∀ u, S u = 0 → ∀ k, h k u = 0 := fun u hu k =>
    abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => abs_nonneg _).1 hu k (Finset.mem_univ k))
  have cF : ∀ r : ℝ, IsCompact (Icc (0 : Fin 4 → ℝ) 1 ∩ {u | u 0 = r}) := fun r =>
    isCompact_Icc.inter_right (isClosed_eq (continuous_apply 0) continuous_const)
  obtain ⟨N₀, hN₀, b0⟩ := le_mul_of_neg (cF 0) (cS.mono inter_subset_left) (cE.mono inter_subset_left) (fun u _ => S0 u)
    fun u hu hz => e0 u hu.1 (Sz u hz) hu.2
  obtain ⟨N₁, hN₁, b1⟩ := le_mul_of_neg (cF 1) (cS.mono inter_subset_left) (cE.neg.mono inter_subset_left) (fun u _ => S0 u)
    fun u hu hz => neg_neg_of_pos (e1 u hu.1 (Sz u hz) hu.2)
  let F : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun u => Fin.cons (E u + (N₀ + N₁) * S u * (2 * u 0 - 1)) fun k => h k u
  obtain ⟨u, hu, hz⟩ := Strip.poincare_miranda hB (F := F) (continuousOn_pi.2 fun i => by
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [F, Fin.cons_zero]
        exact cE.add ((continuousOn_const.mul cS).mul (Continuous.continuousOn (by fun_prop)))
      · simp only [F, Fin.cons_succ]; exact ch k)
    (fun u hu i => by
      refine Fin.cases (fun hi => ?_) (fun k hi => ?_) i
      · simp only [F, Fin.cons_zero, hi]
        nlinarith [b0 u ⟨hu, hi⟩, mul_nonneg hN₁ (S0 u)]
      · simp only [F, Fin.cons_succ]; exact h0 u hu k hi)
    (fun u hu i => by
      refine Fin.cases (fun hi => ?_) (fun k hi => ?_) i
      · simp only [F, Fin.cons_zero, hi]
        have := b1 u ⟨hu, hi⟩
        simp only [Pi.neg_apply] at this
        nlinarith [mul_nonneg hN₀ (S0 u)]
      · simp only [F, Fin.cons_succ]; exact h1 u hu k hi)
  have z1 : ∀ k, h k u = 0 := fun k => by simpa only [F, Fin.cons_succ, Pi.zero_apply] using congrFun hz k.succ
  refine ⟨u, hu, z1, ?_⟩
  have := congrFun hz 0
  have s0 : S u = 0 := Finset.sum_eq_zero fun k _ => by rw [z1 k, abs_zero]
  simpa only [F, Fin.cons_zero, Pi.zero_apply, s0, mul_zero, zero_mul, add_zero] using this

/-- `θ` is a level of the path `Λ` on `S`: `Λ` and `θ` are continuous on `S`, `Λ ≠ 0`, and `θ` is an argument of `Λ`. -/
structure IsLevel (Λ : ℝ → ℂ) (θ : ℝ → ℝ) (S : Set ℝ) : Prop where
  cont : ContinuousOn Λ S
  contLevel : ContinuousOn θ S
  ne : ∀ t ∈ S, Λ t ≠ 0
  polar : ∀ t ∈ S, Λ t = (‖Λ t‖ : ℂ) * Complex.exp ((θ t : ℝ) * I)

theorem IsLevel.mono {Λ : ℝ → ℂ} {θ : ℝ → ℝ} {S S' : Set ℝ} (h : IsLevel Λ θ S) (hs : S' ⊆ S) : IsLevel Λ θ S' :=
  ⟨h.cont.mono hs, h.contLevel.mono hs, fun t ht => h.ne t (hs ht), fun t ht => h.polar t (hs ht)⟩

/-- The number `ξ` for the points `Λ 0 (t 0), Λ 1 (t 1), Λ 3 (t 3)`. -/
noncomputable def xiAt (Λ : Fin 4 → ℝ → ℂ) (t : Fin 4 → ℝ) : ℂ := xi (‖Λ 0 (t 0)‖ ^ 2) (‖Λ 1 (t 1)‖ ^ 2) (‖Λ 3 (t 3)‖ ^ 2)

/-- `E = |z₀|² + |z₂|² - |z₁|² - |z₃|²` for the points `z_k = Λ k (t k)`. -/
noncomputable def flag (Λ : Fin 4 → ℝ → ℂ) (t : Fin 4 → ℝ) : ℝ := ‖Λ 0 (t 0)‖ ^ 2 + ‖Λ 2 (t 2)‖ ^ 2 - ‖Λ 1 (t 1)‖ ^ 2 - ‖Λ 3 (t 3)‖ ^ 2

/-- The set `Z` of the text: `t k` is between `a k` and `b k`, and `θ_k(t_k) = θ_0(t_0) + b_k - 2 π n_k`, where the `b_k` belong to
`ξ min(1, κ/|ξ|)`. (For `k = 0` this is no condition if `n 0 = 0`.) -/
def ZSet (κ : ℝ) (Λ : Fin 4 → ℝ → ℂ) (θ : Fin 4 → ℝ → ℝ) (a b : Fin 4 → ℝ) (n : Fin 4 → ℤ) : Set (Fin 4 → ℝ) :=
  {t | (∀ k, t k ∈ uIcc (a k) (b k)) ∧ ∀ k, θ k (t k) = θ 0 (t 0) + ba (clamp κ (xiAt Λ t)) k - 2 * Real.pi * n k}

theorem continuousOn_xi : ContinuousOn (fun p : ℝ × ℝ × ℝ => xi p.1 p.2.1 p.2.2) {p | 0 < p.2.1 + p.2.2} := by
  have : (fun p : ℝ × ℝ × ℝ => xi p.1 p.2.1 p.2.2) = fun p => (((p.1 - (p.2.1 + p.2.2) / 2) / ((p.2.1 + p.2.2) / 2) : ℝ) : ℂ)
      + ((-((p.2.1 - p.2.2) / 2) / ((p.2.1 + p.2.2) / 2) : ℝ) : ℂ) * I := by
    funext p; exact Complex.mk_eq_add_mul_I _ _
  rw [this]
  have ne : ∀ p ∈ {p : ℝ × ℝ × ℝ | 0 < p.2.1 + p.2.2}, (p.2.1 + p.2.2) / 2 ≠ 0 := fun p hp => by
    have : 0 < p.2.1 + p.2.2 := hp
    positivity
  exact (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) ne)).add
    ((Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) ne)).mul continuousOn_const)

theorem continuous_clamp {κ : ℝ} (h : 0 < κ) : Continuous (clamp κ) := by
  unfold clamp
  refine (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) fun ξ => ?_)).mul continuous_id
  exact (lt_max_of_lt_left h).ne'

theorem continuous_half : Continuous half := by
  unfold half
  exact (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) fun ξ => by positivity)).mul continuous_id

theorem continuousOn_ba (k : Fin 4) : ContinuousOn (fun ξ => ba ξ k) {ξ | ‖ξ‖ < 1} := by
  have : ∀ k, ContinuousOn (fun ξ => ga (half ξ) k) {ξ | ‖ξ‖ < 1} := fun k ξ hξ => by
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.comp (g := Complex.arg) (f := fun ξ => 1 + I ^ (k : ℕ) * half ξ) (Complex.continuousAt_arg (Or.inl ?_)) ?_
    · exact re_pos (by rw [norm_I_pow_mul]; exact norm_half_lt hξ)
    · exact (continuous_const.add (continuous_const.mul continuous_half)).continuousAt
  exact (this k).sub (this 0)

/-- **Four paths** (Lemma `lem:cx-four`). Let `Λ k` be paths with levels `θ k` between the parameters `a k` and `b k` (`b k < a k` is allowed), and
let `n k` be integers, `n 0 = 0`. Suppose that
(i) `θ k (a k) + 2 π n k` is below all levels of `Λ 0` by more than `β_κ`, and `θ k (b k) + 2 π n k` is above all of them by more than `β_κ`;
(ii) `|ξ| ≤ κ` at the points of `Z` with `E = 0`;
(iii) `E` is negative at the points of `Z` with `t 0 = a 0` and positive at the points of `Z` with `t 0 = b 0`, or conversely.
Then there is a point of `Z` with `E = 0`, and the points `Λ k (t k)` are the vertices of a square or four equal points; in the second case
`θ_k(t_k) = θ_0(t_0) - 2 π n_k`. Assumed: Brouwer's theorem for boxes in `ℝ⁴`. -/
theorem four_paths (hB : BrouwerBox 4) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {Λ : Fin 4 → ℝ → ℂ} {θ : Fin 4 → ℝ → ℝ} {a b : Fin 4 → ℝ}
    {n : Fin 4 → ℤ} (hΛ : ∀ k, IsLevel (Λ k) (θ k) (uIcc (a k) (b k))) (hn : n 0 = 0)
    (lo : ∀ k ≠ 0, ∀ s ∈ uIcc (a 0) (b 0), θ k (a k) + 2 * Real.pi * n k < θ 0 s - beta κ)
    (hi : ∀ k ≠ 0, ∀ s ∈ uIcc (a 0) (b 0), θ 0 s + beta κ < θ k (b k) + 2 * Real.pi * n k)
    (hξ : ∀ t ∈ ZSet κ Λ θ a b n, flag Λ t = 0 → ‖xiAt Λ t‖ ≤ κ)
    (hE : ((∀ t ∈ ZSet κ Λ θ a b n, t 0 = a 0 → flag Λ t < 0) ∧ (∀ t ∈ ZSet κ Λ θ a b n, t 0 = b 0 → 0 < flag Λ t)) ∨
      ((∀ t ∈ ZSet κ Λ θ a b n, t 0 = a 0 → 0 < flag Λ t) ∧ (∀ t ∈ ZSet κ Λ θ a b n, t 0 = b 0 → flag Λ t < 0))) :
    ∃ t ∈ ZSet κ Λ θ a b n, flag Λ t = 0 ∧ (SqC (Λ 0 (t 0)) (Λ 1 (t 1)) (Λ 2 (t 2)) (Λ 3 (t 3)) ∨
      ∀ k, Λ k (t k) = Λ 0 (t 0) ∧ θ k (t k) = θ 0 (t 0) - 2 * Real.pi * n k) := by
  -- the parameters on the unit cube
  let P : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun u k => a k + u k * (b k - a k)
  have cP : ∀ k, Continuous fun u => P u k := fun k => by simp only [P]; fun_prop
  have hP : ∀ u ∈ Icc (0 : Fin 4 → ℝ) 1, ∀ k, P u k ∈ uIcc (a k) (b k) := fun u hu k => by
    have u0 : 0 ≤ u k := hu.1 k
    have u1 : u k ≤ 1 := hu.2 k
    rcases le_total (a k) (b k) with h | h
    · rw [uIcc_of_le h]; constructor <;> simp only [P] <;> nlinarith
    · rw [uIcc_of_ge h]; constructor <;> simp only [P] <;> nlinarith
  have P0 : ∀ u k, u k = 0 → P u k = a k := fun u k h => by simp only [P, h]; ring
  have P1 : ∀ u k, u k = 1 → P u k = b k := fun u k h => by simp only [P, h]; ring
  have cr : ∀ k, ContinuousOn (fun u => ‖Λ k (P u k)‖ ^ 2) (Icc 0 1) := fun k =>
    (((hΛ k).cont.comp (cP k).continuousOn fun u hu => hP u hu k).norm).pow 2
  have pr : ∀ k, ∀ s ∈ uIcc (a k) (b k), 0 < ‖Λ k s‖ ^ 2 := fun k s hs => by
    have := norm_pos_iff.2 ((hΛ k).ne s hs); positivity
  have cθ : ∀ k, ContinuousOn (fun u => θ k (P u k)) (Icc 0 1) := fun k =>
    (hΛ k).contLevel.comp (cP k).continuousOn fun u hu => hP u hu k
  have cb : ∀ k, ContinuousOn (fun u => ba (clamp κ (xiAt Λ (P u))) k) (Icc 0 1) := fun k => by
    refine (continuousOn_ba k).comp ((continuous_clamp hκ).comp_continuousOn ?_) fun u _ => (norm_clamp_le hκ _).trans_lt hκ1
    exact continuousOn_xi.comp ((cr 0).prodMk ((cr 1).prodMk (cr 3))) fun u hu =>
      add_pos (pr 1 _ (hP u hu 1)) (pr 3 _ (hP u hu 3))
  have cE : ContinuousOn (fun u => flag Λ (P u)) (Icc 0 1) := (((cr 0).add (cr 2)).sub (cr 1)).sub (cr 3)
  let h : Fin 3 → (Fin 4 → ℝ) → ℝ := fun k u =>
    θ k.succ (P u k.succ) + 2 * Real.pi * n k.succ - θ 0 (P u 0) - ba (clamp κ (xiAt Λ (P u))) k.succ
  have ch : ∀ k, ContinuousOn (h k) (Icc 0 1) := fun k => (((cθ _).add continuousOn_const).sub (cθ 0)).sub (cb _)
  have bb : ∀ u k, |ba (clamp κ (xiAt Λ (P u))) k| ≤ beta κ := fun u k => abs_ba_le (norm_clamp_le hκ _) hκ1 k
  have h0 : ∀ u ∈ Icc (0 : Fin 4 → ℝ) 1, ∀ k, u k.succ = 0 → h k u ≤ 0 := fun u hu k hk => by
    have := lo k.succ (Fin.succ_ne_zero k) _ (hP u hu 0)
    simp only [h, P0 u _ hk]; linarith [(abs_le.1 (bb u k.succ)).1]
  have h1 : ∀ u ∈ Icc (0 : Fin 4 → ℝ) 1, ∀ k, u k.succ = 1 → 0 ≤ h k u := fun u hu k hk => by
    have := hi k.succ (Fin.succ_ne_zero k) _ (hP u hu 0)
    simp only [h, P1 u _ hk]; linarith [(abs_le.1 (bb u k.succ)).2]
  have hZ : ∀ u ∈ Icc (0 : Fin 4 → ℝ) 1, (∀ k, h k u = 0) → P u ∈ ZSet κ Λ θ a b n := fun u hu hz => by
    refine ⟨hP u hu, fun k => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [ba_zero, hn]; simp
    · have := hz j; simp only [h] at this; linarith
  obtain ⟨u, hu, hz, he⟩ : ∃ u ∈ Icc (0 : Fin 4 → ℝ) 1, (∀ k, h k u = 0) ∧ flag Λ (P u) = 0 := by
    rcases hE with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · exact common_zero hB ch cE h0 h1 (fun u hu hz h => e0 _ (hZ u hu hz) (P0 u 0 h)) (fun u hu hz h => e1 _ (hZ u hu hz) (P1 u 0 h))
    · obtain ⟨u, hu, hz, he⟩ := common_zero hB ch cE.neg h0 h1 (fun u hu hz h => neg_neg_of_pos (e0 _ (hZ u hu hz) (P0 u 0 h)))
        (fun u hu hz h => neg_pos_of_neg (e1 _ (hZ u hu hz) (P1 u 0 h)))
      exact ⟨u, hu, hz, neg_eq_zero.1 he⟩
  have tZ := hZ u hu hz
  refine ⟨P u, tZ, he, ?_⟩
  set t := P u
  have hx := hξ t tZ he
  have hc := clamp_eq hκ hx
  have hM : 0 < ‖Λ 1 (t 1)‖ ^ 2 + ‖Λ 3 (t 3)‖ ^ 2 := add_pos (pr 1 _ (tZ.1 1)) (pr 3 _ (tZ.1 3))
  obtain ⟨m, v, -, hv, hk⟩ := square_of_moduli hM (hx.trans_lt hκ1) (θ 0 (t 0))
  have hmod : ∀ k, moduli (‖Λ 0 (t 0)‖ ^ 2) (‖Λ 1 (t 1)‖ ^ 2) (‖Λ 3 (t 3)‖ ^ 2) k = ‖Λ k (t k)‖ ^ 2 := fun k => by
    unfold flag at he
    fin_cases k <;> simp [moduli]
    linarith
  have hz : ∀ k : Fin 4, Λ k (t k) = m + I ^ (k : ℕ) * v := fun k => by
    rw [(hk k).2, hmod k, Real.sqrt_sq (norm_nonneg _), (hΛ k).polar _ (tZ.1 k), tZ.2 k, hc]
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-n k, by simp only [xiAt]; push_cast; ring⟩
  by_cases h0 : v = 0
  · right
    intro k
    refine ⟨by rw [hz k, hz 0, h0]; simp, ?_⟩
    have : xiAt Λ t = 0 := hv.1 h0
    rw [tZ.2 k, hc, this, ba, half_zero]; simp [ga]
  · left
    exact sqC_of_center h0 (z := fun k => Λ k (t k)) hz

/-! ### C. First return to a level (Proposition `prop:cx-return`) -/

theorem ZSet_near {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {Λ : Fin 4 → ℝ → ℂ} {θ : Fin 4 → ℝ → ℝ} {a b : Fin 4 → ℝ} {n : Fin 4 → ℤ}
    {t : Fin 4 → ℝ} (ht : t ∈ ZSet κ Λ θ a b n) (k : Fin 4) : |θ k (t k) - θ 0 (t 0) + 2 * Real.pi * n k| ≤ beta κ := by
  have := abs_ba_le (norm_clamp_le hκ (xiAt Λ t)) hκ1 k
  rw [ht.2 k]; convert this using 2; ring

/-- The common part of the two cases of `first_return`: the numbers of turns are `p, 3, q` with `{p, q} = {1, 2}`, and `W(s₁)` has the
sign of `q - p`. -/
theorem first_return_aux (hB : BrouwerBox 4) {c κ ℓ s₀ s₁ : ℝ} (hc : c ≠ 0) (hκ : 0 < κ) (hκ1 : κ < 1) {Λ : ℝ → ℂ} {θ : ℝ → ℝ}
    (h0 : 0 ≤ s₀) (h1 : s₀ ≤ s₁) (hΛ : IsLevel Λ θ (Icc 0 s₁)) (inj : InjOn Λ (Icc 0 s₁))
    (arc : ∀ t ∈ Icc 0 s₀, ‖Λ t‖ ^ 2 = c * θ t) (deep : θ 0 + 6 * Real.pi + beta κ < ℓ) (e0 : θ s₀ = ℓ) (e1 : θ s₁ = ℓ)
    (above : ∀ t ∈ Icc s₀ s₁, ℓ ≤ θ t) {p q : ℤ} (hpq : p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1)
    (V : ∀ s ∈ Icc s₀ s₁, ∀ t₁ ∈ Icc 0 s₁, ∀ t₂ ∈ Icc 0 s₁, ∀ t₃ ∈ Icc 0 s₁, ‖Λ s‖ ^ 2 + ‖Λ t₂‖ ^ 2 = ‖Λ t₁‖ ^ 2 + ‖Λ t₃‖ ^ 2 →
      |θ t₂ - θ s + 6 * Real.pi| ≤ beta κ → |θ t₁ - θ s + 2 * Real.pi * p| ≤ beta κ → |θ t₃ - θ s + 2 * Real.pi * q| ≤ beta κ →
      ‖xi (‖Λ s‖ ^ 2) (‖Λ t₁‖ ^ 2) (‖Λ t₃‖ ^ 2)‖ ≤ κ)
    (hW : Real.pi / 2 ≤ (q - p : ℝ) * (ℓ - ‖Λ s₁‖ ^ 2 / c)) :
    ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc 0 s₁) ∧ SqC (Λ (t 0)) (Λ (t 1)) (Λ (t 2)) (Λ (t 3)) := by
  have pi0 := Real.pi_pos
  have bpi := beta_lt_pi hκ1
  have b0 := beta_nonneg hκ.le
  have s10 : 0 ≤ s₁ := h0.trans h1
  obtain ⟨tm, htm, hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := s₁)).exists_isMaxOn ⟨0, le_rfl, s10⟩ hΛ.contLevel
  let a : Fin 4 → ℝ := ![s₀, 0, 0, 0]
  let b : Fin 4 → ℝ := ![s₁, tm, tm, tm]
  let n : Fin 4 → ℤ := ![0, p, 3, q]
  have sub : ∀ k, uIcc (a k) (b k) ⊆ Icc 0 s₁ := fun k => by
    refine uIcc_subset_Icc ?_ ?_ <;> fin_cases k <;> simp [a, b, h0, h1, s10, htm.1, htm.2]
  have sub0 : uIcc (a 0) (b 0) = Icc s₀ s₁ := uIcc_of_le h1
  have npos : ∀ k ≠ 0, (1 : ℝ) ≤ n k ∧ (n k : ℝ) ≤ 3 := fun k hk => by
    have : (1 : ℤ) ≤ n k ∧ n k ≤ 3 := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> simp [n] at hk ⊢
    exact_mod_cast this
  have ak : ∀ k ≠ 0, a k = 0 := fun k hk => by fin_cases k <;> simp [a] at hk ⊢
  have bk : ∀ k ≠ 0, b k = tm := fun k hk => by fin_cases k <;> simp [b] at hk ⊢
  -- the points of `Z` with level `ℓ` at `t 0`
  have low : ∀ t ∈ ZSet κ (fun _ => Λ) (fun _ => θ) a b n, θ (t 0) = ℓ → ∀ k ≠ 0,
      ‖Λ (t k)‖ ^ 2 = c * (ℓ + ba (clamp κ (xiAt (fun _ => Λ) t)) k - 2 * Real.pi * n k) := fun t ht h4 k hk => by
    have e := ht.2 k
    simp only [h4] at e
    have h5 := (abs_le.1 (abs_ba_le (norm_clamp_le hκ (xiAt (fun _ => Λ) t)) hκ1 k)).2
    have h6 := npos k hk
    have h7 : θ (t k) < ℓ := by rw [e]; nlinarith
    have h8 := sub k (ht.1 k)
    rw [arc (t k) ⟨h8.1, ?_⟩, e]
    by_contra hcon
    exact absurd (above _ ⟨(not_le.1 hcon).le, h8.2⟩) (not_le.2 h7)
  have hflag : ∀ t ∈ ZSet κ (fun _ => Λ) (fun _ => θ) a b n, θ (t 0) = ℓ → ∃ δ : ℝ, |δ| < Real.pi / 2 ∧
      flag (fun _ => Λ) t = c * (δ - (ℓ - ‖Λ (t 0)‖ ^ 2 / c)) ∧ (‖Λ (t 0)‖ ^ 2 = c * ℓ → 0 < (q - p : ℝ) * δ) := fun t ht h4 => by
    have l1 := low t ht h4 1 (by decide)
    have l2 := low t ht h4 2 (by decide)
    have l3 := low t ht h4 3 (by decide)
    have n1 : n 1 = p := rfl
    have n2 : n 2 = 3 := rfl
    have n3 : n 3 = q := rfl
    rw [n1] at l1; rw [n2] at l2; rw [n3] at l3
    have pos : ∀ k, 0 < ‖Λ (t k)‖ ^ 2 := fun k => by
      have := norm_pos_iff.2 (hΛ.ne _ (sub k (ht.1 k))); positivity
    have hr : 0 < κ / max κ ‖xiAt (fun _ => Λ) t‖ := div_pos hκ (lt_max_of_lt_left hκ)
    have D := delta_sign (x₀ := ‖Λ (t 0)‖ ^ 2) (add_pos (pos 1) (pos 3)) hr ((norm_clamp_le hκ (xiAt (fun _ => Λ) t)).trans_lt hκ1)
    have B1 := abs_le.1 (abs_ba_le (norm_clamp_le hκ (xiAt (fun _ => Λ) t)) hκ1 1)
    have B3 := abs_le.1 (abs_ba_le (norm_clamp_le hκ (xiAt (fun _ => Λ) t)) hκ1 3)
    have hpq3 : (p : ℝ) + q = 3 := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    change |ba (clamp κ (xiAt (fun _ => Λ) t)) 2 - ba (clamp κ (xiAt (fun _ => Λ) t)) 1 - ba (clamp κ (xiAt (fun _ => Λ) t)) 3| < _ ∧
      (0 < ba (clamp κ (xiAt (fun _ => Λ) t)) 2 - ba (clamp κ (xiAt (fun _ => Λ) t)) 1 - ba (clamp κ (xiAt (fun _ => Λ) t)) 3 ↔ _) ∧
      (ba (clamp κ (xiAt (fun _ => Λ) t)) 2 - ba (clamp κ (xiAt (fun _ => Λ) t)) 1 - ba (clamp κ (xiAt (fun _ => Λ) t)) 3 < 0 ↔ _) at D
    generalize ba (clamp κ (xiAt (fun _ => Λ) t)) 1 = b1 at *
    generalize ba (clamp κ (xiAt (fun _ => Λ) t)) 2 = b2 at *
    generalize ba (clamp κ (xiAt (fun _ => Λ) t)) 3 = b3 at *
    refine ⟨b2 - b1 - b3, D.1, ?_, fun hx => ?_⟩
    · simp only [flag]; rw [l1, l2, l3]; push_cast; field_simp
      linear_combination (2 * c * Real.pi) * hpq3
    · have c2 : 0 < c ^ 2 := by positivity
      have A : 0 < 3 * Real.pi - (b1 + b3) / 2 := by linarith
      have e : (‖Λ (t 0)‖ ^ 2 - (‖Λ (t 1)‖ ^ 2 + ‖Λ (t 3)‖ ^ 2) / 2) * (‖Λ (t 1)‖ ^ 2 - ‖Λ (t 3)‖ ^ 2) =
          c ^ 2 * (3 * Real.pi - (b1 + b3) / 2) * (2 * Real.pi * (q - p) + b1 - b3) := by
        rw [hx, l1, l3]
        linear_combination (c ^ 2 * Real.pi * (2 * Real.pi * (q - p) + b1 - b3)) * hpq3
      rw [e] at D
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := D.2.1.2 (mul_pos (mul_pos c2 A) (by push_cast; linarith)); push_cast; linarith
      · have := D.2.2.2 (mul_neg_of_pos_of_neg (mul_pos c2 A) (by push_cast; linarith)); push_cast; linarith
  have ρ0 : ‖Λ s₀‖ ^ 2 = c * ℓ := by rw [arc s₀ ⟨h0, le_rfl⟩, e0]
  have E0 : ∀ t ∈ ZSet κ (fun _ => Λ) (fun _ => θ) a b n, t 0 = a 0 → 0 < (q - p : ℝ) * (flag (fun _ => Λ) t / c) := fun t ht h4 => by
    have h5 : t 0 = s₀ := h4
    obtain ⟨δ, -, h6, h7⟩ := hflag t ht (by rw [h5, e0])
    rw [h5, ρ0, mul_div_cancel_left₀ _ hc, sub_self, sub_zero] at h6
    rw [h6, mul_div_cancel_left₀ _ hc]; exact h7 (by rw [h5, ρ0])
  have E1 : ∀ t ∈ ZSet κ (fun _ => Λ) (fun _ => θ) a b n, t 0 = b 0 → (q - p : ℝ) * (flag (fun _ => Λ) t / c) < 0 := fun t ht h4 => by
    have h5 : t 0 = s₁ := h4
    obtain ⟨δ, h8, h6, -⟩ := hflag t ht (by rw [h5, e1])
    rw [h5] at h6
    rw [h6, mul_div_cancel_left₀ _ hc]
    have := abs_lt.1 h8
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at hW ⊢ <;> linarith
  have key := four_paths hB hκ hκ1 (Λ := fun _ => Λ) (θ := fun _ => θ) (a := a) (b := b) (n := n) (fun k => hΛ.mono (sub k)) rfl
    (fun k hk s hs => by
      rw [sub0] at hs
      have h6 := npos k hk
      rw [ak k hk]; nlinarith [above s hs])
    (fun k hk s hs => by
      rw [sub0] at hs
      have h6 := npos k hk
      have h7 : θ s ≤ θ tm := hmax ⟨h0.trans hs.1, hs.2⟩
      rw [bk k hk]; nlinarith)
    (fun t ht he => by
      have m := fun k => sub k (ht.1 k)
      have m0 := ht.1 0
      rw [sub0] at m0
      have N := ZSet_near hκ hκ1 ht
      have N1 := N 1; have N2 := N 2; have N3 := N 3
      refine V _ m0 _ (m 1) _ (m 2) _ (m 3) ?_ ?_ N1 N3
      · unfold flag at he; linarith
      · convert N2 using 2; simp [n]; ring)
    (by
      have D : ∀ t, c * (flag (fun _ => Λ) t / c) = flag (fun _ => Λ) t := fun t => by field_simp
      have G : 0 < c * (q - p) ∨ c * (q - p) < 0 := by
        rcases lt_or_gt_of_ne hc with h | h <;> rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | (left; push_cast; linarith) | (right; push_cast; linarith)
      have sq : ((q : ℝ) - p) * (q - p) = 1 := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      have D' : ∀ t, flag (fun _ => Λ) t = c * (q - p) * ((q - p) * (flag (fun _ => Λ) t / c)) := fun t => by
        linear_combination (-(flag (fun _ => Λ) t)) * sq + (-((q : ℝ) - p) * (q - p)) * D t
      rcases G with g | g
      · right
        exact ⟨fun t ht h4 => by rw [D']; exact mul_pos g (E0 t ht h4), fun t ht h4 => by rw [D']; exact mul_neg_of_pos_of_neg g (E1 t ht h4)⟩
      · left
        exact ⟨fun t ht h4 => by rw [D']; exact mul_neg_of_neg_of_pos g (E0 t ht h4),
          fun t ht h4 => by rw [D']; exact mul_pos_of_neg_of_neg g (E1 t ht h4)⟩)
  obtain ⟨t, ht, -, sq | eq⟩ := key
  · exact ⟨t, fun k => sub k (ht.1 k), sq⟩
  · exfalso
    have h1 := eq 1; have h2 := eq 2
    have h3 := inj (sub 1 (ht.1 1)) (sub 2 (ht.1 2)) (h1.1.trans h2.1.symm)
    have h4 := h1.2.symm.trans ((congrArg θ h3).trans h2.2)
    have n1 : n 1 = p := rfl
    have n2 : n 2 = 3 := rfl
    rw [n1, n2] at h4
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at h4 <;> linarith

/-- **First return to a level** (Proposition `prop:cx-return`). Let `Λ` be an injective path with level `θ` on `[0, s₁]` that begins with an arc of
the law `|z|² = c θ` on `[0, s₀]`; `θ(s₀) = θ(s₁) = ℓ`, `θ ≥ ℓ` between `s₀` and `s₁`, and `ℓ > θ(0) + 6 π + β_κ`. Suppose the condition `(V_κ)`:
`|ξ| ≤ κ` for all points as in the text. If `|ℓ - |Λ(s₁)|²/c| ≥ π/2`, then `Λ[0, s₁]` contains the vertices of a square.
(The text also assumes that `θ` increases on the first arc and that this arc has at least `7 π`; this is not needed.) -/
theorem first_return (hB : BrouwerBox 4) {c κ ℓ s₀ s₁ : ℝ} (hc : c ≠ 0) (hκ : 0 < κ) (hκ1 : κ < 1) {Λ : ℝ → ℂ} {θ : ℝ → ℝ}
    (h0 : 0 ≤ s₀) (h1 : s₀ ≤ s₁) (hΛ : IsLevel Λ θ (Icc 0 s₁)) (inj : InjOn Λ (Icc 0 s₁))
    (arc : ∀ t ∈ Icc 0 s₀, ‖Λ t‖ ^ 2 = c * θ t) (deep : θ 0 + 6 * Real.pi + beta κ < ℓ) (e0 : θ s₀ = ℓ) (e1 : θ s₁ = ℓ)
    (above : ∀ t ∈ Icc s₀ s₁, ℓ ≤ θ t)
    (V : ∀ s ∈ Icc s₀ s₁, ∀ t₁ ∈ Icc 0 s₁, ∀ t₂ ∈ Icc 0 s₁, ∀ t₃ ∈ Icc 0 s₁, ‖Λ s‖ ^ 2 + ‖Λ t₂‖ ^ 2 = ‖Λ t₁‖ ^ 2 + ‖Λ t₃‖ ^ 2 →
      |θ t₂ - θ s + 6 * Real.pi| ≤ beta κ →
      (|θ t₁ - θ s + 2 * Real.pi| ≤ beta κ ∧ |θ t₃ - θ s + 4 * Real.pi| ≤ beta κ ∨
        |θ t₃ - θ s + 2 * Real.pi| ≤ beta κ ∧ |θ t₁ - θ s + 4 * Real.pi| ≤ beta κ) →
      ‖xi (‖Λ s‖ ^ 2) (‖Λ t₁‖ ^ 2) (‖Λ t₃‖ ^ 2)‖ ≤ κ)
    (hW : Real.pi / 2 ≤ |ℓ - ‖Λ s₁‖ ^ 2 / c|) :
    ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc 0 s₁) ∧ SqC (Λ (t 0)) (Λ (t 1)) (Λ (t 2)) (Λ (t 3)) := by
  have r2 : ∀ x : ℝ, x + 2 * Real.pi * ((1 : ℤ) : ℝ) = x + 2 * Real.pi := fun x => by push_cast; ring
  have r4 : ∀ x : ℝ, x + 2 * Real.pi * ((2 : ℤ) : ℝ) = x + 4 * Real.pi := fun x => by push_cast; ring
  rcases le_abs.1 hW with h | h
  · refine first_return_aux hB hc hκ hκ1 h0 h1 hΛ inj arc deep e0 e1 above (p := 1) (q := 2) (Or.inl ⟨rfl, rfl⟩)
      (fun s hs t₁ h₁ t₂ h₂ t₃ h₃ he a b d => V s hs t₁ h₁ t₂ h₂ t₃ h₃ he a (Or.inl ⟨by rwa [r2] at b, by rwa [r4] at d⟩)) ?_
    push_cast; linarith
  · refine first_return_aux hB hc hκ hκ1 h0 h1 hΛ inj arc deep e0 e1 above (p := 2) (q := 1) (Or.inr ⟨rfl, rfl⟩)
      (fun s hs t₁ h₁ t₂ h₂ t₃ h₃ he a b d => V s hs t₁ h₁ t₂ h₂ t₃ h₃ he a (Or.inr ⟨by rwa [r2] at d, by rwa [r4] at b⟩)) ?_
    push_cast; linarith

/-- The last statement of the proposition, also used for the corridor theorem: if `|z|²` is in `[r, R]` with `R < (3 + 2√2) r`,
then `|ξ| ≤ κ = √2 (R - r)/(R + r) < 1` for all points with `|z₀|² + |z₂|² = |z₁|² + |z₃|²`. -/
theorem xi_le_of_annulus {r R : ℝ} (hr : 0 < r) {z₀ z₁ z₂ z₃ : ℂ} (h0 : ‖z₀‖ ^ 2 ∈ Icc r R) (h1 : ‖z₁‖ ^ 2 ∈ Icc r R)
    (h2 : ‖z₂‖ ^ 2 ∈ Icc r R) (h3 : ‖z₃‖ ^ 2 ∈ Icc r R) (h : ‖z₀‖ ^ 2 + ‖z₂‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₃‖ ^ 2) :
    ‖xi (‖z₀‖ ^ 2) (‖z₁‖ ^ 2) (‖z₃‖ ^ 2)‖ ≤ √2 * ((R - r) / (R + r)) :=
  norm_xi_le hr h0 h1 h3 (by rwa [show ‖z₁‖ ^ 2 + ‖z₃‖ ^ 2 - ‖z₀‖ ^ 2 = ‖z₂‖ ^ 2 by linarith])

/-! ### C. Closing a Fermat packet (Theorem `thm:cx-fermat`), for paths with a level -/

theorem SqC.neg {A B C D : ℂ} (h : SqC (-A) (-B) (-C) (-D)) : SqC A B C D := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun e => h1 (by rw [e]), by linear_combination -h2, by linear_combination -h3⟩

/-- The case in which the path ends with a level below `λ + 7 π`. -/
theorem packet_closed_aux (hB : BrouwerBox 4) {c lam ϖ r R p q : ℝ} (hc : c ≠ 0) (hr : 0 < r) (hR : R < (3 + 2 * √2) * r) {Λ : ℝ → ℂ}
    {θ : ℝ → ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (hΛ : IsLevel Λ θ (Icc 0 1)) (inj : InjOn Λ (Icc 0 1))
    (ann : ∀ t ∈ Icc 0 1, ‖Λ t‖ ^ 2 ∈ Icc r R) (hϖ : Real.pi ≤ |ϖ|)
    (A₁ : ∀ t ∈ Icc 0 p, ‖Λ t‖ ^ 2 = c * θ t) (h0 : θ 0 = lam) (A₂ : ∀ t ∈ Icc q 1, ‖Λ t‖ ^ 2 = c * (θ t - ϖ))
    (exit : ∀ t ∈ Icc p q, lam + 15 / 2 * Real.pi ≤ ‖Λ t‖ ^ 2 / c) (h1 : θ 1 < lam + 7 * Real.pi) :
    ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc 0 1) ∧ SqC (Λ (t 0)) (Λ (t 1)) (Λ (t 2)) (Λ (t 3)) := by
  have pi0 := Real.pi_pos
  have p1 : p ≤ 1 := hpq.trans hq
  have θp : lam + 7 * Real.pi < θ p := by
    have := exit p ⟨le_rfl, hpq⟩
    rw [A₁ p ⟨hp, le_rfl⟩, mul_div_cancel_left₀ _ hc] at this; linarith
  have cθ := hΛ.contLevel
  -- the last time with level `ℓ` on the first arc
  obtain ⟨s₀, ⟨hs₀, es₀⟩, max₀⟩ : ∃ s ∈ Icc 0 p ∩ θ ⁻¹' {lam + 7 * Real.pi}, ∀ t ∈ Icc 0 p ∩ θ ⁻¹' {lam + 7 * Real.pi}, t ≤ s := by
    have cK : IsCompact (Icc 0 p ∩ θ ⁻¹' {lam + 7 * Real.pi}) :=
      isCompact_Icc.of_isClosed_subset ((cθ.mono (Icc_subset_Icc_right p1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        inter_subset_left
    have ne : (Icc 0 p ∩ θ ⁻¹' {lam + 7 * Real.pi}).Nonempty := by
      obtain ⟨s, hs, e⟩ := intermediate_value_Icc hp (cθ.mono (Icc_subset_Icc_right p1)) ⟨by rw [h0]; linarith, θp.le⟩
      exact ⟨s, hs, e⟩
    obtain ⟨s, hs, hm⟩ := cK.exists_isMaxOn ne continuousOn_id
    exact ⟨s, hs, fun t ht => hm ht⟩
  -- the first time with level `ℓ` after the first arc
  obtain ⟨s₁, ⟨hs₁, es₁⟩, min₁⟩ : ∃ s ∈ Icc p 1 ∩ θ ⁻¹' {lam + 7 * Real.pi}, ∀ t ∈ Icc p 1 ∩ θ ⁻¹' {lam + 7 * Real.pi}, s ≤ t := by
    have cK : IsCompact (Icc p 1 ∩ θ ⁻¹' {lam + 7 * Real.pi}) :=
      isCompact_Icc.of_isClosed_subset ((cθ.mono (Icc_subset_Icc_left hp)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        inter_subset_left
    have ne : (Icc p 1 ∩ θ ⁻¹' {lam + 7 * Real.pi}).Nonempty := by
      obtain ⟨s, hs, e⟩ := intermediate_value_Icc' p1 (cθ.mono (Icc_subset_Icc_left hp)) ⟨h1.le, θp.le⟩
      exact ⟨s, hs, e⟩
    obtain ⟨s, hs, hm⟩ := cK.exists_isMinOn ne continuousOn_id
    exact ⟨s, hs, fun t ht => hm ht⟩
  simp only [mem_preimage, mem_singleton_iff] at es₀ es₁
  have above : ∀ t ∈ Icc s₀ s₁, lam + 7 * Real.pi ≤ θ t := fun t ht => by
    by_contra hcon
    push Not at hcon
    rcases le_total t p with h | h
    · obtain ⟨s, hs, e⟩ := intermediate_value_Icc h (cθ.mono (Icc_subset_Icc (hs₀.1.trans ht.1) p1)) ⟨hcon.le, θp.le⟩
      have := max₀ s ⟨⟨hs₀.1.trans (ht.1.trans hs.1), hs.2⟩, e⟩
      have : s = t := le_antisymm (this.trans ht.1) hs.1
      rw [← this, e] at hcon; exact lt_irrefl _ hcon
    · obtain ⟨s, hs, e⟩ := intermediate_value_Icc' h (cθ.mono (Icc_subset_Icc hp (ht.2.trans hs₁.2))) ⟨hcon.le, θp.le⟩
      have := min₁ s ⟨⟨hs.1, hs.2.trans (ht.2.trans hs₁.2)⟩, e⟩
      have : s = t := le_antisymm hs.2 (ht.2.trans this)
      rw [← this, e] at hcon; exact lt_irrefl _ hcon
  have hsub : Icc 0 s₁ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hs₁.2
  have s01 : s₀ ≤ s₁ := hs₀.2.trans hs₁.1
  have rR : r < R := by
    have a0 := ann 0 ⟨le_rfl, zero_le_one⟩
    have a1 := ann s₀ ⟨hs₀.1, hs₀.2.trans p1⟩
    rw [A₁ 0 ⟨le_rfl, hp⟩, h0] at a0
    rw [A₁ s₀ hs₀, es₀] at a1
    refine lt_of_le_of_ne (a0.1.trans a0.2) fun e => ?_
    have : c * (7 * Real.pi) = 0 := by rw [← e] at a0 a1; linarith [a0.1, a0.2, a1.1, a1.2]
    rcases mul_eq_zero.1 this with h | h
    · exact hc h
    · linarith
  have κ1 := ratio_bound hr rR.le hR
  have κ0 : 0 < √2 * ((R - r) / (R + r)) := mul_pos (by positivity) (div_pos (sub_pos.2 rR) (by linarith))
  obtain ⟨t, ht, sq⟩ := first_return hB hc κ0 κ1 hs₀.1 s01 (hΛ.mono hsub) (inj.mono hsub) (fun t ht => A₁ t ⟨ht.1, ht.2.trans hs₀.2⟩)
    (by rw [h0]; linarith [beta_lt_pi κ1]) es₀ es₁ above
    (fun s hs t₁ h₁ t₂ h₂ t₃ h₃ he _ _ => xi_le_of_annulus hr (ann _ (hsub ⟨hs₀.1.trans hs.1, hs.2⟩)) (ann _ (hsub h₁)) (ann _ (hsub h₂))
      (ann _ (hsub h₃)) he) (by
      rcases le_total s₁ q with h | h
      · have := exit s₁ ⟨hs₁.1, h⟩
        rw [le_abs]; right; linarith
      · have := A₂ s₁ ⟨h, hs₁.2⟩
        rw [es₁] at this
        rw [this, mul_div_cancel_left₀ _ hc, sub_sub_cancel]; linarith)
  exact ⟨t, fun k => hsub (ht k), sq⟩

/-- **A packet cannot be closed near by, for paths with a level** (the common core of both parts of Theorem `thm:cx-fermat`). Let `Λ` be an injective
path with level `θ` on `[0, 1]`, `r ≤ |Λ|² ≤ R < (3 + 2√2) r`. On `[0, p]` let `|z|² = c θ`, on `[q, 1]` let `|z|² = c (θ - ϖ)` with an odd multiple
`ϖ` of `π` (the opposite arm), let the first arc start at the level `λ` and the second one end at the level `λ + ϖ`, and let
`|z|²/c ≥ λ + 15 π/2` on `[p, q]`. Then `Λ` contains the vertices of a square.

Here `c ≠ 0` may be negative. It is not assumed that `ϖ = ± π`: if `ϖ ≥ 7 π`, the path `-Λ(1 - t)` is used instead of `Λ`. -/
theorem packet_closed (hB : BrouwerBox 4) {c lam ϖ r R p q : ℝ} (hc : c ≠ 0) (hr : 0 < r) (hR : R < (3 + 2 * √2) * r) {Λ : ℝ → ℂ}
    {θ : ℝ → ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) (hΛ : IsLevel Λ θ (Icc 0 1)) (inj : InjOn Λ (Icc 0 1))
    (ann : ∀ t ∈ Icc 0 1, ‖Λ t‖ ^ 2 ∈ Icc r R) (hϖ : ∃ j : ℤ, ϖ = (2 * j + 1) * Real.pi)
    (A₁ : ∀ t ∈ Icc 0 p, ‖Λ t‖ ^ 2 = c * θ t) (h0 : θ 0 = lam) (A₂ : ∀ t ∈ Icc q 1, ‖Λ t‖ ^ 2 = c * (θ t - ϖ)) (h1 : θ 1 = lam + ϖ)
    (exit : ∀ t ∈ Icc p q, lam + 15 / 2 * Real.pi ≤ ‖Λ t‖ ^ 2 / c) :
    ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc 0 1) ∧ SqC (Λ (t 0)) (Λ (t 1)) (Λ (t 2)) (Λ (t 3)) := by
  have pi0 := Real.pi_pos
  obtain ⟨j, hj⟩ := hϖ
  have hϖ1 : Real.pi ≤ |ϖ| := by
    rw [hj, abs_mul, abs_of_pos pi0]
    refine le_mul_of_one_le_left pi0.le ?_
    have : (1 : ℤ) ≤ |2 * j + 1| := Int.one_le_abs (by omega)
    exact_mod_cast this
  rcases lt_or_ge ϖ (7 * Real.pi) with h | h
  · exact packet_closed_aux hB hc hr hR hp hpq hq hΛ inj ann hϖ1 A₁ h0 A₂ exit (by linarith)
  · have mp : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have cm : Continuous fun t : ℝ => 1 - t := by fun_prop
    obtain ⟨t, ht, sq⟩ := packet_closed_aux hB (Λ := fun t => -Λ (1 - t)) (θ := fun t => θ (1 - t) - ϖ) (ϖ := -ϖ) (lam := lam)
      (p := 1 - q) (q := 1 - p) hc hr hR (by linarith) (by linarith) (by linarith)
      ⟨(hΛ.cont.comp cm.continuousOn mp).neg, (hΛ.contLevel.comp cm.continuousOn mp).sub continuousOn_const,
        fun t ht => neg_ne_zero.2 (hΛ.ne _ (mp ht)), fun t ht => by
          have e : Complex.exp (((θ (1 - t) - ϖ : ℝ) : ℂ) * I) = -Complex.exp ((θ (1 - t) : ℂ) * I) := by
            have : ((θ (1 - t) - ϖ : ℝ) : ℂ) * I = (θ (1 - t) : ℂ) * I + (((-j - 1 : ℤ) : ℂ) * (2 * Real.pi * I) + Real.pi * I) := by
              rw [hj]; push_cast; ring
            rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; ring
          have := hΛ.polar _ (mp ht)
          rw [e, norm_neg, mul_neg, ← this]⟩
      (fun a ha b hb e => by have := inj (mp ha) (mp hb) (neg_injective e); linarith)
      (fun t ht => by rw [norm_neg]; exact ann _ (mp ht)) (by rwa [abs_neg])
      (fun t ht => by rw [norm_neg]; exact A₂ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by simp only [sub_zero, h1]; ring)
      (fun t ht => by rw [norm_neg, A₁ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]; ring)
      (fun t ht => by rw [norm_neg]; exact exit _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by simp only [sub_self, h0]; linarith)
    exact ⟨fun k => 1 - t k, fun k => mp (ht k), SqC.neg sq⟩

/-! ### Existence and uniqueness of levels -/

/-- Every path in `ℂ \ {0}` has a level with a given admissible starting value. -/
theorem exists_level {Λ : ℝ → ℂ} (hc : ContinuousOn Λ (Icc 0 1)) (hne : ∀ t ∈ Icc (0:ℝ) 1, Λ t ≠ 0) {θ₀ : ℝ}
    (h0 : Λ 0 = (‖Λ 0‖ : ℂ) * Complex.exp ((θ₀ : ℝ) * I)) : ∃ θ : ℝ → ℝ, IsLevel Λ θ (Icc 0 1) ∧ θ 0 = θ₀ := by
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hc.norm
  have m0 : 0 < ‖Λ t₀‖ := norm_pos_iff.2 (hne t₀ ht₀)
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hc) _ m0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
  have N0 : (0:ℝ) < n + 1 := by positivity
  let p : ℕ → ℝ → ℝ := fun i t => min t (i / (n + 1))
  have hp : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, p i t ∈ Icc (0:ℝ) 1 := fun i t ht => ⟨le_min ht.1 (by positivity), (min_le_left _ _).trans ht.2⟩
  have hpd : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, dist (p (i + 1) t) (p i t) < d := fun i t _ => by
    refine lt_of_le_of_lt ?_ hn
    have e : ((i + 1 : ℕ) : ℝ) / (n + 1) = i / (n + 1) + 1 / (n + 1) := by push_cast; ring
    have q0 : 0 < 1 / ((n:ℝ) + 1) := by positivity
    simp only [p, e, Real.dist_eq]
    rw [abs_le]
    constructor <;> rcases min_cases t ((i:ℝ) / (n + 1)) with h | h <;> rcases min_cases t ((i:ℝ) / (n + 1) + 1 / (n + 1)) with h' | h' <;> linarith
  have sl : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, Λ (p (i + 1) t) / Λ (p i t) ∈ Complex.slitPlane := fun i t ht => by
    have a := hu _ (hp (i + 1) t ht) _ (hp i t ht) (hpd i t ht)
    have b : ‖Λ t₀‖ ≤ ‖Λ (p i t)‖ := hmin (hp i t ht)
    have b0 := hne _ (hp i t ht)
    left
    have e : Λ (p (i + 1) t) / Λ (p i t) = 1 + (Λ (p (i + 1) t) - Λ (p i t)) / Λ (p i t) := by field_simp; ring
    rw [e]
    refine re_pos ?_
    rw [norm_div, div_lt_one (m0.trans_le b), ← dist_eq_norm]
    exact a.trans_le b
  have cp : ∀ i, Continuous (p i) := fun i => by simp only [p]; fun_prop
  have cΛ : ∀ i, ContinuousOn (fun t => Λ (p i t)) (Icc 0 1) := fun i => hc.comp (cp i).continuousOn (hp i)
  let S : ℕ → ℝ → ℝ := fun k t => θ₀ + ∑ i ∈ Finset.range k, (Λ (p (i + 1) t) / Λ (p i t)).arg
  have cS : ∀ k, ContinuousOn (S k) (Icc 0 1) := fun k => by
    refine continuousOn_const.add (continuousOn_finsetSum _ fun i _ => fun t ht => ?_)
    have q : ContinuousOn (fun t => Λ (p (i + 1) t) / Λ (p i t)) (Icc 0 1) := (cΛ (i + 1)).div (cΛ i) fun t ht => hne _ (hp i t ht)
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun t => Λ (p (i + 1) t) / Λ (p i t))
      (Complex.continuousAt_arg (sl i t ht)) (q t ht)
  have key : ∀ k, ∀ t ∈ Icc (0:ℝ) 1, Λ (p k t) = (‖Λ (p k t)‖ : ℂ) * Complex.exp ((S k t : ℝ) * I) := fun k t ht => by
    induction k with
    | zero =>
      have : p 0 t = 0 := by simp only [p, Nat.cast_zero, zero_div]; exact min_eq_right ht.1
      rw [this]; simpa [S] using h0
    | succ k ih =>
      have b0 := hne _ (hp k t ht)
      have e : Λ (p (k + 1) t) = Λ (p k t) * (Λ (p (k + 1) t) / Λ (p k t)) := by field_simp
      have e2 := Complex.norm_mul_exp_arg_mul_I (Λ (p (k + 1) t) / Λ (p k t))
      have e3 : S (k + 1) t = S k t + (Λ (p (k + 1) t) / Λ (p k t)).arg := by simp only [S, Finset.sum_range_succ]; ring
      have e4 : (‖Λ (p (k + 1) t)‖ : ℂ) = (‖Λ (p k t)‖ : ℂ) * (‖Λ (p (k + 1) t) / Λ (p k t)‖ : ℂ) := by
        rw [← Complex.ofReal_mul, ← norm_mul, ← e]
      rw [e3, e4, Complex.ofReal_add, add_mul, Complex.exp_add, mul_mul_mul_comm, ← ih, e2, ← e]
  have pn : ∀ t ∈ Icc (0:ℝ) 1, p (n + 1) t = t := fun t ht => by
    simp only [p]; push_cast; rw [div_self N0.ne']; exact min_eq_left ht.2
  refine ⟨S (n + 1), ⟨hc, cS _, hne, fun t ht => ?_⟩, ?_⟩
  · have := key (n + 1) t ht
    rwa [pn t ht] at this
  · have z : ∀ i, p i 0 = 0 := fun i => min_eq_left (by positivity)
    have : (Λ 0 / Λ 0).arg = 0 := by rw [div_self (hne 0 ⟨le_rfl, zero_le_one⟩)]; simp
    simp only [S, z, this, Finset.sum_const_zero, add_zero]

/-- Two levels of a path on an interval differ by a constant integer multiple of `2 π`. -/
theorem IsLevel.sub_const {Λ : ℝ → ℂ} {θ θ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : IsLevel Λ θ (Icc a b)) (h' : IsLevel Λ θ' (Icc a b)) :
    ∃ k : ℤ, ∀ t ∈ Icc a b, θ t = θ' t + 2 * Real.pi * k := by
  have pi0 := Real.pi_pos
  have hint : ∀ t ∈ Icc a b, ∃ k : ℤ, θ t = θ' t + 2 * Real.pi * k := fun t ht => by
    have e := (h.polar t ht).symm.trans (h'.polar t ht)
    have e2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h.ne t ht))) e
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e2
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this; linarith
  obtain ⟨k, hk⟩ := hint a ⟨le_rfl, hab⟩
  refine ⟨k, fun t ht => ?_⟩
  obtain ⟨l, hl⟩ := hint t ht
  have cf : ContinuousOn (fun t => θ t - θ' t) (Icc a b) := h.contLevel.sub h'.contLevel
  have no : ∀ j : ℤ, ∀ x ∈ Icc a b, θ x - θ' x ≠ 2 * Real.pi * j + Real.pi := fun j x hx e => by
    obtain ⟨i, hi⟩ := hint x hx
    have : Real.pi * (2 * i) = Real.pi * (2 * j + 1) := by linarith
    have := mul_left_cancel₀ pi0.ne' this
    have : 2 * i = 2 * j + 1 := by exact_mod_cast this
    omega
  have aI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  rcases lt_trichotomy k l with hkl | hkl | hkl
  · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
    obtain ⟨x, hx, e⟩ := isPreconnected_Icc.intermediate_value aI ht cf
      (show 2 * Real.pi * k + Real.pi ∈ _ from ⟨by simp only [hk]; linarith, by simp only [hl]; nlinarith⟩)
    exact absurd e (no k x hx)
  · rw [hl, hkl]
  · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast hkl
    obtain ⟨x, hx, e⟩ := isPreconnected_Icc.intermediate_value ht aI cf
      (show 2 * Real.pi * l + Real.pi ∈ _ from ⟨by simp only [hl]; linarith, by simp only [hk]; nlinarith⟩)
    exact absurd e (no l x hx)

/-! ### C. Theorem `thm:cx-fermat` for the arcs themselves -/

/-- The point `√(c u) e^{iu}` of Fermat's spiral `|z|² = c u`. -/
noncomputable def arm (c u : ℝ) : ℂ := (√(c * u) : ℂ) * Complex.exp ((u : ℝ) * I)

/-- The two arcs `A_± = {± √(c u) e^{iu} : a ≤ u ≤ b}`. -/
def packet (c a b : ℝ) : Set ℂ := {z | ∃ u ∈ Icc a b, z = arm c u ∨ z = -arm c u}

/-- `e : [0, 1] → ℂ` is an arc from `√(c u) e^{iu}` to `-√(c u) e^{iu}` that has no other point in common with `packet c a b`.
(`u = b` for an exit at the outer end, `u = a` for the inner end.) -/
structure ExitArc (c a b u : ℝ) (e : ℝ → ℂ) : Prop where
  cont : ContinuousOn e (Icc 0 1)
  inj : InjOn e (Icc 0 1)
  start : e 0 = arm c u
  stop : e 1 = -arm c u
  avoid : ∀ t ∈ Ioo (0:ℝ) 1, e t ∉ packet c a b

/-- The set `S` contains the vertices of a non-degenerate square. -/
def HasSquare (S : Set ℂ) : Prop := ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, ∃ D ∈ S, SqC A B C D

theorem HasSquare.inscribes {S : Set ℂ} {K : Set Plane} (h : HasSquare S) (hS : ∀ z ∈ S, (z.re, z.im) ∈ K) : InscribesSquare K := by
  obtain ⟨A, hA, B, hB, C, hC, D, hD, h1, h2, h3⟩ := h
  refine ⟨_, hS A hA, _, hS B hB, _, hS C hC, _, hS D hD, (B - A).re, (B - A).im, fun h0 => h1 ?_, ?_, ?_, ?_⟩
  · have := Prod.ext_iff.1 h0
    exact sub_eq_zero.1 (Complex.ext this.1 this.2)
  · ext <;> simp
  · rw [h2]; ext
    · simp; ring
    · simp
  · rw [h3]; ext
    · simp; ring
    · simp

theorem SqC.conj {A B C D : ℂ} (h : SqC (starRingEnd ℂ A) (starRingEnd ℂ B) (starRingEnd ℂ C) (starRingEnd ℂ D)) : SqC A D C B := by
  obtain ⟨h1, h2, h3⟩ := h
  have h2' := congrArg (starRingEnd ℂ) h2
  have h3' := congrArg (starRingEnd ℂ) h3
  simp only [map_add, map_mul, map_sub, Complex.conj_conj, Complex.conj_I] at h2' h3'
  have h4 : B ≠ A := fun e => h1 (by rw [e])
  refine ⟨fun e => h4 ?_, ?_, ?_⟩
  · have : I * (B - A) = 0 := by linear_combination h3' - e
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left Complex.I_ne_zero)
  · rw [h2', h3']; linear_combination (B - A) * Complex.I_sq
  · rw [h3']; linear_combination (B - A) * Complex.I_sq

theorem norm_arm {c u : ℝ} (h : 0 ≤ c * u) : ‖arm c u‖ ^ 2 = c * u := by
  rw [arm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h]

theorem continuous_arm (c : ℝ) : Continuous (arm c) := by
  unfold arm
  exact (Complex.continuous_ofReal.comp (by fun_prop)).mul (Complex.continuous_exp.comp (by fun_prop))

theorem arm_ne_zero {c u : ℝ} (h : 0 < c * u) : arm c u ≠ 0 := fun e => by
  have := norm_arm h.le
  rw [e, norm_zero] at this
  linarith

theorem arm_polar {c u : ℝ} (h : 0 ≤ c * u) : arm c u = (‖arm c u‖ : ℂ) * Complex.exp ((u : ℝ) * I) := by
  have : ‖arm c u‖ = √(c * u) := by rw [← norm_arm h, Real.sqrt_sq (norm_nonneg _)]
  rw [this]; rfl

/-- The common form of both parts of Theorem `thm:cx-fermat`: the arcs `± √(c θ) e^{iθ}`, `a ≤ θ ≤ b`, with `c > 0` or `c < 0`, and an exit arc `e` at the end
`θ = b`. If `r ≤ |z|² ≤ R < (3 + 2√2) r` on all three arcs and `|z|²/c ≥ a + 15 π/2` on `e`, their union contains the vertices of a square. -/
theorem fermat_closed (hB : BrouwerBox 4) {c a b r R : ℝ} (hc : c ≠ 0) (hab : a < b) (hr : 0 < r) (hR : R < (3 + 2 * √2) * r)
    (h1 : ∀ u ∈ Icc a b, c * u ∈ Icc r R) {e : ℝ → ℂ} (he : ExitArc c a b b e)
    (h2 : ∀ t ∈ Icc (0:ℝ) 1, ‖e t‖ ^ 2 ∈ Icc r R) (h3 : ∀ t ∈ Icc (0:ℝ) 1, a + 15 / 2 * Real.pi ≤ ‖e t‖ ^ 2 / c) :
    HasSquare (packet c a b ∪ e '' Icc 0 1) := by
  have T0 : 0 < b - a := sub_pos.2 hab
  have bI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have pos : ∀ u ∈ Icc a b, 0 < c * u := fun u hu => hr.trans_le (h1 u hu).1
  -- the path
  let v₁ : ℝ → ℝ := fun t => a + 3 * t * (b - a)
  let v₃ : ℝ → ℝ := fun t => a + 3 * (1 - t) * (b - a)
  let e' : ℝ → ℂ := fun t => e (max 0 (min 1 (3 * t - 1)))
  let Λ : ℝ → ℂ := fun t => if t ≤ 1 / 3 then arm c (v₁ t) else if t ≤ 2 / 3 then e' t else -arm c (v₃ t)
  have ce' : Continuous e' := he.cont.comp_continuous (by fun_prop) fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have m1 : ∀ t ∈ Icc (0:ℝ) (1/3), v₁ t ∈ Icc a b := fun t ht => ⟨by simp only [v₁]; nlinarith [ht.1], by simp only [v₁]; nlinarith [ht.2]⟩
  have m3 : ∀ t ∈ Icc (2/3:ℝ) 1, v₃ t ∈ Icc a b := fun t ht => ⟨by simp only [v₃]; nlinarith [ht.2], by simp only [v₃]; nlinarith [ht.1]⟩
  have m2 : ∀ t ∈ Icc (1/3:ℝ) (2/3), 3 * t - 1 ∈ Icc (0:ℝ) 1 ∧ e' t = e (3 * t - 1) := fun t ht => by
    have h : 3 * t - 1 ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨h, by simp only [e']; rw [min_eq_right h.2, max_eq_right h.1]⟩
  have L1 : ∀ t ∈ Icc (0:ℝ) (1/3), Λ t = arm c (v₁ t) := fun t ht => ite_eq_left ht.2
  have L2 : ∀ t ∈ Icc (1/3:ℝ) (2/3), Λ t = e (3 * t - 1) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [L1 t ⟨by linarith, h.symm.le⟩, ← h]
      have e1 : v₁ (1/3) = b := by simp only [v₁]; ring
      rw [e1, ← he.start]; norm_num
    · simp only [Λ]; rw [ite_eq_right (not_le.2 h), ite_eq_left ht.2, (m2 t ht).2]
  have L3 : ∀ t ∈ Icc (2/3:ℝ) 1, Λ t = -arm c (v₃ t) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [L2 t ⟨by linarith, h.symm.le⟩, ← h]
      have e1 : v₃ (2/3) = b := by simp only [v₃]; ring
      rw [e1, ← he.stop]; norm_num
    · simp only [Λ]; rw [ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 h)]
  have cases3 : ∀ t ∈ Icc (0:ℝ) 1, t ∈ Icc (0:ℝ) (1/3) ∨ t ∈ Ioc (1/3:ℝ) (2/3) ∨ t ∈ Ioc (2/3:ℝ) 1 := fun t ht => by
    rcases le_or_gt t (1/3) with h | h
    · exact Or.inl ⟨ht.1, h⟩
    · rcases le_or_gt t (2/3) with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h', ht.2⟩)
  have cΛ : Continuous Λ := by
    refine Continuous.if_le ((continuous_arm c).comp (by fun_prop)) (Continuous.if_le ce' ((continuous_arm c).comp (by fun_prop)).neg
      continuous_id continuous_const fun t ht => ?_) continuous_id continuous_const fun t ht => ?_
    · have q : t ∈ Icc (2/3:ℝ) 1 := by constructor <;> linarith
      have q' : t ∈ Icc (1/3:ℝ) (2/3) := by constructor <;> linarith
      rw [← L3 t q, L2 t q', (m2 t q').2]
    · have q : t ∈ Icc (0:ℝ) (1/3) := by constructor <;> linarith
      have q' : t ∈ Icc (1/3:ℝ) (2/3) := by constructor <;> linarith
      rw [ite_eq_left (by linarith : t ≤ 2/3), ← L1 t q, L2 t q', (m2 t q').2]
  have ρ1 : ∀ t ∈ Icc (0:ℝ) (1/3), ‖Λ t‖ ^ 2 = c * v₁ t := fun t ht => by rw [L1 t ht, norm_arm (pos _ (m1 t ht)).le]
  have ρ3 : ∀ t ∈ Icc (2/3:ℝ) 1, ‖Λ t‖ ^ 2 = c * v₃ t := fun t ht => by rw [L3 t ht, norm_neg, norm_arm (pos _ (m3 t ht)).le]
  have ann : ∀ t ∈ Icc (0:ℝ) 1, ‖Λ t‖ ^ 2 ∈ Icc r R := fun t ht => by
    rcases cases3 t ht with h | h | h
    · rw [ρ1 t h]; exact h1 _ (m1 t h)
    · rw [L2 t ⟨h.1.le, h.2⟩]; exact h2 _ (m2 t ⟨h.1.le, h.2⟩).1
    · rw [ρ3 t ⟨h.1.le, h.2⟩]; exact h1 _ (m3 t ⟨h.1.le, h.2⟩)
  have ne : ∀ t ∈ Icc (0:ℝ) 1, Λ t ≠ 0 := fun t ht h0 => by
    have := (ann t ht).1; rw [h0, norm_zero] at this; norm_num at this; linarith
  -- different points of the three parts
  have armneg : ∀ u ∈ Icc a b, ∀ w ∈ Icc a b, arm c u ≠ -arm c w := fun u hu w hw e0 => by
    have q := congrArg (fun z => ‖z‖ ^ 2) e0
    simp only [norm_neg, norm_arm (pos u hu).le, norm_arm (pos w hw).le] at q
    rw [← mul_left_cancel₀ hc q] at e0
    exact arm_ne_zero (pos u hu) (self_eq_neg.1 e0)
  have d12 : ∀ t ∈ Icc (0:ℝ) (1/3), ∀ s ∈ Ioc (1/3:ℝ) (2/3), Λ t ≠ Λ s := fun t ht s hs e0 => by
    rw [L1 t ht, L2 s ⟨hs.1.le, hs.2⟩] at e0
    rcases hs.2.eq_or_lt with h | h
    · rw [h, show 3 * (2/3:ℝ) - 1 = 1 by norm_num, he.stop] at e0
      exact armneg _ (m1 t ht) _ bI e0
    · exact he.avoid (3 * s - 1) ⟨by linarith [hs.1], by linarith⟩ ⟨_, m1 t ht, Or.inl e0.symm⟩
  have d23 : ∀ t ∈ Ioc (2/3:ℝ) 1, ∀ s ∈ Ioc (1/3:ℝ) (2/3), Λ t ≠ Λ s := fun t ht s hs e0 => by
    have ht' : t ∈ Icc (2/3:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rcases hs.2.eq_or_lt with h | h
    · have : ‖Λ t‖ ^ 2 = ‖Λ s‖ ^ 2 := by rw [e0]
      rw [ρ3 t ht', h, ρ3 (2/3) ⟨le_rfl, by norm_num⟩] at this
      have := mul_left_cancel₀ hc this
      simp only [v₃] at this
      nlinarith [ht.1]
    · rw [L3 t ht', L2 s ⟨hs.1.le, hs.2⟩] at e0
      exact he.avoid (3 * s - 1) ⟨by linarith [hs.1], by linarith⟩ ⟨_, m3 t ht', Or.inr e0.symm⟩
  have d13 : ∀ t ∈ Icc (0:ℝ) (1/3), ∀ s ∈ Ioc (2/3:ℝ) 1, Λ t ≠ Λ s := fun t ht s hs e0 => by
    have hs' : s ∈ Icc (2/3:ℝ) 1 := ⟨hs.1.le, hs.2⟩
    rw [L1 t ht, L3 s hs'] at e0
    exact armneg _ (m1 t ht) _ (m3 s hs') e0
  have inj : InjOn Λ (Icc 0 1) := fun t ht s hs e0 => by
    have q : ‖Λ t‖ ^ 2 = ‖Λ s‖ ^ 2 := by rw [e0]
    rcases cases3 t ht with h | h | h <;> rcases cases3 s hs with k | k | k
    · rw [ρ1 t h, ρ1 s k] at q
      have := mul_left_cancel₀ hc q
      simp only [v₁] at this
      have : (t - s) * (b - a) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    · exact absurd e0 (d12 t h s k)
    · exact absurd e0 (d13 t h s k)
    · exact absurd e0.symm (d12 s k t h)
    · have h' : t ∈ Icc (1/3:ℝ) (2/3) := ⟨h.1.le, h.2⟩
      have k' : s ∈ Icc (1/3:ℝ) (2/3) := ⟨k.1.le, k.2⟩
      rw [L2 t h', L2 s k'] at e0
      have := he.inj (m2 t h').1 (m2 s k').1 e0; linarith
    · exact absurd e0.symm (d23 s k t h)
    · exact absurd e0.symm (d13 s k t h)
    · exact absurd e0 (d23 t h s k)
    · rw [ρ3 t ⟨h.1.le, h.2⟩, ρ3 s ⟨k.1.le, k.2⟩] at q
      have := mul_left_cancel₀ hc q
      simp only [v₃] at this
      have : (t - s) * (b - a) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
  -- the level
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) (1/3) := by norm_num
  have v0 : v₁ 0 = a := by simp only [v₁]; ring
  obtain ⟨θ, hΛ, hθ⟩ := exists_level cΛ.continuousOn ne (θ₀ := a) (by
    rw [L1 0 z0, v0]; exact arm_polar (pos a ⟨le_rfl, hab.le⟩).le)
  have ha1 : ∀ t ∈ Icc (0:ℝ) (1/3), θ t = v₁ t := by
    have l1 : IsLevel Λ v₁ (Icc 0 (1/3)) := ⟨cΛ.continuousOn, by fun_prop, fun t ht => ne t ⟨ht.1, by linarith [ht.2]⟩, fun t ht => by
      rw [L1 t ht]; exact arm_polar (pos _ (m1 t ht)).le⟩
    obtain ⟨k, hk⟩ := (hΛ.mono (Icc_subset_Icc_right (by norm_num))).sub_const (by norm_num) l1
    have := hk 0 z0
    rw [hθ, v0] at this
    intro t ht; rw [hk t ht]; linarith
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ t ∈ Icc (2/3:ℝ) 1, θ t = v₃ t + Real.pi + 2 * Real.pi * k := by
    have l3 : IsLevel Λ (fun t => v₃ t + Real.pi) (Icc (2/3) 1) :=
      ⟨cΛ.continuousOn, by fun_prop, fun t ht => ne t ⟨by linarith [ht.1], ht.2⟩, fun t ht => by
        rw [L3 t ht, norm_neg, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, mul_neg,
          ← arm_polar (pos _ (m3 t ht)).le]⟩
    exact (hΛ.mono (Icc_subset_Icc_left (by norm_num))).sub_const (by norm_num) l3
  obtain ⟨t, ht, sq⟩ := packet_closed hB (ϖ := (2 * k + 1) * Real.pi) (lam := a) (p := 1/3) (q := 2/3) hc hr hR (by norm_num) (by norm_num) (by norm_num)
    hΛ inj ann ⟨k, rfl⟩ (fun t ht => by rw [ha1 t ht, ρ1 t ht]) hθ (fun t ht => by rw [hk t ht, ρ3 t ht]; ring)
    (by rw [hk 1 ⟨by norm_num, le_rfl⟩]; simp only [v₃]; ring) (fun t ht => by rw [L2 t ht]; exact h3 _ (m2 t ht).1)
  have hS : ∀ t ∈ Icc (0:ℝ) 1, Λ t ∈ packet c a b ∪ e '' Icc 0 1 := fun t ht => by
    rcases cases3 t ht with h | h | h
    · exact Or.inl ⟨_, m1 t h, Or.inl (L1 t h)⟩
    · have h' : t ∈ Icc (1/3:ℝ) (2/3) := ⟨h.1.le, h.2⟩
      exact Or.inr ⟨_, (m2 t h').1, (L2 t h').symm⟩
    · have h' : t ∈ Icc (2/3:ℝ) 1 := ⟨h.1.le, h.2⟩
      exact Or.inl ⟨_, m3 t h', Or.inr (L3 t h')⟩
  exact ⟨_, hS _ (ht 0), _, hS _ (ht 1), _, hS _ (ht 2), _, hS _ (ht 3), sq⟩

/-- **Theorem `thm:cx-fermat` (1): the outer end of a Fermat packet cannot be closed near by.** Let `c, a > 0`, `b ≥ a + 15 π/2`, and let `e` be an arc that
joins the outer ends `± √(c b) e^{ib}` of the two arcs `± √(c u) e^{iu}`, `a ≤ u ≤ b`, and has no other point in common with them. If
`c (a + 15 π/2) ≤ |z|² < (3 + 2√2) c a` on `e`, then the union of the three arcs contains the vertices of a square. -/
theorem fermat_outer (hB : BrouwerBox 4) {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a + 15 / 2 * Real.pi ≤ b) {e : ℝ → ℂ}
    (he : ExitArc c a b b e) (h1 : ∀ t ∈ Icc (0:ℝ) 1, c * (a + 15 / 2 * Real.pi) ≤ ‖e t‖ ^ 2)
    (h2 : ∀ t ∈ Icc (0:ℝ) 1, ‖e t‖ ^ 2 < (3 + 2 * √2) * (c * a)) : HasSquare (packet c a b ∪ e '' Icc 0 1) := by
  have pi0 := Real.pi_pos
  obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ (he.cont.norm.pow 2)
  have hb : c * b ≤ ‖e t₀‖ ^ 2 := by
    have : ‖e 0‖ ^ 2 ≤ ‖e t₀‖ ^ 2 := hmax ⟨le_rfl, zero_le_one⟩
    rwa [he.start, norm_arm (by have : 0 < b := by linarith
                                positivity)] at this
  refine fermat_closed hB hc.ne' (by linarith) (r := c * a) (by positivity) (h2 t₀ ht₀)
    (fun u hu => ⟨mul_le_mul_of_nonneg_left hu.1 hc.le, (mul_le_mul_of_nonneg_left hu.2 hc.le).trans hb⟩) he
    (fun t ht => ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith) hc.le) (h1 t ht), hmax ht⟩)
    (fun t ht => by rw [le_div_iff₀ hc]; linarith [h1 t ht])

/-- **Theorem `thm:cx-fermat` (2): the inner end.** Let `c, a > 0`, `b ≥ a + 15 π/2`, and let `e` be an arc that joins the inner ends `± √(c a) e^{ia}` and
has no other point in common with the two arcs. If `c b / (3 + 2√2) < |z|² ≤ c (b - 15 π/2)` on `e`, then the union of the three arcs contains the
vertices of a square. -/
theorem fermat_inner (hB : BrouwerBox 4) {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a + 15 / 2 * Real.pi ≤ b) {e : ℝ → ℂ}
    (he : ExitArc c a b a e) (h1 : ∀ t ∈ Icc (0:ℝ) 1, c * b / (3 + 2 * √2) < ‖e t‖ ^ 2)
    (h2 : ∀ t ∈ Icc (0:ℝ) 1, ‖e t‖ ^ 2 ≤ c * (b - 15 / 2 * Real.pi)) : HasSquare (packet c a b ∪ e '' Icc 0 1) := by
  have pi0 := Real.pi_pos
  have carm : ∀ u, arm (-c) (-u) = starRingEnd ℂ (arm c u) := fun u => by
    simp only [arm, map_mul, Complex.conj_ofReal, neg_mul_neg]
    rw [← Complex.exp_conj]; simp
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ (he.cont.norm.pow 2)
  have b0 : 0 < b := by linarith
  have hr : 0 < ‖e t₀‖ ^ 2 := lt_trans (by positivity) (h1 t₀ ht₀)
  have hb : ‖e t₀‖ ^ 2 ≤ c * a := by
    have : ‖e t₀‖ ^ 2 ≤ ‖e 0‖ ^ 2 := hmin ⟨le_rfl, zero_le_one⟩
    rwa [he.start, norm_arm (by positivity)] at this
  have pk : ∀ z, starRingEnd ℂ z ∈ packet (-c) (-b) (-a) → z ∈ packet c a b := by
    rintro z ⟨u, hu, h⟩
    refine ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
    have := carm (-u)
    rw [neg_neg] at this
    rw [this] at h
    rcases h with h | h
    · exact Or.inl ((starRingEnd ℂ).injective h)
    · exact Or.inr ((starRingEnd ℂ).injective (by rw [h, map_neg]))
  obtain ⟨A, hA, B, hB, C, hC, D, hD, sq⟩ := fermat_closed hB (c := -c) (a := -b) (b := -a) (r := ‖e t₀‖ ^ 2) (R := c * b)
    (e := fun t => starRingEnd ℂ (e t)) (neg_ne_zero.2 hc.ne') (by linarith) hr
    (by have := h1 t₀ ht₀; rw [div_lt_iff₀ (by positivity)] at this; linarith)
    (fun u hu => ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩)
    ⟨Complex.continuous_conj.comp_continuousOn he.cont, fun s hs t ht h => he.inj hs ht ((starRingEnd ℂ).injective h),
      by rw [he.start, carm], by rw [he.stop, carm, map_neg], fun t ht h => he.avoid t ht (pk _ h)⟩
    (fun t ht => by
      rw [Complex.norm_conj]
      exact ⟨hmin ht, (h2 t ht).trans (mul_le_mul_of_nonneg_left (by linarith) hc.le)⟩)
    (fun t ht => by rw [Complex.norm_conj, div_neg, le_neg, div_le_iff₀ hc]; linarith [h2 t ht])
  have back : ∀ z ∈ packet (-c) (-b) (-a) ∪ (fun t => starRingEnd ℂ (e t)) '' Icc 0 1, starRingEnd ℂ z ∈ packet c a b ∪ e '' Icc 0 1 := by
    rintro z (h | ⟨t, ht, rfl⟩)
    · exact Or.inl (pk _ (by rwa [Complex.conj_conj]))
    · exact Or.inr ⟨t, ht, (Complex.conj_conj _).symm⟩
  exact ⟨_, back A hA, _, back D hD, _, back C hC, _, back B hB, SqC.conj (by simpa only [Complex.conj_conj] using sq)⟩

/-- Theorem `thm:cx-fermat` (1) for a Jordan curve `γ` that contains the two arcs `A_±` and the exit arc `e`. -/
theorem fermat_outer_jordan (hB : BrouwerBox 4) (γ : JordanCurve) {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a + 15 / 2 * Real.pi ≤ b)
    {e : ℝ → ℂ} (he : ExitArc c a b b e) (hγ : ∀ z ∈ packet c a b ∪ e '' Icc 0 1, (z.re, z.im) ∈ range γ.toFun)
    (h1 : ∀ t ∈ Icc (0:ℝ) 1, c * (a + 15 / 2 * Real.pi) ≤ ‖e t‖ ^ 2) (h2 : ∀ t ∈ Icc (0:ℝ) 1, ‖e t‖ ^ 2 < (3 + 2 * √2) * (c * a)) :
    InscribesSquare (range γ.toFun) :=
  (fermat_outer hB hc ha hab he h1 h2).inscribes hγ

/-- Theorem `thm:cx-fermat` (2) for a Jordan curve `γ` that contains the two arcs `A_±` and the arc `e` between their inner ends. -/
theorem fermat_inner_jordan (hB : BrouwerBox 4) (γ : JordanCurve) {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a + 15 / 2 * Real.pi ≤ b)
    {e : ℝ → ℂ} (he : ExitArc c a b a e) (hγ : ∀ z ∈ packet c a b ∪ e '' Icc 0 1, (z.re, z.im) ∈ range γ.toFun)
    (h1 : ∀ t ∈ Icc (0:ℝ) 1, c * b / (3 + 2 * √2) < ‖e t‖ ^ 2) (h2 : ∀ t ∈ Icc (0:ℝ) 1, ‖e t‖ ^ 2 ≤ c * (b - 15 / 2 * Real.pi)) :
    InscribesSquare (range γ.toFun) :=
  (fermat_inner hB hc ha hab he h1 h2).inscribes hγ

/-! ### D. Closing a corridor (Theorem `thm:cx-corridor`) -/

/-- The parameters of the arm `A_+ = Λ[0, s₀]` (`true`) or `A_- = Λ[s₁, 1]` (`false`). -/
def side (s₀ s₁ : ℝ) (σ : Bool) : Set ℝ := if σ then Icc 0 s₀ else Icc s₁ 1

/-- **Closing a corridor** (Theorem `thm:cx-corridor`). Let `Λ` be an injective path with level `θ` on `[0, 1]`, `θ(s₀) = θ(s₁) = u` and `θ ≥ u`
between `s₀ ≤ s₁`. Let `m k ≥ 1` and `σ k`, `k = 1, 2, 3`, be numbers of turns and signs, not all `m k` equal or not all `σ k` equal. (The values
for `k = 0` play no role.) Suppose that
(a) `θ(0), θ(1) < u - 2 π m k - β_κ` for all `k`;
(b) `|ξ| ≤ κ` for all points with `t 0 ∈ [s₀, s₁]`, `|θ(t k) - θ(t 0) + 2 π m k| ≤ β_κ` and `|z₀|² + |z₂|² = |z₁|² + |z₃|²`;
(c) for `t 0 ∈ {s₀, s₁}` and all points `t k` of the arms `A_{σ k}` with the levels `u + b_k - 2 π m k`, the number `|z₁|² + |z₃|² - |z₂|²` is strictly
between `|Λ(s₀)|²` and `|Λ(s₁)|²`.
Then `Λ` contains the vertices of a square. Nothing else is assumed about the path between `s₀` and `s₁`. -/
theorem corridor (hB : BrouwerBox 4) {κ u s₀ s₁ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {Λ : ℝ → ℂ} {θ : ℝ → ℝ} (h0 : 0 ≤ s₀) (h01 : s₀ ≤ s₁)
    (h1 : s₁ ≤ 1) (hΛ : IsLevel Λ θ (Icc 0 1)) (inj : InjOn Λ (Icc 0 1)) (e0 : θ s₀ = u) (e1 : θ s₁ = u) (above : ∀ t ∈ Icc s₀ s₁, u ≤ θ t)
    {m : Fin 4 → ℕ} {σ : Fin 4 → Bool} (hm : ∀ k ≠ 0, 1 ≤ m k) (hne : ∃ j ≠ 0, ∃ k ≠ 0, m j ≠ m k ∨ σ j ≠ σ k)
    (ha : ∀ k ≠ 0, θ 0 < u - 2 * Real.pi * m k - beta κ ∧ θ 1 < u - 2 * Real.pi * m k - beta κ)
    (hb : ∀ t : Fin 4 → ℝ, t 0 ∈ Icc s₀ s₁ → (∀ k ≠ 0, t k ∈ Icc 0 1 ∧ |θ (t k) - θ (t 0) + 2 * Real.pi * m k| ≤ beta κ) →
      ‖Λ (t 0)‖ ^ 2 + ‖Λ (t 2)‖ ^ 2 = ‖Λ (t 1)‖ ^ 2 + ‖Λ (t 3)‖ ^ 2 → ‖xi (‖Λ (t 0)‖ ^ 2) (‖Λ (t 1)‖ ^ 2) (‖Λ (t 3)‖ ^ 2)‖ ≤ κ)
    (hc : ∀ t : Fin 4 → ℝ, (t 0 = s₀ ∨ t 0 = s₁) → (∀ k ≠ 0, t k ∈ side s₀ s₁ (σ k) ∧
        θ (t k) = u + ba (clamp κ (xi (‖Λ (t 0)‖ ^ 2) (‖Λ (t 1)‖ ^ 2) (‖Λ (t 3)‖ ^ 2))) k - 2 * Real.pi * m k) →
      ‖Λ (t 1)‖ ^ 2 + ‖Λ (t 3)‖ ^ 2 - ‖Λ (t 2)‖ ^ 2 ∈ Ioo (min (‖Λ s₀‖ ^ 2) (‖Λ s₁‖ ^ 2)) (max (‖Λ s₀‖ ^ 2) (‖Λ s₁‖ ^ 2))) :
    ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc 0 1) ∧ SqC (Λ (t 0)) (Λ (t 1)) (Λ (t 2)) (Λ (t 3)) := by
  have pi0 := Real.pi_pos
  have bpi := beta_lt_pi hκ1
  have sI : Icc s₀ s₁ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc h0 h1
  obtain ⟨tm, htm, hmax⟩ := (isCompact_Icc (a := s₀) (b := s₁)).exists_isMaxOn ⟨s₀, le_rfl, h01⟩ (hΛ.contLevel.mono sI)
  have tm1 := sI htm
  let a : Fin 4 → ℝ := fun k => if k = 0 then s₀ else if σ k then 0 else 1
  let b : Fin 4 → ℝ := fun k => if k = 0 then s₁ else tm
  let n : Fin 4 → ℤ := fun k => if k = 0 then 0 else m k
  have a0 : a 0 = s₀ := by simp [a]
  have b0 : b 0 = s₁ := by simp [b]
  have bk : ∀ k ≠ 0, b k = tm := fun k hk => by simp [b, hk]
  have nk : ∀ k ≠ 0, ((n k : ℤ) : ℝ) = m k := fun k hk => by simp [n, hk]
  have mk : ∀ k ≠ 0, (1:ℝ) ≤ m k := fun k hk => by exact_mod_cast hm k hk
  have sub0 : uIcc (a 0) (b 0) = Icc s₀ s₁ := by rw [a0, b0, uIcc_of_le h01]
  have subk : ∀ k ≠ 0, uIcc (a k) (b k) = if σ k then Icc 0 tm else Icc tm 1 := fun k hk => by
    rw [bk k hk]
    cases h : σ k <;> simp only [a, hk, h, ite_false, ite_true, Bool.false_eq_true]
    · exact uIcc_of_ge tm1.2
    · exact uIcc_of_le tm1.1
  have sub : ∀ k, uIcc (a k) (b k) ⊆ Icc 0 1 := fun k => by
    by_cases hk : k = 0
    · rw [hk, sub0]; exact sI
    · rw [subk k hk]; split_ifs
      · exact Icc_subset_Icc_right tm1.2
      · exact Icc_subset_Icc_left tm1.1
  -- the points of `Z` over `s₀` and `s₁`
  have mid : ∀ t ∈ ZSet κ (fun _ => Λ) (fun _ => θ) a b n, (t 0 = s₀ ∨ t 0 = s₁) →
      ‖Λ (t 1)‖ ^ 2 + ‖Λ (t 3)‖ ^ 2 - ‖Λ (t 2)‖ ^ 2 ∈ Ioo (min (‖Λ s₀‖ ^ 2) (‖Λ s₁‖ ^ 2)) (max (‖Λ s₀‖ ^ 2) (‖Λ s₁‖ ^ 2)) := fun t ht h => by
    refine hc t h fun k hk => ?_
    have hu : θ (t 0) = u := by rcases h with h | h <;> rw [h] <;> assumption
    have e := ht.2 k
    simp only [hu, nk k hk] at e
    refine ⟨?_, e⟩
    have h5 := (abs_le.1 (abs_ba_le (norm_clamp_le hκ (xiAt (fun _ => Λ) t)) hκ1 k)).2
    have h7 : θ (t k) < u := by rw [e]; nlinarith [mk k hk]
    have h8 : t k ∉ Icc s₀ s₁ := fun h => absurd (above _ h) (not_le.2 h7)
    have h9 := ht.1 k
    rw [subk k hk] at h9
    unfold side
    split_ifs at h9 ⊢
    · refine ⟨h9.1, ?_⟩
      by_contra hcon
      exact h8 ⟨(not_le.1 hcon).le, h9.2.trans htm.2⟩
    · refine ⟨?_, h9.2⟩
      by_contra hcon
      exact h8 ⟨htm.1.trans h9.1, (not_le.1 hcon).le⟩
  obtain ⟨t, ht, -, sq | eq⟩ := four_paths hB hκ hκ1 (Λ := fun _ => Λ) (θ := fun _ => θ) (a := a) (b := b) (n := n) (fun k => hΛ.mono (sub k))
    (by simp [n])
    (fun k hk s hs => by
      rw [sub0] at hs
      have h6 := ha k hk
      have h7 := above s hs
      rw [nk k hk]
      simp only [a, hk, ite_false]
      split_ifs <;> linarith)
    (fun k hk s hs => by
      rw [sub0] at hs
      have h6 := mk k hk
      have h7 : θ s ≤ θ tm := hmax hs
      rw [nk k hk, bk k hk]; nlinarith)
    (fun t ht he => by
      have m0 := ht.1 0
      rw [sub0] at m0
      refine hb t m0 (fun k hk => ⟨sub k (ht.1 k), ?_⟩) (by unfold flag at he; linarith)
      have := ZSet_near hκ hκ1 ht k
      rwa [nk k hk] at this)
    (by
      have F : ∀ t, flag (fun _ => Λ) t = ‖Λ (t 0)‖ ^ 2 - (‖Λ (t 1)‖ ^ 2 + ‖Λ (t 3)‖ ^ 2 - ‖Λ (t 2)‖ ^ 2) := fun t => by unfold flag; ring
      rcases le_total (‖Λ s₀‖ ^ 2) (‖Λ s₁‖ ^ 2) with h | h
      · left
        constructor <;> intro t ht e
        · rw [a0] at e
          have := mid t ht (Or.inl e)
          rw [min_eq_left h] at this
          rw [F, e]; linarith [this.1]
        · rw [b0] at e
          have := mid t ht (Or.inr e)
          rw [max_eq_right h] at this
          rw [F, e]; linarith [this.2]
      · right
        constructor <;> intro t ht e
        · rw [a0] at e
          have := mid t ht (Or.inl e)
          rw [max_eq_left h] at this
          rw [F, e]; linarith [this.2]
        · rw [b0] at e
          have := mid t ht (Or.inr e)
          rw [min_eq_right h] at this
          rw [F, e]; linarith [this.1])
  · exact ⟨t, fun k => sub k (ht.1 k), sq⟩
  · exfalso
    obtain ⟨j, hj, k, hk, h⟩ := hne
    have hjk : t j = t k := inj (sub j (ht.1 j)) (sub k (ht.1 k)) ((eq j).1.trans (eq k).1.symm)
    have lj := (eq j).2
    have lk := (eq k).2
    simp only [nk j hj] at lj
    simp only [nk k hk] at lk
    rcases h with h | h
    · rw [hjk, lk] at lj
      have : Real.pi * (m j : ℝ) = Real.pi * m k := by linarith
      exact h (by exact_mod_cast mul_left_cancel₀ pi0.ne' this)
    · have m0 := ht.1 0
      rw [sub0] at m0
      have q1 : θ (t 0) ≤ θ tm := hmax m0
      have q2 : t j = tm := by
        have hj' := ht.1 j
        have hk' := ht.1 k
        rw [subk j hj] at hj'
        rw [subk k hk, ← hjk] at hk'
        cases e : σ j <;> cases e' : σ k <;> simp only [e, e', ite_true, ite_false, Bool.false_eq_true] at hj' hk' h
        · exact absurd rfl h
        · exact le_antisymm hk'.2 hj'.1
        · exact le_antisymm hj'.2 hk'.1
        · exact absurd rfl h
      rw [q2] at lj
      nlinarith [mk j hj]

/-- Theorem `thm:cx-corridor` with its last statement: condition (b) holds with `κ = √2 (R - r)/(R + r)` if `r ≤ |Λ|² ≤ R < (3 + 2√2) r`. -/
theorem corridor_annulus (hB : BrouwerBox 4) {r R u s₀ s₁ : ℝ} (hr : 0 < r) (rR : r < R) (hR : R < (3 + 2 * √2) * r) {Λ : ℝ → ℂ} {θ : ℝ → ℝ}
    (h0 : 0 ≤ s₀) (h01 : s₀ ≤ s₁) (h1 : s₁ ≤ 1) (hΛ : IsLevel Λ θ (Icc 0 1)) (inj : InjOn Λ (Icc 0 1))
    (ann : ∀ t ∈ Icc 0 1, ‖Λ t‖ ^ 2 ∈ Icc r R) (e0 : θ s₀ = u) (e1 : θ s₁ = u) (above : ∀ t ∈ Icc s₀ s₁, u ≤ θ t)
    {m : Fin 4 → ℕ} {σ : Fin 4 → Bool} (hm : ∀ k ≠ 0, 1 ≤ m k) (hne : ∃ j ≠ 0, ∃ k ≠ 0, m j ≠ m k ∨ σ j ≠ σ k)
    (ha : ∀ k ≠ 0, θ 0 < u - 2 * Real.pi * m k - beta (√2 * ((R - r) / (R + r))) ∧ θ 1 < u - 2 * Real.pi * m k - beta (√2 * ((R - r) / (R + r))))
    (hc : ∀ t : Fin 4 → ℝ, (t 0 = s₀ ∨ t 0 = s₁) → (∀ k ≠ 0, t k ∈ side s₀ s₁ (σ k) ∧ θ (t k) =
        u + ba (clamp (√2 * ((R - r) / (R + r))) (xi (‖Λ (t 0)‖ ^ 2) (‖Λ (t 1)‖ ^ 2) (‖Λ (t 3)‖ ^ 2))) k - 2 * Real.pi * m k) →
      ‖Λ (t 1)‖ ^ 2 + ‖Λ (t 3)‖ ^ 2 - ‖Λ (t 2)‖ ^ 2 ∈ Ioo (min (‖Λ s₀‖ ^ 2) (‖Λ s₁‖ ^ 2)) (max (‖Λ s₀‖ ^ 2) (‖Λ s₁‖ ^ 2))) :
    ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc 0 1) ∧ SqC (Λ (t 0)) (Λ (t 1)) (Λ (t 2)) (Λ (t 3)) :=
  corridor hB (mul_pos (by positivity) (div_pos (sub_pos.2 rR) (by linarith))) (ratio_bound hr rR.le hR) h0 h01 h1 hΛ inj e0 e1 above hm hne ha
    (fun _ h2 h3 h4 => xi_le_of_annulus hr (ann _ ⟨h0.trans h2.1, h2.2.trans h1⟩) (ann _ (h3 1 (by decide)).1) (ann _ (h3 2 (by decide)).1)
      (ann _ (h3 3 (by decide)).1) h4) hc

/-! ### Witnesses -/

/-- Lemma `lem:cx-square` for `x₀ = 1.2`, `x₁ = 1.2`, `x₃ = 1`: here `|ξ| < 1`, and the square is not a point. -/
example : ‖xi 1.2 1.2 1‖ < 1 ∧ ∃ m v : ℂ, v ≠ 0 ∧ ∀ k : Fin 4,
    m + I ^ (k : ℕ) * v = (√(moduli 1.2 1.2 1 k) : ℂ) * Complex.exp ((0 + ba (xi 1.2 1.2 1) k : ℝ) * I) := by
  have h : ‖xi 1.2 1.2 1‖ < 1 := by
    refine (norm_xi_le (r := 1) (R := 1.2) one_pos ?_ ?_ ?_ ?_).trans_lt (ratio_bound one_pos (by norm_num) ?_) <;>
      first | (constructor <;> norm_num) | nlinarith [Real.sqrt_nonneg 2]
  refine ⟨h, ?_⟩
  obtain ⟨m, v, -, hv, hk⟩ := square_of_moduli (by norm_num) h 0
  refine ⟨m, v, fun h0 => ?_, fun k => (hk k).2⟩
  have := congrArg Complex.re (hv.1 h0)
  norm_num [xi] at this

/-- `delta_sign` applies to these numbers, `r = 1`: `δ > 0`. -/
example : 0 < ba (((1:ℝ) : ℂ) * xi 1.2 1.2 1) 2 - ba (((1:ℝ) : ℂ) * xi 1.2 1.2 1) 1 - ba (((1:ℝ) : ℂ) * xi 1.2 1.2 1) 3 := by
  refine (delta_sign (by norm_num) one_pos ?_).2.1.2 (by norm_num)
  rw [Complex.ofReal_one, one_mul]
  refine (norm_xi_le (r := 1) (R := 1.2) one_pos ?_ ?_ ?_ ?_).trans_lt (ratio_bound one_pos (by norm_num) ?_) <;>
    first | (constructor <;> norm_num) | nlinarith [Real.sqrt_nonneg 2]

theorem isLevel_polar {ρ θ : ℝ → ℝ} {S : Set ℝ} (hρ : ContinuousOn ρ S) (hθ : ContinuousOn θ S) (h : ∀ t ∈ S, 0 < ρ t) :
    IsLevel (fun t => (√(ρ t) : ℂ) * Complex.exp ((θ t : ℝ) * I)) θ S ∧
      ∀ t ∈ S, ‖(√(ρ t) : ℂ) * Complex.exp ((θ t : ℝ) * I)‖ ^ 2 = ρ t := by
  have n : ∀ t, ‖(√(ρ t) : ℂ) * Complex.exp ((θ t : ℝ) * I)‖ = √(ρ t) := fun t => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨⟨?_, hθ, fun t ht h0 => ?_, fun t _ => by rw [n]⟩, fun t ht => by rw [n, Real.sq_sqrt (h t ht).le]⟩
  · exact (Complex.continuous_ofReal.comp_continuousOn hρ.sqrt).mul
      (Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn hθ).mul continuousOn_const))
  · have := n t
    rw [h0, norm_zero] at this
    exact (Real.sqrt_pos.2 (h t ht)).ne this

/-- `four_paths` applies to `κ = 1/2`, the segment-like path `Λ₀` with `|Λ₀(s)|² = 1 + s/2` and level `0`, and three circular paths
`√(x_k) e^{i(8t - 4)}`, `x₁ = 1.2`, `x₂ = x₃ = 1`, with `n k = 0`; the result is a square, not a point, since `x₁ ≠ x₂`. -/
example (hB : BrouwerBox 4) : ∃ t : Fin 4 → ℝ, SqC ((√(1 + t 0 / 2) : ℂ) * Complex.exp (((0:ℝ) : ℂ) * I))
    ((√1.2 : ℂ) * Complex.exp (((8 * t 1 - 4 : ℝ) : ℂ) * I)) ((√1 : ℂ) * Complex.exp (((8 * t 2 - 4 : ℝ) : ℂ) * I))
    ((√1 : ℂ) * Complex.exp (((8 * t 3 - 4 : ℝ) : ℂ) * I)) := by
  let ρ : Fin 4 → ℝ → ℝ := ![fun s => 1 + s / 2, fun _ => 1.2, fun _ => 1, fun _ => 1]
  let θ : Fin 4 → ℝ → ℝ := ![fun _ => 0, fun t => 8 * t - 4, fun t => 8 * t - 4, fun t => 8 * t - 4]
  have L : ∀ k, IsLevel (fun t => (√(ρ k t) : ℂ) * Complex.exp ((θ k t : ℝ) * I)) (θ k) (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ‖(√(ρ k t) : ℂ) * Complex.exp ((θ k t : ℝ) * I)‖ ^ 2 = ρ k t := fun k => by
    refine isLevel_polar ?_ ?_ fun t ht => ?_ <;> fin_cases k <;> simp [ρ, θ] <;> first | fun_prop | linarith [ht.1]
  have u01 : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have b1 := beta_lt_pi (κ := 1/2) (by norm_num)
  have b2 : beta (1/2) < 4 := b1.trans Real.pi_lt_four
  have θk : ∀ k ≠ 0, θ k = fun t => 8 * t - 4 := fun k hk => by fin_cases k <;> simp [θ] at hk ⊢
  have fl : ∀ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc (0:ℝ) 1) →
      flag (fun k t => (√(ρ k t) : ℂ) * Complex.exp ((θ k t : ℝ) * I)) t = t 0 / 2 - 0.2 := fun t ht => by
    simp only [flag]; rw [(L 0).2 _ (ht 0), (L 1).2 _ (ht 1), (L 2).2 _ (ht 2), (L 3).2 _ (ht 3)]
    simp [ρ]; ring
  obtain ⟨t, ht, -, sq | eq⟩ := four_paths hB (κ := 1/2) (by norm_num) (by norm_num) (Λ := fun k t => (√(ρ k t) : ℂ) * Complex.exp ((θ k t : ℝ) * I))
    (θ := θ) (a := fun _ => 0) (b := fun _ => 1) (n := fun _ => 0) (fun k => by rw [u01]; exact (L k).1) rfl
    (fun k hk s _ => by rw [θk k hk]; simp [θ]; linarith) (fun k hk s _ => by rw [θk k hk]; simp [θ]; linarith)
    (fun t ht he => by
      have h := fun k => ht.1 k
      simp only [u01] at h
      rw [fl t h] at he
      have t0 : t 0 = 0.4 := by linarith
      simp only [xiAt]
      rw [(L 0).2 _ (h 0), (L 1).2 _ (h 1), (L 3).2 _ (h 3)]
      simp only [ρ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, t0]
      refine (norm_xi_le (r := 1) (R := 1.2) one_pos ?_ ?_ ?_ ?_).trans ?_
      iterate 4 (constructor <;> norm_num)
      have : √2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
      norm_num; linarith)
    (Or.inl ⟨fun t ht e => by
      have h := fun k => ht.1 k
      simp only [u01] at h
      rw [fl t h, e]; norm_num, fun t ht e => by
      have h := fun k => ht.1 k
      simp only [u01] at h
      rw [fl t h, e]; norm_num⟩)
  · exact ⟨t, sq⟩
  · exfalso
    have h := fun k => ht.1 k
    simp only [u01] at h
    have q1 := (L 1).2 _ (h 1)
    rw [(eq 1).1.trans (eq 2).1.symm, (L 2).2 _ (h 2)] at q1
    norm_num [ρ] at q1

/-! An explicit Jordan curve that satisfies the hypotheses of all theorems of parts C and D: the arc `|z|² = u`, `100 ≤ u ≤ 100 + 10 π`, outwards, half
of the outer circle, the opposite arc inwards, half of the inner circle. -/

/-- `0` before `0`, then slope `1`, then `1`. -/
noncomputable def cl (x : ℝ) : ℝ := max 0 (min 1 x)

/-- `|z|²` on the witness: `100 + 10 π min(t, 1, 3 - t)⁺`. -/
noncomputable def wr (t : ℝ) : ℝ := 100 + 10 * Real.pi * max 0 (min (min t 1) (3 - t))

/-- The level of the witness minus `|z|²`, divided by `π`. -/
noncomputable def wh (t : ℝ) : ℝ := cl (t - 1) - cl (t - 3)

/-- The level of the witness. -/
noncomputable def wl (t : ℝ) : ℝ := wr t + Real.pi * wh t

/-- The witness, a closed path on `[0, 4]`. -/
noncomputable def wit (t : ℝ) : ℂ := (√(wr t) : ℂ) * Complex.exp ((wl t : ℝ) * I)

theorem wit_cases {t : ℝ} (ht : t ∈ Icc (0:ℝ) 4) :
    (t ≤ 1 ∧ wr t = 100 + 10 * Real.pi * t ∧ wh t = 0) ∨ (1 ≤ t ∧ t ≤ 2 ∧ wr t = 100 + 10 * Real.pi ∧ wh t = t - 1) ∨
    (2 ≤ t ∧ t ≤ 3 ∧ wr t = 100 + 10 * Real.pi * (3 - t) ∧ wh t = 1) ∨ (3 ≤ t ∧ wr t = 100 ∧ wh t = 4 - t) := by
  obtain ⟨h0, h4⟩ := ht
  unfold wr wh cl
  rcases le_total t 1 with h | h
  · left
    rw [min_eq_left h, min_eq_left (by linarith : t ≤ 3 - t), max_eq_right h0, min_eq_right (by linarith : t - 1 ≤ 1), max_eq_left (by linarith),
      min_eq_right (by linarith : t - 3 ≤ 1), max_eq_left (by linarith)]
    exact ⟨h, rfl, by ring⟩
  rcases le_total t 2 with h' | h'
  · right; left
    rw [min_eq_right h, min_eq_left (by linarith : 1 ≤ 3 - t), max_eq_right zero_le_one, min_eq_right (by linarith : t - 1 ≤ 1),
      max_eq_right (by linarith), min_eq_right (by linarith : t - 3 ≤ 1), max_eq_left (by linarith)]
    exact ⟨h, h', by ring, by ring⟩
  rcases le_total t 3 with h3 | h3
  · right; right; left
    rw [min_eq_right h, min_eq_right (by linarith : 3 - t ≤ 1), max_eq_right (by linarith), min_eq_left (by linarith : 1 ≤ t - 1),
      max_eq_right zero_le_one, min_eq_right (by linarith : t - 3 ≤ 1), max_eq_left (by linarith)]
    exact ⟨h', h3, rfl, by ring⟩
  · right; right; right
    rw [min_eq_right h, min_eq_right (by linarith : 3 - t ≤ 1), max_eq_left (by linarith), min_eq_left (by linarith : 1 ≤ t - 1),
      max_eq_right zero_le_one, min_eq_right (by linarith : t - 3 ≤ 1), max_eq_right (by linarith)]
    exact ⟨h3, by ring, by ring⟩

theorem wr_mem (t : ℝ) : wr t ∈ Icc 100 (100 + 10 * Real.pi) := by
  have pi0 := Real.pi_pos
  have h1 : max 0 (min (min t 1) (3 - t)) ≤ 1 := max_le zero_le_one ((min_le_left _ _).trans (min_le_right _ _))
  have h0 : 0 ≤ max 0 (min (min t 1) (3 - t)) := le_max_left _ _
  unfold wr; constructor <;> nlinarith

theorem continuous_wr : Continuous wr := by unfold wr; fun_prop
theorem continuous_wl : Continuous wl := by unfold wl wr wh cl; fun_prop

theorem wit_level (S : Set ℝ) : IsLevel wit wl S ∧ ∀ t ∈ S, ‖wit t‖ ^ 2 = wr t :=
  isLevel_polar continuous_wr.continuousOn continuous_wl.continuousOn fun t _ => by linarith [(wr_mem t).1]

theorem wit_norm (t : ℝ) : ‖wit t‖ ^ 2 = wr t := (wit_level univ).2 t trivial

theorem continuous_wit : Continuous wit := continuousOn_univ.1 (wit_level univ).1.cont

theorem wh_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 4) : wh t ∈ Icc (0:ℝ) 1 := by
  rcases wit_cases ht with ⟨h, -, e⟩ | ⟨h, h', -, e⟩ | ⟨h, h', -, e⟩ | ⟨h, -, e⟩ <;> rw [e] <;> constructor <;> linarith [ht.1, ht.2]

/-- The witness is injective on `[0, 4]` up to the common ends. -/
theorem wit_inj {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 4) (hs : s ∈ Icc (0:ℝ) 4) (h : wit t = wit s) : t = s ∨ t = 0 ∧ s = 4 ∨ t = 4 ∧ s = 0 := by
  have pi3 := Real.pi_gt_three
  have r : wr t = wr s := by rw [← wit_norm, ← wit_norm, h]
  have l : wh t = wh s := by
    have p1 := (wit_level univ).1.polar t trivial
    have p2 := (wit_level univ).1.polar s trivial
    rw [h] at p1
    have e := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ((wit_level univ).1.ne s trivial))) (p1.symm.trans p2)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have := congrArg Complex.im hk
    simp at this
    have h2 : Real.pi * (wh t - wh s) = Real.pi * (2 * k) := by unfold wl at this; linarith
    have h3 := mul_left_cancel₀ (by positivity) h2
    have a := wh_mem ht
    have b := wh_mem hs
    have k1 : (-1 : ℝ) < k := by linarith [a.1, b.2]
    have k2 : (k : ℝ) < 1 := by linarith [a.2, b.1]
    have : k = 0 := by
      have : (-1 : ℤ) < k := by exact_mod_cast k1
      have : k < 1 := by exact_mod_cast k2
      omega
    rw [this] at h3; push_cast at h3; linarith
  have q : ∀ x y : ℝ, 100 + 10 * Real.pi * x = 100 + 10 * Real.pi * y → x = y := fun x y h =>
    mul_left_cancel₀ (show 10 * Real.pi ≠ 0 by positivity) (by linarith)
  have q1 : ∀ x : ℝ, 100 + 10 * Real.pi * x = 100 + 10 * Real.pi → x = 1 := fun x h => q x 1 (by linarith)
  have q0 : ∀ x : ℝ, 100 + 10 * Real.pi * x = 100 → x = 0 := fun x h => q x 0 (by linarith)
  obtain ⟨t0, t4⟩ := ht
  obtain ⟨s0, s4⟩ := hs
  rcases wit_cases ⟨t0, t4⟩ with ⟨a, e, f⟩ | ⟨a, a', e, f⟩ | ⟨a, a', e, f⟩ | ⟨a, e, f⟩ <;>
    rcases wit_cases ⟨s0, s4⟩ with ⟨b, e', f'⟩ | ⟨b, b', e', f'⟩ | ⟨b, b', e', f'⟩ | ⟨b, e', f'⟩ <;>
      rw [e, e'] at r <;> rw [f, f'] at l
  · left; exact q _ _ r
  · left; have := q1 _ r; linarith
  · norm_num at l
  · have := q0 _ r; right; left; constructor <;> linarith
  · left; have := q1 _ r.symm; linarith
  · left; linarith
  · left; have := q1 _ r.symm; linarith
  · exact absurd r (by linarith)
  · norm_num at l
  · left; have := q1 _ r; linarith
  · left; have := q _ _ r; linarith
  · left; have := q0 _ r; linarith
  · have := q0 _ r.symm; right; right; constructor <;> linarith
  · exact absurd r (by linarith)
  · left; have := q0 _ r.symm; linarith
  · left; linarith

theorem wit_inj' : InjOn wit (Icc 0 3) := fun t ht s hs h => by
  rcases wit_inj ⟨ht.1, by linarith [ht.2]⟩ ⟨hs.1, by linarith [hs.2]⟩ h with h | h | h
  · exact h
  · linarith [hs.2, h.2]
  · linarith [ht.2, h.1]

theorem wit_arm {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : wit t = arm 1 (100 + 10 * Real.pi * t) := by
  have e : wr t = 100 + 10 * Real.pi * t ∧ wh t = 0 := by
    rcases wit_cases ⟨ht.1, by linarith [ht.2]⟩ with h | h | h | h
    · exact h.2
    · have : t = 1 := le_antisymm ht.2 h.1
      rw [h.2.2.1, h.2.2.2, this]; constructor <;> ring
    · linarith [ht.2, h.1]
    · linarith [ht.2, h.1]
  rw [wit, wl, arm, e.1, e.2]; simp

theorem wit_arm' {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : wit (3 - t) = -arm 1 (100 + 10 * Real.pi * t) := by
  have e : wr (3 - t) = 100 + 10 * Real.pi * t ∧ wh (3 - t) = 1 := by
    rcases wit_cases (t := 3 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ with h | h | h | h
    · linarith [ht.2, h.1]
    · have : t = 1 := by linarith [ht.2, h.2.1]
      rw [h.2.2.1, h.2.2.2, this]; constructor <;> ring
    · rw [h.2.2.1, h.2.2.2]; constructor <;> ring
    · have : t = 0 := by linarith [ht.1, h.1]
      rw [h.2.1, h.2.2, this]; constructor <;> ring
  rw [wit, wl, arm, e.1, e.2, mul_one, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; simp

theorem packet_wit {z : ℂ} (h : z ∈ packet 1 100 (100 + 10 * Real.pi)) : ∃ t ∈ Icc (0:ℝ) 1 ∪ Icc 2 3, z = wit t := by
  have pi0 := Real.pi_pos
  obtain ⟨u, hu, h⟩ := h
  have ht : (u - 100) / (10 * Real.pi) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith [hu.1]) (by positivity), (div_le_one (by positivity)).2 (by linarith [hu.2])⟩
  have e : 100 + 10 * Real.pi * ((u - 100) / (10 * Real.pi)) = u := by field_simp; ring
  rcases h with h | h
  · exact ⟨_, Or.inl ht, by rw [wit_arm ht, e, h]⟩
  · exact ⟨3 - (u - 100) / (10 * Real.pi), Or.inr ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [wit_arm' ht, e, h]⟩

theorem wit_four : wit 4 = wit 0 := by
  have a := wit_arm' (t := 0) ⟨le_rfl, zero_le_one⟩
  have b := wit_arm (t := 0) ⟨le_rfl, zero_le_one⟩
  have e : wr 4 = 100 ∧ wh 4 = 0 := by
    rcases wit_cases (t := 4) ⟨by norm_num, le_rfl⟩ with h | h | h | h
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · exact ⟨h.2.1, by rw [h.2.2]; ring⟩
  rw [b, wit, wl, arm, e.1, e.2]; simp

/-- The outer half circle is an exit arc of the packet at its outer end. -/
theorem exit_outer : ExitArc 1 100 (100 + 10 * Real.pi) (100 + 10 * Real.pi) (fun s => wit (1 + s)) where
  cont := (continuous_wit.comp (by fun_prop)).continuousOn
  inj := fun t ht s hs h => by
    have := wit_inj' ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ h; linarith
  start := by simp only [add_zero]; rw [wit_arm ⟨zero_le_one, le_rfl⟩, mul_one]
  stop := by
    have := wit_arm' (t := 1) ⟨zero_le_one, le_rfl⟩
    rw [mul_one] at this
    rw [← this]; norm_num
  avoid := fun t ht h => by
    obtain ⟨s, hs, e⟩ := packet_wit h
    have hs' : s ∈ Icc (0:ℝ) 3 := by rcases hs with h | h <;> constructor <;> linarith [h.1, h.2]
    have := wit_inj' ⟨by linarith [ht.1], by linarith [ht.2]⟩ hs' e
    rcases hs with h | h <;> linarith [h.1, h.2, ht.1, ht.2]

/-- The inner half circle, run backwards, is an exit arc of the packet at its inner end. -/
theorem exit_inner : ExitArc 1 100 (100 + 10 * Real.pi) 100 (fun s => wit (4 - s)) where
  cont := (continuous_wit.comp (by fun_prop)).continuousOn
  inj := fun t ht s hs h => by
    rcases wit_inj ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩ h with h | h | h
    · linarith
    · linarith [h.1, ht.2]
    · linarith [h.2, hs.2]
  start := by
    simp only [sub_zero]
    rw [wit_four, wit_arm ⟨le_rfl, zero_le_one⟩, mul_zero, add_zero]
  stop := by
    have := wit_arm' (t := 0) ⟨le_rfl, zero_le_one⟩
    rw [mul_zero, add_zero] at this
    rw [← this]; norm_num
  avoid := fun t ht h => by
    obtain ⟨s, hs, e⟩ := packet_wit h
    have hs' : s ∈ Icc (0:ℝ) 4 := by rcases hs with h | h <;> constructor <;> linarith [h.1, h.2]
    rcases wit_inj ⟨by linarith [ht.2], by linarith [ht.1]⟩ hs' e with h' | h' | h'
    · rcases hs with h | h <;> linarith [h.1, h.2, ht.1, ht.2]
    · linarith [h'.1, ht.2]
    · linarith [h'.1, ht.1]

theorem outer_const {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖wit (1 + t)‖ ^ 2 = 100 + 10 * Real.pi := by
  rw [wit_norm]
  rcases wit_cases (t := 1 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ with h | h | h | h
  · have : t = 0 := by linarith [ht.1, h.1]
    rw [h.2.1, this]; ring
  · exact h.2.2.1
  · have : t = 1 := by linarith [ht.2, h.1]
    rw [h.2.2.1, this]; ring
  · linarith [ht.2, h.1]

theorem inner_const {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖wit (4 - t)‖ ^ 2 = 100 := by
  rw [wit_norm]
  rcases wit_cases (t := 4 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ with h | h | h | h
  · linarith [ht.2, h.1]
  · linarith [ht.2, h.2.1]
  · have : t = 1 := by linarith [ht.2, h.2.1]
    rw [h.2.2.1, this]; ring
  · exact h.2.1

/-- The closed path `wit` as a Jordan curve. -/
noncomputable def witCurve : JordanCurve where
  toFun := AddCircle.liftIco 1 0 fun x => ((wit (4 * x)).re, (wit (4 * x)).im)
  continuous' := by
    refine AddCircle.liftIco_continuous ?_ ?_
    · norm_num [wit_four]
    · have c : Continuous fun x : ℝ => wit (4 * x) := continuous_wit.comp (by fun_prop)
      exact ((Complex.continuous_re.comp c).prodMk (Complex.continuous_im.comp c)).continuousOn
  injective' := fun x y h => by
    have hx : (0:ℝ) ≤ (AddCircle.equivIco 1 0 x : ℝ) ∧ (AddCircle.equivIco 1 0 x : ℝ) < 1 :=
      ⟨(AddCircle.equivIco 1 0 x).2.1, (AddCircle.equivIco 1 0 x).2.2.trans_eq (zero_add 1)⟩
    have hy : (0:ℝ) ≤ (AddCircle.equivIco 1 0 y : ℝ) ∧ (AddCircle.equivIco 1 0 y : ℝ) < 1 :=
      ⟨(AddCircle.equivIco 1 0 y).2.1, (AddCircle.equivIco 1 0 y).2.2.trans_eq (zero_add 1)⟩
    have h2 : wit (4 * (AddCircle.equivIco 1 0 x : ℝ)) = wit (4 * (AddCircle.equivIco 1 0 y : ℝ)) := by
      have := Prod.ext_iff.1 h
      exact Complex.ext this.1 this.2
    refine (AddCircle.equivIco 1 0).injective (Subtype.ext ?_)
    rcases wit_inj ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩ h2 with h | h | h
    · linarith
    · linarith [h.2, hy.2]
    · linarith [h.1, hx.2]

theorem wit_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 4) : ((wit t).re, (wit t).im) ∈ range witCurve.toFun := by
  have key : ∀ t ∈ Ico (0:ℝ) 4, ((wit t).re, (wit t).im) ∈ range witCurve.toFun := fun t ht => by
    refine ⟨((t / 4 : ℝ) : AddCircle (1:ℝ)), ?_⟩
    change AddCircle.liftIco (1:ℝ) 0 (fun x => ((wit (4 * x)).re, (wit (4 * x)).im)) _ = _
    rw [AddCircle.liftIco_coe_apply ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  rcases ht.2.eq_or_lt with h | h
  · rw [h, wit_four]; exact key 0 (by norm_num)
  · exact key t ⟨ht.1, h⟩

theorem wit_const : 100 + 10 * Real.pi < (3 + 2 * √2) * 100 := by
  nlinarith [Real.pi_lt_four, Real.sqrt_nonneg 2]

/-- All hypotheses of `fermat_outer` and `fermat_outer_jordan` hold for `c = 1`, `a = 100`, `b = 100 + 10 π`, the outer half circle and the curve
`witCurve`. -/
theorem witness_outer : 100 + 15 / 2 * Real.pi ≤ 100 + 10 * Real.pi ∧
    ExitArc 1 100 (100 + 10 * Real.pi) (100 + 10 * Real.pi) (fun s => wit (1 + s)) ∧
    (∀ z ∈ packet 1 100 (100 + 10 * Real.pi) ∪ (fun s => wit (1 + s)) '' Icc 0 1, (z.re, z.im) ∈ range witCurve.toFun) ∧
    (∀ t ∈ Icc (0:ℝ) 1, 1 * (100 + 15 / 2 * Real.pi) ≤ ‖wit (1 + t)‖ ^ 2) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ‖wit (1 + t)‖ ^ 2 < (3 + 2 * √2) * (1 * 100)) := by
  have pi0 := Real.pi_pos
  refine ⟨by linarith, exit_outer, ?_, fun t ht => by rw [outer_const ht]; linarith, fun t ht => by rw [outer_const ht, one_mul]; exact wit_const⟩
  rintro z (h | ⟨t, ht, rfl⟩)
  · obtain ⟨s, hs, rfl⟩ := packet_wit h
    exact wit_mem (by rcases hs with h | h <;> constructor <;> linarith [h.1, h.2])
  · exact wit_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- All hypotheses of `fermat_inner` and `fermat_inner_jordan` hold for the same curve and the inner half circle. -/
theorem witness_inner : ExitArc 1 100 (100 + 10 * Real.pi) 100 (fun s => wit (4 - s)) ∧
    (∀ z ∈ packet 1 100 (100 + 10 * Real.pi) ∪ (fun s => wit (4 - s)) '' Icc 0 1, (z.re, z.im) ∈ range witCurve.toFun) ∧
    (∀ t ∈ Icc (0:ℝ) 1, 1 * (100 + 10 * Real.pi) / (3 + 2 * √2) < ‖wit (4 - t)‖ ^ 2) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ‖wit (4 - t)‖ ^ 2 ≤ 1 * (100 + 10 * Real.pi - 15 / 2 * Real.pi)) := by
  have pi0 := Real.pi_pos
  refine ⟨exit_inner, ?_, fun t ht => ?_, fun t ht => by rw [inner_const ht]; linarith⟩
  · rintro z (h | ⟨t, ht, rfl⟩)
    · obtain ⟨s, hs, rfl⟩ := packet_wit h
      exact wit_mem (by rcases hs with h | h <;> constructor <;> linarith [h.1, h.2])
    · exact wit_mem ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [inner_const ht, div_lt_iff₀ (by positivity)]; linarith [wit_const]

example (hB : BrouwerBox 4) : InscribesSquare (range witCurve.toFun) :=
  fermat_outer_jordan hB witCurve one_pos (by norm_num) witness_outer.1 witness_outer.2.1 witness_outer.2.2.1 witness_outer.2.2.2.1
    witness_outer.2.2.2.2

example (hB : BrouwerBox 4) : InscribesSquare (range witCurve.toFun) :=
  fermat_inner_jordan hB witCurve one_pos (by norm_num) witness_outer.1 witness_inner.1 witness_inner.2.1 witness_inner.2.2.1
    witness_inner.2.2.2

/-- The level on the first three parts of the witness: at least `100 + 9 π` between `t = 9/10` and `t = 22/10`. -/
theorem wl_above {t : ℝ} (ht : t ∈ Icc (9/10:ℝ) (22/10)) : 100 + 9 * Real.pi ≤ wl t := by
  have pi0 := Real.pi_pos
  unfold wl
  rcases wit_cases (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ with h | h | h | h
  · rw [h.2.1, h.2.2]; nlinarith [ht.1]
  · rw [h.2.2.1, h.2.2.2]; nlinarith [h.1]
  · rw [h.2.2.1, h.2.2.2]; nlinarith [ht.2]
  · linarith [ht.2, h.1]

theorem wl_first {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : wl t = wr t ∧ wr t = 100 + 10 * Real.pi * t := by
  rcases wit_cases ⟨ht.1, by linarith [ht.2]⟩ with h | h | h | h
  · unfold wl; rw [h.2.1, h.2.2]; constructor <;> ring
  · have : t = 1 := le_antisymm ht.2 h.1
    unfold wl; rw [h.2.2.1, h.2.2.2, this]; constructor <;> ring
  · linarith [ht.2, h.1]
  · linarith [ht.2, h.1]

theorem wl_last {t : ℝ} (ht : t ∈ Icc (2:ℝ) 3) : wl t = wr t + Real.pi ∧ wr t = 100 + 10 * Real.pi * (3 - t) := by
  have := wit_arm' (t := 3 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rcases wit_cases (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ with h | h | h | h
  · linarith [ht.1, h.1]
  · have : t = 2 := le_antisymm h.2.1 ht.1
    unfold wl; rw [h.2.2.1, h.2.2.2, this]; constructor <;> ring
  · unfold wl; rw [h.2.2.1, h.2.2.2]; constructor <;> ring
  · have : t = 3 := le_antisymm ht.2 h.1
    unfold wl; rw [h.2.1, h.2.2, this]; constructor <;> ring

theorem wit_ratio : 0 < √2 * ((100 + 10 * Real.pi - 100) / (100 + 10 * Real.pi + 100)) ∧
    √2 * ((100 + 10 * Real.pi - 100) / (100 + 10 * Real.pi + 100)) < 1 := by
  have pi0 := Real.pi_pos
  exact ⟨mul_pos (by positivity) (div_pos (by linarith) (by positivity)), ratio_bound (by norm_num) (by linarith) wit_const⟩

/-- `first_return` applies to the witness, with the level `ℓ = 100 + 9 π`, `s₀ = 9/10`, `s₁ = 22/10`; here `ℓ - |Λ(s₁)|² = π`. -/
example (hB : BrouwerBox 4) : ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc (0:ℝ) (22/10)) ∧ SqC (wit (t 0)) (wit (t 1)) (wit (t 2)) (wit (t 3)) := by
  have pi0 := Real.pi_pos
  obtain ⟨k0, k1⟩ := wit_ratio
  refine first_return hB (c := 1) (ℓ := 100 + 9 * Real.pi) (s₀ := 9/10) (θ := wl) one_ne_zero k0 k1 (by norm_num) (by norm_num) (wit_level _).1
    (wit_inj'.mono (Icc_subset_Icc_right (by norm_num)))
    (fun t ht => by rw [wit_norm, one_mul, (wl_first ⟨ht.1, by linarith [ht.2]⟩).1])
    (by have := wl_first (t := 0) (by norm_num); rw [this.1, this.2]; linarith [beta_lt_pi k1])
    (by have := wl_first (t := 9/10) (by norm_num); rw [this.1, this.2]; ring)
    (by have := wl_last (t := 22/10) (by norm_num); rw [this.1, this.2]; ring) (fun t ht => wl_above ht)
    (fun s _ t₁ _ t₂ _ t₃ _ he _ _ => xi_le_of_annulus (by norm_num) (by rw [wit_norm]; exact wr_mem _) (by rw [wit_norm]; exact wr_mem _)
      (by rw [wit_norm]; exact wr_mem _) (by rw [wit_norm]; exact wr_mem _) he) ?_
  have := wl_last (t := 22/10) (by norm_num)
  rw [wit_norm, this.2, show 100 + 9 * Real.pi - (100 + 10 * Real.pi * (3 - 22/10)) / 1 = Real.pi by ring, abs_of_pos pi0]
  linarith

/-- `packet_closed` applies to the witness, parametrised by `[0, 1]`. -/
example (hB : BrouwerBox 4) : ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc (0:ℝ) 1) ∧
    SqC (wit (3 * t 0)) (wit (3 * t 1)) (wit (3 * t 2)) (wit (3 * t 3)) := by
  have pi0 := Real.pi_pos
  refine packet_closed hB (c := 1) (lam := 100) (ϖ := Real.pi) (r := 100) (R := 100 + 10 * Real.pi) (p := 1/3) (q := 2/3)
    (Λ := fun t => wit (3 * t)) (θ := fun t => wl (3 * t)) one_ne_zero (by norm_num) wit_const (by norm_num) (by norm_num) (by norm_num)
    ⟨(continuous_wit.comp (by fun_prop)).continuousOn, (continuous_wl.comp (by fun_prop)).continuousOn,
      fun t _ => (wit_level univ).1.ne _ trivial, fun t _ => (wit_level univ).1.polar _ trivial⟩
    (fun t ht s hs h => by
      have := wit_inj' ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ h; linarith)
    (fun t _ => by rw [wit_norm]; exact wr_mem _) ⟨0, by push_cast; ring⟩
    (fun t ht => by rw [wit_norm, (wl_first ⟨by linarith [ht.1], by linarith [ht.2]⟩).1, one_mul])
    (by have := wl_first (t := 0) (by norm_num); rw [mul_zero, this.1, this.2]; ring)
    (fun t ht => by rw [wit_norm, (wl_last ⟨by linarith [ht.1], by linarith [ht.2]⟩).1]; ring)
    (by have := wl_last (t := 3) (by norm_num); rw [mul_one, this.1, this.2]; ring)
    (fun t ht => by
      have := outer_const (t := 3 * t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [show 1 + (3 * t - 1) = 3 * t by ring] at this
      rw [this]; linarith)

/-- `corridor_annulus` (and so `corridor`) applies to the witness, parametrised by `[0, 1]`: `u = 100 + 9 π`, `s₀ = 3/10`, `s₁ = 22/30`, all vertices on
`A_+`, `(m₁, m₂, m₃) = (1, 3, 2)`. -/
example (hB : BrouwerBox 4) : ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc (0:ℝ) 1) ∧
    SqC (wit (3 * t 0)) (wit (3 * t 1)) (wit (3 * t 2)) (wit (3 * t 3)) := by
  have pi0 := Real.pi_pos
  obtain ⟨k0, k1⟩ := wit_ratio
  have a0 := wl_first (t := 0) (by norm_num)
  have a1 := wl_last (t := 3) (by norm_num)
  have b0 := wl_first (t := 9/10) (by norm_num)
  have b1 := wl_last (t := 22/10) (by norm_num)
  have bp := beta_lt_pi k1
  refine corridor_annulus hB (r := 100) (R := 100 + 10 * Real.pi) (u := 100 + 9 * Real.pi) (s₀ := 3/10) (s₁ := 22/30) (m := ![0, 1, 3, 2])
    (σ := fun _ => true) (Λ := fun t => wit (3 * t)) (θ := fun t => wl (3 * t)) (by norm_num) (by linarith) wit_const (by norm_num) (by norm_num)
    (by norm_num)
    ⟨(continuous_wit.comp (by fun_prop)).continuousOn, (continuous_wl.comp (by fun_prop)).continuousOn,
      fun t _ => (wit_level univ).1.ne _ trivial, fun t _ => (wit_level univ).1.polar _ trivial⟩
    (fun t ht s hs h => by
      have := wit_inj' ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ h; linarith)
    (fun t _ => by rw [wit_norm]; exact wr_mem _)
    (by rw [show 3 * (3/10:ℝ) = 9/10 by norm_num, b0.1, b0.2]; ring) (by rw [show 3 * (22/30:ℝ) = 22/10 by norm_num, b1.1, b1.2]; ring)
    (fun t ht => wl_above ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun k hk => by fin_cases k <;> simp at hk ⊢) ⟨1, by decide, 2, by decide, Or.inl (by decide)⟩ (fun k hk => ?_) (fun t h0 ht => ?_)
  · have mk : (![0, 1, 3, 2] : Fin 4 → ℕ) k ≤ 3 := by fin_cases k <;> simp
    have mk' : (((![0, 1, 3, 2] : Fin 4 → ℕ) k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast mk
    rw [mul_zero, mul_one, a0.1, a0.2, a1.1, a1.2]
    constructor <;> nlinarith
  · have x : ∀ k ≠ 0, ‖wit (3 * t k)‖ ^ 2 = wl (3 * t k) := fun k hk => by
      have h : t k ∈ Icc (0:ℝ) (3/10) := (ht k hk).1
      rw [wit_norm, (wl_first (t := 3 * t k) ⟨by linarith [h.1], by linarith [h.2]⟩).1]
    have x1 := (x 1 (by decide)).trans (ht 1 (by decide)).2
    have x2 := (x 2 (by decide)).trans (ht 2 (by decide)).2
    have x3 := (x 3 (by decide)).trans (ht 3 (by decide)).2
    have r0 : ‖wit (3 * (3/10))‖ ^ 2 = 100 + 9 * Real.pi := by rw [wit_norm, show 3 * (3/10:ℝ) = 9/10 by norm_num, b0.2]; ring
    have r1 : ‖wit (3 * (22/30))‖ ^ 2 = 100 + 8 * Real.pi := by rw [wit_norm, show 3 * (22/30:ℝ) = 22/10 by norm_num, b1.2]; ring
    have x0 : 100 + 8 * Real.pi ≤ ‖wit (3 * t 0)‖ ^ 2 := by rcases h0 with h | h <;> rw [h] <;> simp only [r0, r1] <;> linarith
    have cl := norm_clamp_le k0 (xi (‖wit (3 * t 0)‖ ^ 2) (‖wit (3 * t 1)‖ ^ 2) (‖wit (3 * t 3)‖ ^ 2))
    have pos : 0 < ‖wit (3 * t 1)‖ ^ 2 + ‖wit (3 * t 3)‖ ^ 2 := by rw [wit_norm, wit_norm]; linarith [(wr_mem (3 * t 1)).1, (wr_mem (3 * t 3)).1]
    have D := delta_sign (x₀ := ‖wit (3 * t 0)‖ ^ 2) pos (div_pos k0 (lt_max_of_lt_left k0)) (cl.trans_lt k1)
    have B1 := abs_le.1 (abs_ba_le cl k1 1)
    have B3 := abs_le.1 (abs_ba_le cl k1 3)
    simp only [clamp] at x1 x2 x3 B1 B3
    simp only at D
    rw [r0, r1, max_eq_left (by linarith), min_eq_right (by linarith)]
    simp only [Matrix.cons_val_one, Matrix.cons_val, Nat.cast_one, Nat.cast_ofNat] at x1 x2 x3
    set β₁ := ba _ 1
    set β₂ := ba _ 2
    set β₃ := ba _ 3
    have D1 := abs_lt.1 D.1
    have D2 := D.2.1.2 (mul_pos (by rw [x1, x3]; linarith) (by rw [x1, x3]; linarith))
    rw [x1, x2, x3]
    constructor <;> linarith

end InscribedSquare.OuterExit

#print axioms InscribedSquare.OuterExit.square_of_moduli
#print axioms InscribedSquare.OuterExit.delta_sign
#print axioms InscribedSquare.OuterExit.abs_ba_le
#print axioms InscribedSquare.OuterExit.beta_lt_pi
#print axioms InscribedSquare.OuterExit.norm_xi_le
#print axioms InscribedSquare.OuterExit.ratio_bound
#print axioms InscribedSquare.OuterExit.common_zero
#print axioms InscribedSquare.OuterExit.four_paths
#print axioms InscribedSquare.OuterExit.first_return
#print axioms InscribedSquare.OuterExit.xi_le_of_annulus
#print axioms InscribedSquare.OuterExit.exists_level
#print axioms InscribedSquare.OuterExit.packet_closed
#print axioms InscribedSquare.OuterExit.fermat_outer
#print axioms InscribedSquare.OuterExit.fermat_inner
#print axioms InscribedSquare.OuterExit.fermat_outer_jordan
#print axioms InscribedSquare.OuterExit.fermat_inner_jordan
#print axioms InscribedSquare.OuterExit.corridor
#print axioms InscribedSquare.OuterExit.corridor_annulus
#print axioms InscribedSquare.OuterExit.witness_outer
#print axioms InscribedSquare.OuterExit.witness_inner

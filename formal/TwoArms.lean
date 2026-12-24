module

public import NonLiouville
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Two opposite arms and the return arm

Theorem `thm:turnback` and Corollary `cor:tblaws` (i), (ii) of `paper/manuscript.tex`.

Two opposite arms `P_j(t) = (-1)^j √(F t) e^{it}`, `0 ≤ t ≤ T`, lie in a thin round ring: `1 ≤ F ≤ 1 + W`, `W ≤ 1/100`,
and `F` has Lipschitz constant `ℓ ≤ 1/2` (`ArmLaw`).  A continuous path `q : [0, 1] → {1 - W ≤ |z|² ≤ 1 + 2W}` with a
continuous argument `α` (`RingPath`) starts at an end of an arm; it may wind, and cross itself and the arms.
`TurnSquare F T q`: there is a square with one vertex on `q` and three on the two arms, with side greater than `1.4`.
Angles are in radians; `u = π/2 + mπ`, `m ∈ ℕ`, is a free parameter; `ω₁, ω₂` are `ω_-, ω_+` of the text.

* `return_arm` (a): `F` convex and non-increasing, `q` from `P₀(T)` to `P₁(T)` with net angle `Δ = (2k+1)π`, inequality
  `(H_{Δ,u})` (`HH`).  `return_arm_neg`: the same with net angle `-Δ` (in the text: reverse `q`, exchange the arms).
* `dive` (b): `F` convex and non-increasing, `q` from `P₀(T)` to a point with `|z|² = 1 - W`.
* `exit_inner_end` (c): `q` from `P₀(T)` to a point with `|z|² = 1 + 2W`, inequality `(H_{π,u})`.
* `exit_outer_end` (d): `q` from `P₀(0)` to a point with `|z|² = 1 + 2W`, `F(0) + F(2u+π) + 6.3 ℓ W ≤ 2 F(u)`.
* `family`, `turn_core`: the common core.  For arbitrary offsets `o_k ≡ kπ/2 (mod π)` and any path, there is a family of
  squares with `v₀ = q(s)` and `v₁, v₃` on the arms, and a continuous function `E(s)` whose zeros give the fourth vertex.
* `law_HH`, `law_outer`, `law_cond`, `law_half` (Corollary (i)), `law_return`, `law_return_neg`, `law_dive`,
  `law_exit_inner_end`, `law_exit_outer_end` (Corollary (ii)): the laws `F = 1 + 2p(T-t) + (κ/2)p²(T-t)²`, `0 ≤ κ ≤ 2`,
  which contain constant speed (`κ = 2`) and Fermat's law (`κ = 0`).
* `nonvacuous_constant_speed`, `nonvacuous_fermat`: each of the five cases applied to explicit arms (`T = 10`, `W = 1/100`,
  `p = 1/2100`) and an explicit path; these statements have no hypotheses.

The hypotheses and constants of the theorem are those of the text; that `ω_± ≥ 0` is not needed as a hypothesis.

Differences in the proof.  The text solves for the angles through the centre `z` of the square; here `β₁, β₃` are the
fixed point of `(β₁, β₃) ↦ (arctan ((ρ₃ cos β₃ - r)/(ρ₁ cos β₁)), arctan ((r - ρ₁ cos β₁)/(ρ₃ cos β₃)))`, where `r = |v₀|`
and `ρ_k = √(F(α + o_k + β_k))`.  This is a contraction of the box `|β_k| ≤ 1.1 W` with constant `1/2`, no square root of
a discriminant is needed, and the error term in `(H_{Δ,u})` would only have to be `3.3 ℓ W` instead of `6.3 ℓ W`
(`E_nonpos`).  The sign of the defect `β₂ - β₁ - β₃` is read off from the sine of this angle (`defect_sign`).

Not formalised: the existence of a continuous argument `α` of `q` (`α` is part of the data); part (iii) of the corollary
(perturbations of the laws) and the translation into the number `λ = wN/R`; Theorem `thm:twoarm` (the two arms of constant
speed contain no square) and Proposition `prop:offset` (arms at another offset).  Nothing is claimed for paths that wind
more than the hypotheses allow; Fermat's spiral shows that such a bound is needed.

Banach's fixed point theorem and the intermediate value theorem are the only tools; there is no topological hypothesis.
No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Set Topology Filter
open scoped NNReal

namespace InscribedSquare.TwoArms

open Spiral

/-! ### The fixed point of a contraction with parameters -/

/-- The fixed point of a contraction that depends continuously on a parameter is continuous in the parameter. -/
theorem param_fixed {S X : Type*} [TopologicalSpace S] [MetricSpace X] [CompleteSpace X] [Nonempty X] {K : ℝ≥0}
    (f : S → X → X) (hf : ∀ s, ContractingWith K (f s)) (hc : ∀ x, Continuous fun s => f s x) :
    ∃ g : S → X, Continuous g ∧ ∀ s, f s (g s) = g s := by
  refine ⟨fun s => ContractingWith.fixedPoint (f s) (hf s), ?_, fun s => (hf s).fixedPoint_isFixedPt⟩
  rw [continuous_iff_continuousAt]
  intro s₀
  set x := ContractingWith.fixedPoint (f s₀) (hf s₀) with hx
  have h : ∀ s, dist (ContractingWith.fixedPoint (f s) (hf s)) x ≤ dist x (f s x) / (1 - K) := fun s => by
    rw [dist_comm]; exact (hf s).dist_fixedPoint_le x
  have h0 : dist x (f s₀ x) / (1 - K) = 0 := by
    rw [(hf s₀).fixedPoint_isFixedPt.eq, dist_self, zero_div]
  have hl : Tendsto (fun s => dist x (f s x) / (1 - (K : ℝ))) (𝓝 s₀) (𝓝 0) := by
    rw [← h0]
    exact ((continuous_const.dist (hc x)).div_const _).tendsto s₀
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) h hl)

/-! ### Estimates -/

theorem arctan_lip (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  have h : LipschitzWith 1 Real.arctan := by
    refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.deriv_arctan, Real.norm_eq_abs, NNReal.coe_one,
      abs_of_pos (by positivity), div_le_one (by positivity)]
    nlinarith [sq_nonneg x]
  simpa [Real.dist_eq] using h.dist_le_mul x y

theorem sqrt_lip {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : |√x - √y| ≤ |x - y| / 2 := by
  have hx' := Real.one_le_sqrt.2 hx
  have hy' := Real.one_le_sqrt.2 hy
  have e : x - y = (√x - √y) * (√x + √y) := by
    have a := Real.mul_self_sqrt (zero_le_one.trans hx)
    have b := Real.mul_self_sqrt (zero_le_one.trans hy)
    linear_combination b - a
  rw [e, abs_mul, abs_of_pos (by linarith : 0 < √x + √y)]
  nlinarith [abs_nonneg (√x - √y)]

theorem cos_lip {b x y : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ b) : |Real.cos x - Real.cos y| ≤ b * |x - y| := by
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  have h1 : |Real.sin ((x + y) / 2)| ≤ b := Real.abs_sin_le_abs.trans (abs_le.2 ⟨by linarith, by linarith⟩)
  have h2 : |Real.sin ((x - y) / 2)| ≤ |x - y| / 2 :=
    Real.abs_sin_le_abs.trans (by rw [abs_div, abs_two])
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
  nlinarith [abs_nonneg (Real.sin ((x - y) / 2)), abs_nonneg (Real.sin ((x + y) / 2)), abs_nonneg x, abs_nonneg (x - y),
    mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg x).trans hx)]

/-- The standing assumptions on the squared radius `F` of the arms, here on the whole line. -/
structure Law (F : ℝ → ℝ) (W ℓ : ℝ) : Prop where
  W0 : 0 < W
  W1 : W ≤ 1 / 100
  l0 : 0 ≤ ℓ
  l1 : ℓ ≤ 1 / 2
  one_le : ∀ t, 1 ≤ F t
  le : ∀ t, F t ≤ 1 + W
  lip : ∀ t t', |F t - F t'| ≤ ℓ * |t - t'|

/-- `|v| cos β` for the vertex `v` on the arm at the time `a + β`. -/
noncomputable def cc (F : ℝ → ℝ) (a β : ℝ) : ℝ := √(F (a + β)) * Real.cos β

variable {F : ℝ → ℝ} {W ℓ : ℝ}

theorem Law.sqrt_mem (h : Law F W ℓ) (t : ℝ) : 1 ≤ √(F t) ∧ √(F t) ≤ 1 + W / 2 := by
  refine ⟨Real.one_le_sqrt.2 (h.one_le t), Real.sqrt_le_iff.2 ⟨by linarith [h.W0], ?_⟩⟩
  nlinarith [h.le t, h.W0]

theorem Law.cc_mem (h : Law F W ℓ) {a β : ℝ} (hβ : |β| ≤ 11 / 10 * W) : 1 - W / 100 ≤ cc F a β ∧ cc F a β ≤ 1 + W / 2 := by
  have hW := h.W0; have hW' := h.W1
  obtain ⟨h1, h2⟩ := h.sqrt_mem (a + β)
  have h3 : 1 - W / 100 ≤ Real.cos β := by
    have := Real.one_sub_sq_div_two_le_cos (x := β)
    have h4 : β ^ 2 ≤ (11 / 10 * W) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hβ 2
    nlinarith
  have h4 := Real.cos_le_one β
  unfold cc
  constructor <;> nlinarith

theorem Law.cc_lip (h : Law F W ℓ) {a x y : ℝ} (hx : |x| ≤ 11 / 10 * W) (hy : |y| ≤ 11 / 10 * W) :
    |cc F a x - cc F a y| ≤ 27 / 100 * |x - y| := by
  have hW := h.W0; have hW' := h.W1
  have h1 := (sqrt_lip (h.one_le (a + x)) (h.one_le (a + y))).trans
    (div_le_div_of_nonneg_right (h.lip (a + x) (a + y)) (by norm_num))
  rw [show a + x - (a + y) = x - y by ring] at h1
  have h2 := cos_lip hx hy
  obtain ⟨h3, h4⟩ := h.sqrt_mem (a + y)
  have h5 := Real.abs_cos_le_one x
  have e : cc F a x - cc F a y = (√(F (a + x)) - √(F (a + y))) * Real.cos x +
      √(F (a + y)) * (Real.cos x - Real.cos y) := by unfold cc; ring
  have h6 := abs_nonneg (x - y)
  have h7 : ℓ * |x - y| ≤ 1 / 2 * |x - y| := mul_le_mul_of_nonneg_right h.l1 h6
  have h8 : 11 / 10 * W * |x - y| ≤ 11 / 1000 * |x - y| := mul_le_mul_of_nonneg_right (by linarith) h6
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < √(F (a + y)))]
  have h9 : |√(F (a + x)) - √(F (a + y))| * |Real.cos x| ≤ 1 / 4 * |x - y| := by
    refine (mul_le_of_le_one_right (abs_nonneg _) h5).trans ?_
    linarith
  have h10 : √(F (a + y)) * |Real.cos x - Real.cos y| ≤ (1 + W / 2) * (11 / 1000 * |x - y|) :=
    mul_le_mul h4 (h2.trans h8) (abs_nonneg _) (by linarith)
  nlinarith

/-- The bound for the angles. -/
theorem ratio_le {c d r : ℝ} (hW : 0 < W) (hW' : W ≤ 1 / 100) (hr0 : 1 - W ≤ r ^ 2) (hr1 : r ^ 2 ≤ 1 + 2 * W) (hr : 0 < r)
    (hc : 1 - W / 100 ≤ c ∧ c ≤ 1 + W / 2) (hd : 1 - W / 100 ≤ d) :
    |c - r| ≤ 102 / 100 * W ∧ |(c - r) / d| ≤ 11 / 10 * W := by
  have h1 : r ≤ 1 + W := by nlinarith
  have h2 : 1 - 51 / 100 * W ≤ r := by nlinarith
  have h3 : |c - r| ≤ 102 / 100 * W := abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  refine ⟨h3, ?_⟩
  have hd0 : 0 < d := by linarith
  rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  nlinarith

theorem ratio_lip {c c' d d' r h : ℝ} (hc' : |c' - r| ≤ 11 / 1000) (hd : 99 / 100 ≤ d) (hd' : 99 / 100 ≤ d')
    (h1 : |c - c'| ≤ 27 / 100 * h) (h2 : |d - d'| ≤ 27 / 100 * h) :
    |(c - r) / d - (c' - r) / d'| ≤ 1 / 2 * h := by
  have h0 : 0 ≤ h := by nlinarith [abs_nonneg (c - c')]
  have e : (c - r) / d - (c' - r) / d' = ((c - c') * d' - (c' - r) * (d - d')) / (d * d') := by field_simp; ring
  have hdd : 0 < d * d' := by positivity
  rw [e, abs_div, abs_of_pos hdd, div_le_iff₀ hdd]
  have h3 : |(c - c') * d' - (c' - r) * (d - d')| ≤ 27 / 100 * h * d' + 11 / 1000 * (27 / 100 * h) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (by linarith : 0 < d')]; exact mul_le_mul_of_nonneg_right h1 (by linarith)
    · rw [abs_mul]; exact mul_le_mul hc' h2 (abs_nonneg _) (by norm_num)
  have h4 : 0 ≤ h * d' := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hd h4, mul_le_mul_of_nonneg_left hd' h0]

/-! ### The square -/

/-- `√(X² + Y²) (cos β, sin β) = (X, Y)` for `β = arctan (Y / X)`, `X > 0`. -/
theorem polar_arctan {X Y : ℝ} (hX : 0 < X) :
    √(X ^ 2 + Y ^ 2) * Real.cos (Real.arctan (Y / X)) = X ∧ √(X ^ 2 + Y ^ 2) * Real.sin (Real.arctan (Y / X)) = Y := by
  have hc := Real.cos_arctan_pos (Y / X)
  have ht := Real.tan_arctan (Y / X)
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc.ne' hX.ne'] at ht
  set c := Real.cos (Real.arctan (Y / X))
  set s := Real.sin (Real.arctan (Y / X))
  have h1 : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have h2 : √(X ^ 2 + Y ^ 2) = X / c := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, eq_div_iff (by positivity)]
    linear_combination (-(s * X) - Y * c) * ht + X ^ 2 * h1
  rw [h2]
  constructor
  · field_simp
  · field_simp; linarith

/-- The square with one vertex at `(r, α)`, whose neighbours have the polar coordinates `(r₁, α + π/2 + β₁)` and
`(r₃, α + 3π/2 + β₃)`. -/
theorem square_of_polar {r r₁ r₃ β₁ β₃ : ℝ} (α : ℝ) (h1 : r₁ * Real.sin β₁ = r₃ * Real.cos β₃ - r)
    (h3 : r₃ * Real.sin β₃ = r - r₁ * Real.cos β₁) (hX : 0 < r₁ * Real.cos β₁ + r₃ * Real.cos β₃ - r)
    (hc : 0 < r₁ * Real.cos β₁) :
    IsSquare4 (polar r α) (polar r₁ (α + Real.pi / 2 + β₁))
      (polar √(r₁ ^ 2 + r₃ ^ 2 - r ^ 2) (α + Real.pi +
        Real.arctan ((r₃ * Real.cos β₃ - r₁ * Real.cos β₁) / (r₁ * Real.cos β₁ + r₃ * Real.cos β₃ - r))))
      (polar r₃ (α + 3 * Real.pi / 2 + β₃)) ∧
    sqd (polar r α) (polar r₁ (α + Real.pi / 2 + β₁)) = (r₁ * Real.cos β₁) ^ 2 + (r₃ * Real.cos β₃) ^ 2 := by
  have s1 := Real.sin_sq_add_cos_sq β₁
  have s3 := Real.sin_sq_add_cos_sq β₃
  have sα := Real.sin_sq_add_cos_sq α
  obtain ⟨p1, p2⟩ := polar_arctan (Y := r₃ * Real.cos β₃ - r₁ * Real.cos β₁) hX
  have e : r₁ ^ 2 + r₃ ^ 2 - r ^ 2 = (r₁ * Real.cos β₁ + r₃ * Real.cos β₃ - r) ^ 2 +
      (r₃ * Real.cos β₃ - r₁ * Real.cos β₁) ^ 2 := by
    linear_combination (-r₁ ^ 2) * s1 - r₃ ^ 2 * s3 + (r₁ * Real.sin β₁ + (r₃ * Real.cos β₃ - r)) * h1 +
      (r₃ * Real.sin β₃ + (r - r₁ * Real.cos β₁)) * h3
  rw [e]
  set β₂ := Real.arctan ((r₃ * Real.cos β₃ - r₁ * Real.cos β₁) / (r₁ * Real.cos β₁ + r₃ * Real.cos β₃ - r))
  set r₂ := √((r₁ * Real.cos β₁ + r₃ * Real.cos β₃ - r) ^ 2 + (r₃ * Real.cos β₃ - r₁ * Real.cos β₁) ^ 2)
  have c1 : Real.cos (α + Real.pi / 2 + β₁) = -Real.sin α * Real.cos β₁ - Real.cos α * Real.sin β₁ := by
    rw [Real.cos_add, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have d1 : Real.sin (α + Real.pi / 2 + β₁) = Real.cos α * Real.cos β₁ - Real.sin α * Real.sin β₁ := by
    rw [Real.sin_add, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
  have c2 : Real.cos (α + Real.pi + β₂) = -Real.cos α * Real.cos β₂ + Real.sin α * Real.sin β₂ := by
    rw [Real.cos_add, Real.cos_add_pi, Real.sin_add_pi]; ring
  have d2 : Real.sin (α + Real.pi + β₂) = -Real.sin α * Real.cos β₂ - Real.cos α * Real.sin β₂ := by
    rw [Real.sin_add, Real.cos_add_pi, Real.sin_add_pi]; ring
  have a3 : α + 3 * Real.pi / 2 + β₃ = α + Real.pi / 2 + β₃ + Real.pi := by ring
  have c3 : Real.cos (α + 3 * Real.pi / 2 + β₃) = Real.sin α * Real.cos β₃ + Real.cos α * Real.sin β₃ := by
    rw [a3, Real.cos_add_pi, Real.cos_add, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
  have d3 : Real.sin (α + 3 * Real.pi / 2 + β₃) = -Real.cos α * Real.cos β₃ + Real.sin α * Real.sin β₃ := by
    rw [a3, Real.sin_add_pi, Real.sin_add, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
  constructor
  · refine ⟨-(r₃ * Real.cos β₃) * Real.cos α - r₁ * Real.cos β₁ * Real.sin α,
      r₁ * Real.cos β₁ * Real.cos α - r₃ * Real.cos β₃ * Real.sin α, fun h => ?_, ?_, ?_, ?_⟩
    · have h4 := congrArg Prod.fst h
      have h5 := congrArg Prod.snd h
      simp only at h4 h5
      have : (r₁ * Real.cos β₁) ^ 2 + (r₃ * Real.cos β₃) ^ 2 = 0 := by
        linear_combination (-(r₃ * Real.cos β₃) * Real.cos α - r₁ * Real.cos β₁ * Real.sin α) * h4 +
          (r₁ * Real.cos β₁ * Real.cos α - r₃ * Real.cos β₃ * Real.sin α) * h5 -
          ((r₁ * Real.cos β₁) ^ 2 + (r₃ * Real.cos β₃) ^ 2) * sα
      nlinarith [sq_nonneg (r₃ * Real.cos β₃)]
    · refine Prod.ext ?_ ?_ <;> simp only [polar]
      · rw [c1]; linear_combination (-Real.cos α) * h1
      · rw [d1]; linear_combination (-Real.sin α) * h1
    · refine Prod.ext ?_ ?_ <;> simp only [polar]
      · rw [c2]; linear_combination (-Real.cos α) * p1 + Real.sin α * p2
      · rw [d2]; linear_combination (-Real.sin α) * p1 - Real.cos α * p2
    · refine Prod.ext ?_ ?_ <;> simp only [polar]
      · rw [c3]; linear_combination Real.cos α * h3
      · rw [d3]; linear_combination Real.sin α * h3
  · unfold sqd
    simp only [polar]
    rw [c1, d1]
    linear_combination (r₃ * Real.cos β₃ + r₁ * Real.sin β₁ + r) * h1 +
      ((r₁ * Real.sin β₁ + r) ^ 2 + (r₁ * Real.cos β₁) ^ 2) * sα

/-- The sign of the defect of the angles: `β₂ ≤ β₁ + β₃` if `r₁ ≤ r₃` and `2 r² ≤ r₁² + r₃²`. -/
theorem defect_sign {r r₁ r₃ β₁ β₃ : ℝ} (hr : 0 < r) (hr1 : 0 < r₁) (hr3 : 0 < r₃) (hβ1 : |β₁| ≤ 1 / 2) (hβ3 : |β₃| ≤ 1 / 2)
    (h1 : r₁ * Real.sin β₁ = r₃ * Real.cos β₃ - r) (h3 : r₃ * Real.sin β₃ = r - r₁ * Real.cos β₁)
    (hX : 0 < r₁ * Real.cos β₁ + r₃ * Real.cos β₃ - r) (hle : r₁ ^ 2 ≤ r₃ ^ 2) (hM : 2 * r ^ 2 ≤ r₁ ^ 2 + r₃ ^ 2) :
    Real.arctan ((r₃ * Real.cos β₃ - r₁ * Real.cos β₁) / (r₁ * Real.cos β₁ + r₃ * Real.cos β₃ - r)) ≤ β₁ + β₃ := by
  have s1 := Real.sin_sq_add_cos_sq β₁
  have s3 := Real.sin_sq_add_cos_sq β₃
  obtain ⟨p1, p2⟩ := polar_arctan (Y := r₃ * Real.cos β₃ - r₁ * Real.cos β₁) hX
  set β₂ := Real.arctan ((r₃ * Real.cos β₃ - r₁ * Real.cos β₁) / (r₁ * Real.cos β₁ + r₃ * Real.cos β₃ - r)) with hβ₂
  set r₂ := √((r₁ * Real.cos β₁ + r₃ * Real.cos β₃ - r) ^ 2 + (r₃ * Real.cos β₃ - r₁ * Real.cos β₁) ^ 2)
  have hr2 : 0 < r₂ := Real.sqrt_pos.2 (by positivity)
  have hπ := Real.pi_gt_three
  have b2 := Real.neg_pi_div_two_lt_arctan ((r₃ * Real.cos β₃ - r₁ * Real.cos β₁) / (r₁ * Real.cos β₁ + r₃ * Real.cos β₃ - r))
  have b2' := Real.arctan_lt_pi_div_two ((r₃ * Real.cos β₃ - r₁ * Real.cos β₁) / (r₁ * Real.cos β₁ + r₃ * Real.cos β₃ - r))
  rw [← hβ₂] at b2 b2'
  have b1 := abs_le.1 hβ1
  have b3 := abs_le.1 hβ3
  set c₁ := r₁ * Real.cos β₁ with hc1
  set c₃ := r₃ * Real.cos β₃ with hc3
  have q1 : r₁ ^ 2 = c₁ ^ 2 + (c₃ - r) ^ 2 := by
    rw [← h1, hc1]; linear_combination (-r₁ ^ 2) * s1
  have q3 : r₃ ^ 2 = c₃ ^ 2 + (r - c₁) ^ 2 := by
    rw [← h3, hc3]; linear_combination (-r₃ ^ 2) * s3
  have g1 : 0 ≤ c₃ - c₁ := by nlinarith
  have g2 : 0 ≤ r * (c₃ + c₁ - 2 * r) + (r - c₁) ^ 2 + (c₃ - r) ^ 2 := by nlinarith
  have key : r₁ * r₃ * r₂ * Real.sin (β₁ + β₃ - β₂) =
      (c₃ - c₁) * (r * (c₃ + c₁ - 2 * r) + (r - c₁) ^ 2 + (c₃ - r) ^ 2) := by
    have : r₁ * r₃ * r₂ * Real.sin (β₁ + β₃ - β₂) =
        (r₁ * Real.sin β₁ * c₃ + c₁ * (r₃ * Real.sin β₃)) * (r₂ * Real.cos β₂) -
          (c₁ * c₃ - r₁ * Real.sin β₁ * (r₃ * Real.sin β₃)) * (r₂ * Real.sin β₂) := by
      rw [Real.sin_sub, Real.sin_add, Real.cos_add, hc1, hc3]; ring
    rw [this, p1, p2, h1, h3]; ring
  by_contra hc
  push Not at hc
  have hneg : Real.sin (β₁ + β₃ - β₂) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have := mul_nonneg g1 g2
  rw [← key] at this
  have hpos : 0 < r₁ * r₃ * r₂ := by positivity
  nlinarith

/-! ### The family of squares -/

theorem Law.continuous (h : Law F W ℓ) : Continuous F := by
  have : LipschitzWith ⟨ℓ, h.l0⟩ F := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [Real.dist_eq]; exact h.lip x y
  exact this.continuous

/-- The contraction: the angles `β₁`, `β₃` for given positions of the vertices `v₁`, `v₃` on the arms. -/
theorem angles (h : Law F W ℓ) {S : Type*} [TopologicalSpace S] {r α : S → ℝ} (hr : Continuous r) (hα : Continuous α)
    (hr0 : ∀ s, 0 < r s) (hr1 : ∀ s, 1 - W ≤ r s ^ 2) (hr2 : ∀ s, r s ^ 2 ≤ 1 + 2 * W) (o₁ o₃ : ℝ) :
    ∃ β₁ β₃ : S → ℝ, Continuous β₁ ∧ Continuous β₃ ∧ ∀ s, |β₁ s| ≤ 11 / 10 * W ∧ |β₃ s| ≤ 11 / 10 * W ∧
      √(F (α s + o₁ + β₁ s)) * Real.sin (β₁ s) = √(F (α s + o₃ + β₃ s)) * Real.cos (β₃ s) - r s ∧
      √(F (α s + o₃ + β₃ s)) * Real.sin (β₃ s) = r s - √(F (α s + o₁ + β₁ s)) * Real.cos (β₁ s) := by
  have hW := h.W0; have hW' := h.W1
  set b := 11 / 10 * W with hb
  have hb0 : 0 ≤ b := by positivity
  let I := ↥(Icc (-b) b)
  have : Nonempty I := ⟨⟨0, by constructor <;> linarith⟩⟩
  have : CompleteSpace I := isClosed_Icc.completeSpace_coe
  have hI : ∀ x : I, |(x : ℝ)| ≤ b := fun x => abs_le.2 x.2
  let g₁ : S → I × I → ℝ := fun s x => Real.arctan ((cc F (α s + o₃) x.2 - r s) / cc F (α s + o₁) x.1)
  let g₃ : S → I × I → ℝ := fun s x => -Real.arctan ((cc F (α s + o₁) x.1 - r s) / cc F (α s + o₃) x.2)
  have hc : ∀ a (x : I), 1 - W / 100 ≤ cc F a x ∧ cc F a x ≤ 1 + W / 2 := fun a x => h.cc_mem (hI x)
  have m₁ : ∀ s x, g₁ s x ∈ Icc (-b) b := fun s x => abs_le.1 <|
    Real.abs_arctan_le_abs.trans (ratio_le hW hW' (hr1 s) (hr2 s) (hr0 s) (hc _ _) (hc _ _).1).2
  have m₃ : ∀ s x, g₃ s x ∈ Icc (-b) b := fun s x => abs_le.1 <| by
    simp only [g₃, abs_neg]
    exact Real.abs_arctan_le_abs.trans (ratio_le hW hW' (hr1 s) (hr2 s) (hr0 s) (hc _ _) (hc _ _).1).2
  let f : S → I × I → I × I := fun s x => (⟨g₁ s x, m₁ s x⟩, ⟨g₃ s x, m₃ s x⟩)
  have hd1 : ∀ x y : I × I, |(x.1 : ℝ) - y.1| ≤ dist x y := fun x y => le_max_left (dist x.1 y.1) (dist x.2 y.2)
  have hd2 : ∀ x y : I × I, |(x.2 : ℝ) - y.2| ≤ dist x y := fun x y => le_max_right (dist x.1 y.1) (dist x.2 y.2)
  have hl1 : ∀ a (x y : I × I), |cc F a x.1 - cc F a y.1| ≤ 27 / 100 * dist x y := fun a x y =>
    (h.cc_lip (hI _) (hI _)).trans (mul_le_mul_of_nonneg_left (hd1 x y) (by norm_num))
  have hl2 : ∀ a (x y : I × I), |cc F a x.2 - cc F a y.2| ≤ 27 / 100 * dist x y := fun a x y =>
    (h.cc_lip (hI _) (hI _)).trans (mul_le_mul_of_nonneg_left (hd2 x y) (by norm_num))
  have hh : ∀ s a (x : I), |cc F a x - r s| ≤ 11 / 1000 := fun s a x =>
    (ratio_le hW hW' (hr1 s) (hr2 s) (hr0 s) (hc a x) (hc a x).1).1.trans (by linarith)
  have h99 : ∀ a (x : I), 99 / 100 ≤ cc F a x := fun a x => by linarith [(hc a x).1]
  have hf : ∀ s, ContractingWith (1 / 2) (f s) := fun s => by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hK : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hK]
    refine max_le ?_ ?_
    · change |g₁ s x - g₁ s y| ≤ _
      exact (arctan_lip _ _).trans (ratio_lip (hh _ _ _) (h99 _ _) (h99 _ _) (hl2 _ _ _) (hl1 _ _ _))
    · change |g₃ s x - g₃ s y| ≤ _
      simp only [g₃]
      rw [neg_sub_neg, abs_sub_comm]
      exact (arctan_lip _ _).trans (ratio_lip (hh _ _ _) (h99 _ _) (h99 _ _) (hl1 _ _ _) (hl2 _ _ _))
  have hFc := h.continuous
  have ccc : ∀ o (x : I), Continuous fun s => cc F (α s + o) x := fun o x => by unfold cc; fun_prop
  have hcf : ∀ x, Continuous fun s => f s x := fun x => by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact Real.continuous_arctan.comp (((ccc _ _).sub hr).div (ccc _ _) fun s => by linarith [h99 (α s + o₁) x.1])
    · exact (Real.continuous_arctan.comp
        (((ccc _ _).sub hr).div (ccc _ _) fun s => by linarith [h99 (α s + o₃) x.2])).neg
  obtain ⟨g, hg, hfix⟩ := param_fixed f hf hcf
  refine ⟨fun s => (g s).1, fun s => (g s).2, continuous_subtypeVal.comp (continuous_fst.comp hg),
    continuous_subtypeVal.comp (continuous_snd.comp hg), fun s => ⟨hI _, hI _, ?_, ?_⟩⟩
  · have e : g₁ s (g s) = (g s).1 := congrArg (fun x : I × I => (x.1 : ℝ)) (hfix s)
    have t := congrArg Real.tan e
    have h1 := h99 (α s + o₁) (g s).1
    simp only [g₁] at t
    rw [Real.tan_arctan, Real.tan_eq_sin_div_cos, div_eq_div_iff (by linarith)] at t
    · have hp : 0 < Real.cos ((g s).1 : ℝ) := by
        by_contra hn
        have : cc F (α s + o₁) (g s).1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (not_lt.1 hn)
        linarith
      unfold cc at t
      refine mul_right_cancel₀ hp.ne' ?_
      linarith
    · intro hn; unfold cc at h1; rw [hn] at h1; norm_num at h1
  · have e : g₃ s (g s) = (g s).2 := congrArg (fun x : I × I => (x.2 : ℝ)) (hfix s)
    have t := congrArg Real.tan e
    have h1 := h99 (α s + o₃) (g s).2
    simp only [g₃] at t
    rw [Real.tan_neg, Real.tan_arctan, Real.tan_eq_sin_div_cos, ← neg_div, div_eq_div_iff (by linarith)] at t
    · have hp : 0 < Real.cos ((g s).2 : ℝ) := by
        by_contra hn
        have : cc F (α s + o₃) (g s).2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (not_lt.1 hn)
        linarith
      unfold cc at t
      refine mul_right_cancel₀ hp.ne' ?_
      linarith
    · intro hn; unfold cc at h1; rw [hn] at h1; norm_num at h1

/-- **The family.**  Let `(r, α)` be the polar coordinates of a point `v₀` that depends continuously on `s ∈ S`, with
`1 - W ≤ r² ≤ 1 + 2W`.  There are continuous small angles `β₁, β₂, β₃` such that, with `t_k = α + o_k + β_k`, the number
`E = r² + F(t₂) - F(t₁) - F(t₃)` is zero only if the four points with polar coordinates `(r, α)` and
`(√F(t_k), α + kπ/2 + β_k)` are the vertices of a square. -/
theorem family (h : Law F W ℓ) {S : Type*} [TopologicalSpace S] {r α : S → ℝ} (hr : Continuous r) (hα : Continuous α)
    (hr0 : ∀ s, 0 < r s) (hr1 : ∀ s, 1 - W ≤ r s ^ 2) (hr2 : ∀ s, r s ^ 2 ≤ 1 + 2 * W) (o₁ o₂ o₃ : ℝ) :
    ∃ β₁ β₂ β₃ : S → ℝ, Continuous β₁ ∧ Continuous β₂ ∧ Continuous β₃ ∧
      ∀ s, |β₁ s| ≤ 11 / 10 * W ∧ |β₂ s| ≤ 11 / 10 * W ∧ |β₃ s| ≤ 11 / 10 * W ∧
        (F (α s + o₁ + β₁ s) ≤ F (α s + o₃ + β₃ s) → 2 * r s ^ 2 ≤ F (α s + o₁ + β₁ s) + F (α s + o₃ + β₃ s) →
          β₂ s ≤ β₁ s + β₃ s) ∧
        (r s ^ 2 + F (α s + o₂ + β₂ s) = F (α s + o₁ + β₁ s) + F (α s + o₃ + β₃ s) →
          IsSquare4 (polar (r s) (α s)) (polar √(F (α s + o₁ + β₁ s)) (α s + Real.pi / 2 + β₁ s))
            (polar √(F (α s + o₂ + β₂ s)) (α s + Real.pi + β₂ s))
            (polar √(F (α s + o₃ + β₃ s)) (α s + 3 * Real.pi / 2 + β₃ s)) ∧
          (7 / 5) ^ 2 < sqd (polar (r s) (α s)) (polar √(F (α s + o₁ + β₁ s)) (α s + Real.pi / 2 + β₁ s))) := by
  have hW := h.W0; have hW' := h.W1
  obtain ⟨β₁, β₃, c1, c3, hβ⟩ := angles h hr hα hr0 hr1 hr2 o₁ o₃
  have hFc := h.continuous
  let C₁ : S → ℝ := fun s => √(F (α s + o₁ + β₁ s)) * Real.cos (β₁ s)
  let C₃ : S → ℝ := fun s => √(F (α s + o₃ + β₃ s)) * Real.cos (β₃ s)
  have hC₁ : ∀ s, 1 - W / 100 ≤ C₁ s ∧ C₁ s ≤ 1 + W / 2 := fun s => h.cc_mem (hβ s).1
  have hC₃ : ∀ s, 1 - W / 100 ≤ C₃ s ∧ C₃ s ≤ 1 + W / 2 := fun s => h.cc_mem (hβ s).2.1
  have hX : ∀ s, 1 - 11 / 10 * W ≤ C₁ s + C₃ s - r s := fun s => by
    have : r s ≤ 1 + W := by nlinarith [hr0 s, hr2 s]
    linarith [(hC₁ s).1, (hC₃ s).1]
  have hX0 : ∀ s, 0 < C₁ s + C₃ s - r s := fun s => by linarith [hX s]
  have k1 : Continuous C₁ := by fun_prop
  have k3 : Continuous C₃ := by fun_prop
  refine ⟨β₁, fun s => Real.arctan ((C₃ s - C₁ s) / (C₁ s + C₃ s - r s)), β₃, c1,
    Real.continuous_arctan.comp ((k3.sub k1).div ((k1.add k3).sub hr) fun s => (hX0 s).ne'), c3, fun s => ?_⟩
  obtain ⟨b1, b3, e1, e3⟩ := hβ s
  have p1 : ∀ t, √(F t) ^ 2 = F t := fun t => Real.sq_sqrt (zero_le_one.trans (h.one_le t))
  have p0 : ∀ t, 0 < √(F t) := fun t => Real.sqrt_pos.2 (zero_lt_one.trans_le (h.one_le t))
  refine ⟨b1, ?_, b3, fun hle hM => ?_, fun hE => ?_⟩
  · refine Real.abs_arctan_le_abs.trans ?_
    rw [abs_div, abs_of_pos (hX0 s), div_le_iff₀ (hX0 s)]
    have : |C₃ s - C₁ s| ≤ 51 / 100 * W := abs_le.2 ⟨by linarith [(hC₁ s).2, (hC₃ s).1], by linarith [(hC₁ s).1, (hC₃ s).2]⟩
    nlinarith [hX s]
  · exact defect_sign (hr0 s) (p0 _) (p0 _) (b1.trans (by linarith)) (b3.trans (by linarith)) e1 e3 (hX0 s)
      (by rw [p1, p1]; exact hle) (by rw [p1, p1]; exact hM)
  · have hq := square_of_polar (α s) e1 e3 (hX0 s) (by linarith [(hC₁ s).1] : 0 < C₁ s)
    rw [p1, p1, show F (α s + o₁ + β₁ s) + F (α s + o₃ + β₃ s) - r s ^ 2 =
      F (α s + o₂ + Real.arctan ((C₃ s - C₁ s) / (C₁ s + C₃ s - r s))) by linarith] at hq
    refine ⟨hq.1, ?_⟩
    rw [hq.2]
    have a1 := (hC₁ s).1
    have a3 := (hC₃ s).1
    have : (7 / 5 : ℝ) ^ 2 < C₁ s ^ 2 + C₃ s ^ 2 := by nlinarith
    exact this

/-! ### Statement -/

/-- Squared distance from the origin. -/
def nsq (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- The arm `P_j(t) = (-1)^j √(F t) e^{it}`; `t` is the angle in radians. -/
noncomputable def arm (F : ℝ → ℝ) (j : ℕ) (t : ℝ) : Plane := polar ((-1) ^ j * √(F t)) t

/-- The union of the two opposite arms `P₀`, `P₁` over `[0, T]`. -/
def arms (F : ℝ → ℝ) (T : ℝ) : Set Plane := {v | ∃ t ∈ Icc 0 T, v = arm F 0 t ∨ v = arm F 1 t}

/-- The assumptions on the arms: on `[0, T]` the squared radius `F` has values in `[1, 1 + W]` and the Lipschitz constant
`ℓ ≤ 1/2`, and `0 < W ≤ 1/100`. -/
structure ArmLaw (F : ℝ → ℝ) (T W ℓ : ℝ) : Prop where
  W0 : 0 < W
  W1 : W ≤ 1 / 100
  l0 : 0 ≤ ℓ
  l1 : ℓ ≤ 1 / 2
  mem : ∀ t ∈ Icc 0 T, F t ∈ Icc 1 (1 + W)
  lip : ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, |F t - F t'| ≤ ℓ * |t - t'|

/-- `q : [0, 1] → ℝ²` is a continuous path in the ring `1 - W ≤ |z|² ≤ 1 + 2W`, and `α` is a continuous argument of
`q`. -/
structure RingPath (q : ℝ → Plane) (α : ℝ → ℝ) (W : ℝ) : Prop where
  cont : ContinuousOn q (Icc 0 1)
  contArg : ContinuousOn α (Icc 0 1)
  arg : ∀ s ∈ Icc (0 : ℝ) 1, q s = polar √(nsq (q s)) (α s)
  mem : ∀ s ∈ Icc (0 : ℝ) 1, nsq (q s) ∈ Icc (1 - W) (1 + 2 * W)

/-- There is a square with one vertex on the path `q`, the three others on the two arms, and side greater than `1.4`. -/
def TurnSquare (F : ℝ → ℝ) (T : ℝ) (q : ℝ → Plane) : Prop :=
  ∃ s ∈ Icc (0 : ℝ) 1, ∃ v₁ ∈ arms F T, ∃ v₂ ∈ arms F T, ∃ v₃ ∈ arms F T,
    IsSquare4 (q s) v₁ v₂ v₃ ∧ (7 / 5) ^ 2 < sqd (q s) v₁

variable {T : ℝ} {q : ℝ → Plane} {α : ℝ → ℝ}

theorem polar_mem_arms {t θ : ℝ} (ht : t ∈ Icc 0 T) (n : ℤ) (h : θ + n * Real.pi = t) : polar √(F t) θ ∈ arms F T := by
  refine ⟨t, ht, ?_⟩
  obtain rfl : θ = t - n * Real.pi := by linarith
  rcases Int.even_or_odd n with hn | hn
  · left; simp [arm, polar, Real.cos_sub_int_mul_pi, Real.sin_sub_int_mul_pi, hn.neg_one_zpow]
  · right; simp [arm, polar, Real.cos_sub_int_mul_pi, Real.sin_sub_int_mul_pi, hn.neg_one_zpow]

/-- `x₀ + F(t₂) - F(t₁) - F(t₃)` at the times `t_k = a + o_k + β_k`. -/
def EE (F : ℝ → ℝ) (x₀ a o₁ o₂ o₃ β₁ β₂ β₃ : ℝ) : ℝ := x₀ + F (a + o₂ + β₂) - F (a + o₁ + β₁) - F (a + o₃ + β₃)

/-- What is known of the angles `β_k` of the family of squares at one parameter. -/
def Ang (F : ℝ → ℝ) (W x₀ a o₁ o₃ β₁ β₂ β₃ : ℝ) : Prop :=
  |β₁| ≤ 11 / 10 * W ∧ |β₂| ≤ 11 / 10 * W ∧ |β₃| ≤ 11 / 10 * W ∧
    (F (a + o₁ + β₁) ≤ F (a + o₃ + β₃) → 2 * x₀ ≤ F (a + o₁ + β₁) + F (a + o₃ + β₃) → β₂ ≤ β₁ + β₃)

/-- **The common core.**  Offsets `o_k ≡ kπ/2 (mod π)` such that all `α(s) + o_k` lie in `[0, T]`, with the margin
`1.1 W` for the angles.  If the number `E` of the family is `≤ 0` at one point of the path and `≥ 0` at another one, there
is a square with one vertex on the path and three on the arms. -/
theorem turn_core (hF : ArmLaw F T W ℓ) (hq : RingPath q α W) {o₁ o₂ o₃ : ℝ} (n₁ n₂ n₃ : ℤ)
    (e₁ : o₁ = Real.pi / 2 + n₁ * Real.pi) (e₂ : o₂ = Real.pi + n₂ * Real.pi) (e₃ : o₃ = 3 * Real.pi / 2 + n₃ * Real.pi)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ o ∈ ({o₁, o₂, o₃} : Set ℝ), 11 / 10 * W ≤ α s + o ∧ α s + o ≤ T - 11 / 10 * W)
    {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ β₁ β₂ β₃, Ang F W (nsq (q s₀)) (α s₀) o₁ o₃ β₁ β₂ β₃ → EE F (nsq (q s₀)) (α s₀) o₁ o₂ o₃ β₁ β₂ β₃ ≤ 0)
    (h1 : ∀ β₁ β₂ β₃, Ang F W (nsq (q s₁)) (α s₁) o₁ o₃ β₁ β₂ β₃ → 0 ≤ EE F (nsq (q s₁)) (α s₁) o₁ o₂ o₃ β₁ β₂ β₃) :
    TurnSquare F T q := by
  have hW := hF.W0; have hW' := hF.W1
  have hT : 0 ≤ T := by
    have := hb s₀ hs₀ o₁ (by simp); linarith [this.1, this.2]
  let G : ℝ → ℝ := fun t => F (max 0 (min T t))
  have hcl : ∀ t, max 0 (min T t) ∈ Icc 0 T := fun t => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hG : ∀ t ∈ Icc 0 T, G t = F t := fun t ht => by
    simp only [G]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hL : Law G W ℓ := ⟨hF.W0, hF.W1, hF.l0, hF.l1, fun t => (hF.mem _ (hcl t)).1, fun t => (hF.mem _ (hcl t)).2,
    fun t t' => (hF.lip _ (hcl t) _ (hcl t')).trans (mul_le_mul_of_nonneg_left (by
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)) hF.l0)⟩
  have hN : Continuous nsq := by unfold nsq; fun_prop
  have hr : Continuous fun s : Icc (0 : ℝ) 1 => √(nsq (q s)) :=
    Real.continuous_sqrt.comp (hN.comp (continuousOn_iff_continuous_domRestrict.1 hq.cont))
  have hα : Continuous fun s : Icc (0 : ℝ) 1 => α s := continuousOn_iff_continuous_domRestrict.1 hq.contArg
  have hpos : ∀ s : Icc (0 : ℝ) 1, 0 < nsq (q s) := fun s => by linarith [(hq.mem s s.2).1]
  have hsq : ∀ s : Icc (0 : ℝ) 1, √(nsq (q s)) ^ 2 = nsq (q s) := fun s => Real.sq_sqrt (hpos s).le
  obtain ⟨β₁, β₂, β₃, c1, c2, c3, H⟩ := family hL hr hα (fun s => Real.sqrt_pos.2 (hpos s))
    (fun s => by rw [hsq]; exact (hq.mem s s.2).1) (fun s => by rw [hsq]; exact (hq.mem s s.2).2) o₁ o₂ o₃
  simp only [hsq] at H
  have hm : ∀ (s : Icc (0 : ℝ) 1) (o β : ℝ), o ∈ ({o₁, o₂, o₃} : Set ℝ) → |β| ≤ 11 / 10 * W → α s + o + β ∈ Icc 0 T :=
    fun s o β ho hβ => by
      have a := hb s s.2 o ho; have b := abs_le.1 hβ
      exact ⟨by linarith [a.1], by linarith [a.2]⟩
  have m1 : ∀ s : Icc (0 : ℝ) 1, α s + o₁ + β₁ s ∈ Icc 0 T := fun s => hm s _ _ (by simp) (H s).1
  have m2 : ∀ s : Icc (0 : ℝ) 1, α s + o₂ + β₂ s ∈ Icc 0 T := fun s => hm s _ _ (by simp) (H s).2.1
  have m3 : ∀ s : Icc (0 : ℝ) 1, α s + o₃ + β₃ s ∈ Icc 0 T := fun s => hm s _ _ (by simp) (H s).2.2.1
  simp only [hG _ (m1 _), hG _ (m2 _), hG _ (m3 _)] at H
  let E : Icc (0 : ℝ) 1 → ℝ := fun s => nsq (q s) + G (α s + o₂ + β₂ s) - G (α s + o₁ + β₁ s) - G (α s + o₃ + β₃ s)
  have hGc := hL.continuous
  have hnc : Continuous fun s : Icc (0 : ℝ) 1 => nsq (q s) := hN.comp (continuousOn_iff_continuous_domRestrict.1 hq.cont)
  have hE : Continuous E :=
    ((hnc.add (hGc.comp ((hα.add continuous_const).add c2))).sub (hGc.comp ((hα.add continuous_const).add c1))).sub
      (hGc.comp ((hα.add continuous_const).add c3))
  have hEE : ∀ s : Icc (0 : ℝ) 1, E s = EE F (nsq (q s)) (α s) o₁ o₂ o₃ (β₁ s) (β₂ s) (β₃ s) := fun s => by
    simp only [E, EE, hG _ (m1 _), hG _ (m2 _), hG _ (m3 _)]
  have hA : ∀ s : Icc (0 : ℝ) 1, Ang F W (nsq (q s)) (α s) o₁ o₃ (β₁ s) (β₂ s) (β₃ s) := fun s =>
    ⟨(H s).1, (H s).2.1, (H s).2.2.1, (H s).2.2.2.1⟩
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ)) hE
    ⟨⟨s₀, hs₀⟩, by rw [hEE ⟨s₀, hs₀⟩]; exact h0 _ _ _ (hA ⟨s₀, hs₀⟩)⟩ ⟨⟨s₁, hs₁⟩, by rw [hEE ⟨s₁, hs₁⟩]; exact h1 _ _ _ (hA ⟨s₁, hs₁⟩)⟩
  rw [hEE] at hs
  have hsqr := (H s).2.2.2.2 (by unfold EE at hs; linarith)
  rw [← hq.arg s s.2] at hsqr
  exact ⟨s, s.2, _, polar_mem_arms (m1 s) n₁ (by rw [e₁]; ring), _, polar_mem_arms (m2 s) n₂ (by rw [e₂]; ring), _,
    polar_mem_arms (m3 s) n₃ (by rw [e₃]; ring), hsqr.1, hsqr.2⟩

/-! ### Signs of `E` -/

/-- `E ≤ 0` on the inner circle of the ring. -/
theorem E_inner (hF : ArmLaw F T W ℓ) {a o₁ o₂ o₃ : ℝ}
    (hb : ∀ o ∈ ({o₁, o₂, o₃} : Set ℝ), 11 / 10 * W ≤ a + o ∧ a + o ≤ T - 11 / 10 * W) {β₁ β₂ β₃ : ℝ}
    (h : Ang F W (1 - W) a o₁ o₃ β₁ β₂ β₃) : EE F (1 - W) a o₁ o₂ o₃ β₁ β₂ β₃ ≤ 0 := by
  have m : ∀ o β : ℝ, o ∈ ({o₁, o₂, o₃} : Set ℝ) → |β| ≤ 11 / 10 * W → F (a + o + β) ∈ Icc 1 (1 + W) := fun o β ho hβ => by
    have a := hb o ho; have b := abs_le.1 hβ
    exact hF.mem _ ⟨by linarith [a.1], by linarith [a.2]⟩
  unfold EE
  linarith [(m o₁ β₁ (by simp) h.1).1, (m o₂ β₂ (by simp) h.2.1).2, (m o₃ β₃ (by simp) h.2.2.1).1]

/-- `E ≥ 0` on the outer circle of the ring. -/
theorem E_outer (hF : ArmLaw F T W ℓ) {a o₁ o₂ o₃ : ℝ}
    (hb : ∀ o ∈ ({o₁, o₂, o₃} : Set ℝ), 11 / 10 * W ≤ a + o ∧ a + o ≤ T - 11 / 10 * W) {β₁ β₂ β₃ : ℝ}
    (h : Ang F W (1 + 2 * W) a o₁ o₃ β₁ β₂ β₃) : 0 ≤ EE F (1 + 2 * W) a o₁ o₂ o₃ β₁ β₂ β₃ := by
  have m : ∀ o β : ℝ, o ∈ ({o₁, o₂, o₃} : Set ℝ) → |β| ≤ 11 / 10 * W → F (a + o + β) ∈ Icc 1 (1 + W) := fun o β ho hβ => by
    have a := hb o ho; have b := abs_le.1 hβ
    exact hF.mem _ ⟨by linarith [a.1], by linarith [a.2]⟩
  unfold EE
  linarith [(m o₁ β₁ (by simp) h.1).2, (m o₂ β₂ (by simp) h.2.1).1, (m o₃ β₃ (by simp) h.2.2.1).2]

/-- `E ≤ 0` if the inequality holds, with the margin `3.3 ℓ W`, at the times `a + o_k`. -/
theorem E_nonpos (hF : ArmLaw F T W ℓ) {x₀ a o₁ o₂ o₃ : ℝ}
    (hb : ∀ o ∈ ({o₁, o₂, o₃} : Set ℝ), 11 / 10 * W ≤ a + o ∧ a + o ≤ T - 11 / 10 * W) {β₁ β₂ β₃ : ℝ}
    (hx : x₀ + F (a + o₂) + 33 / 10 * ℓ * W ≤ F (a + o₁) + F (a + o₃))
    (h : Ang F W x₀ a o₁ o₃ β₁ β₂ β₃) : EE F x₀ a o₁ o₂ o₃ β₁ β₂ β₃ ≤ 0 := by
  have hW := hF.W0
  have m : ∀ o β : ℝ, o ∈ ({o₁, o₂, o₃} : Set ℝ) → |β| ≤ 11 / 10 * W → |F (a + o + β) - F (a + o)| ≤ ℓ * (11 / 10 * W) :=
    fun o β ho hβ => by
      have c := hb o ho; have b := abs_le.1 hβ
      refine (hF.lip _ ⟨by linarith [c.1], by linarith [c.2]⟩ _ ⟨by linarith [c.1], by linarith [c.2]⟩).trans
        (mul_le_mul_of_nonneg_left ?_ hF.l0)
      rwa [add_sub_cancel_left]
  have b1 := abs_le.1 (m o₁ β₁ (by simp) h.1)
  have b2 := abs_le.1 (m o₂ β₂ (by simp) h.2.1)
  have b3 := abs_le.1 (m o₃ β₃ (by simp) h.2.2.1)
  unfold EE
  linarith [b1.1, b2.2, b3.1]

theorem convex_pair {a b x y : ℝ} (hF : ConvexOn ℝ (Icc 0 T) F) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hx : x ∈ Icc a b)
    (h : x + y = a + b) : F x + F y ≤ F a + F b := by
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | hab
  · obtain rfl : x = a := le_antisymm hx.2 hx.1
    obtain rfl : y = x := by linarith
    exact le_rfl
  · have hd : 0 < b - a := by linarith
    have hs : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp; ring
    have h1 := hF.2 ha hb (div_nonneg (by linarith [hx.2]) hd.le) (div_nonneg (by linarith [hx.1]) hd.le) hs
    have h2 := hF.2 hb ha (div_nonneg (by linarith [hx.2]) hd.le) (div_nonneg (by linarith [hx.1]) hd.le) hs
    simp only [smul_eq_mul] at h1 h2
    rw [show (b - x) / (b - a) * a + (x - a) / (b - a) * b = x by field_simp; ring] at h1
    rw [show (b - x) / (b - a) * b + (x - a) / (b - a) * a = y by
      rw [show y = a + b - x by linarith]; field_simp; ring] at h2
    have e : (b - x) / (b - a) * F a + (x - a) / (b - a) * F b + ((b - x) / (b - a) * F b + (x - a) / (b - a) * F a) =
        ((b - x) / (b - a) + (x - a) / (b - a)) * (F a + F b) := by ring
    rw [hs, one_mul] at e
    linarith

/-- `E ≥ 0` at the inner ends of the arms, if `F` is convex and non-increasing and `T + τ₂ = τ₁ + τ₃` for the times
`τ_k = a + o_k`. -/
theorem E_nonneg (hF : ArmLaw F T W ℓ) (hc : ConvexOn ℝ (Icc 0 T) F) (hm : AntitoneOn F (Icc 0 T)) {a o₁ o₂ o₃ : ℝ}
    (hb : ∀ o ∈ ({o₁, o₂, o₃} : Set ℝ), 11 / 10 * W ≤ a + o ∧ a + o ≤ T - 11 / 10 * W) {β₁ β₂ β₃ : ℝ}
    (hs : T + (a + o₂) = (a + o₁) + (a + o₃)) (h2 : o₂ + 1 ≤ o₁) (h3 : o₃ + 1 ≤ o₁)
    (h : Ang F W (F T) a o₁ o₃ β₁ β₂ β₃) : 0 ≤ EE F (F T) a o₁ o₂ o₃ β₁ β₂ β₃ := by
  have hW := hF.W0; have hW' := hF.W1
  have m : ∀ o β : ℝ, o ∈ ({o₁, o₂, o₃} : Set ℝ) → |β| ≤ 11 / 10 * W → a + o + β ∈ Icc 0 T := fun o β ho hβ => by
    have a := hb o ho; have b := abs_le.1 hβ
    exact ⟨by linarith [a.1], by linarith [a.2]⟩
  have m1 := m o₁ β₁ (by simp) h.1
  have m2 := m o₂ β₂ (by simp) h.2.1
  have m3 := m o₃ β₃ (by simp) h.2.2.1
  have hT : T ∈ Icc 0 T := ⟨m1.1.trans m1.2, le_rfl⟩
  have b1 := abs_le.1 h.1; have b2 := abs_le.1 h.2.1; have b3 := abs_le.1 h.2.2.1
  have hβ := h.2.2.2 (hm m3 m1 (by linarith [b1.1, b3.2])) (by linarith [hm m1 hT m1.2, hm m3 hT m3.2])
  have hy : T + (a + o₂ + β₂) - (a + o₁ + β₁) ∈ Icc 0 T := ⟨by linarith [m1.2, m2.1], by linarith [b1.1, b2.2]⟩
  have k1 := convex_pair hc m2 hT (x := a + o₁ + β₁) (y := T + (a + o₂ + β₂) - (a + o₁ + β₁))
    ⟨by linarith [b1.1, b2.2], m1.2⟩ (by ring)
  have k2 := hm hy m3 (by linarith)
  unfold EE
  linarith

theorem nsq_polar (r θ : ℝ) : nsq (polar r θ) = r ^ 2 := by
  unfold nsq polar; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ

theorem nsq_arm {x : ℝ} (hx : 0 ≤ x) (j : ℕ) (hF : F T = x) : nsq (arm F j T) = F T := by
  rw [arm, nsq_polar, mul_pow, hF, Real.sq_sqrt hx, ← pow_mul, mul_comm j, pow_mul]; norm_num

/-- The inequality `(H_{Δ,u})`. -/
def HH (F : ℝ → ℝ) (T Δ u ℓ W : ℝ) : Prop :=
  F T + F (T - Δ - 2 * u - Real.pi) + 63 / 10 * ℓ * W ≤ F (T - Δ - u) + F (T - Δ - u - Real.pi)

/-! ### The theorem -/

/-- Return arm, for both directions of the path: `E ≤ 0` at the end `s₀` with the argument `T + jπ`, `E ≥ 0` at the end
`s₁` with the argument `T + jπ + Δ`. -/
theorem return_aux (hF : ArmLaw F T W ℓ) (hq : RingPath q α W) (hc : ConvexOn ℝ (Icc 0 T) F) (hm : AntitoneOn F (Icc 0 T))
    {u Δ ω₁ ω₂ : ℝ} (m k : ℕ) (j : ℤ) (hu : u = Real.pi / 2 + m * Real.pi) (hΔ : Δ = (2 * k + 1) * Real.pi)
    (huω : ω₂ + 3 / 100 ≤ u) (hT : Δ + ω₁ + 2 * u + Real.pi + 3 / 100 ≤ T) (hH : HH F T Δ u ℓ W)
    {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hx₀ : nsq (q s₀) = F T) (hx₁ : nsq (q s₁) = F T)
    (hα₀ : α s₀ = T + j * Real.pi) (hα₁ : α s₁ = T + j * Real.pi + Δ)
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Icc (T + j * Real.pi - ω₁) (T + j * Real.pi + Δ + ω₂)) : TurnSquare F T q := by
  have hπ := Real.pi_gt_three
  have hW := hF.W0; have hW' := hF.W1; have hl := hF.l0
  have hm0 : (0 : ℝ) ≤ m * Real.pi := by positivity
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ o ∈ ({-(Δ + u) - j * Real.pi, -(Δ + 2 * u + Real.pi) - j * Real.pi,
      -(Δ + u + Real.pi) - j * Real.pi} : Set ℝ), 11 / 10 * W ≤ α s + o ∧ α s + o ≤ T - 11 / 10 * W := by
    intro s hs o ho
    have a := hα s hs
    simp only [mem_insert_iff, mem_singleton_iff] at ho
    rcases ho with rfl | rfl | rfl <;> constructor <;> linarith [a.1, a.2]
  refine turn_core hF hq (-(2 * k + 1) - m - 1 - j) (-(2 * k + 1) - 2 * m - 3 - j) (-(2 * k + 1) - m - 3 - j)
    (by push_cast; rw [hΔ, hu]; ring) (by push_cast; rw [hΔ, hu]; ring) (by push_cast; rw [hΔ, hu]; ring) hb hs₀ hs₁
    (fun β₁ β₂ β₃ h => E_nonpos hF (hb s₀ hs₀) ?_ h) (fun β₁ β₂ β₃ h => ?_)
  · unfold HH at hH
    rw [hx₀, hα₀, show T + j * Real.pi + (-(Δ + 2 * u + Real.pi) - j * Real.pi) = T - Δ - 2 * u - Real.pi by ring,
      show T + j * Real.pi + (-(Δ + u) - j * Real.pi) = T - Δ - u by ring,
      show T + j * Real.pi + (-(Δ + u + Real.pi) - j * Real.pi) = T - Δ - u - Real.pi by ring]
    nlinarith [mul_nonneg hl hW.le]
  · rw [hx₁] at h ⊢
    exact E_nonneg hF hc hm (hb s₁ hs₁) (by rw [hα₁]; ring) (by linarith) (by linarith) h

/-- **Theorem `thm:turnback` (a), the return arm.** -/
theorem return_arm (hF : ArmLaw F T W ℓ) (hq : RingPath q α W) (hc : ConvexOn ℝ (Icc 0 T) F)
    (hm : AntitoneOn F (Icc 0 T)) {u Δ ω₁ ω₂ : ℝ} (m k : ℕ) (hu : u = Real.pi / 2 + m * Real.pi)
    (hΔ : Δ = (2 * k + 1) * Real.pi) (hq0 : q 0 = arm F 0 T) (hq1 : q 1 = arm F 1 T) (hα0 : α 0 = T) (hα1 : α 1 = T + Δ)
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Icc (T - ω₁) (T + Δ + ω₂)) (huω : ω₂ + 3 / 100 ≤ u)
    (hT : Δ + ω₁ + 2 * u + Real.pi + 3 / 100 ≤ T) (hH : HH F T Δ u ℓ W) : TurnSquare F T q := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hF0 : 0 ≤ F T := by
    have := (hF.mem T ⟨?_, le_rfl⟩).1
    · linarith
    · have a := hα 0 h0; have b := hα 1 h1
      rw [hα0] at a; rw [hα1] at b
      have : 0 ≤ Δ := by rw [hΔ]; positivity
      have : 0 ≤ u := by rw [hu]; positivity
      linarith [a.1, a.2, b.1, b.2, Real.pi_pos]
  exact return_aux hF hq hc hm m k 0 hu hΔ huω hT hH h0 h1 (by rw [hq0]; exact nsq_arm hF0 0 rfl)
    (by rw [hq1]; exact nsq_arm hF0 1 rfl) (by simp [hα0]) (by simp [hα1]) (by simpa using hα)

/-- Theorem `thm:turnback` (a) for a negative net angle `-Δ`. -/
theorem return_arm_neg (hF : ArmLaw F T W ℓ) (hq : RingPath q α W) (hc : ConvexOn ℝ (Icc 0 T) F)
    (hm : AntitoneOn F (Icc 0 T)) {u Δ ω₁ ω₂ : ℝ} (m k : ℕ) (hu : u = Real.pi / 2 + m * Real.pi)
    (hΔ : Δ = (2 * k + 1) * Real.pi) (hq0 : q 0 = arm F 0 T) (hq1 : q 1 = arm F 1 T) (hα0 : α 0 = T) (hα1 : α 1 = T - Δ)
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Icc (T - Δ - ω₁) (T + ω₂)) (huω : ω₂ + 3 / 100 ≤ u)
    (hT : Δ + ω₁ + 2 * u + Real.pi + 3 / 100 ≤ T) (hH : HH F T Δ u ℓ W) : TurnSquare F T q := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hF0 : 0 ≤ F T := by
    have := (hF.mem T ⟨?_, le_rfl⟩).1
    · linarith
    · have a := hα 1 h1
      rw [hα1] at a
      have : 0 ≤ Δ := by rw [hΔ]; positivity
      have : 0 ≤ u := by rw [hu]; positivity
      linarith [a.1, a.2, Real.pi_pos]
  have e : ((-(2 * k + 1) : ℤ) : ℝ) * Real.pi = -Δ := by rw [hΔ]; push_cast; ring
  refine return_aux hF hq hc hm m k (-(2 * k + 1)) hu hΔ huω hT hH h1 h0 (by rw [hq1]; exact nsq_arm hF0 1 rfl)
    (by rw [hq0]; exact nsq_arm hF0 0 rfl) (by rw [e, hα1]; ring) (by rw [e, hα0]; ring) fun s hs => ?_
  rw [e]
  have a := hα s hs
  exact ⟨by linarith [a.1], by linarith [a.2]⟩

/-- **Theorem `thm:turnback` (b), the dive.** -/
theorem dive (hF : ArmLaw F T W ℓ) (hq : RingPath q α W) (hc : ConvexOn ℝ (Icc 0 T) F)
    (hm : AntitoneOn F (Icc 0 T)) {u ω₁ ω₂ : ℝ} (m : ℕ) (hu : u = Real.pi / 2 + m * Real.pi)
    (hq0 : q 0 = arm F 0 T) (hq1 : nsq (q 1) = 1 - W) (hα0 : α 0 = T)
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Icc (T - ω₁) (T + ω₂)) (huω : ω₂ + 3 / 100 ≤ u)
    (hT : ω₁ + 2 * u + Real.pi + 3 / 100 ≤ T) : TurnSquare F T q := by
  have hπ := Real.pi_gt_three
  have hW := hF.W0; have hW' := hF.W1
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hm0 : (0 : ℝ) ≤ m * Real.pi := by positivity
  have hω : 0 ≤ ω₁ := by have a := hα 0 h0; rw [hα0] at a; linarith [a.1]
  have hF0 : 0 ≤ F T := by linarith [(hF.mem T ⟨by linarith, le_rfl⟩).1]
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ o ∈ ({-u, -(2 * u + Real.pi), -(u + Real.pi)} : Set ℝ),
      11 / 10 * W ≤ α s + o ∧ α s + o ≤ T - 11 / 10 * W := by
    intro s hs o ho
    have a := hα s hs
    simp only [mem_insert_iff, mem_singleton_iff] at ho
    rcases ho with rfl | rfl | rfl <;> constructor <;> linarith [a.1, a.2]
  refine turn_core hF hq (-m - 1) (-2 * m - 3) (-m - 3)
    (by push_cast; rw [hu]; ring) (by push_cast; rw [hu]; ring) (by push_cast; rw [hu]; ring) hb h1 h0
    (fun β₁ β₂ β₃ h => ?_) (fun β₁ β₂ β₃ h => ?_)
  · rw [hq1] at h ⊢; exact E_inner hF (hb 1 h1) h
  · have hx : nsq (q 0) = F T := by rw [hq0]; exact nsq_arm hF0 0 rfl
    rw [hx] at h ⊢
    exact E_nonneg hF hc hm (hb 0 h0) (by rw [hα0]; ring) (by linarith) (by linarith) h

/-- **Theorem `thm:turnback` (c), the outward exit from the inner end.**  `F` need not be convex or monotone. -/
theorem exit_inner_end (hF : ArmLaw F T W ℓ) (hq : RingPath q α W) {u ω₁ ω₂ : ℝ} (m : ℕ)
    (hu : u = Real.pi / 2 + m * Real.pi) (hq0 : q 0 = arm F 0 T) (hq1 : nsq (q 1) = 1 + 2 * W) (hα0 : α 0 = T)
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Icc (T - ω₁) (T + Real.pi + ω₂)) (huω : ω₂ + 3 / 100 ≤ u)
    (hT : ω₁ + 2 * u + 2 * Real.pi + 3 / 100 ≤ T) (hH : HH F T Real.pi u ℓ W) : TurnSquare F T q := by
  have hπ := Real.pi_gt_three
  have hW := hF.W0; have hW' := hF.W1; have hl := hF.l0
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hm0 : (0 : ℝ) ≤ m * Real.pi := by positivity
  have hω : 0 ≤ ω₁ := by have a := hα 0 h0; rw [hα0] at a; linarith [a.1]
  have hF0 : 0 ≤ F T := by linarith [(hF.mem T ⟨by linarith, le_rfl⟩).1]
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ o ∈ ({-(Real.pi + u), -(Real.pi + 2 * u + Real.pi), -(Real.pi + u + Real.pi)} : Set ℝ),
      11 / 10 * W ≤ α s + o ∧ α s + o ≤ T - 11 / 10 * W := by
    intro s hs o ho
    have a := hα s hs
    simp only [mem_insert_iff, mem_singleton_iff] at ho
    rcases ho with rfl | rfl | rfl <;> constructor <;> linarith [a.1, a.2]
  refine turn_core hF hq (-m - 2) (-2 * m - 4) (-m - 4)
    (by push_cast; rw [hu]; ring) (by push_cast; rw [hu]; ring) (by push_cast; rw [hu]; ring) hb h0 h1
    (fun β₁ β₂ β₃ h => E_nonpos hF (hb 0 h0) ?_ h) (fun β₁ β₂ β₃ h => ?_)
  · unfold HH at hH
    rw [hq0, nsq_arm hF0 0 rfl, hα0, show T + -(Real.pi + 2 * u + Real.pi) = T - Real.pi - 2 * u - Real.pi by ring,
      show T + -(Real.pi + u) = T - Real.pi - u by ring, show T + -(Real.pi + u + Real.pi) = T - Real.pi - u - Real.pi by ring]
    nlinarith [mul_nonneg hl hW.le]
  · rw [hq1] at h ⊢; exact E_outer hF (hb 1 h1) h

/-- **Theorem `thm:turnback` (d), the exit from the outer end.**  `F` need not be convex or monotone. -/
theorem exit_outer_end (hF : ArmLaw F T W ℓ) (hq : RingPath q α W) {u ω₁ ω₂ : ℝ} (m : ℕ)
    (hu : u = Real.pi / 2 + m * Real.pi) (hq0 : q 0 = arm F 0 0) (hq1 : nsq (q 1) = 1 + 2 * W) (hα0 : α 0 = 0)
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Icc (-ω₂) ω₁) (huω : ω₂ + 3 / 100 ≤ u)
    (hT : ω₁ + 2 * u + Real.pi + 3 / 100 ≤ T)
    (hH : F 0 + F (2 * u + Real.pi) + 63 / 10 * ℓ * W ≤ 2 * F u) : TurnSquare F T q := by
  have hπ := Real.pi_gt_three
  have hW := hF.W0; have hW' := hF.W1; have hl := hF.l0
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hm0 : (0 : ℝ) ≤ m * Real.pi := by positivity
  have hω : 0 ≤ ω₁ := by have a := hα 0 h0; rw [hα0] at a; linarith [a.2]
  have hF0 : 0 ≤ F 0 := by linarith [(hF.mem 0 ⟨le_rfl, by linarith⟩).1]
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ o ∈ ({u, 2 * u + Real.pi, u} : Set ℝ),
      11 / 10 * W ≤ α s + o ∧ α s + o ≤ T - 11 / 10 * W := by
    intro s hs o ho
    have a := hα s hs
    simp only [mem_insert_iff, mem_singleton_iff] at ho
    rcases ho with rfl | rfl | rfl <;> constructor <;> linarith [a.1, a.2]
  refine turn_core hF hq m (2 * m + 1) (m - 1)
    (by push_cast; rw [hu]) (by push_cast; rw [hu]; ring) (by push_cast; rw [hu]; ring) hb h0 h1
    (fun β₁ β₂ β₃ h => E_nonpos hF (hb 0 h0) ?_ h) (fun β₁ β₂ β₃ h => ?_)
  · rw [hq0, nsq_arm hF0 0 rfl, hα0, zero_add, zero_add]
    nlinarith [mul_nonneg hl hW.le]
  · rw [hq1] at h ⊢; exact E_outer hF (hb 1 h1) h

/-! ### Explicit laws (Corollary `cor:tblaws`) -/

/-- `F(t) = 1 + 2p(T - t) + (κ/2) p² (T - t)²`; `κ = 0` is Fermat's law, `κ = 2` is constant speed. -/
noncomputable def law (p κ T t : ℝ) : ℝ := 1 + 2 * p * (T - t) + κ / 2 * p ^ 2 * (T - t) ^ 2

theorem law_speed (p T t : ℝ) : law p 2 T t = (1 + p * (T - t)) ^ 2 := by unfold law; ring

variable {p κ : ℝ}

theorem law_small (hp : 0 < p) (hκ : 0 ≤ κ) (hT : 1 ≤ T) (hW : W ≤ 1 / 100) (h0 : law p κ T 0 ≤ 1 + W) :
    2 * p * T ≤ W ∧ p ≤ 1 / 200 := by
  have h1 : 0 ≤ κ / 2 * p ^ 2 * (T - 0) ^ 2 := by positivity
  have h2 : 2 * p * T ≤ W := by unfold law at h0; linarith
  exact ⟨h2, by nlinarith⟩

theorem law_lip (hp : 0 < p) (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) (hT : 1 ≤ T) (hW : W ≤ 1 / 100) (h0 : law p κ T 0 ≤ 1 + W) :
    2 * p + κ * p ^ 2 * T ≤ 201 / 100 * p := by
  obtain ⟨h1, -⟩ := law_small hp hκ hT hW h0
  have h2 : κ * (p * T) ≤ 2 * (1 / 200) := mul_le_mul hκ' (by linarith) (by positivity) (by norm_num)
  nlinarith

theorem law_antitone (hp : 0 < p) (hκ : 0 ≤ κ) : AntitoneOn (law p κ T) (Icc 0 T) := by
  intro x _ y hy hxy
  have h1 : (T - y) ^ 2 ≤ (T - x) ^ 2 := pow_le_pow_left₀ (by linarith [hy.2]) (by linarith) 2
  have h2 : 0 ≤ κ / 2 * p ^ 2 := by positivity
  unfold law
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

theorem law_convex (hκ : 0 ≤ κ) : ConvexOn ℝ (Icc 0 T) (law p κ T) := by
  refine ⟨convex_Icc 0 T, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have h : 0 ≤ κ / 2 * p ^ 2 * (a * (1 - a)) * (x - y) ^ 2 := by positivity
  simp only [smul_eq_mul]
  unfold law
  linarith

theorem law_arm (hp : 0 < p) (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) (hT : 1 ≤ T) (hW : W ≤ 1 / 100) (h0 : law p κ T 0 ≤ 1 + W) :
    ArmLaw (law p κ T) T W (2 * p + κ * p ^ 2 * T) := by
  obtain ⟨h1, h2⟩ := law_small hp hκ hT hW h0
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, by linarith⟩
  have hT1 : T ∈ Icc 0 T := ⟨by linarith, le_rfl⟩
  refine ⟨lt_of_lt_of_le (by positivity) h1, hW, by positivity, by linarith [law_lip hp hκ hκ' hT hW h0], fun t ht => ?_,
    fun t ht t' ht' => ?_⟩
  · have a := law_antitone hp hκ ht hT1 ht.2
    have b := law_antitone hp hκ hT0 ht ht.1
    have c : law p κ T T = 1 := by unfold law; ring
    exact ⟨by linarith, by linarith⟩
  · have e : law p κ T t - law p κ T t' = -((2 * p + κ / 2 * p ^ 2 * ((T - t) + (T - t'))) * (t - t')) := by
      unfold law; ring
    have h3 : 0 ≤ κ / 2 * p ^ 2 := by positivity
    have h4 : 0 ≤ (T - t) + (T - t') := by linarith [ht.2, ht'.2]
    have h5 : (T - t) + (T - t') ≤ 2 * T := by linarith [ht.1, ht'.1]
    rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h5 h3]

/-- Corollary `cor:tblaws` (i) for (a) and (c): `(H_{Δ,u})` holds if `Δ ≥ π` and `κ p u (u + π) ≤ 6`. -/
theorem law_HH (hp : 0 < p) (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) (hT : 1 ≤ T) (hW : W ≤ 1 / 100) (h0 : law p κ T 0 ≤ 1 + W)
    {Δ u : ℝ} (hΔ : Real.pi ≤ Δ) (hu : κ * p * (u * (u + Real.pi)) ≤ 6) :
    HH (law p κ T) T Δ u (2 * p + κ * p ^ 2 * T) W := by
  have hπ := Real.pi_gt_d2
  have hl := law_lip hp hκ hκ' hT hW h0
  have hl0 : 0 ≤ 2 * p + κ * p ^ 2 * T := by positivity
  have h1 : (2 * p + κ * p ^ 2 * T) * W ≤ 201 / 100 * p * (1 / 100) :=
    (mul_le_mul_of_nonneg_left hW hl0).trans (mul_le_mul_of_nonneg_right hl (by norm_num))
  have h2 : κ * p * (u * (u + Real.pi)) * p ≤ 6 * p := mul_le_mul_of_nonneg_right hu hp.le
  have h3 : 0 ≤ κ * p ^ 2 * Δ ^ 2 := by positivity
  have h4 : 314 / 100 * p ≤ Δ * p := mul_le_mul_of_nonneg_right (by linarith) hp.le
  unfold HH law
  nlinarith

/-- Corollary `cor:tblaws` (i) for (d). -/
theorem law_outer (hp : 0 < p) (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) (hT : 1 ≤ T) (hW : W ≤ 1 / 100) (h0 : law p κ T 0 ≤ 1 + W)
    {u : ℝ} (hu0 : 0 ≤ u) (huT : 2 * u + Real.pi ≤ T) (hu : κ * p * (u * (u + Real.pi)) ≤ 6) :
    law p κ T 0 + law p κ T (2 * u + Real.pi) + 63 / 10 * (2 * p + κ * p ^ 2 * T) * W ≤ 2 * law p κ T u := by
  have hπ := Real.pi_gt_d2
  have hl := law_lip hp hκ hκ' hT hW h0
  have hl0 : 0 ≤ 2 * p + κ * p ^ 2 * T := by positivity
  have h1 : (2 * p + κ * p ^ 2 * T) * W ≤ 201 / 100 * p * (1 / 100) :=
    (mul_le_mul_of_nonneg_left hW hl0).trans (mul_le_mul_of_nonneg_right hl (by norm_num))
  have h2 : κ * p * (u * (u + Real.pi)) * p ≤ 6 * p := mul_le_mul_of_nonneg_right hu hp.le
  have h4 : 314 / 100 * p ≤ Real.pi * p := mul_le_mul_of_nonneg_right (by linarith) hp.le
  have h5 : 0 ≤ κ * p ^ 2 * Real.pi * (T - (2 * u + Real.pi)) := mul_nonneg (by positivity) (by linarith)
  have h6 : 0 ≤ κ * p ^ 2 * (Real.pi * u) := by positivity
  have h7 : 0 ≤ κ * p ^ 2 * Real.pi ^ 2 := by positivity
  have e : 2 * law p κ T u - law p κ T 0 - law p κ T (2 * u + Real.pi) =
      2 * (Real.pi * p) - κ * p * (u * (u + Real.pi)) * p + κ * p ^ 2 * Real.pi * (T - (2 * u + Real.pi)) +
        κ * p ^ 2 * (Real.pi * u) + κ * p ^ 2 * Real.pi ^ 2 / 2 := by unfold law; ring
  linarith

/-- The condition of `law_HH` holds for every `u` allowed in the theorem if `κ p T² ≤ 24`. -/
theorem law_cond (hp : 0 < p) (hκ : 0 ≤ κ) {u : ℝ} (hu0 : 0 ≤ u) (huT : 2 * u + Real.pi ≤ T) (h : κ * p * T ^ 2 ≤ 24) :
    κ * p * (u * (u + Real.pi)) ≤ 6 := by
  have hπ := Real.pi_pos
  have h1 : u * (u + Real.pi) ≤ T ^ 2 / 4 := by nlinarith
  have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ κ * p)
  linarith

/-- For `u = π/2` the condition of `law_HH` holds always. -/
theorem law_half (hp : 0 < p) (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) (hT : 1 ≤ T) (hW : W ≤ 1 / 100) (h0 : law p κ T 0 ≤ 1 + W) :
    κ * p * (Real.pi / 2 * (Real.pi / 2 + Real.pi)) ≤ 6 := by
  obtain ⟨-, h1⟩ := law_small hp hκ hT hW h0
  have h2 : κ * p ≤ 2 * (1 / 200) := mul_le_mul hκ' h1 hp.le (by norm_num)
  have h3 := Real.pi_lt_d2
  have h4 := Real.pi_pos
  have h5 : Real.pi / 2 * (Real.pi / 2 + Real.pi) ≤ 10 := by nlinarith
  calc _ ≤ 2 * (1 / 200) * 10 := mul_le_mul h2 h5 (by positivity) (by norm_num)
    _ ≤ 6 := by norm_num

section corollary

variable {ω : ℝ}

/-- Corollary `cor:tblaws` (ii), return arm: net angle `π`, overshoot at most `1.5`; `3π + 0.03 + ω` of angle are
enough. -/
theorem law_return (hp : 0 < p) (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) (hW : W ≤ 1 / 100) (h0 : law p κ T 0 ≤ 1 + W)
    (hq : RingPath q α W) (hq0 : q 0 = arm (law p κ T) 0 T) (hq1 : q 1 = arm (law p κ T) 1 T) (hα0 : α 0 = T)
    (hα1 : α 1 = T + Real.pi) (hα : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Icc (T - ω) (T + Real.pi + 3 / 2))
    (hT : 3 * Real.pi + 3 / 100 + ω ≤ T) : TurnSquare (law p κ T) T q := by
  have hπ := Real.pi_gt_d2
  have hω : 0 ≤ ω := by have a := hα 0 (by simp); rw [hα0] at a; linarith [a.1]
  have hT1 : 1 ≤ T := by linarith
  exact return_arm (law_arm hp hκ hκ' hT1 hW h0) hq (law_convex hκ) (law_antitone hp hκ) (u := Real.pi / 2) 0 0 (by simp)
    (Δ := Real.pi) (by simp) hq0 hq1 hα0 hα1 hα (by linarith) (by linarith)
    (law_HH hp hκ hκ' hT1 hW h0 le_rfl (law_half hp hκ hκ' hT1 hW h0))

/-- Corollary `cor:tblaws` (ii), return arm with net angle `-π`. -/
theorem law_return_neg (hp : 0 < p) (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) (hW : W ≤ 1 / 100) (h0 : law p κ T 0 ≤ 1 + W)
    (hq : RingPath q α W) (hq0 : q 0 = arm (law p κ T) 0 T) (hq1 : q 1 = arm (law p κ T) 1 T) (hα0 : α 0 = T)
    (hα1 : α 1 = T - Real.pi) (hα : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Icc (T - Real.pi - ω) (T + 3 / 2))
    (hT : 3 * Real.pi + 3 / 100 + ω ≤ T) : TurnSquare (law p κ T) T q := by
  have hπ := Real.pi_gt_d2
  have hω : 0 ≤ ω := by have a := hα 1 (by simp); rw [hα1] at a; linarith [a.1]
  have hT1 : 1 ≤ T := by linarith
  exact return_arm_neg (law_arm hp hκ hκ' hT1 hW h0) hq (law_convex hκ) (law_antitone hp hκ) (u := Real.pi / 2) 0 0
    (by simp) (Δ := Real.pi) (by simp) hq0 hq1 hα0 hα1 hα (by linarith) (by linarith)
    (law_HH hp hκ hκ' hT1 hW h0 le_rfl (law_half hp hκ hκ' hT1 hW h0))

/-- Corollary `cor:tblaws` (ii), dive; `2π + 0.03 + ω` of angle are enough. -/
theorem law_dive (hp : 0 < p) (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) (hW : W ≤ 1 / 100) (h0 : law p κ T 0 ≤ 1 + W)
    (hq : RingPath q α W) (hq0 : q 0 = arm (law p κ T) 0 T) (hq1 : nsq (q 1) = 1 - W) (hα0 : α 0 = T)
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Icc (T - ω) (T + 3 / 2)) (hT : 2 * Real.pi + 3 / 100 + ω ≤ T) :
    TurnSquare (law p κ T) T q := by
  have hπ := Real.pi_gt_d2
  have hω : 0 ≤ ω := by have a := hα 0 (by simp); rw [hα0] at a; linarith [a.1]
  exact dive (law_arm hp hκ hκ' (by linarith) hW h0) hq (law_convex hκ) (law_antitone hp hκ) (u := Real.pi / 2) 0 (by simp)
    hq0 hq1 hα0 hα (by linarith) (by linarith)

/-- Corollary `cor:tblaws` (ii), outward exit from the inner end; `3π + 0.03 + ω` of angle are enough. -/
theorem law_exit_inner_end (hp : 0 < p) (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) (hW : W ≤ 1 / 100) (h0 : law p κ T 0 ≤ 1 + W)
    (hq : RingPath q α W) (hq0 : q 0 = arm (law p κ T) 0 T) (hq1 : nsq (q 1) = 1 + 2 * W) (hα0 : α 0 = T)
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Icc (T - ω) (T + Real.pi + 3 / 2)) (hT : 3 * Real.pi + 3 / 100 + ω ≤ T) :
    TurnSquare (law p κ T) T q := by
  have hπ := Real.pi_gt_d2
  have hω : 0 ≤ ω := by have a := hα 0 (by simp); rw [hα0] at a; linarith [a.1]
  have hT1 : 1 ≤ T := by linarith
  exact exit_inner_end (law_arm hp hκ hκ' hT1 hW h0) hq (u := Real.pi / 2) 0 (by simp) hq0 hq1 hα0 hα (by linarith)
    (by linarith) (law_HH hp hκ hκ' hT1 hW h0 le_rfl (law_half hp hκ hκ' hT1 hW h0))

/-- Corollary `cor:tblaws` (ii), exit from the outer end; `2π + 0.03 + ω` of angle are enough. -/
theorem law_exit_outer_end (hp : 0 < p) (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) (hW : W ≤ 1 / 100) (h0 : law p κ T 0 ≤ 1 + W)
    (hq : RingPath q α W) (hq0 : q 0 = arm (law p κ T) 0 0) (hq1 : nsq (q 1) = 1 + 2 * W) (hα0 : α 0 = 0)
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ Icc (-(3 / 2)) ω) (hT : 2 * Real.pi + 3 / 100 + ω ≤ T) :
    TurnSquare (law p κ T) T q := by
  have hπ := Real.pi_gt_d2
  have hω : 0 ≤ ω := by have a := hα 0 (by simp); rw [hα0] at a; linarith [a.2]
  have hT1 : 1 ≤ T := by linarith
  exact exit_outer_end (law_arm hp hκ hκ' hT1 hW h0) hq (u := Real.pi / 2) 0 (by simp) hq0 hq1 hα0 hα (by linarith)
    (by linarith) (law_outer hp hκ hκ' hT1 hW h0 (by positivity) (by linarith) (law_half hp hκ hκ' hT1 hW h0))

end corollary

/-! ### The hypotheses can be satisfied -/

theorem RingPath.of_polar {r α : ℝ → ℝ} (hr : Continuous r) (hα : Continuous α) (h0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ r s)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, r s ^ 2 ∈ Icc (1 - W) (1 + 2 * W)) : RingPath (fun s => polar (r s) (α s)) α W where
  cont := by unfold polar; fun_prop
  contArg := hα.continuousOn
  arg s hs := by rw [nsq_polar, Real.sqrt_sq (h0 s hs)]
  mem s hs := by rw [nsq_polar]; exact h s hs

theorem law_end (p κ T : ℝ) : law p κ T T = 1 := by unfold law; ring

theorem demo_range (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) : 1 ≤ law (1 / 2100) κ 10 0 ∧ law (1 / 2100) κ 10 0 ≤ 1 + 1 / 100 := by
  unfold law; constructor <;> linarith

/-- Return arm on the circle `|z| = 1`, from `P₀(10)` through the angle `π` to `P₁(10)`. -/
theorem demo_return (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) :
    TurnSquare (law (1 / 2100) κ 10) 10 fun s => polar 1 (10 + Real.pi * s) := by
  have hπ := Real.pi_lt_d4
  have hπ0 := Real.pi_pos
  refine law_return (W := 1 / 100) (ω := 0) (α := fun s => 10 + Real.pi * s) (by norm_num) hκ hκ' le_rfl
    (demo_range hκ hκ').2 (RingPath.of_polar (r := fun _ => 1) (by fun_prop) (by fun_prop) (fun _ _ => zero_le_one)
      fun _ _ => by constructor <;> norm_num) ?_ ?_ (by simp) (by simp) (fun s hs => ?_) (by linarith)
  · simp [arm, law_end]
  · simp [arm, law_end, polar, Real.cos_add_pi, Real.sin_add_pi]
  · constructor <;> nlinarith [hs.1, hs.2]

/-- Return arm on the circle `|z| = 1`, from `P₀(10)` through the angle `-π` to `P₁(10)`. -/
theorem demo_return_neg (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) :
    TurnSquare (law (1 / 2100) κ 10) 10 fun s => polar 1 (10 - Real.pi * s) := by
  have hπ := Real.pi_lt_d4
  have hπ0 := Real.pi_pos
  refine law_return_neg (W := 1 / 100) (ω := 0) (α := fun s => 10 - Real.pi * s) (by norm_num) hκ hκ' le_rfl
    (demo_range hκ hκ').2 (RingPath.of_polar (r := fun _ => 1) (by fun_prop) (by fun_prop) (fun _ _ => zero_le_one)
      fun _ _ => by constructor <;> norm_num) ?_ ?_ (by simp) (by simp) (fun s hs => ?_) (by linarith)
  · simp [arm, law_end]
  · simp [arm, law_end, polar, Real.cos_sub_pi, Real.sin_sub_pi]
  · constructor <;> nlinarith [hs.1, hs.2]

/-- Dive from `P₀(10)` to `|z|² = 0.99`, with one more radian of winding. -/
theorem demo_dive (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) :
    TurnSquare (law (1 / 2100) κ 10) 10 fun s => polar √(1 - s / 100) (10 + s) := by
  have hπ := Real.pi_lt_d4
  have h : ∀ s ∈ Icc (0 : ℝ) 1, √(1 - s / 100) ^ 2 = 1 - s / 100 := fun s hs => Real.sq_sqrt (by linarith [hs.2])
  refine law_dive (W := 1 / 100) (ω := 0) (α := fun s => 10 + s) (by norm_num) hκ hκ' le_rfl
    (demo_range hκ hκ').2 (RingPath.of_polar (by fun_prop) (by fun_prop) (fun _ _ => Real.sqrt_nonneg _)
      fun s hs => by rw [h s hs]; constructor <;> linarith [hs.1, hs.2]) ?_ ?_ (by simp) (fun s hs => ?_) (by linarith)
  · simp [arm, law_end]
  · rw [nsq_polar, h 1 (by simp)]
  · constructor <;> linarith [hs.1, hs.2]

/-- Exit from `P₀(10)` to `|z|² = 1.02`, with one more radian of winding. -/
theorem demo_exit_inner_end (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) :
    TurnSquare (law (1 / 2100) κ 10) 10 fun s => polar √(1 + s / 50) (10 + s) := by
  have hπ := Real.pi_lt_d4
  have hπ0 := Real.pi_pos
  have h : ∀ s ∈ Icc (0 : ℝ) 1, √(1 + s / 50) ^ 2 = 1 + s / 50 := fun s hs => Real.sq_sqrt (by linarith [hs.1])
  refine law_exit_inner_end (W := 1 / 100) (ω := 0) (α := fun s => 10 + s) (by norm_num) hκ hκ' le_rfl
    (demo_range hκ hκ').2 (RingPath.of_polar (by fun_prop) (by fun_prop) (fun _ _ => Real.sqrt_nonneg _)
      fun s hs => by rw [h s hs]; constructor <;> linarith [hs.1, hs.2]) ?_ ?_ (by simp) (fun s hs => ?_) (by linarith)
  · simp [arm, law_end]
  · rw [nsq_polar, h 1 (by simp)]; norm_num
  · constructor <;> linarith [hs.1, hs.2]

/-- Exit from the outer end `P₀(0)` to `|z|² = 1.02`, with one radian of winding away from the arms. -/
theorem demo_exit_outer_end (hκ : 0 ≤ κ) (hκ' : κ ≤ 2) :
    TurnSquare (law (1 / 2100) κ 10) 10 fun s =>
      polar √((1 - s) * law (1 / 2100) κ 10 0 + s * (102 / 100)) (-s) := by
  have hπ := Real.pi_lt_d4
  obtain ⟨d1, d2⟩ := demo_range hκ hκ'
  have h' : ∀ s ∈ Icc (0 : ℝ) 1, 1 ≤ (1 - s) * law (1 / 2100) κ 10 0 + s * (102 / 100) ∧
      (1 - s) * law (1 / 2100) κ 10 0 + s * (102 / 100) ≤ 102 / 100 := fun s hs => by
    constructor <;> nlinarith [hs.1, hs.2]
  have h : ∀ s ∈ Icc (0 : ℝ) 1, √((1 - s) * law (1 / 2100) κ 10 0 + s * (102 / 100)) ^ 2 =
      (1 - s) * law (1 / 2100) κ 10 0 + s * (102 / 100) := fun s hs => Real.sq_sqrt (by linarith [(h' s hs).1])
  refine law_exit_outer_end (W := 1 / 100) (ω := 0) (α := fun s => -s) (by norm_num) hκ hκ' le_rfl d2
    (RingPath.of_polar (by fun_prop) (by fun_prop) (fun _ _ => Real.sqrt_nonneg _)
      fun s hs => by rw [h s hs]; constructor <;> linarith [(h' s hs).1, (h' s hs).2]) ?_ ?_ (by simp) (fun s hs => ?_)
    (by linarith)
  · simp [arm]
  · rw [nsq_polar, h 1 (by simp)]; norm_num
  · constructor <;> linarith [hs.1, hs.2]

/-- **Non-vacuity, constant speed.**  For the arms `±(1 + (10 - t)/2100) e^{it}`, `0 ≤ t ≤ 10`, each case of the theorem
applies to an explicit path; no hypotheses are left. -/
theorem nonvacuous_constant_speed :
    TurnSquare (fun t => (1 + 1 / 2100 * (10 - t)) ^ 2) 10 (fun s => polar 1 (10 + Real.pi * s)) ∧
    TurnSquare (fun t => (1 + 1 / 2100 * (10 - t)) ^ 2) 10 (fun s => polar 1 (10 - Real.pi * s)) ∧
    TurnSquare (fun t => (1 + 1 / 2100 * (10 - t)) ^ 2) 10 (fun s => polar √(1 - s / 100) (10 + s)) ∧
    TurnSquare (fun t => (1 + 1 / 2100 * (10 - t)) ^ 2) 10 (fun s => polar √(1 + s / 50) (10 + s)) ∧
    TurnSquare (fun t => (1 + 1 / 2100 * (10 - t)) ^ 2) 10
      (fun s => polar √((1 - s) * (211 / 210) ^ 2 + s * (102 / 100)) (-s)) := by
  have e : (fun t : ℝ => (1 + 1 / 2100 * (10 - t)) ^ 2) = law (1 / 2100) 2 10 := funext fun t => (law_speed _ _ _).symm
  have e0 : law (1 / 2100) 2 10 0 = (211 / 210) ^ 2 := by rw [law_speed]; norm_num
  rw [e, ← e0]
  exact ⟨demo_return zero_le_two le_rfl, demo_return_neg zero_le_two le_rfl, demo_dive zero_le_two le_rfl,
    demo_exit_inner_end zero_le_two le_rfl, demo_exit_outer_end zero_le_two le_rfl⟩

/-- **Non-vacuity, Fermat's law** `F(t) = 1 + (10 - t)/1050`. -/
theorem nonvacuous_fermat :
    TurnSquare (fun t => 1 + (10 - t) / 1050) 10 (fun s => polar 1 (10 + Real.pi * s)) ∧
    TurnSquare (fun t => 1 + (10 - t) / 1050) 10 (fun s => polar 1 (10 - Real.pi * s)) ∧
    TurnSquare (fun t => 1 + (10 - t) / 1050) 10 (fun s => polar √(1 - s / 100) (10 + s)) ∧
    TurnSquare (fun t => 1 + (10 - t) / 1050) 10 (fun s => polar √(1 + s / 50) (10 + s)) ∧
    TurnSquare (fun t => 1 + (10 - t) / 1050) 10
      (fun s => polar √((1 - s) * (106 / 105) + s * (102 / 100)) (-s)) := by
  have e : (fun t : ℝ => 1 + (10 - t) / 1050) = law (1 / 2100) 0 10 := funext fun t => by unfold law; ring
  have e0 : law (1 / 2100) 0 10 0 = 106 / 105 := by unfold law; norm_num
  rw [e, ← e0]
  exact ⟨demo_return le_rfl zero_le_two, demo_return_neg le_rfl zero_le_two, demo_dive le_rfl zero_le_two,
    demo_exit_inner_end le_rfl zero_le_two, demo_exit_outer_end le_rfl zero_le_two⟩

end InscribedSquare.TwoArms

module

public import BoundedJump
public import NonVacuous
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.ExtendFrom

/-!
# The primitive of a Jordan curve

The paper's Theorem `thm:transfer`(2) and Corollary `cor:primitive`(1), (2) and a part of (4), for conformal approximations. `Φ` is continuous on the closed
unit disc and holomorphic inside, with `∫ |Φ'|² < ∞`. For a Riemann map `Φ` onto the interior of a Jordan curve the integral is the area of the interior
(`finite_area_of_injOn`, `integral_eq_area`), but injectivity is used only where it is stated. The boundary curve is `γ(θ) = Φ(e^{iθ})` and
`γ_ρ(θ) = Φ(ρ e^{iθ})`; the period is `2π`, not `1` as in the paper. We use logarithmic polar coordinates `x + iθ` with `ρ = e^x`, `x < 0`. Then an interval of
`θ` of the length `log (1/ρ) = -x` corresponds to `δ_ρ` in the paper, and the box over it is a square.

* `exists_short_ray`, `exists_short_ray_conformal` (`thm:transfer`(2), first claim): every open interval of length `log (1/ρ)` contains a `θ` whose ray from
  `γ_ρ` to the boundary has a length of at most `ω(ρ) = |Φ({ρ < |z| < 1})|^{1/2}`.
* `green_polar`: Green's formula on a polar rectangle.
* `volume_good`, `exists_isPrimitive`, `IsPrimitive.turn` (`cor:primitive`(1)): almost all rays have finite length; for these *good* parameters `s`, `t` the
  actions `∫_{γ_ρ[s,t]} λ` converge to `F t - F s`; and `F (t + 2π) = F t + ∫ |Φ'|²`. The formula `eq:F`, which expresses `F t - F s` by a winding function, is
  proved on paper only.
* `IsPrimitive.abs_sub_le`, `IsPrimitive.approx` (`cor:primitive`(2), first claim): the uniform estimate. `small_arc`: arcs of `γ_ρ` of angle `log (1/ρ)` are
  uniformly short.
* `jumpLt_iff_oscLt`, `jump_eq_osc`, `IsPrimitive.jump_eq_osc` (`cor:primitive`(2), last claim): for every sequence `ρ_n → 1` the jump `J(t₀)` is the
  oscillation `osc_F(t₀)`, in `[0, ∞]`.
* `extends_tfae`, `IsPrimitive.extends_tfae` (part of `cor:primitive`(4)): `F` extends continuously to `ℝ` if and only if the `f_ρ` converge locally
  uniformly, and if and only if `osc_F = 0`. That this is equivalent to Liouville regularity needs `cor:primitive`(3), which is proved on paper only.
* `IsPrimitive.exists_square`, `IsPrimitive.exists_square_of_actionBound` (the sentence after `cor:primitive`): if `osc_F(t₀) < ½ min (a, π - a)` for all
  `t₀`, then the boundary curve inscribes a square. The input from symplectic topology is an explicit hypothesis, as in `BoundedJump.lean`.
* Examples. `primitive_id`, `circle_hypotheses`: for `Φ = id` all hypotheses hold, every parameter is good, and `F t = t / 2`. `sine_jump`: continuous
  functions `U n` that converge to `sin (1 / |t|)` off `0`, with `J(0) = osc_F(0) = 2`.

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped ENNReal Interval

namespace InscribedSquare.Primitive

open InscribedSquare.Action

/-! ## Short rays -/

/-- A function whose square is integrable over a set of finite measure is integrable, and Cauchy-Schwarz. -/
theorem sq_setIntegral_le {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : Measurable g)
    (hi : IntegrableOn (fun x => g x ^ 2) (Ioo a b)) :
    IntegrableOn g (Ioo a b) ∧ (∫ x in Ioo a b, g x) ^ 2 ≤ (b - a) * ∫ x in Ioo a b, g x ^ 2 := by
  have h1 : ∀ c : ℝ, IntegrableOn (fun _ => c) (Ioo a b) := fun c => integrableOn_const (by simp)
  have h2 : IntegrableOn g (Ioo a b) := by
    refine Integrable.mono' ((h1 1).add hi) hg.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Pi.add_apply, Real.norm_eq_abs]
    rcases abs_cases (g x) with h | h <;> nlinarith [sq_nonneg (g x - 1), sq_nonneg (g x + 1)]
  refine ⟨h2, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x in Ioo a b, g x := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∫ x in Ioo a b, g x ^ 2 := ⟨_, rfl⟩
  have h3 : ∀ c : ℝ, 0 ≤ q - 2 * c * m + c ^ 2 * (b - a) := fun c => by
    have h4 : 0 ≤ ∫ x in Ioo a b, (g x - c) ^ 2 := integral_nonneg fun x => sq_nonneg _
    have e : (fun x => (g x - c) ^ 2) = fun x => g x ^ 2 - 2 * c * g x + c ^ 2 := by ext x; ring
    have i1 : Integrable (fun x => g x ^ 2 - 2 * c * g x) (volume.restrict (Ioo a b)) := hi.sub (h2.const_mul _)
    rw [e, integral_add i1 (h1 _), integral_sub hi (h2.const_mul _), integral_const_mul, setIntegral_const] at h4
    simpa [hm, hq, hab, mul_comm] using h4
  rw [← hm, ← hq]
  rcases hab.eq_or_lt with rfl | hlt
  · have : m = 0 := by rw [hm]; simp
    rw [this]; simp
  · have h5 := h3 (m / (b - a))
    have hpos : 0 < b - a := sub_pos.2 hlt
    have e : q - 2 * (m / (b - a)) * m + (m / (b - a)) ^ 2 * (b - a) = q - m ^ 2 / (b - a) := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hpos] at h5
    linarith

/-- **Short rays exist** (Theorem `thm:transfer`(2), the length-area argument). In logarithmic polar coordinates `x + iθ`, `x = log r`, the box
`(a, 0) × (θ₀, θ₀ - a)` is a square. If `∫∫ g² ≤ A` over the box, then `∫ g(x, θ) dx ≤ √A` for some `θ`. With `g = |Φ'(e^{x + iθ})| e^x` this is the length of
a ray, and `∫∫ g²` is the area of the image of the box. -/
theorem exists_short_ray {g : ℝ × ℝ → ℝ} {a θ₀ A : ℝ} (ha : a < 0) (hg : Measurable g)
    (hi : IntegrableOn (fun p => g p ^ 2) (Ioo a 0 ×ˢ Ioo θ₀ (θ₀ - a)))
    (hA : ∫ p in Ioo a 0 ×ˢ Ioo θ₀ (θ₀ - a), g p ^ 2 ≤ A) :
    ∃ θ ∈ Ioo θ₀ (θ₀ - a), IntegrableOn (fun x => g (x, θ)) (Ioo a 0) ∧ ∫ x in Ioo a 0, g (x, θ) ≤ √A := by
  have hi' : Integrable (fun p => g p ^ 2) ((volume.restrict (Ioo a 0)).prod (volume.restrict (Ioo θ₀ (θ₀ - a)))) := by
    rw [Measure.prod_restrict]; exact hi
  have h1 := hi'.prod_left_ae
  have h2 := hi'.integral_prod_right
  have h3 : ∫ θ in Ioo θ₀ (θ₀ - a), ∫ x in Ioo a 0, g (x, θ) ^ 2 ≤ A := by
    rw [← integral_prod_symm _ hi', Measure.prod_restrict]; exact hA
  have hμ : (volume.restrict (Ioo θ₀ (θ₀ - a))) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]; linarith
  -- the exceptional set
  have h4 : ∀ᵐ θ ∂(volume.restrict (Ioo θ₀ (θ₀ - a))), θ ∈ Ioo θ₀ (θ₀ - a) ∧ Integrable (fun x => g (x, θ) ^ 2) (volume.restrict (Ioo a 0)) :=
    (ae_restrict_mem measurableSet_Ioo).and h1
  obtain ⟨θ, hθ, h5⟩ := exists_notMem_null_le_average hμ h2 (ae_iff.1 h4)
  rw [mem_ofPred_eq, not_not] at hθ
  obtain ⟨h6, h7⟩ := sq_setIntegral_le ha.le (hg.comp measurable_prodMk_right) hθ.2
  refine ⟨θ, hθ.1, h6, ?_⟩
  have h8 : -a * ∫ x in Ioo a 0, g (x, θ) ^ 2 ≤ A := by
    rw [average_eq, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
      show θ₀ - a - θ₀ = -a by ring, ← div_eq_inv_mul, le_div_iff₀ (by linarith)] at h5
    linarith
  refine Real.le_sqrt_of_sq_le (h7.trans ?_)
  rw [zero_sub]; exact h8


/-! ## Level curves and Green's formula -/

/-- The level curves of `Φ` in logarithmic polar coordinates: `lev Φ x θ = Φ (e^{x + iθ})`. For `ρ = e^x < 1` the curve `lev Φ x` is `γ_ρ`, with the parameter
`θ ∈ ℝ / 2π`. -/
noncomputable def lev (Φ : ℂ → ℂ) (x θ : ℝ) : ℂ := Φ (Complex.exp (x + θ * Complex.I))

/-- The complex derivative of `Φ (e^{x + iθ})` with respect to `x + iθ`.  Its norm is the speed of the level curves in `θ` and of the rays in `x`. -/
noncomputable def lev' (Φ : ℂ → ℂ) (x θ : ℝ) : ℂ := deriv Φ (Complex.exp (x + θ * Complex.I)) * Complex.exp (x + θ * Complex.I)

/-- `∫ λ` over the arc `γ_ρ[s, t]`, where `ρ = e^x` and `λ = (x dy - y dx) / 2`. -/
noncomputable def arcAct (Φ : ℂ → ℂ) (x s t : ℝ) : ℝ := ∫ θ in s..t, ((starRingEnd ℂ) (lev Φ x θ) * (Complex.I * lev' Φ x θ)).im / 2

/-- `∫ λ` over the image of the ray from `e^{a + iθ}` to `e^{b + iθ}`. -/
noncomputable def rayAct (Φ : ℂ → ℂ) (θ a b : ℝ) : ℝ := ∫ x in a..b, ((starRingEnd ℂ) (lev Φ x θ) * lev' Φ x θ).im / 2

theorem exp_mem_ball {w : ℂ} (h : w.re < 0) : Complex.exp w ∈ Metric.ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 h

variable {Φ : ℂ → ℂ}

/-- `lev'` is the derivative of `lev`. -/
theorem hasDerivAt_exp_comp (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) {w : ℂ} (h : w.re < 0) :
    HasDerivAt (fun w => Φ (Complex.exp w)) (deriv Φ (Complex.exp w) * Complex.exp w) w :=
  ((hΦ.differentiableAt (Metric.isOpen_ball.mem_nhds (exp_mem_ball h))).hasDerivAt).comp w (Complex.hasDerivAt_exp w)

theorem exists_second_deriv (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) : ∃ k : ℂ → ℂ, ∀ w : ℂ, w.re < 0 →
    HasDerivAt (fun w => deriv Φ (Complex.exp w) * Complex.exp w) (k w) w :=
  ⟨fun w => deriv (fun w => deriv Φ (Complex.exp w) * Complex.exp w) w, fun w h => by
    have h1 := (hΦ.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds (exp_mem_ball h))
    exact ((h1.comp w Complex.differentiableAt_exp).mul Complex.differentiableAt_exp).hasDerivAt⟩

theorem re_line (x θ : ℝ) : ((x:ℂ) + θ * Complex.I).re = x := by simp

theorem continuous_lev (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) : ContinuousOn (fun p : ℝ × ℝ => lev Φ p.1 p.2) (Iio 0 ×ˢ univ) := by
  have h : ContinuousOn (fun w => Φ (Complex.exp w)) {w | w.re < 0} := fun w hw => (hasDerivAt_exp_comp hΦ hw).continuousAt.continuousWithinAt
  exact h.comp (f := fun p : ℝ × ℝ => (p.1:ℂ) + p.2 * Complex.I) (by fun_prop) fun p hp => by
    rw [mem_ofPred_eq, re_line]; exact hp.1

theorem continuous_lev' (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) : ContinuousOn (fun p : ℝ × ℝ => lev' Φ p.1 p.2) (Iio 0 ×ˢ univ) := by
  obtain ⟨k, hk⟩ := exists_second_deriv hΦ
  have h : ContinuousOn (fun w => deriv Φ (Complex.exp w) * Complex.exp w) {w | w.re < 0} := fun w hw => (hk w hw).continuousAt.continuousWithinAt
  exact h.comp (f := fun p : ℝ × ℝ => (p.1:ℂ) + p.2 * Complex.I) (by fun_prop) fun p hp => by
    rw [mem_ofPred_eq, re_line]; exact hp.1

/-- **Green's formula on a polar rectangle.** The difference of the actions of the arcs `γ_ρ'[s, t]` and `γ_ρ[s, t]`, `ρ = e^a`, `ρ' = e^b < 1`, is the area of
the image of the rectangle between them (counted with multiplicity) plus the actions of the two rays. The order of `a`, `b` and of `s`, `t` does not matter. -/
theorem green_polar (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) {a b : ℝ} (ha : a < 0) (hb : b < 0) (s t : ℝ) :
    arcAct Φ b s t - arcAct Φ a s t = (∫ x in a..b, ∫ θ in s..t, ‖lev' Φ x θ‖ ^ 2) + rayAct Φ t a b - rayAct Φ s a b := by
  obtain ⟨k, hk⟩ := exists_second_deriv hΦ
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, H = fun w => Φ (Complex.exp w) := ⟨_, rfl⟩
  obtain ⟨H', hH'⟩ : ∃ H' : ℂ → ℂ, H' = fun w => deriv Φ (Complex.exp w) * Complex.exp w := ⟨_, rfl⟩
  have d1 : ∀ w : ℂ, w.re < 0 → HasDerivAt H (H' w) w := fun w hw => by rw [hH, hH']; exact hasDerivAt_exp_comp hΦ hw
  have d2 : ∀ w : ℂ, w.re < 0 → HasDerivAt H' (k w) w := fun w hw => by rw [hH']; exact hk w hw
  -- the real derivative of `conj H * H'`
  obtain ⟨D, hD⟩ : ∃ D : ℂ → ℂ →L[ℝ] ℂ, ∀ w : ℂ, w.re < 0 → HasFDerivAt (fun w => (starRingEnd ℂ) (H w) * H' w) (D w) w ∧
      ∀ v, D w v = (starRingEnd ℂ) (H w) * (k w * v) + H' w * (starRingEnd ℂ) (H' w * v) := by
    refine ⟨fun w => fderiv ℝ (fun w => (starRingEnd ℂ) (H w) * H' w) w, fun w hw => ?_⟩
    have e1 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := H w)).comp w ((d1 w hw).hasFDerivAt.restrictScalars ℝ)
    have e2 := e1.mul ((d2 w hw).hasFDerivAt.restrictScalars ℝ)
    refine ⟨e2.differentiableAt.hasFDerivAt, fun v => ?_⟩
    refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) e2.fderiv).trans ?_
    simp [mul_comm]
  have hval : ∀ w : ℂ, w.re < 0 → Complex.I • D w 1 - D w Complex.I = 2 * Complex.I * ((‖H' w‖ ^ 2 : ℝ) : ℂ) := fun w hw => by
    rw [(hD w hw).2, (hD w hw).2, smul_eq_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_one, mul_one, map_mul, Complex.conj_I]
    ring
  have hneg : ∀ x ∈ uIcc a b, x < 0 := fun x hx => hx.2.trans_lt (max_lt ha hb)
  have cH : ContinuousOn H {w | w.re < 0} := fun w hw => (d1 w hw).continuousAt.continuousWithinAt
  have cH' : ContinuousOn H' {w | w.re < 0} := fun w hw => (d2 w hw).continuousAt.continuousWithinAt
  have hsub : [[a, b]] ×ℂ [[s, t]] ⊆ {w | w.re < 0} := fun w hw => hneg _ hw.1
  have green := Complex.integral_boundary_rect_of_hasFDerivAt_real_off_countable (fun w => (starRingEnd ℂ) (H w) * H' w) D ⟨a, s⟩ ⟨b, t⟩ ∅
    countable_empty ((Complex.continuous_conj.comp_continuousOn (cH.mono hsub)).mul (cH'.mono hsub))
    (fun w hw => (hD w (hneg _ (Ioo_subset_Icc_self hw.1.1))).1) ?_
  · dsimp only at green
    -- the imaginary part
    have ir : ∀ θ : ℝ, IntervalIntegrable (fun x : ℝ => (starRingEnd ℂ) (H (x + θ * Complex.I)) * H' (x + θ * Complex.I)) volume a b := fun θ => by
      refine ContinuousOn.intervalIntegrable ?_
      have h1 : MapsTo (fun x : ℝ => (x:ℂ) + θ * Complex.I) [[a, b]] {w | w.re < 0} := fun x hx => by rw [mem_ofPred_eq, re_line]; exact hneg x hx
      exact (Complex.continuous_conj.comp_continuousOn (cH.comp (by fun_prop) h1)).mul (cH'.comp (by fun_prop) h1)
    have ia : ∀ x : ℝ, x < 0 → IntervalIntegrable (fun θ : ℝ => (starRingEnd ℂ) (H (x + θ * Complex.I)) * H' (x + θ * Complex.I)) volume s t := fun x hx => by
      refine Continuous.intervalIntegrable ?_ _ _
      have h1 : ∀ θ : ℝ, (x:ℂ) + θ * Complex.I ∈ {w : ℂ | w.re < 0} := fun θ => by rw [mem_ofPred_eq, re_line]; exact hx
      exact (Complex.continuous_conj.comp (cH.comp_continuous (by fun_prop) h1)).mul (cH'.comp_continuous (by fun_prop) h1)
    have er : ∀ θ, rayAct Φ θ a b = (∫ x in a..b, (starRingEnd ℂ) (H (x + θ * Complex.I)) * H' (x + θ * Complex.I)).im / 2 := fun θ => by
      have h1 := Complex.imCLM.intervalIntegral_comp_comm (ir θ)
      rw [Complex.imCLM_apply] at h1
      rw [← h1, ← intervalIntegral.integral_div, hH, hH']; rfl
    have ea : ∀ x : ℝ, x < 0 → arcAct Φ x s t = (Complex.I • ∫ θ in s..t, (starRingEnd ℂ) (H (x + θ * Complex.I)) * H' (x + θ * Complex.I)).im / 2 :=
        fun x hx => by
      have h1 := Complex.imCLM.intervalIntegral_comp_comm ((ia x hx).smul Complex.I)
      simp only [Pi.smul_apply] at h1
      rw [Complex.imCLM_apply, intervalIntegral.integral_smul] at h1
      rw [← h1, ← intervalIntegral.integral_div, hH, hH']
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [lev, lev', Complex.imCLM_apply, smul_eq_mul]
      congr 2; ring
    have ei : (∫ x in a..b, ∫ y in s..t, Complex.I • D (x + y * Complex.I) 1 - D (x + y * Complex.I) Complex.I) =
        2 * Complex.I * ((∫ x in a..b, ∫ θ in s..t, ‖lev' Φ x θ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [hval _ (by rw [re_line]; exact hneg x hx), hH']; rfl
    rw [ei] at green
    have h1 := congrArg Complex.im green
    have e2 : ∀ r : ℝ, (2 * Complex.I * (r:ℂ)).im = 2 * r := fun r => by simp
    rw [Complex.sub_im, Complex.add_im, Complex.sub_im, e2] at h1
    rw [er, er, ea b hb, ea a ha]
    linarith
  · have h1 : ContinuousOn (fun w => 2 * Complex.I * ((‖H' w‖ ^ 2 : ℝ) : ℂ)) ([[a, b]] ×ℂ [[s, t]]) :=
      continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ((cH'.mono hsub).norm.pow 2))
    exact (h1.congr fun w hw => hval w (hsub hw)).integrableOn_compact (isCompact_uIcc.reProdIm isCompact_uIcc)


/-! ## Finite area -/

theorem measurable_lev' (Φ : ℂ → ℂ) : Measurable (fun p : ℝ × ℝ => lev' Φ p.1 p.2) := by
  have h : Measurable fun p : ℝ × ℝ => Complex.exp (p.1 + p.2 * Complex.I) := by fun_prop
  exact ((measurable_deriv Φ).comp h).mul h

/-- The determinant of the multiplication with `c`, as a real linear map, is `|c|²`. -/
theorem det_smul_one (c : ℂ) : ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  have h := Action.cr_map (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) 1 Complex.I
  rw [ContinuousLinearMap.det, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Action.cr] at h
  exact h.symm

/-- For an injective `Φ` the area `∫ |Φ'|²` is the area of the image of the disc, and so it is finite if `Φ` is bounded. -/
theorem finite_area_of_injOn (hΦ : DiffContOnCl ℂ Φ (Metric.ball 0 1)) (hi : InjOn Φ (Metric.ball 0 1)) :
    IntegrableOn (fun z => ‖deriv Φ z‖ ^ 2) (Metric.ball 0 1) := by
  have h1 : ∀ z ∈ Metric.ball (0:ℂ) 1, HasFDerivWithinAt Φ ((ContinuousLinearMap.toSpanSingleton ℂ (deriv Φ z)).restrictScalars ℝ) (Metric.ball 0 1) z :=
      fun z hz =>
    ((hΦ.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have h2 := lintegral_abs_det_fderiv_eq_addHaar_image volume measurableSet_ball h1 hi
  refine ⟨((measurable_deriv Φ).norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => by positivity)]
  have h3 : IsCompact (Φ '' Metric.closedBall 0 1) := (isCompact_closedBall _ _).image_of_continuousOn (by
    have := hΦ.continuousOn; rwa [closure_ball _ one_ne_zero] at this)
  refine (lintegral_congr fun z => ?_).trans_lt (h2.trans_lt ((measure_mono (image_mono Metric.ball_subset_closedBall)).trans_lt h3.measure_lt_top))
  rw [det_smul_one, abs_of_nonneg (by positivity)]

/-- `exp` is injective on horizontal strips of height `2π`. -/
theorem exp_inj_of_im {z w : ℂ} (him : |z.im - w.im| < 2 * Real.pi) (h : Complex.exp z = Complex.exp w) : z = w := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 := congrArg Complex.im hn
  simp at h1
  have h4 : n = 0 := by
    by_contra hne
    have h5 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [h1, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at him
    nlinarith [Real.two_pi_pos]
  rw [hn, h4]; simp

/-- `∫∫ |Φ'(e^{x + iθ})|² e^{2x} dx dθ < ∞` over boxes `(-1, 0) × (-R, R)`, if `∫ |Φ'|² < ∞` over the unit disc. -/
theorem integrableOn_box (hA : IntegrableOn (fun z => ‖deriv Φ z‖ ^ 2) (Metric.ball 0 1)) (R : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => ‖lev' Φ p.1 p.2‖ ^ 2) (Ioo (-1) 0 ×ˢ Ioo (-R) R) := by
  -- a box of height one
  have box : ∀ α : ℝ, IntegrableOn (fun p : ℝ × ℝ => ‖lev' Φ p.1 p.2‖ ^ 2) (Ioo (-1) 0 ×ˢ Ioc α (α + 1)) := fun α => by
    have hB : MeasurableSet (Complex.measurableEquivRealProd ⁻¹' (Ioo (-1) 0 ×ˢ Ioc α (α + 1))) :=
      Complex.measurableEquivRealProd.measurable (measurableSet_Ioo.prod measurableSet_Ioc)
    have hm : ∀ w ∈ Complex.measurableEquivRealProd ⁻¹' (Ioo (-1:ℝ) 0 ×ˢ Ioc α (α + 1)), w.re < 0 ∧ α < w.im ∧ w.im ≤ α + 1 := fun w hw =>
      ⟨hw.1.2, hw.2.1, hw.2.2⟩
    have hinj : InjOn Complex.exp (Complex.measurableEquivRealProd ⁻¹' (Ioo (-1) 0 ×ˢ Ioc α (α + 1))) := fun z hz w hw h => by
      have h2 := hm z hz; have h3 := hm w hw
      exact exp_inj_of_im (abs_lt.2 ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩) h
    have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hB
      (fun w _ => ((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj fun z => ‖deriv Φ z‖ ^ 2).1
      (hA.mono_set (by rintro _ ⟨w, hw, rfl⟩; exact exp_mem_ball (hm w hw).1))
    refine (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage Complex.measurableEquivRealProd.measurableEmbedding).1
        (h1.congr_fun (fun w _ => ?_) hB)
    dsimp only
    rw [det_smul_one, abs_of_nonneg (by positivity), smul_eq_mul, ← mul_pow, ← norm_mul, mul_comm]
    simp [lev', Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  have boxes : ∀ n : ℕ, IntegrableOn (fun p : ℝ × ℝ => ‖lev' Φ p.1 p.2‖ ^ 2) (Ioo (-1) 0 ×ˢ Ioc (-R) (-R + n)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : Ioc (-R) (-R + (n + 1 : ℕ)) = Ioc (-R) (-R + n) ∪ Ioc (-R + n) (-R + n + 1) := by
        rw [Ioc_union_Ioc_eq_Ioc (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)]; push_cast; rw [add_assoc]
      rw [e, prod_union]
      exact ih.union (box _)
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * R)
  exact (boxes n).mono_set (prod_mono subset_rfl fun θ hθ => ⟨hθ.1, by linarith [hθ.2]⟩)


/-! ## Good parameters -/

/-- The parameters `θ` whose ray `{Φ (r e^{iθ}) : e^{-1} < r < 1}` has finite length.  (The paper has `r > 1/2`; the set is the same, see `good_of_ray`.) -/
def good (Φ : ℂ → ℂ) : Set ℝ := {θ | IntegrableOn (fun x => ‖lev' Φ x θ‖) (Ioo (-1) 0)}

/-- `F` is a primitive of the boundary curve `Φ (e^{iθ})`: on the good parameters its differences are the limits of the actions of the arcs of the level
curves. -/
def IsPrimitive (Φ : ℂ → ℂ) (F : ℝ → ℝ) : Prop :=
  ∀ s ∈ good Φ, ∀ t ∈ good Φ, Tendsto (fun x => arcAct Φ x s t) (𝓝[<] 0) (𝓝 (F t - F s))

/-- The length of the ray at the angle `θ` from `e^x` to the boundary. -/
noncomputable def rayLen (Φ : ℂ → ℂ) (x θ : ℝ) : ℝ := ∫ u in Ioo x 0, ‖lev' Φ u θ‖

/-- The area, with multiplicity, of the part of the collar over the angles in `(-R, R)`. -/
noncomputable def collar (Φ : ℂ → ℂ) (R x : ℝ) : ℝ := ∫ p in Ioo x 0 ×ˢ Ioo (-R) R, ‖lev' Φ p.1 p.2‖ ^ 2

theorem continuous_lev'_ray (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (θ : ℝ) : ContinuousOn (fun x => lev' Φ x θ) (Iio 0) :=
  (continuous_lev' hΦ).comp (f := fun x : ℝ => (x, θ)) (by fun_prop) fun x hx => ⟨hx, mem_univ _⟩

theorem continuous_lev_ray (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (θ : ℝ) : ContinuousOn (fun x => lev Φ x θ) (Iio 0) :=
  (continuous_lev hΦ).comp (f := fun x : ℝ => (x, θ)) (by fun_prop) fun x hx => ⟨hx, mem_univ _⟩

theorem continuous_lev'_arc (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) {x : ℝ} (hx : x < 0) : Continuous (fun θ => lev' Φ x θ) :=
  (continuous_lev' hΦ).comp_continuous (f := fun θ : ℝ => (x, θ)) (by fun_prop) fun _ => ⟨hx, mem_univ _⟩

theorem continuous_lev_arc (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) {x : ℝ} (hx : x < 0) : Continuous (fun θ => lev Φ x θ) :=
  (continuous_lev hΦ).comp_continuous (f := fun θ : ℝ => (x, θ)) (by fun_prop) fun _ => ⟨hx, mem_univ _⟩

/-- It does not matter where the ray starts. -/
theorem good_of_ray (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) {x θ : ℝ} (hx : x < 0) (h : IntegrableOn (fun u => ‖lev' Φ u θ‖) (Ioo x 0)) : θ ∈ good Φ := by
  have h0 : Icc (-1) x ⊆ Iio 0 := fun u hu => hu.2.trans_lt hx
  have h1 : IntegrableOn (fun u => ‖lev' Φ u θ‖) (Icc (-1) x) := ((continuous_lev'_ray hΦ θ).norm.mono h0).integrableOn_compact isCompact_Icc
  have h2 : Ioo (-1) 0 ⊆ Icc (-1) x ∪ Ioo x 0 := fun u hu => (le_or_gt u x).imp (fun h => ⟨hu.1.le, h⟩) fun h => ⟨h, hu.2⟩
  exact (h1.union h).mono_set h2

/-- Integrals over shrinking sets tend to zero. -/
theorem tendsto_rayLen {θ : ℝ} (h : θ ∈ good Φ) : Tendsto (fun x => rayLen Φ x θ) (𝓝[<] 0) (𝓝 0) := by
  have h1 := Integrable.tendsto_setIntegral_nhds_zero (l := 𝓝[<] (0:ℝ)) (s := fun x => Ioo x 0) h ?_
  · refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 0 by norm_num)] with x hx
    rw [rayLen, Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo_left hx.1.le)]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun x : ℝ => ENNReal.ofReal (0 - x)) ?_ (fun _ => bot_le)
      fun x => (Measure.restrict_apply_le _ _).trans_eq Real.volume_Ioo
    have h2 : Tendsto (fun x : ℝ => ENNReal.ofReal (0 - x)) (𝓝 0) (𝓝 (ENNReal.ofReal (0 - 0))) :=
      (ENNReal.continuous_ofReal.comp (show Continuous fun x : ℝ => 0 - x by fun_prop)).tendsto 0
    rw [sub_zero, ENNReal.ofReal_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds

theorem tendsto_collar (hA : IntegrableOn (fun z => ‖deriv Φ z‖ ^ 2) (Metric.ball 0 1)) (R : ℝ) : Tendsto (collar Φ R) (𝓝[<] 0) (𝓝 0) := by
  have h1 := Integrable.tendsto_setIntegral_nhds_zero (l := 𝓝[<] (0:ℝ)) (s := fun x => Ioo x 0 ×ˢ Ioo (-R) R) (integrableOn_box hA R) ?_
  · refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 0 by norm_num)] with x hx
    rw [collar, Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo), inter_eq_left.2 (prod_mono_left (Ioo_subset_Ioo_left hx.1.le))]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun x : ℝ => ENNReal.ofReal (0 - x) * ENNReal.ofReal (R - -R)) ?_
        (fun _ => bot_le)
      fun x => (Measure.restrict_apply_le _ _).trans_eq (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo])
    have h2 : Tendsto (fun x : ℝ => ENNReal.ofReal (0 - x)) (𝓝 0) (𝓝 (ENNReal.ofReal (0 - 0))) :=
      (ENNReal.continuous_ofReal.comp (show Continuous fun x : ℝ => 0 - x by fun_prop)).tendsto 0
    rw [sub_zero, ENNReal.ofReal_zero] at h2
    have h3 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (R - -R)) (h2.mono_left (nhdsWithin_le_nhds (s := Iio 0))) (Or.inr ENNReal.ofReal_ne_top)
    rwa [zero_mul] at h3

/-- **Almost every parameter is good** (stated before Corollary `cor:primitive`). -/
theorem volume_good (hA : IntegrableOn (fun z => ‖deriv Φ z‖ ^ 2) (Metric.ball 0 1)) : volume (good Φ)ᶜ = 0 := by
  have h1 : ∀ n : ℕ, volume ((good Φ)ᶜ ∩ Ioo (-(n:ℝ)) n) = 0 := fun n => by
    have h2 : Integrable (fun p : ℝ × ℝ => ‖lev' Φ p.1 p.2‖ ^ 2) ((volume.restrict (Ioo (-1) 0)).prod (volume.restrict (Ioo (-(n:ℝ)) n))) := by
      rw [Measure.prod_restrict]; exact integrableOn_box hA n
    have h3 := ae_iff.1 h2.prod_left_ae
    rw [Measure.restrict_apply' measurableSet_Ioo] at h3
    have h4 : (good Φ)ᶜ ∩ Ioo (-(n:ℝ)) n ⊆ {θ | ¬ Integrable (fun x => ‖lev' Φ x θ‖ ^ 2) (volume.restrict (Ioo (-1) 0))} ∩ Ioo (-(n:ℝ)) n := fun θ hθ =>
      ⟨fun h => hθ.1 (sq_setIntegral_le (g := fun x => ‖lev' Φ x θ‖) (by norm_num) ((measurable_lev' Φ).norm.comp measurable_prodMk_right) h).1, hθ.2⟩
    exact measure_mono_null h4 h3
  refine measure_mono_null (fun θ hθ => ?_) (measure_iUnion_null h1)
  obtain ⟨n, hn⟩ := exists_nat_gt |θ|
  exact mem_iUnion.2 ⟨n, hθ, abs_lt.1 hn⟩

theorem dense_good (hA : IntegrableOn (fun z => ‖deriv Φ z‖ ^ 2) (Metric.ball 0 1)) : Dense (good Φ) := by
  have h : ∀ᵐ θ : ℝ, θ ∈ good Φ := by rw [ae_iff]; exact volume_good hA
  exact Measure.dense_of_ae h

/-! ## The primitive of the boundary curve -/

theorem exists_bound (hΦ : DiffContOnCl ℂ Φ (Metric.ball 0 1)) : ∃ M, 0 ≤ M ∧ ∀ x < 0, ∀ θ, ‖lev Φ x θ‖ ≤ M := by
  have h1 := hΦ.continuousOn
  rw [closure_ball _ one_ne_zero] at h1
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn h1
  exact ⟨M, (norm_nonneg _).trans (hM 0 (by simp)), fun x hx θ => hM _ (Metric.ball_subset_closedBall (exp_mem_ball (by rw [re_line]; exact hx)))⟩

theorem abs_rayAct_le (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) {M : ℝ} (hM : ∀ x < 0, ∀ θ, ‖lev Φ x θ‖ ≤ M) {θ x b : ℝ} (hθ : θ ∈ good Φ) (hx : -1 ≤ x)
    (hxb : x ≤ b) (hb : b < 0) : |rayAct Φ θ x b| ≤ M / 2 * rayLen Φ x θ := by
  have hi : IntegrableOn (fun u => ‖lev' Φ u θ‖) (Ioo x 0) := IntegrableOn.mono_set hθ (Ioo_subset_Ioo_left hx)
  have hs : Ioc x b ⊆ Ioo x 0 := fun u hu => ⟨hu.1, hu.2.trans_lt hb⟩
  rw [rayAct, rayLen, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm hxb).trans ?_
  rw [intervalIntegral.integral_of_le hxb]
  refine (setIntegral_mono_on ?_ ((hi.mono_set hs).const_mul (M / 2)) measurableSet_Ioc fun u hu => ?_).trans
    (setIntegral_mono_set (hi.const_mul (M / 2)) ?_ (Eventually.of_forall hs))
  · refine (ContinuousOn.integrableOn_compact (K := Icc x b) isCompact_Icc ?_).mono_set Ioc_subset_Icc_self
    have hs' : Icc x b ⊆ Iio 0 := fun u hu => hu.2.trans_lt hb
    exact ((Complex.continuous_im.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn ((continuous_lev_ray hΦ θ).mono hs')).mul
      ((continuous_lev'_ray hΦ θ).mono hs'))).div_const 2).norm
  · rw [Real.norm_eq_abs, abs_div, abs_two]
    have h1 := Complex.abs_im_le_norm ((starRingEnd ℂ) (lev Φ u θ) * lev' Φ u θ)
    rw [norm_mul, Complex.norm_conj] at h1
    have h2 := mul_le_mul_of_nonneg_right (hM u (hs hu).2 θ) (norm_nonneg (lev' Φ u θ))
    linarith
  · refine Eventually.of_forall fun u => mul_nonneg ?_ (norm_nonneg _)
    exact div_nonneg ((norm_nonneg _).trans (hM (-1) (by norm_num) 0)) two_pos.le

theorem abs_area_le (hA : IntegrableOn (fun z => ‖deriv Φ z‖ ^ 2) (Metric.ball 0 1)) {R s t x b : ℝ} (hs : |s| < R) (ht : |t| < R) (hx : -1 ≤ x)
    (hxb : x ≤ b) (hb : b < 0) : |∫ u in x..b, ∫ θ in s..t, ‖lev' Φ u θ‖ ^ 2| ≤ collar Φ R x := by
  have hs := abs_lt.1 hs; have ht := abs_lt.1 ht
  have hsub : Ioc x b ×ˢ Ι s t ⊆ Ioo x 0 ×ˢ Ioo (-R) R := prod_mono (fun u hu => ⟨hu.1, hu.2.trans_lt hb⟩) fun θ hθ =>
    ⟨(lt_min hs.1 ht.1).trans hθ.1, hθ.2.trans_lt (max_lt hs.2 ht.2)⟩
  have hi : IntegrableOn (fun p : ℝ × ℝ => ‖lev' Φ p.1 p.2‖ ^ 2) (Ioo x 0 ×ˢ Ioo (-R) R) := (integrableOn_box hA R).mono_set
      (prod_mono_left (Ioo_subset_Ioo_left hx))
  rw [← Real.norm_eq_abs, collar]
  refine (intervalIntegral.norm_integral_le_integral_norm hxb).trans ?_
  rw [intervalIntegral.integral_of_le hxb]
  have hi2 : IntegrableOn (fun p : ℝ × ℝ => ‖lev' Φ p.1 p.2‖ ^ 2) (Ioc x b ×ˢ Ι s t) := hi.mono_set hsub
  refine le_trans ?_ (setIntegral_mono_set hi (Eventually.of_forall fun p => by positivity) (Eventually.of_forall hsub))
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hi3 : Integrable (fun p : ℝ × ℝ => ‖lev' Φ p.1 p.2‖ ^ 2) ((volume.restrict (Ioc x b)).prod (volume.restrict (Ι s t))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hi2
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi3.integral_prod_left (Eventually.of_forall fun u => ?_)
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans_eq (integral_congr_ae (Eventually.of_forall fun θ => ?_))
  exact Real.norm_of_nonneg (by positivity)

/-- The action of an arc of a level curve with good ends changes by at most `E(x)` from the level `x` to any higher level. -/
theorem abs_arcAct_sub_le (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hA : IntegrableOn (fun z => ‖deriv Φ z‖ ^ 2) (Metric.ball 0 1)) {M : ℝ}
    (hM : ∀ x < 0, ∀ θ, ‖lev Φ x θ‖ ≤ M) {R s t x b : ℝ} (hs : s ∈ good Φ) (ht : t ∈ good Φ) (hsR : |s| < R) (htR : |t| < R) (hx : -1 ≤ x) (hxb : x ≤ b)
        (hb : b < 0) :
    |arcAct Φ b s t - arcAct Φ x s t| ≤ collar Φ R x + M / 2 * (rayLen Φ x s + rayLen Φ x t) := by
  rw [green_polar hΦ (hxb.trans_lt hb) hb]
  have h1 := abs_le.1 (abs_area_le hA hsR htR hx hxb hb)
  have h2 := abs_le.1 (abs_rayAct_le hΦ hM hs hx hxb hb)
  have h3 := abs_le.1 (abs_rayAct_le hΦ hM ht hx hxb hb)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_error {M R s t : ℝ} (hA : IntegrableOn (fun z => ‖deriv Φ z‖ ^ 2) (Metric.ball 0 1)) (hs : s ∈ good Φ) (ht : t ∈ good Φ) :
    Tendsto (fun x => collar Φ R x + M / 2 * (rayLen Φ x s + rayLen Φ x t)) (𝓝[<] 0) (𝓝 0) := by
  have := (tendsto_collar hA R).add (((tendsto_rayLen hs).add (tendsto_rayLen ht)).const_mul (M / 2))
  simpa using this

theorem arcAct_add (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) {x : ℝ} (hx : x < 0) (r s t : ℝ) : arcAct Φ x r s + arcAct Φ x s t = arcAct Φ x r t := by
  have h : Continuous fun θ => ((starRingEnd ℂ) (lev Φ x θ) * (Complex.I * lev' Φ x θ)).im / 2 :=
    (Complex.continuous_im.comp ((Complex.continuous_conj.comp (continuous_lev_arc hΦ hx)).mul (continuous_const.mul (continuous_lev'_arc hΦ hx)))).div_const 2
  exact intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)

/-- **The primitive of a Jordan curve exists** (Corollary `cor:primitive`(1)). `Φ` is continuous on the closed unit disc and holomorphic inside, with finite
area `∫ |Φ'|²`. (It need not be injective.) Then there is a function `F` such that for all good `s`, `t` the actions of the arcs `γ_ρ[s, t]` tend to
`F t - F s` as `ρ → 1`. -/
theorem exists_isPrimitive (hΦ : DiffContOnCl ℂ Φ (Metric.ball 0 1)) (hA : IntegrableOn (fun z => ‖deriv Φ z‖ ^ 2) (Metric.ball 0 1)) : ∃ F, IsPrimitive Φ F :=
    by
  obtain ⟨M, hM0, hM⟩ := exists_bound hΦ
  have hd := hΦ.differentiableOn
  obtain ⟨s₀, hs₀⟩ := (dense_good hA).nonempty
  have hex : ∀ t, ∃ L, t ∈ good Φ → Tendsto (fun x => arcAct Φ x s₀ t) (𝓝[<] 0) (𝓝 L) := fun t => by
    by_cases ht : t ∈ good Φ
    · refine (exists_congr fun L => ⟨fun h _ => h, fun h => h ht⟩).1 (cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩))
      have hs1 : |s₀| < |s₀| + |t| + 1 := by linarith [abs_nonneg t]
      have ht1 : |t| < |s₀| + |t| + 1 := by linarith [abs_nonneg s₀]
      obtain ⟨x, hx1, hx2⟩ := (((tendsto_error (M := M) (R := |s₀| + |t| + 1) hA hs₀ ht).eventually_lt_const (show 0 < ε / 2 by linarith)).and
        (Ioo_mem_nhdsLT (show (-1:ℝ) < 0 by norm_num))).exists
      refine ⟨(fun x => arcAct Φ x s₀ t) '' Ioo x 0, image_mem_map (Ioo_mem_nhdsLT hx2.2), ?_⟩
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      have h1 := abs_le.1 ((abs_arcAct_sub_le hd hA hM hs₀ ht hs1 ht1 hx2.1.le hy.1.le hy.2).trans hx1.le)
      have h2 := abs_le.1 ((abs_arcAct_sub_le hd hA hM hs₀ ht hs1 ht1 hx2.1.le hz.1.le hz.2).trans_lt hx1).le
      have h3 := (abs_arcAct_sub_le hd hA hM hs₀ ht hs1 ht1 hx2.1.le hy.1.le hy.2).trans_lt hx1
      have h4 := (abs_arcAct_sub_le hd hA hM hs₀ ht hs1 ht1 hx2.1.le hz.1.le hz.2).trans_lt hx1
      have h3 := abs_lt.1 h3; have h4 := abs_lt.1 h4
      rw [Real.dist_eq]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose F hF using hex
  refine ⟨F, fun s hs t ht => ((hF t ht).sub (hF s hs)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [← arcAct_add hd hx s₀ s t]; ring

/-- The rate of convergence: `|(F t - F s) - ∫_{γ_ρ[s,t]} λ|` is at most the area of the collar plus `max |γ| / 2` times the lengths of the two rays. -/
theorem IsPrimitive.abs_sub_le {F : ℝ → ℝ} (hF : IsPrimitive Φ F) (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1))
    (hA : IntegrableOn (fun z => ‖deriv Φ z‖ ^ 2) (Metric.ball 0 1)) {M : ℝ}
    (hM : ∀ x < 0, ∀ θ, ‖lev Φ x θ‖ ≤ M) {R s t x : ℝ} (hs : s ∈ good Φ) (ht : t ∈ good Φ) (hsR : |s| < R) (htR : |t| < R) (hx : -1 ≤ x) (hx0 : x < 0) :
    |F t - F s - arcAct Φ x s t| ≤ collar Φ R x + M / 2 * (rayLen Φ x s + rayLen Φ x t) := by
  refine le_of_tendsto ((hF s hs t ht).sub_const _).abs ?_
  filter_upwards [Ioo_mem_nhdsLT hx0] with b hb using abs_arcAct_sub_le hΦ hA hM hs ht hsR htR hx hb.1.le hb.2

/-- By Cauchy's estimate the arcs of `γ_ρ` of angle at most `log (1/ρ)` are uniformly short. -/
theorem small_arc (hΦ : DiffContOnCl ℂ Φ (Metric.ball 0 1)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in 𝓝[<] (0:ℝ), ∀ θ, ‖lev' Φ x θ‖ * -x ≤ ε := by
  have hc := hΦ.continuousOn
  rw [closure_ball _ one_ne_zero] at hc
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous hc) ε hε
  have h2 : Tendsto (fun x : ℝ => 1 - Real.exp x) (𝓝[<] 0) (𝓝 0) := by
    have := (show Continuous fun x : ℝ => 1 - Real.exp x by fun_prop).tendsto 0
    rw [Real.exp_zero, sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h2.eventually_lt_const hδ, self_mem_nhdsWithin] with x h3 (hx : x < 0) θ
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (x + θ * Complex.I) := ⟨_, rfl⟩
  have hzn : ‖z‖ = Real.exp x := by rw [hz, Complex.norm_exp, re_line]
  have hR : 0 < 1 - Real.exp x := sub_pos.2 (Real.exp_lt_one_iff.2 hx)
  have hsub : Metric.closedBall z (1 - Real.exp x) ⊆ Metric.closedBall 0 1 := Metric.closedBall_subset_closedBall' (by rw [dist_zero_right, hzn]; linarith)
  have hsub' : Metric.ball z (1 - Real.exp x) ⊆ Metric.ball 0 1 := Metric.ball_subset_ball' (by rw [dist_zero_right, hzn]; linarith)
  have h4 : ‖deriv (fun w => Φ w - Φ z) z‖ ≤ ε / (1 - Real.exp x) :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR ((hΦ.mono hsub').sub_const (Φ z)) fun w hw => by
      have h5 := h1 w (hsub (Metric.sphere_subset_closedBall hw)) z (hsub (Metric.mem_closedBall_self hR.le)) (by rw [Metric.mem_sphere.1 hw]; exact h3)
      rw [dist_eq_norm] at h5; exact h5.le
  rw [deriv_sub_const, le_div_iff₀ hR] at h4
  have h6 : Real.exp x * -x ≤ 1 - Real.exp x := by
    have h7 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h7; linarith
  rw [lev', ← hz, norm_mul, hzn, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h6 (norm_nonneg _)).trans h4

/-- **Uniform approximation** (Corollary `cor:primitive`(2), first claim). Let `s` be good. If `ρ = e^x` is close to `1`, then every `t ∈ [-R, R]` has a good
`t'` with `|t' - t| ≤ log (1/ρ)` such that `∫_{γ_ρ[s,t]} λ` differs from `F t' - F s` by at most `ε`. -/
theorem IsPrimitive.approx {F : ℝ → ℝ} (hF : IsPrimitive Φ F) (hΦ : DiffContOnCl ℂ Φ (Metric.ball 0 1))
    (hA : IntegrableOn (fun z => ‖deriv Φ z‖ ^ 2) (Metric.ball 0 1))
    {s : ℝ} (hs : s ∈ good Φ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝[<] (0:ℝ), ∀ t, |t| ≤ R → ∃ t' ∈ good Φ, |t' - t| ≤ -x ∧ |arcAct Φ x s t - (F t' - F s)| ≤ ε := by
  obtain ⟨M, hM0, hM⟩ := exists_bound hΦ
  have hd := hΦ.differentiableOn
  obtain ⟨R', hR'⟩ : ∃ R', R' = |s| + |R| + 2 := ⟨_, rfl⟩
  have hsR : |s| < R' := by rw [hR']; linarith [abs_nonneg R]
  have h1 : Tendsto (fun x => collar Φ R' x + M / 2 * (rayLen Φ x s + √(collar Φ R' x))) (𝓝[<] 0) (𝓝 0) := by
    have h2 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_collar hA R')
    rw [Real.sqrt_zero] at h2
    simpa using (tendsto_collar hA R').add (((tendsto_rayLen hs).add h2).const_mul (M / 2))
  filter_upwards [h1.eventually_le_const (show 0 < ε / 2 by linarith), small_arc hΦ (show 0 < ε / (M + 1) by positivity),
    Ioo_mem_nhdsLT (show (-1:ℝ) < 0 by norm_num)] with x h2 h3 hx t ht
  have ht := abs_le.1 (ht.trans (le_abs_self R))
  have hbox : Ioo x 0 ×ˢ Ioo t (t - x) ⊆ Ioo x 0 ×ˢ Ioo (-R') R' := prod_mono subset_rfl fun θ hθ =>
    ⟨by linarith [hθ.1, abs_nonneg s], by linarith [hθ.2, hx.1, abs_nonneg s]⟩
  have hi : IntegrableOn (fun p : ℝ × ℝ => ‖lev' Φ p.1 p.2‖ ^ 2) (Ioo x 0 ×ˢ Ioo (-R') R') := (integrableOn_box hA R').mono_set
      (prod_mono_left (Ioo_subset_Ioo_left hx.1.le))
  -- a short ray close to `t`
  obtain ⟨t', ht', h4, h5⟩ := exists_short_ray (g := fun p => ‖lev' Φ p.1 p.2‖) (θ₀ := t) (A := collar Φ R' x) hx.2 (measurable_lev' Φ).norm (hi.mono_set hbox)
    (setIntegral_mono_set hi (Eventually.of_forall fun p => by positivity) (Eventually.of_forall hbox))
  have hg : t' ∈ good Φ := good_of_ray hd hx.2 h4
  have h6 := hF.abs_sub_le hd hA hM hs hg hsR (R := R') (abs_lt.2 ⟨by linarith [ht'.1, abs_nonneg s], by linarith [ht'.2, hx.1, abs_nonneg s]⟩) hx.1.le hx.2
  -- the arc between `t` and `t'`
  have h7 : |arcAct Φ x t t'| ≤ ε / 2 := by
    have h8 : ∀ θ ∈ Ι t t', ‖((starRingEnd ℂ) (lev Φ x θ) * (Complex.I * lev' Φ x θ)).im / 2‖ ≤ M * (ε / (M + 1) / -x) / 2 := fun θ _ => by
      rw [Real.norm_eq_abs, abs_div, abs_two]
      refine div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans ?_) two_pos.le
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_I, one_mul]
      exact mul_le_mul (hM x hx.2 θ) ((le_div_iff₀ (neg_pos.2 hx.2)).2 (h3 θ)) (norm_nonneg _) hM0
    have h9 := intervalIntegral.norm_integral_le_of_norm_le_const h8
    rw [Real.norm_eq_abs] at h9
    have hx' : 0 < -x := neg_pos.2 hx.2
    refine h9.trans ((mul_le_mul_of_nonneg_left (show |t' - t| ≤ -x from ?_) (by positivity)).trans ?_)
    · rw [abs_of_pos (sub_pos.2 ht'.1)]; linarith [ht'.2]
    · have e : M * (ε / (M + 1) / -x) / 2 * -x = M / (M + 1) * (ε / 2) := by
        have : x ≠ 0 := hx.2.ne
        field_simp
      rw [e]
      exact mul_le_of_le_one_left (by linarith) ((div_le_one (by linarith)).2 (by linarith))
  refine ⟨t', hg, by rw [abs_of_pos (sub_pos.2 ht'.1)]; linarith [ht'.2], ?_⟩
  have h10 := arcAct_add hd hx.2 s t t'
  have h11 : collar Φ R' x + M / 2 * (rayLen Φ x s + rayLen Φ x t') ≤ ε / 2 :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h5 _) (by positivity)) _) h2
  have h6 := abs_le.1 (h6.trans h11); have h7 := abs_le.1 h7
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## Example: the unit circle -/

/-- **Example: `Φ = id`.**  All parameters are good, `∫_{γ_ρ[s,t]} λ = ρ² (t - s) / 2`, and `F t = t / 2` is a primitive. -/
theorem primitive_id : DiffContOnCl ℂ id (Metric.ball (0:ℂ) 1) ∧ IntegrableOn (fun z => ‖deriv id z‖ ^ 2) (Metric.ball (0:ℂ) 1) ∧ good id = univ ∧
    (∀ x s t, arcAct id x s t = Real.exp (2 * x) * ((t - s) / 2)) ∧ IsPrimitive id fun t => t / 2 := by
  have h1 : ∀ x θ, lev' id x θ = Complex.exp (x + θ * Complex.I) := fun x θ => by rw [lev', deriv_id, one_mul]
  have h2 : ∀ x s t, arcAct id x s t = Real.exp (2 * x) * ((t - s) / 2) := fun x s t => by
    have h3 : ∀ θ : ℝ, ((starRingEnd ℂ) (lev id x θ) * (Complex.I * lev' id x θ)).im / 2 = Real.exp (2 * x) / 2 := fun θ => by
      have e : (starRingEnd ℂ) (lev id x θ) * (Complex.I * lev' id x θ) = Complex.I * ((‖Complex.exp (x + θ * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
        rw [h1, lev, id, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
      rw [e, Complex.I_mul_im, Complex.ofReal_re, Complex.norm_exp, re_line, ← Real.exp_natCast_mul]; norm_num
    rw [arcAct]; simp_rw [h3]
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  refine ⟨differentiable_id.diffContOnCl, ?_, ?_, h2, fun s _ t _ => ?_⟩
  · simp only [deriv_id, norm_one, one_pow]
    exact integrableOn_const (by finiteness)
  · refine eq_univ_of_forall fun θ => ?_
    have h4 : (fun x => ‖lev' id x θ‖) = Real.exp := by ext x; rw [h1, Complex.norm_exp, re_line]
    rw [good, mem_ofPred_eq, h4]
    exact (Real.continuous_exp.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · simp_rw [h2]
    have h5 := ((show Continuous fun x : ℝ => Real.exp (2 * x) * ((t - s) / 2) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
    rw [mul_zero, Real.exp_zero, one_mul] at h5
    convert h5 using 2; ring


/-- **Short rays of a conformal map** (Theorem `thm:transfer`(2), first claim). Let `Φ` be injective and holomorphic in the unit disc, with image of finite
area, and `e^{-2π} ≤ ρ = e^x < 1`. Every open interval of length `log (1/ρ)` contains a `θ` whose ray from `γ_ρ` to the boundary has length at most
`ω(ρ) = |Φ({ρ < |z| < 1})|^{1/2}`. -/
theorem exists_short_ray_conformal (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hi : InjOn Φ (Metric.ball 0 1)) (hfin : volume (Φ '' Metric.ball 0 1) ≠ ⊤)
    {x : ℝ} (hx : x < 0)
    (hx' : -(2 * Real.pi) ≤ x) (θ₀ : ℝ) :
    ∃ θ ∈ Ioo θ₀ (θ₀ - x), IntegrableOn (fun u => ‖lev' Φ u θ‖) (Ioo x 0) ∧ rayLen Φ x θ ≤ √(volume.real (Φ '' {z | Real.exp x < ‖z‖ ∧ ‖z‖ < 1})) := by
  obtain ⟨B, hB⟩ : ∃ B, B = Complex.measurableEquivRealProd ⁻¹' (Ioo x 0 ×ˢ Ioo θ₀ (θ₀ - x)) := ⟨_, rfl⟩
  have mB : MeasurableSet B := hB ▸ Complex.measurableEquivRealProd.measurable (measurableSet_Ioo.prod measurableSet_Ioo)
  have hm : ∀ w ∈ B, x < w.re ∧ w.re < 0 ∧ θ₀ < w.im ∧ w.im < θ₀ - x := fun w hw => by
    rw [hB] at hw; exact ⟨hw.1.1, hw.1.2, hw.2.1, hw.2.2⟩
  have inj : InjOn (fun w => Φ (Complex.exp w)) B := fun z hz w hw h => by
    have h1 := hm z hz; have h2 := hm w hw
    exact exp_inj_of_im (abs_lt.2 ⟨by linarith, by linarith⟩) (hi (exp_mem_ball h1.2.1) (exp_mem_ball h2.2.1) h)
  have area := lintegral_abs_det_fderiv_eq_addHaar_image volume mB
    (fun w hw => ((hasDerivAt_exp_comp hΦ (hm w hw).2.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) inj
  simp only [det_smul_one, abs_of_nonneg (sq_nonneg ‖_‖)] at area
  have hsub : (fun w => Φ (Complex.exp w)) '' B ⊆ Φ '' {z | Real.exp x < ‖z‖ ∧ ‖z‖ < 1} := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨Complex.exp w, ?_, rfl⟩
    rw [mem_ofPred_eq, Complex.norm_exp]
    exact ⟨Real.exp_lt_exp.2 (hm w hw).1, Real.exp_lt_one_iff.2 (hm w hw).2.1⟩
  have hsub' : Φ '' {z | Real.exp x < ‖z‖ ∧ ‖z‖ < 1} ⊆ Φ '' Metric.ball 0 1 := image_mono fun z hz => mem_ball_zero_iff.2 hz.2
  have hfin' : volume (Φ '' {z | Real.exp x < ‖z‖ ∧ ‖z‖ < 1}) ≠ ⊤ := ((measure_mono hsub').trans_lt hfin.lt_top).ne
  have mH : Measurable fun w => deriv Φ (Complex.exp w) * Complex.exp w :=
    ((measurable_deriv Φ).comp Complex.measurable_exp).mul Complex.measurable_exp
  have i1 : IntegrableOn (fun w => ‖deriv Φ (Complex.exp w) * Complex.exp w‖ ^ 2) B := by
    refine ⟨(mH.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w => by positivity), area]
    exact (measure_mono hsub).trans_lt hfin'.lt_top
  have i2 : ∫ w in B, ‖deriv Φ (Complex.exp w) * Complex.exp w‖ ^ 2 ≤ volume.real (Φ '' {z | Real.exp x < ‖z‖ ∧ ‖z‖ < 1}) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => by positivity) (mH.norm.pow_const 2).aestronglyMeasurable, area]
    exact ENNReal.toReal_mono hfin' (measure_mono hsub)
  -- real coordinates
  have e : ∀ w, ‖deriv Φ (Complex.exp w) * Complex.exp w‖ ^ 2 = (fun p : ℝ × ℝ => ‖lev' Φ p.1 p.2‖ ^ 2) (Complex.measurableEquivRealProd w) := fun w => by
    simp [lev', Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  simp_rw [e] at i1 i2
  rw [hB] at i1 i2
  have i3 := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => ‖lev' Φ p.1 p.2‖ ^ 2) (Ioo x 0 ×ˢ Ioo θ₀ (θ₀ - x))
  exact exists_short_ray hx (measurable_lev' Φ).norm
    ((Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage Complex.measurableEquivRealProd.measurableEmbedding).1 i1) (i3.ge.trans i2)

/-- Example: the rays of the disc itself, `Φ = id`, have the length `1 - ρ`, and `1 - ρ ≤ ω(ρ) = (π (1 - ρ²))^{1/2}`. -/
example : rayLen id (-1) 0 = 1 - Real.exp (-1) ∧ ∃ θ ∈ Ioo (0:ℝ) (0 - -1), rayLen id (-1) θ ≤ √(volume.real (id '' {z : ℂ | Real.exp (-1) < ‖z‖ ∧ ‖z‖ < 1})) :=
    by
  constructor
  · have h4 : ∀ u, ‖lev' id u 0‖ = Real.exp u := fun u => by rw [lev', deriv_id, one_mul, Complex.norm_exp, re_line]
    rw [rayLen]; simp_rw [h4]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => Real.hasDerivAt_exp u) (Real.continuous_exp.intervalIntegrable _ _), Real.exp_zero]
  · obtain ⟨θ, h1, -, h2⟩ := exists_short_ray_conformal (Φ := id) (x := -1) differentiable_id.differentiableOn (injOn_id _)
        (by rw [image_id]; exact measure_ball_lt_top.ne) (by norm_num)
      (by linarith [Real.two_le_pi]) 0
    exact ⟨θ, h1, h2⟩

/-! ## One turn -/

theorem exp_turn (x θ : ℝ) : Complex.exp (x + (θ + 2 * Real.pi : ℝ) * Complex.I) = Complex.exp (x + θ * Complex.I) := by
  have e : (x:ℂ) + (θ + 2 * Real.pi : ℝ) * Complex.I = x + θ * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
  rw [e, Complex.exp_periodic]

theorem lev_turn (Φ : ℂ → ℂ) (x θ : ℝ) : lev Φ x (θ + 2 * Real.pi) = lev Φ x θ := by rw [lev, exp_turn, lev]

theorem lev'_turn (Φ : ℂ → ℂ) (x θ : ℝ) : lev' Φ x (θ + 2 * Real.pi) = lev' Φ x θ := by rw [lev', exp_turn, lev']

theorem good_turn {θ : ℝ} (h : θ ∈ good Φ) : θ + 2 * Real.pi ∈ good Φ := by
  rw [good, mem_ofPred_eq]; simp_rw [lev'_turn]; exact h

/-- The exponential map from the rectangle `(a, b] × (0, 2π]` onto the annulus `e^a < |z| ≤ e^b`. -/
theorem exp_image_rect (a b : ℝ) : Complex.exp '' (Complex.measurableEquivRealProd ⁻¹' (Ioc a b ×ˢ Ioc 0 (2 * Real.pi))) =
    {z | Real.exp a < ‖z‖ ∧ ‖z‖ ≤ Real.exp b} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ofPred_eq, Complex.norm_exp]
    exact ⟨Real.exp_lt_exp.2 hw.1.1, Real.exp_le_exp.2 hw.1.2⟩
  · rintro ⟨h1, h2⟩
    have hz : 0 < ‖z‖ := (Real.exp_pos a).trans h1
    have h3 : a < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hz).2 h1
    have h4 : Real.log ‖z‖ ≤ b := (Real.log_le_iff_le_exp hz).2 h2
    have h5 := Complex.neg_pi_lt_arg z; have h6 := Complex.arg_le_pi z
    rcases lt_or_ge 0 (Complex.arg z) with h | h
    · refine ⟨Complex.log z, ⟨?_, ?_⟩, Complex.exp_log (norm_pos_iff.1 hz)⟩
      · rw [Complex.measurableEquivRealProd_apply, Complex.log_re]; exact ⟨h3, h4⟩
      · rw [Complex.measurableEquivRealProd_apply, Complex.log_im]; exact ⟨h, by linarith⟩
    · refine ⟨Complex.log z + 2 * Real.pi * Complex.I, ⟨?_, ?_⟩, by rw [Complex.exp_periodic, Complex.exp_log (norm_pos_iff.1 hz)]⟩
      · rw [Complex.measurableEquivRealProd_apply]
        simpa [Complex.log_re] using And.intro h3 h4
      · rw [Complex.measurableEquivRealProd_apply]
        simp only [Complex.add_im, Complex.log_im]
        have : (2 * (Real.pi:ℂ) * Complex.I).im = 2 * Real.pi := by simp
        rw [this]; exact ⟨by linarith, by linarith⟩

/-- The action of the closed level curve grows by the area of the image of the annulus. -/
theorem arcAct_annulus (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    arcAct Φ b 0 (2 * Real.pi) - arcAct Φ a 0 (2 * Real.pi) = ∫ z in {z : ℂ | Real.exp a < ‖z‖ ∧ ‖z‖ ≤ Real.exp b}, ‖deriv Φ z‖ ^ 2 := by
  have h0 : rayAct Φ (2 * Real.pi) a b = rayAct Φ 0 a b := by
    rw [rayAct, rayAct]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have e1 := lev_turn Φ x 0; have e2 := lev'_turn Φ x 0
    rw [zero_add] at e1 e2
    rw [e1, e2]
  rw [green_polar hΦ (hab.trans_lt hb) hb, h0, add_sub_cancel_right]
  have hB : MeasurableSet (Complex.measurableEquivRealProd ⁻¹' (Ioc a b ×ˢ Ioc 0 (2 * Real.pi))) :=
    Complex.measurableEquivRealProd.measurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have inj : InjOn Complex.exp (Complex.measurableEquivRealProd ⁻¹' (Ioc a b ×ˢ Ioc 0 (2 * Real.pi))) := fun z hz w hw h => by
    have h1 : 0 < z.im ∧ z.im ≤ 2 * Real.pi := hz.2
    have h2 : 0 < w.im ∧ w.im ≤ 2 * Real.pi := hw.2
    exact exp_inj_of_im (abs_lt.2 ⟨by linarith, by linarith⟩) h
  rw [← exp_image_rect, integral_image_eq_integral_abs_det_fderiv_smul volume hB
    (fun w _ => ((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) inj]
  have e : ∀ w, |((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp w)).restrictScalars ℝ).det| • ‖deriv Φ (Complex.exp w)‖ ^ 2 =
      (fun p : ℝ × ℝ => ‖lev' Φ p.1 p.2‖ ^ 2) (Complex.measurableEquivRealProd w) := fun w => by
    rw [det_smul_one, abs_of_nonneg (by positivity), smul_eq_mul, ← mul_pow, ← norm_mul, mul_comm]
    simp [lev', Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  have i3 := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => ‖lev' Φ p.1 p.2‖ ^ 2) (Ioc a b ×ˢ Ioc 0 (2 * Real.pi))
  refine Eq.trans ?_ (i3.symm.trans (setIntegral_congr_fun hB fun w _ => (e w).symm))
  have hc : ContinuousOn (fun p : ℝ × ℝ => ‖lev' Φ p.1 p.2‖ ^ 2) (Icc a b ×ˢ Icc 0 (2 * Real.pi)) :=
    ((continuous_lev' hΦ).mono (prod_mono (show Icc a b ⊆ Iio 0 from fun u hu => hu.2.trans_lt hb) (subset_univ _))).norm.pow 2
  have hi := (hc.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi, intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  exact intervalIntegral.integral_of_le (by positivity)

/-- `∫_{γ_ρ} λ → 0` as `ρ → 0`. -/
theorem tendsto_arcAct_atBot (hΦ : DiffContOnCl ℂ Φ (Metric.ball 0 1)) : Tendsto (fun a => arcAct Φ a 0 (2 * Real.pi)) atBot (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound hΦ
  have hcd := (hΦ.differentiableOn.deriv Metric.isOpen_ball).continuousOn
  have hr : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) (Real.exp (-1))).exists_bound_of_continuousOn (hcd.mono (Metric.closedBall_subset_ball hr))
  have h1 : Tendsto (fun a => M * (C * Real.exp a) / 2 * |2 * Real.pi - 0|) atBot (𝓝 (M * (C * 0) / 2 * |2 * Real.pi - 0|)) :=
    (((Real.tendsto_exp_atBot.const_mul C).const_mul M).div_const 2).mul_const _
  rw [mul_zero, mul_zero, zero_div, zero_mul] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_le_atBot (-1)] with a ha
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
  rw [Real.norm_eq_abs, abs_div, abs_two]
  refine div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans ?_) two_pos.le
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_I, one_mul]
  refine mul_le_mul (hM a (by linarith) θ) ?_ (norm_nonneg _) hM0
  rw [lev', norm_mul, Complex.norm_exp, re_line]
  refine mul_le_mul_of_nonneg_right (hC _ ?_) (Real.exp_pos a).le
  rw [mem_closedBall_zero_iff, Complex.norm_exp, re_line]; exact Real.exp_le_exp.2 ha

/-- **One turn** (Corollary `cor:primitive`(1)): `F (t + 2π) = F t + ∫ |Φ'|²`. For an injective `Φ` the integral is the area of the domain
(`integral_eq_area`). -/
theorem IsPrimitive.turn {F : ℝ → ℝ} (hF : IsPrimitive Φ F) (hΦ : DiffContOnCl ℂ Φ (Metric.ball 0 1))
    (hA : IntegrableOn (fun z => ‖deriv Φ z‖ ^ 2) (Metric.ball 0 1)) {t : ℝ} (ht : t ∈ good Φ) :
    F (t + 2 * Real.pi) = F t + ∫ z in Metric.ball (0:ℂ) 1, ‖deriv Φ z‖ ^ 2 := by
  have h1 : ∀ x < 0, arcAct Φ x t (t + 2 * Real.pi) = arcAct Φ x 0 (2 * Real.pi) := fun x hx => by
    have e1 : arcAct Φ x (0 + 2 * Real.pi) (t + 2 * Real.pi) = arcAct Φ x 0 t := by
      rw [arcAct, ← intervalIntegral.integral_comp_add_right, arcAct]; simp_rw [lev_turn, lev'_turn]
    have e2 := arcAct_add hΦ.differentiableOn hx 0 t (t + 2 * Real.pi)
    have e3 := arcAct_add hΦ.differentiableOn hx 0 (2 * Real.pi) (t + 2 * Real.pi)
    rw [zero_add] at e1; linarith
  have h2 : Tendsto (fun x => arcAct Φ x 0 (2 * Real.pi)) (𝓝[<] 0) (𝓝 (F (t + 2 * Real.pi) - F t)) := by
    refine (hF t ht _ (good_turn ht)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using h1 x hx
  -- annuli that exhaust the disc without its centre
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Set ℂ, S = fun n : ℕ => {z : ℂ | Real.exp (-((n:ℝ) + 1)) < ‖z‖ ∧ ‖z‖ ≤ Real.exp (-(1 / ((n:ℝ) + 1)))} := ⟨_, rfl⟩
  have hle : ∀ n : ℕ, -((n:ℝ) + 1) ≤ -(1 / ((n:ℝ) + 1)) := fun n => by
    have : (0:ℝ) ≤ n := n.cast_nonneg
    rw [neg_le_neg_iff, div_le_iff₀ (by linarith)]; nlinarith
  have hneg : ∀ n : ℕ, -(1 / ((n:ℝ) + 1)) < 0 := fun n => neg_lt_zero.2 (by positivity)
  have h3 : ∀ n : ℕ, arcAct Φ (-(1 / ((n:ℝ) + 1))) 0 (2 * Real.pi) - arcAct Φ (-((n:ℝ) + 1)) 0 (2 * Real.pi) = ∫ z in S n, ‖deriv Φ z‖ ^ 2 := fun n => by
    rw [hS]; exact arcAct_annulus hΦ.differentiableOn (hle n) (hneg n)
  have mS : ∀ n, MeasurableSet (S n) := fun n => by
    rw [hS]; exact (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have monoS : Monotone S := fun m n hmn z hz => by
    rw [hS] at hz ⊢
    have h4 : (m:ℝ) ≤ n := Nat.cast_le.2 hmn
    have h5 := one_div_le_one_div_of_le (show (0:ℝ) < (m:ℝ) + 1 by positivity) (show (m:ℝ) + 1 ≤ (n:ℝ) + 1 by linarith)
    exact ⟨(Real.exp_le_exp.2 (by linarith)).trans_lt hz.1, hz.2.trans (Real.exp_le_exp.2 (by linarith))⟩
  have uS : ⋃ n, S n = Metric.ball (0:ℂ) 1 \ {0} := by
    ext z
    rw [mem_iUnion, Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff]
    constructor
    · rintro ⟨n, hn⟩
      rw [hS] at hn
      exact ⟨hn.2.trans_lt (Real.exp_lt_one_iff.2 (hneg n)), norm_pos_iff.1 ((Real.exp_pos _).trans hn.1)⟩
    · rintro ⟨hz1, hz0⟩
      have hz : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hl := Real.log_neg hz hz1
      obtain ⟨n, hn⟩ := exists_nat_gt (max (-Real.log ‖z‖) (1 / -Real.log ‖z‖))
      have h4 := (le_max_left _ _).trans_lt hn; have h5 := (le_max_right _ _).trans_lt hn
      refine ⟨n, ?_⟩
      rw [hS]
      refine ⟨(Real.lt_log_iff_exp_lt hz).1 (by linarith), (Real.log_le_iff_le_exp hz).1 ?_⟩
      rw [div_lt_iff₀ (neg_pos.2 hl)] at h5
      rw [le_neg, div_le_iff₀ (by positivity)]; nlinarith
  have h4 := tendsto_setIntegral_of_monotone mS monoS (f := fun z => ‖deriv Φ z‖ ^ 2) (μ := volume) (by rw [uS]; exact hA.mono_set sdiff_subset)
  have h5 : ∫ z in Metric.ball (0:ℂ) 1 \ {0}, ‖deriv Φ z‖ ^ 2 = ∫ z in Metric.ball (0:ℂ) 1, ‖deriv Φ z‖ ^ 2 := setIntegral_congr_set
      (sdiff_null_ae_eq_self (measure_singleton _))
  rw [uS, h5] at h4
  have hx0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h6 : Tendsto (fun n : ℕ => -(1 / ((n:ℝ) + 1))) atTop (𝓝[<] 0) := tendsto_nhdsWithin_iff.2 ⟨by simpa using hx0.neg, Eventually.of_forall hneg⟩
  have h7 : Tendsto (fun n : ℕ => -((n:ℝ) + 1)) atTop atBot := tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h8 := (h2.comp h6).sub ((tendsto_arcAct_atBot hΦ).comp h7)
  have h9 := tendsto_nhds_unique (h8.congr h3) h4
  linarith

/-- For an injective `Φ` the integral of `|Φ'|²` over the disc is the area of the image. -/
theorem integral_eq_area (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hi : InjOn Φ (Metric.ball 0 1)) :
    ∫ z in Metric.ball (0:ℂ) 1, ‖deriv Φ z‖ ^ 2 = volume.real (Φ '' Metric.ball 0 1) := by
  have h := lintegral_abs_det_fderiv_eq_addHaar_image volume measurableSet_ball
    (fun z hz => ((hΦ.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hi
  simp only [det_smul_one, abs_of_nonneg (sq_nonneg ‖_‖)] at h
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => by positivity) ((measurable_deriv Φ).norm.pow_const 2).aestronglyMeasurable, h,
      Measure.real]

/-- `green_polar` for `Φ = id`: the area of a sector of an annulus. -/
example {a b : ℝ} (ha : a < 0) (hb : b < 0) (s t : ℝ) : ∫ x in a..b, ∫ θ in s..t, ‖lev' id x θ‖ ^ 2 = (Real.exp (2 * b) - Real.exp (2 * a)) * ((t - s) / 2) :=
    by
  have h1 : ∀ θ, rayAct id θ a b = 0 := fun θ => by
    have h2 : ∀ x : ℝ, ((starRingEnd ℂ) (lev id x θ) * lev' id x θ).im / 2 = 0 := fun x => by
      rw [lev, lev', deriv_id, one_mul, id, mul_comm, Complex.mul_conj, Complex.ofReal_im, zero_div]
    rw [rayAct]; simp_rw [h2]; exact intervalIntegral.integral_zero
  have h3 := green_polar (Φ := id) differentiable_id.differentiableOn ha hb s t
  rw [h1, h1, primitive_id.2.2.2.1, primitive_id.2.2.2.1] at h3
  linarith

/-- `IsPrimitive.turn` and `integral_eq_area` for `Φ = id`: the area of the unit disc is `π`. -/
example : volume.real (id '' Metric.ball (0:ℂ) 1) = Real.pi := by
  have h1 := primitive_id.2.2.2.2.turn primitive_id.1 primitive_id.2.1 (t := 0) (by rw [primitive_id.2.2.1]; exact mem_univ 0)
  rw [integral_eq_area differentiable_id.differentiableOn (injOn_id _)] at h1
  linarith

/-! ## The jump of the approximations is the oscillation of the limit -/

/-- `osc_F(t₀) = lim_{δ → 0} sup {|F t - F s| : s, t ∈ G, |s - t₀|, |t - t₀| < δ}`, with values in `[0, ∞]`. -/
noncomputable def osc (F : ℝ → ℝ) (G : Set ℝ) (t₀ : ℝ) : ℝ≥0∞ :=
  ⨅ δ : ℝ, ⨅ _ : 0 < δ, Metric.ediam (F '' (G ∩ Metric.ball t₀ δ))

/-- `osc_F(t₀) < b`, written out (see `osc_lt_iff`). -/
def OscLt (F : ℝ → ℝ) (G : Set ℝ) (t₀ b : ℝ) : Prop :=
  ∃ j < b, ∃ δ > 0, ∀ s ∈ G, ∀ t ∈ G, |s - t₀| < δ → |t - t₀| < δ → |F t - F s| ≤ j

theorem osc_lt_iff {F : ℝ → ℝ} {G : Set ℝ} {t₀ b : ℝ} (h₀ : t₀ ∈ closure G) : osc F G t₀ < ENNReal.ofReal b ↔ OscLt F G t₀ b := by
  constructor
  · intro h
    obtain ⟨δ, h⟩ := iInf_lt_iff.1 h
    obtain ⟨hδ, h⟩ := iInf_lt_iff.1 h
    refine ⟨(Metric.ediam (F '' (G ∩ Metric.ball t₀ δ))).toReal, ENNReal.toReal_lt_of_lt_ofReal h, δ, hδ, fun s hs t ht hs' ht' => ?_⟩
    have h3 := Metric.edist_le_ediam_of_mem (mem_image_of_mem F (show t ∈ G ∩ Metric.ball t₀ δ from ⟨ht, Metric.mem_ball.2 ht'⟩))
      (mem_image_of_mem F (show s ∈ G ∩ Metric.ball t₀ δ from ⟨hs, Metric.mem_ball.2 hs'⟩))
    rw [edist_dist, Real.dist_eq] at h3
    exact (ENNReal.ofReal_le_iff_le_toReal (h.trans_le le_top).ne).1 h3
  · rintro ⟨j, hj, δ, hδ, h⟩
    have hj0 : 0 ≤ j := by
      obtain ⟨s, hs, hs'⟩ := Metric.mem_closure_iff.1 h₀ δ hδ
      rw [dist_comm, Real.dist_eq] at hs'
      simpa using h s hs s hs hs' hs'
    refine (iInf₂_le δ hδ).trans_lt (lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff (hj0.trans_lt hj)).2 hj))
    refine Metric.ediam_le ?_
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩ _ ⟨s, ⟨hs, hs'⟩, rfl⟩
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h s hs t ht (Metric.mem_ball.1 hs') (Metric.mem_ball.1 ht'))

/-- **The jump is the oscillation** (Corollary `cor:primitive`(2), last claim), for the written-out bounds. `h1`: the differences of the functions `U n`
converge on `G` to those of `F`. `h2`: on bounded sets every point of the graph of `U n`, moved by a constant `c n`, is close to a point of the graph of `F`
over `G`. -/
theorem jumpLt_iff_oscLt {U : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {G : Set ℝ}
    (h1 : ∀ s ∈ G, ∀ t ∈ G, Tendsto (fun n => U n t - U n s) atTop (𝓝 (F t - F s)))
    (h2 : ∃ c : ℕ → ℝ, ∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, |t| ≤ R → ∃ t' ∈ G, |t' - t| ≤ ε ∧ |U n t - F t' - c n| ≤ ε)
    (t₀ b : ℝ) : JumpLt U t₀ b ↔ OscLt F G t₀ b := by
  constructor
  · rintro ⟨j, hj, δ, hδ, h⟩
    refine ⟨j, hj, δ, hδ, fun s hs t ht hs' ht' => le_of_tendsto (h1 s hs t ht).abs ?_⟩
    filter_upwards [h] with n hn using hn s t hs' ht'
  · rintro ⟨j, hj, δ, hδ, h⟩
    obtain ⟨c, h2⟩ := h2
    obtain ⟨ε, hε⟩ : ∃ ε, ε = min (δ / 2) ((b - j) / 4) := ⟨_, rfl⟩
    have hε0 : 0 < ε := hε ▸ lt_min (by linarith) (by linarith)
    have hε1 : ε ≤ δ / 2 := hε ▸ min_le_left _ _
    have hε2 : ε ≤ (b - j) / 4 := hε ▸ min_le_right _ _
    refine ⟨j + 2 * ε, by linarith, δ / 2, by linarith, ?_⟩
    filter_upwards [h2 (|t₀| + δ) (by positivity) ε hε0] with n hn s t hs ht
    have near : ∀ x, |x - t₀| < δ / 2 → |x| ≤ |t₀| + δ := fun x hx => by
      have := abs_add_le (x - t₀) t₀; rw [sub_add_cancel] at this; linarith
    obtain ⟨s', hs', h3, h4⟩ := hn s (near s hs)
    obtain ⟨t', ht', h5, h6⟩ := hn t (near t ht)
    have h7 := h s' hs' t' ht' (by have := abs_add_le (s' - s) (s - t₀); rw [sub_add_sub_cancel] at this; linarith)
      (by have := abs_add_le (t' - t) (t - t₀); rw [sub_add_sub_cancel] at this; linarith)
    have h4 := abs_le.1 h4; have h6 := abs_le.1 h6; have h7 := abs_le.1 h7
    exact abs_le.2 ⟨by linarith [h4.1, h4.2, h6.1, h6.2, h7.1], by linarith [h4.1, h4.2, h6.1, h6.2, h7.2]⟩

/-- **The jump is the oscillation**: `J(t₀) = osc_F(t₀)`, as elements of `[0, ∞]` (Corollary `cor:primitive`(2), last claim). -/
theorem jump_eq_osc {U : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {G : Set ℝ} (hG : Dense G)
    (h1 : ∀ s ∈ G, ∀ t ∈ G, Tendsto (fun n => U n t - U n s) atTop (𝓝 (F t - F s)))
    (h2 : ∃ c : ℕ → ℝ, ∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, |t| ≤ R → ∃ t' ∈ G, |t' - t| ≤ ε ∧ |U n t - F t' - c n| ≤ ε)
    (t₀ : ℝ) : jump U t₀ = osc F G t₀ := by
  have key : ∀ b : ℝ, jump U t₀ < ENNReal.ofReal b ↔ osc F G t₀ < ENNReal.ofReal b := fun b => by
    rw [jump_lt_iff, osc_lt_iff (hG t₀), jumpLt_iff_oscLt h1 h2]
  have le : ∀ x y : ℝ≥0∞, (∀ b : ℝ, y < ENNReal.ofReal b → x < ENNReal.ofReal b) → x ≤ y := fun x y h => by
    refine le_of_forall_gt fun c hc => ?_
    obtain ⟨r, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    rw [← ENNReal.ofReal_coe_nnreal] at h3 h4
    exact (h _ h3).trans h4
  exact le_antisymm (le _ _ fun b => (key b).2) (le _ _ fun b => (key b).1)

/-- Multiplication of the approximations by factors that tend to `1` does not change the condition `J(t₀) < b`. -/
theorem jumpLt_scale {U : ℕ → ℝ → ℝ} {k : ℕ → ℝ} (hk : Tendsto k atTop (𝓝 1)) {t₀ b : ℝ} (h : JumpLt U t₀ b) :
    JumpLt (fun n t => k n * U n t) t₀ b := by
  obtain ⟨j, hj, δ, hδ, h⟩ := h
  have hlim : Tendsto (fun n => |k n| * j) atTop (𝓝 (|1| * j)) := hk.abs.mul_const j
  rw [abs_one, one_mul] at hlim
  refine ⟨(j + b) / 2, by linarith, δ, hδ, ?_⟩
  filter_upwards [h, hlim.eventually_le_const (show j < (j + b) / 2 by linarith)] with n h1 h2 s t hs ht
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (h1 s t hs ht) (abs_nonneg _)).trans h2

/-- **Example for `jumpLt_iff_oscLt` with a positive jump.** The continuous functions `U n t = sin (1 / (|t| + 1 / (n + 1)))` and `F t = sin (1 / |t|)`,
`G = ℝ ∖ {0}`, satisfy both hypotheses (with `c = 0`), and `J(0) = osc_F(0) = 2`. -/
theorem sine_jump : ∃ (U : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (G : Set ℝ), Dense G ∧ (∀ n, Continuous (U n)) ∧ (∀ t ∈ G, Tendsto (fun n => U n t) atTop (𝓝 (F t))) ∧
    (∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, |t| ≤ R → ∃ t' ∈ G, |t' - t| ≤ ε ∧ |U n t - F t'| ≤ ε) ∧ jump U 0 = osc F G 0 ∧ osc F G 0 = ENNReal.ofReal 2 := by
  have hx0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hpos : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 1) := fun n => by positivity
  have hG : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
  have h1 : ∀ t ∈ ({0}ᶜ : Set ℝ), Tendsto (fun n : ℕ => Real.sin (1 / (|t| + 1 / ((n:ℝ) + 1)))) atTop (𝓝 (Real.sin (1 / |t|))) := fun t ht => by
    have h2 : Tendsto (fun n : ℕ => |t| + 1 / ((n:ℝ) + 1)) atTop (𝓝 |t|) := by simpa using hx0.const_add |t|
    exact (Real.continuous_sin.tendsto _).comp (tendsto_const_nhds.div h2 (abs_ne_zero.2 ht))
  have h2 : ∀ R > 0, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ R → ∃ t' ∈ ({0}ᶜ : Set ℝ), |t' - t| ≤ ε ∧
      |Real.sin (1 / (|t| + 1 / ((n:ℝ) + 1))) - Real.sin (1 / |t'|)| ≤ ε := fun R _ ε hε => by
    filter_upwards [hx0.eventually_lt_const hε] with n hn t _
    have hp := hpos n
    rcases le_or_gt 0 t with h | h
    · refine ⟨t + 1 / ((n:ℝ) + 1), ne_of_gt (by linarith), by rw [add_sub_cancel_left, abs_of_pos hp]; exact hn.le, ?_⟩
      rw [abs_of_nonneg h, abs_of_pos (show 0 < t + 1 / ((n:ℝ) + 1) by linarith), sub_self, abs_zero]; exact hε.le
    · refine ⟨t - 1 / ((n:ℝ) + 1), ne_of_lt (show t - 1 / ((n:ℝ) + 1) < 0 by linarith), by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hp]; exact hn.le, ?_⟩
      rw [abs_of_neg h, abs_of_neg (show t - 1 / ((n:ℝ) + 1) < 0 by linarith), neg_sub, neg_add_eq_sub, sub_self, abs_zero]; exact hε.le
  refine ⟨fun n t => Real.sin (1 / (|t| + 1 / ((n:ℝ) + 1))), fun t => Real.sin (1 / |t|), {0}ᶜ, hG, fun n => ?_, h1, h2,
    jump_eq_osc hG (fun s hs t ht => (h1 t ht).sub (h1 s hs)) ⟨fun _ => 0, by simpa using h2⟩ 0, le_antisymm ?_ ?_⟩
  · have h3 : ∀ t : ℝ, |t| + 1 / ((n:ℝ) + 1) ≠ 0 := fun t => by have := hpos n; positivity
    exact Real.continuous_sin.comp (continuous_const.div (continuous_abs.add continuous_const) h3)
  · refine (iInf₂_le 1 one_pos).trans (Metric.ediam_le ?_)
    rintro _ ⟨t, -, rfl⟩ _ ⟨s, -, rfl⟩
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [Real.sin_le_one (1 / |t|), Real.neg_one_le_sin (1 / |t|), Real.sin_le_one (1 / |s|), Real.neg_one_le_sin (1 / |s|)]
  · refine le_iInf₂ fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hπ := Real.two_le_pi
    have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
    -- the points `1 / x` with `x = π / 2 + 2 π n` and `x = - π / 2 + 2 π (n + 1)`
    have mem : ∀ x : ℝ, 0 < x → (n:ℝ) ≤ x → 1 / x ∈ ({0}ᶜ : Set ℝ) ∩ Metric.ball 0 δ := fun x hx hxn => by
      refine ⟨ne_of_gt (show 0 < 1 / x by positivity), ?_⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_iff₀ hx]
      rw [div_lt_iff₀ hδ] at hn
      nlinarith
    have val : ∀ x : ℝ, 0 < x → Real.sin (1 / |1 / x|) = Real.sin x := fun x hx => by rw [abs_of_pos (by positivity), one_div_one_div]
    have p1 : 0 < Real.pi / 2 + n * (2 * Real.pi) := by positivity
    have p2 : 0 < -(Real.pi / 2) + (n + 1 : ℕ) * (2 * Real.pi) := by push_cast; nlinarith
    have m1 := mem_image_of_mem (fun t => Real.sin (1 / |t|)) (mem _ p1 (by nlinarith))
    have m2 := mem_image_of_mem (fun t => Real.sin (1 / |t|)) (mem _ p2 (by push_cast; nlinarith))
    refine le_trans (le_of_eq ?_) (Metric.edist_le_ediam_of_mem m1 m2)
    rw [edist_dist, Real.dist_eq, val _ p1, val _ p2, Real.sin_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    norm_num

/-! ## Continuous extension and uniform convergence -/

/-- **The primitive extends continuously if and only if the approximations converge locally uniformly, if and only if there is no oscillation** (the elementary
part of Corollary `cor:primitive`(4)). `h1`, `h2` as in `jumpLt_iff_oscLt`, for any filter and with the constants `0`. -/
theorem extends_tfae {ι : Type*} {l : Filter ι} [l.NeBot] {U : ι → ℝ → ℝ} {F : ℝ → ℝ} {G : Set ℝ} (hG : Dense G) (hU : ∀ᶠ n in l, Continuous (U n))
    (h1 : ∀ t ∈ G, Tendsto (fun n => U n t) l (𝓝 (F t)))
    (h2 : ∀ R > 0, ∀ ε > 0, ∀ᶠ n in l, ∀ t, |t| ≤ R → ∃ t' ∈ G, |t' - t| ≤ ε ∧ |U n t - F t'| ≤ ε) :
    List.TFAE [∃ g : ℝ → ℝ, Continuous g ∧ EqOn g F G, ∃ g : ℝ → ℝ, TendstoLocallyUniformly U g l, ∀ t₀, osc F G t₀ = 0, ∀ t₀, ∀ b > 0, OscLt F G t₀ b] := by
  tfae_have 1 → 2 := by
    rintro ⟨g, hg, hgF⟩
    refine ⟨g, Metric.tendstoLocallyUniformly_iff.2 fun ε hε x => ?_⟩
    obtain ⟨δ, hδ, h3⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := x)) (ε / 3) (by linarith)
    refine ⟨Metric.ball x (δ / 2), Metric.ball_mem_nhds x (by linarith), ?_⟩
    filter_upwards [h2 (|x| + δ) (by positivity) (min (ε / 4) (δ / 3)) (lt_min (by linarith) (by linarith))] with n hn y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    obtain ⟨t', ht', h4, h5⟩ := hn y (by have := abs_add_le (y - x) x; rw [sub_add_cancel] at this; linarith)
    have h6 := h3 (x := y) (by rw [Real.dist_eq]; linarith)
    have h7 := h3 (x := t') (by
      rw [Real.dist_eq]; have := abs_add_le (t' - y) (y - x); rw [sub_add_sub_cancel] at this
      linarith [h4.trans (min_le_right _ _)])
    rw [Real.dist_eq] at h6 h7 ⊢
    rw [← hgF ht'] at h5
    have h5 := abs_le.1 (h5.trans (min_le_left _ _)); have h6 := abs_lt.1 h6; have h7 := abs_lt.1 h7
    exact abs_lt.2 ⟨by linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2], by linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]⟩
  tfae_have 2 → 1 := by
    rintro ⟨g, hg⟩
    exact ⟨g, hg.continuous hU.frequently, fun t ht => tendsto_nhds_unique (hg.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)) (h1 t ht)⟩
  tfae_have 1 → 4 := by
    rintro ⟨g, hg, hgF⟩ t₀ b hb
    obtain ⟨δ, hδ, h3⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := t₀)) (b / 4) (by linarith)
    refine ⟨b / 2, by linarith, δ, hδ, fun s hs t ht hs' ht' => ?_⟩
    have h6 := h3 (x := s) (by rwa [Real.dist_eq]); have h7 := h3 (x := t) (by rwa [Real.dist_eq])
    rw [Real.dist_eq, hgF hs] at h6; rw [Real.dist_eq, hgF ht] at h7
    have h6 := abs_lt.1 h6; have h7 := abs_lt.1 h7
    exact abs_le.2 ⟨by linarith, by linarith⟩
  tfae_have 4 → 1 := by
    intro h
    have hex : ∀ x, ∃ y, Tendsto F (𝓝[G] x) (𝓝 y) := fun x => by
      have : (𝓝[G] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hG x)
      refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
      obtain ⟨j, hj, δ, hδ, h3⟩ := h x ε hε
      refine ⟨F '' (G ∩ Metric.ball x δ), image_mem_map (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ))), ?_⟩
      rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩ _ ⟨s, ⟨hs, hs'⟩, rfl⟩
      rw [Real.dist_eq]
      exact (h3 s hs t ht (Metric.mem_ball.1 hs') (Metric.mem_ball.1 ht')).trans_lt hj
    refine ⟨extendFrom G F, continuous_extendFrom hG hex, fun t ht => ?_⟩
    obtain ⟨y, hy⟩ := hex t
    rw [extendFrom_eq (hG t) hy]
    exact (tendsto_nhds_unique (tendsto_pure_nhds F t) (hy.mono_left (pure_le_nhdsWithin ht))).symm
  tfae_have 3 ↔ 4 := by
    refine forall_congr' fun t₀ => ⟨fun h b hb => (osc_lt_iff (hG t₀)).1 (h ▸ ENNReal.ofReal_pos.2 hb), fun h => ?_⟩
    refine le_antisymm (le_of_forall_gt fun c hc => ?_) bot_le
    obtain ⟨r, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    rw [← ENNReal.ofReal_coe_nnreal] at h3 h4
    exact ((osc_lt_iff (hG t₀)).2 (h _ (ENNReal.ofReal_pos.1 h3))).trans h4
  tfae_finish

/-! ## The jump of the conformal approximations, and squares -/

section Conformal

variable (hΦ : DiffContOnCl ℂ Φ (Metric.ball 0 1)) (hA : IntegrableOn (fun z => ‖deriv Φ z‖ ^ 2) (Metric.ball 0 1)) {F : ℝ → ℝ} (hF : IsPrimitive Φ F)

include hΦ hA hF

/-- The two hypotheses of `jumpLt_iff_oscLt` hold for every sequence of level curves `γ_ρ`, `ρ = e^{x n} → 1`, and their primitives from the parameter `0`. -/
theorem IsPrimitive.sequence {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[<] 0)) :
    (∀ s ∈ good Φ, ∀ t ∈ good Φ, Tendsto (fun n => arcAct Φ (x n) 0 t - arcAct Φ (x n) 0 s) atTop (𝓝 (F t - F s))) ∧
    ∃ c : ℕ → ℝ, ∀ R > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, |t| ≤ R → ∃ t' ∈ good Φ, |t' - t| ≤ ε ∧ |arcAct Φ (x n) 0 t - F t' - c n| ≤ ε := by
  have hneg : ∀ᶠ n in atTop, x n < 0 := hx.eventually self_mem_nhdsWithin
  constructor
  · intro s hs t ht
    refine ((hF s hs t ht).comp hx).congr' ?_
    filter_upwards [hneg] with n hn
    rw [Function.comp, ← arcAct_add hΦ.differentiableOn hn 0 s t]; ring
  · obtain ⟨s, hs⟩ := (dense_good hA).nonempty
    refine ⟨fun n => arcAct Φ (x n) 0 s - F s, fun R _ ε hε => ?_⟩
    have h1 : ∀ᶠ y in 𝓝[<] (0:ℝ), -ε < y := (eventually_gt_nhds (show -ε < 0 by linarith)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hneg, hx.eventually (hF.approx hΦ hA hs R hε), hx.eventually h1] with n hn h2 h3 t ht
    obtain ⟨t', ht', h4, h5⟩ := h2 t ht
    refine ⟨t', ht', by linarith, ?_⟩
    rw [← arcAct_add hΦ.differentiableOn hn 0 s t]
    convert h5 using 2; ring

/-- **The jump of the conformal approximations is the oscillation of the primitive** (Corollary `cor:primitive`(2)): `J(t₀) = osc_F(t₀)` for every sequence
`ρ_n → 1`. -/
theorem IsPrimitive.jump_eq_osc {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[<] 0)) (t₀ : ℝ) :
    jump (fun n t => arcAct Φ (x n) 0 t) t₀ = osc F (good Φ) t₀ :=
  Primitive.jump_eq_osc (dense_good hA) (hF.sequence hΦ hA hx).1 (hF.sequence hΦ hA hx).2 t₀

omit hA hF in
theorem continuous_arcAct {x : ℝ} (hx : x < 0) (s : ℝ) : Continuous (arcAct Φ x s) := by
  have h : Continuous fun θ => ((starRingEnd ℂ) (lev Φ x θ) * (Complex.I * lev' Φ x θ)).im / 2 :=
    (Complex.continuous_im.comp ((Complex.continuous_conj.comp (continuous_lev_arc hΦ.differentiableOn hx)).mul
      (continuous_const.mul (continuous_lev'_arc hΦ.differentiableOn hx)))).div_const 2
  exact intervalIntegral.continuous_primitive (fun a b => h.intervalIntegrable a b) s

/-- **Continuous extension** (Corollary `cor:primitive`(4), without the part on Liouville regularity). Let `s` be good. Equivalent are: `F` extends
continuously from the good parameters to `ℝ`; the primitives `f_ρ(t) = ∫_{γ_ρ[s,t]} λ` converge locally uniformly as `ρ → 1`; `osc_F = 0` everywhere. -/
theorem IsPrimitive.extends_tfae {s : ℝ} (hs : s ∈ good Φ) :
    List.TFAE [∃ g : ℝ → ℝ, Continuous g ∧ EqOn g F (good Φ), ∃ g : ℝ → ℝ, TendstoLocallyUniformly (fun x => arcAct Φ x s) g (𝓝[<] 0),
      ∀ t₀, osc F (good Φ) t₀ = 0] := by
  have h := Primitive.extends_tfae (l := 𝓝[<] (0:ℝ)) (U := fun x => arcAct Φ x s) (F := fun t => F t - F s) (dense_good hA)
    (by filter_upwards [self_mem_nhdsWithin] with x hx using continuous_arcAct hΦ hx s) (fun t ht => hF s hs t ht) fun R _ ε hε => by
      have h1 : ∀ᶠ y in 𝓝[<] (0:ℝ), -ε < y := (eventually_gt_nhds (show -ε < 0 by linarith)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hF.approx hΦ hA hs R hε, h1] with x h2 h3 t ht
      obtain ⟨t', ht', h4, h5⟩ := h2 t ht
      exact ⟨t', ht', by linarith, h5⟩
  have e1 : (∃ g : ℝ → ℝ, Continuous g ∧ EqOn g F (good Φ)) ↔ ∃ g : ℝ → ℝ, Continuous g ∧ EqOn g (fun t => F t - F s) (good Φ) :=
    ⟨fun ⟨g, h1, h2⟩ => ⟨fun t => g t - F s, h1.sub continuous_const, fun t ht => by dsimp only; rw [h2 ht]⟩,
      fun ⟨g, h1, h2⟩ => ⟨fun t => g t + F s, h1.add continuous_const, fun t ht => by dsimp only; rw [h2 ht]; ring⟩⟩
  have e2 : ∀ t₀, osc (fun t => F t - F s) (good Φ) t₀ = osc F (good Φ) t₀ := fun t₀ => by
    refine iInf_congr fun δ => iInf_congr fun _ => ?_
    have : (fun t => F t - F s) '' (good Φ ∩ Metric.ball t₀ δ) = (fun y => y - F s) '' (F '' (good Φ ∩ Metric.ball t₀ δ)) := by rw [image_image]
    rw [this]
    exact Isometry.ediam_image (IsometryEquiv.subRight (F s)).isometry _
  simp only [e2] at h
  rw [e1]
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_finish

/-- The primitives of rescaled conformal approximations. If `f n ∘ circ` is the level curve `γ_ρ`, `ρ = e^{x n} < 1`, scaled by `k n`, then its primitive is
`(k n)² ∫_{γ_ρ[0,t]} λ`, and `osc_F(t₀) < b` implies `J(t₀) < b`. -/
theorem IsPrimitive.jumpLt {x k : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[<] 0)) (hk : Tendsto k atTop (𝓝 1)) {f : ℕ → ℂ → ℂ}
    (hfΦ : ∀ n t, f n (circ t) = k n * lev Φ (x n) t)
    {U : ℕ → ℝ → ℝ} (hU : ∀ n, IsPrim (f n ∘ circ) (U n)) {t₀ b : ℝ} (hosc : OscLt F (good Φ) t₀ b) : JumpLt U t₀ b := by
  obtain ⟨h1, h2⟩ := hF.sequence hΦ hA hx
  have hk2 : Tendsto (fun n => k n ^ 2) atTop (𝓝 1) := by simpa using hk.pow 2
  obtain ⟨j, hj, δ, hδ, h⟩ := jumpLt_scale hk2 ((jumpLt_iff_oscLt h1 h2 t₀ b).2 hosc)
  refine ⟨j, hj, δ, hδ, ?_⟩
  filter_upwards [h, hx.eventually self_mem_nhdsWithin] with n hn (hneg : x n < 0) s t hs ht
  -- the primitive is unique
  have key : ∀ t, U n t = k n ^ 2 * arcAct Φ (x n) 0 t := fun t => by
    have hd : ∀ t : ℝ, HasDerivAt (lev Φ (x n)) (Complex.I * lev' Φ (x n) t) t := fun t => by
      have e1 := hasDerivAt_exp_comp hΦ.differentiableOn (w := (x n : ℂ) + t * Complex.I) (by rw [re_line]; exact hneg)
      have e2 : HasDerivAt (fun t : ℝ => (x n : ℂ) + t * Complex.I) Complex.I t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (x n : ℂ)
      exact (e1.scomp t e2).congr_deriv (by rw [smul_eq_mul])
    have hf : f n ∘ circ = fun t => (k n : ℂ) * lev Φ (x n) t := funext (hfΦ n)
    have hc : Continuous fun θ => ((starRingEnd ℂ) (lev Φ (x n) θ) * (Complex.I * lev' Φ (x n) θ)).im / 2 :=
      (Complex.continuous_im.comp ((Complex.continuous_conj.comp (continuous_lev_arc hΦ.differentiableOn hneg)).mul
        (continuous_const.mul (continuous_lev'_arc hΦ.differentiableOn hneg)))).div_const 2
    have hdiff : ∀ t, HasDerivAt (fun t => U n t - k n ^ 2 * arcAct Φ (x n) 0 t) 0 t := fun t => by
      have e1 := (hU n).2 t
      rw [hf, ((hd t).const_mul (k n : ℂ)).deriv] at e1
      have e2 := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul (k n ^ 2)
      refine (e1.sub e2).congr_deriv ?_
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      rw [Complex.mul_im ((starRingEnd ℂ) _), Complex.conj_re, Complex.conj_im]
      ring
    have h3 := is_const_of_deriv_eq_zero (fun t => (hdiff t).differentiableAt) (fun t => (hdiff t).deriv) t 0
    have h4 : arcAct Φ (x n) 0 0 = 0 := intervalIntegral.integral_same
    rw [(hU n).1, h4, mul_zero, sub_zero] at h3
    linarith
  rw [key, key]; exact hn s t hs ht

omit hA hF in
/-- The limit of the approximations is the boundary curve. -/
theorem boundary_eq {φ : ℂ → ℂ} {x k : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[<] 0)) (hk : Tendsto k atTop (𝓝 1)) {f : ℕ → ℂ → ℂ}
    (hfΦ : ∀ n t, f n (circ t) = k n * lev Φ (x n) t)
    (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2)) : φ ∘ circ = Φ ∘ circ := by
  refine funext fun t => ?_
  have hmem : circ t ∈ Metric.closedBall (0:ℂ) 2 := by rw [mem_closedBall_zero_iff, norm_circ]; norm_num
  refine tendsto_nhds_unique (hlim.tendsto_at hmem) ?_
  simp_rw [hfΦ]
  have h1 := hΦ.continuousOn
  rw [closure_ball _ one_ne_zero] at h1
  have h2 : Tendsto (fun n => Complex.exp (x n + t * Complex.I)) atTop (𝓝[Metric.closedBall 0 1] (circ t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 := (show Continuous fun y : ℝ => Complex.exp (y + t * Complex.I) by fun_prop).tendsto 0
      rw [Complex.ofReal_zero, zero_add] at h3
      exact h3.comp (hx.mono_right nhdsWithin_le_nhds)
    · filter_upwards [hx.eventually self_mem_nhdsWithin] with n hn using Metric.ball_subset_closedBall (exp_mem_ball (by rw [re_line]; exact hn))
  have h3 := ((h1 (circ t) (by rw [mem_closedBall_zero_iff, norm_circ])).tendsto.comp h2)
  have h4 : Tendsto (fun n => (k n : ℂ)) atTop (𝓝 1) := by
    have := (Complex.continuous_ofReal.tendsto 1).comp hk; rwa [Complex.ofReal_one] at this
  simpa [lev] using h4.mul h3

/-- **The intrinsic form of Theorem `thm:jump`** (the sentence after Corollary `cor:primitive`). Let `F` be the primitive of the boundary curve `Φ (e^{iθ})`.
The approximations are the level curves `γ_ρ`, `ρ = e^{x n} → 1`, scaled by factors `k n → 1` to the area `π`, and given by area-preserving diffeomorphisms
`f n` that converge uniformly to a homeomorphism `φ` (Lemma `lem:approx`, on paper). The symplectic input is the hypothesis `hcan`, as in
`bounded_jump_canonical`: the approximations have squares with actions close to `± a` modulo `π`, `a = a*(γ)` (Theorem `thm:canon`). If
`osc_F(t₀) < ½ min (a, π - a)` for all `t₀`, then the curve `Φ (e^{iθ})` inscribes a square. -/
theorem IsPrimitive.exists_square {φ : ℂ → ℂ} (cφ : ContinuousOn φ (Metric.closedBall 0 2)) (hi : InjOn φ (Metric.closedBall 0 2)) {x k : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝[<] 0))
    (hk : Tendsto k atTop (𝓝 1)) {f : ℕ → ℂ → ℂ} (hf : ∀ n, IsAreaDiffeo (f n)) (hfΦ : ∀ n t, f n (circ t) = k n * lev Φ (x n) t)
    (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2)) {U : ℕ → ℝ → ℝ} (hU : ∀ n, IsPrim (f n ∘ circ) (U n)) {a : ℝ} (hcan : HasAction f U a)
    (hosc : ∀ t₀ ∈ Ico 0 (2 * Real.pi), osc F (good Φ) t₀ < ENNReal.ofReal (1 / 2 * min a (Real.pi - a))) : ∃ t, Sq (Φ ∘ circ) t := by
  rw [← boundary_eq hΦ hx hk hfΦ hlim]
  exact bounded_jump_canonical cφ hi (fun n => (hf n).isLimit (hU n)) hlim hcan fun t₀ ht₀ =>
    hF.jumpLt hΦ hA hx hk hfΦ hU ((osc_lt_iff (dense_good hA t₀)).1 (hosc t₀ ht₀))

/-- The same from the action bound of Theorem 17.1 (`ActionBound`), with the explicit constant `½ · (π/2) c(φ)`. -/
theorem IsPrimitive.exists_square_of_actionBound (hAB : ActionBound) {φ : ℂ → ℂ} (cφ : ContinuousOn φ (Metric.closedBall 0 2))
    (hi : InjOn φ (Metric.closedBall 0 2)) {x k : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝[<] 0)) (hk : Tendsto k atTop (𝓝 1)) {f : ℕ → ℂ → ℂ} (hf : ∀ n, IsAreaDiffeo (f n))
        (hfΦ : ∀ n t, f n (circ t) = k n * lev Φ (x n) t)
    (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2))
        (hosc : ∀ t₀ ∈ Ico 0 (2 * Real.pi), osc F (good Φ) t₀ < ENNReal.ofReal (1 / 2 * (Real.pi / 2 * spread φ))) :
    ∃ t, Sq (Φ ∘ circ) t := by
  rw [← boundary_eq hΦ hx hk hfΦ hlim]
  choose U hU using fun n => exists_isPrim (hf n)
  refine bounded_jump hAB cφ hi (fun n => (hf n).isLimit (hU n)) (fun n => ?_) hlim fun t₀ ht₀ =>
    hF.jumpLt hΦ hA hx hk hfΦ hU ((osc_lt_iff (dense_good hA t₀)).1 (hosc t₀ ht₀))
  obtain ⟨ψ, -, hψ, -⟩ := (hf n).inv
  exact hψ.injective.injOn

end Conformal

/-- The primitive `t / 2` of the unit circle has no oscillation. -/
theorem osc_id (t₀ : ℝ) : osc (fun t => t / 2) (good id) t₀ = 0 := by
  have h0 := (primitive_id.2.2.2.2.extends_tfae primitive_id.1 primitive_id.2.1 (s := 0) (by rw [primitive_id.2.2.1]; exact mem_univ 0)).out 1 3
  exact h0.1 ⟨fun t => t / 2, by fun_prop, fun _ _ => rfl⟩ t₀

/-- **All hypotheses of `IsPrimitive.exists_square` hold for the unit circle**, with `Φ = φ = f n = id`, `x n = - 1 / (n + 1)`, `k n = e^{-x n}`,
`F t = U n t = t / 2` and the action `a = π / 2` of the squares on the circle. The bound `½ min (a, π - a)` is `π / 4`, and `osc_F = 0`. -/
theorem circle_hypotheses : ∃ (x k : ℕ → ℝ) (U : ℕ → ℝ → ℝ), Tendsto x atTop (𝓝[<] 0) ∧ Tendsto k atTop (𝓝 1) ∧ IsAreaDiffeo id ∧
    (∀ n t, id (circ t) = k n * lev id (x n) t) ∧
    TendstoUniformlyOn (fun _ : ℕ => (id : ℂ → ℂ)) id atTop (Metric.closedBall 0 2) ∧ (∀ n, IsPrim (id ∘ circ) (U n)) ∧ HasAction (fun _ => id) U
        (Real.pi / 2) ∧
    ∀ t₀, osc (fun t => t / 2) (good id) t₀ < ENNReal.ofReal (1 / 2 * min (Real.pi / 2) (Real.pi - Real.pi / 2)) := by
  have hx0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨fun n => -(1 / ((n:ℝ) + 1)), fun n => Real.exp (1 / ((n:ℝ) + 1)), fun _ t => t / 2, ?_, ?_, ?_, fun n t => ?_,
    fun u hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu, fun _ => ⟨by norm_num, fun t => ?_⟩, fun η hη => Frequently.of_forall fun _ => ?_,
        fun t₀ => ?_⟩
  · refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hx0.neg, Eventually.of_forall fun n => ?_⟩
    have : 0 < 1 / ((n:ℝ) + 1) := by positivity
    exact neg_lt_zero.2 this
  · have := (Real.continuous_exp.tendsto 0).comp hx0
    rwa [Real.exp_zero] at this
  · exact ⟨contDiff_id, ⟨id, contDiff_id, fun _ => rfl, fun _ => rfl⟩, fun z => by rw [fderiv_id]; exact LinearMap.det_id, ⟨0, fun _ _ => rfl⟩⟩
  · rw [lev, id, id, circ, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  · rw [Function.id_comp, (hasDerivAt_circ t).deriv]
    have h1 : (circ t).re ^ 2 + (circ t).im ^ 2 = 1 := by
      have := Complex.sq_norm (circ t)
      rw [norm_circ, Complex.normSq_apply] at this; linarith
    refine ((hasDerivAt_id t).div_const 2).congr_deriv ?_
    rw [Complex.mul_I_re, Complex.mul_I_im]; linarith
  · -- the square with vertices `1, i, -1, -i`
    have c : ∀ t, pl ((id ∘ circ) t) = (Real.cos t, Real.sin t) := fun t => by
      rw [Function.id_comp, pl, circ, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have e : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    refine ⟨![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2], ?_, 0, Or.inl ?_⟩
    · rw [Sq, c, c, c, c]
      refine ⟨-1, 1, by simp, ?_, ?_, ?_⟩ <;> simp [e, Real.cos_add_pi, Real.sin_add_pi]
    · simp only [alt, Matrix.cons_val]
      rw [show Real.pi / 2 / 2 - 0 / 2 + 3 * Real.pi / 2 / 2 - Real.pi / 2 - (Real.pi / 2 + ((0:ℤ):ℝ) * Real.pi) = 0 by push_cast; ring, abs_zero]
      exact hη
  · rw [osc_id, ENNReal.ofReal_pos]
    have : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [this, min_self]; positivity

/-- `IsPrimitive.exists_square` applied to the unit circle. -/
example : ∃ t, Sq (id ∘ circ) t := by
  obtain ⟨x, k, U, h1, h2, h3, h4, h5, h6, h7, h8⟩ := circle_hypotheses
  exact primitive_id.2.2.2.2.exists_square primitive_id.1 primitive_id.2.1 continuousOn_id (injOn_id _) h1 h2 (fun _ => h3) h4 h5 h6 h7 fun t₀ _ => h8 t₀

/-- `IsPrimitive.exists_square_of_actionBound` applied to the unit circle. -/
example (hAB : ActionBound) : ∃ t, Sq (id ∘ circ) t := by
  obtain ⟨x, k, U, h1, h2, h3, h4, h5, -, -, h8⟩ := circle_hypotheses
  refine primitive_id.2.2.2.2.exists_square_of_actionBound primitive_id.1 primitive_id.2.1 hAB continuousOn_id (injOn_id _) h1 h2
      (fun _ => h3) h4 h5 fun t₀ _ => ?_
  have h9 : 0 < spread (id : ℂ → ℂ) := spread_pos continuousOn_id (injOn_id _)
  rw [osc_id, ENNReal.ofReal_pos]; positivity

/-! ### An example that is not a circle -/

/-- A conformal map of the unit disc whose image is not a disc: `z + z² / 3`. -/
noncomputable def quad (z : ℂ) : ℂ := z + z ^ 2 / 3

/-- `quad` satisfies the standing hypotheses of this file. -/
theorem quad_ok : DiffContOnCl ℂ quad (Metric.ball 0 1) ∧
    IntegrableOn (fun z => ‖deriv quad z‖ ^ 2) (Metric.ball (0 : ℂ) 1) ∧ InjOn quad (Metric.ball 0 1) := by
  have hd : Differentiable ℂ quad := by unfold quad; fun_prop
  refine ⟨hd.diffContOnCl, ?_, ?_⟩
  · have e : deriv quad = fun z => 1 + 2 * z / 3 := by
      ext z
      have h : HasDerivAt quad (1 + ((2 : ℕ) : ℂ) * z ^ (2 - 1) * 1 / 3) z := by
        unfold quad; exact (hasDerivAt_id' z).add (((hasDerivAt_id' z).pow 2).div_const 3)
      rw [h.deriv]; simp
    rw [e]
    have hc : Continuous fun z : ℂ => ‖1 + 2 * z / 3‖ ^ 2 := by fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set Metric.ball_subset_closedBall
  · intro z hz w hw h
    rw [mem_ball_zero_iff] at hz hw
    have h1 : (z - w) * (1 + (z + w) / 3) = 0 := by unfold quad at h; linear_combination h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact sub_eq_zero.1 h2
    · exfalso
      have h3 : z + w = -3 := by linear_combination 3 * h2
      have h4 := norm_add_le z w
      rw [h3] at h4; norm_num at h4; linarith

/-- The curve `quad (e^{iθ})` is not a circle. -/
theorem quad_not_circle : ¬ ∃ (c : ℂ) (r : ℝ), ∀ z : ℂ, ‖z‖ = 1 → ‖quad z - c‖ = r := by
  rintro ⟨c, r, h⟩
  have k : ∀ z : ℂ, ‖z‖ = 1 → (quad z - c).re ^ 2 + (quad z - c).im ^ 2 = r ^ 2 := fun z hz => by
    rw [← h z hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h1 := k 1 (by simp)
  have h2 := k (-1) (by simp)
  have h3 := k Complex.I (by simp)
  have h4 := k (-Complex.I) (by simp)
  have e1 : quad 1 = ((4 / 3 : ℝ) : ℂ) := by unfold quad; push_cast; norm_num
  have e2 : quad (-1) = ((-2 / 3 : ℝ) : ℂ) := by unfold quad; push_cast; norm_num
  have e3 : quad Complex.I = ⟨-1 / 3, 1⟩ := by unfold quad; rw [Complex.I_sq]; apply Complex.ext <;> norm_num
  have e4 : quad (-Complex.I) = ⟨-1 / 3, -1⟩ := by unfold quad; rw [neg_sq, Complex.I_sq]; apply Complex.ext <;> norm_num
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2 h3 h4
  have a : c.re = 1 / 3 := by nlinarith
  have b : c.im = 0 := by nlinarith
  rw [a, b] at h1 h3
  norm_num at h1 h3
  linarith
/-- Every parameter is good. -/
theorem quad_good : good quad = univ := by
  refine eq_univ_of_forall fun θ => ?_
  have hc : Continuous fun x : ℝ => ‖(1 + 2 * Complex.exp (x + θ * Complex.I) / 3) * Complex.exp (x + θ * Complex.I)‖ := by fun_prop
  have e : deriv quad = fun z => 1 + 2 * z / 3 := by
    ext z
    have h : HasDerivAt quad (1 + ((2 : ℕ) : ℂ) * z ^ (2 - 1) * 1 / 3) z := by
      unfold quad; exact (hasDerivAt_id' z).add (((hasDerivAt_id' z).pow 2).div_const 3)
    rw [h.deriv]; simp
  show IntegrableOn (fun x => ‖lev' quad x θ‖) (Ioo (-1) 0)
  unfold lev'; rw [e]
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- **Non-vacuity of `exists_isPrimitive`, `IsPrimitive.turn` and `integral_eq_area` for a curve that is not a circle.** The primitive of the
curve `quad (e^{iθ})` exists and grows by the enclosed area in one turn, for every good parameter `t`; by `quad_good` this is every `t`. The curve is
smooth and `osc_F = 0`. So this is no example with `osc_F ≠ 0`, and none for `IsPrimitive.exists_square`. -/
theorem quad_primitive : ∃ F, IsPrimitive quad F ∧
    ∀ t ∈ good quad, F (t + 2 * Real.pi) = F t + volume.real (quad '' Metric.ball 0 1) := by
  obtain ⟨h1, h2, h3⟩ := quad_ok
  obtain ⟨F, hF⟩ := exists_isPrimitive h1 h2
  refine ⟨F, hF, fun t ht => ?_⟩
  rw [← integral_eq_area h1.differentiableOn h3]
  exact hF.turn h1 h2 ht

end InscribedSquare.Primitive

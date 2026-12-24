module

public import BoundedJump
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The hypotheses of the action filter are not empty

A check of the definitions in `ActionFilter.lean`; it proves nothing about squares.  An earlier version of `IsAreaDiffeo` was satisfied by the identity
only.  Here it is shown that the present one has enough examples.

* `twist_isAreaDiffeo`: the twist about a point `p`, which turns the circle of radius `√s` about `p` by the angle `c e ^ (-1/(1-s))` for `s < 1` and
  is the identity outside the unit disc about `p`, satisfies `IsAreaDiffeo`.
* `exists_twist_not_circle`: for some `c` the image of the unit circle under the twist about `p = 1` is not contained in any circle.
* `exists_isPrim`: for every `φ` with `IsAreaDiffeo φ` the curve `φ ∘ circ` has a primitive in the sense of `IsPrim`.  So `ActionBound` says
  something about every such `φ`.
* `bounded_jump_hypotheses`: all hypotheses of `bounded_jump` except `ActionBound` hold for such a twist and a constant sequence.

That `ActionBound` itself is true is Theorem 17.1, which is not proved in Lean.

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Filter Topology Set
open scoped ContDiff ENNReal

namespace InscribedSquare.Action

/-! ## A smooth function that is zero on a half line -/

/-- `x ^ (-n) e ^ (-1/x)` for `x > 0`, and `0` for `x ≤ 0`. -/
noncomputable def flat (n : ℕ) (x : ℝ) : ℝ := if 0 < x then x⁻¹ ^ n * Real.exp (-x⁻¹) else 0

theorem flat_of_pos {n : ℕ} {x : ℝ} (h : 0 < x) : flat n x = x⁻¹ ^ n * Real.exp (-x⁻¹) := ite_eq_left h

theorem flat_of_nonpos {n : ℕ} {x : ℝ} (h : x ≤ 0) : flat n x = 0 := ite_eq_right (not_lt.2 h)

theorem flat_tendsto (n : ℕ) : Tendsto (flat n) (𝓝 0) (𝓝 0) := by
  have h0 : Tendsto (flat n) (𝓝[≤] 0 ⊔ 𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_sup]
    constructor
    · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (flat_of_nonpos hx).symm)
    · exact ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp tendsto_inv_nhdsGT_zero).congr'
        (eventually_nhdsWithin_of_forall fun x hx => (flat_of_pos hx).symm)
  rwa [nhdsLE_sup_nhdsGT] at h0

theorem flat_hasDerivAt (n : ℕ) (x : ℝ) : HasDerivAt (flat n) (flat (n + 2) x - n * flat (n + 1) x) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [flat_of_nonpos h.le, flat_of_nonpos h.le, mul_zero, sub_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ((eventually_lt_nhds h).mono fun y hy => flat_of_nonpos hy.le)
  · rw [flat_of_nonpos le_rfl, flat_of_nonpos le_rfl, mul_zero, sub_zero, hasDerivAt_iff_tendsto_slope]
    refine ((flat_tendsto (n + 1)).mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun y hy => ?_)
    rw [slope_def_field, flat_of_nonpos (n := n) le_rfl, sub_zero, sub_zero]
    rcases lt_or_gt_of_ne hy with h | h
    · rw [flat_of_nonpos h.le, flat_of_nonpos h.le, zero_div]
    · rw [flat_of_pos h, flat_of_pos h, pow_succ]; field_simp
  · have h1 : HasDerivAt (fun y : ℝ => y⁻¹ ^ n * Real.exp (-y⁻¹)) (flat (n + 2) x - n * flat (n + 1) x) x := by
      have h2 := hasDerivAt_inv h.ne'
      have h3 : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * -(-(x ^ 2)⁻¹)) x := h2.neg.exp
      have h4 : HasDerivAt (fun y : ℝ => y⁻¹ ^ n) (n * x⁻¹ ^ (n - 1) * -(x ^ 2)⁻¹) x := h2.pow n
      refine (h4.mul h3).congr_deriv ?_
      rw [flat_of_pos h, flat_of_pos h]
      cases n with
      | zero => simp; ring
      | succ n =>
        simp only [Nat.add_sub_cancel, ← inv_pow]; push_cast; ring
    exact h1.congr_of_eventuallyEq ((eventually_gt_nhds h).mono fun y hy => flat_of_pos hy)

theorem flat_contDiff (n : ℕ) : ContDiff ℝ ∞ (flat n) := by
  refine contDiff_infty.2 fun k => ?_
  induction k generalizing n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (flat_hasDerivAt n x).continuousAt)
  | succ k ih =>
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (flat_hasDerivAt n x).differentiableAt, by simp, ?_⟩
    rw [funext fun x => (flat_hasDerivAt n x).deriv]
    exact (ih (n + 2)).sub (contDiff_const.mul (ih (n + 1)))

/-! ## Twists -/

/-- The angle of the twist at distance `√s` from the centre: `c e ^ (-1/(1-s))` for `s < 1`, and `0` for `s ≥ 1`. -/
noncomputable def ang (c s : ℝ) : ℝ := c * flat 0 (1 - s)

theorem ang_contDiff (c : ℝ) : ContDiff ℝ ∞ (ang c) :=
  contDiff_const.mul ((flat_contDiff 0).comp (contDiff_const.sub contDiff_id))

/-- The twist about `p`: the circle of radius `√s` about `p` is turned by the angle `ang c s`. -/
noncomputable def twist (p : ℂ) (c : ℝ) (z : ℂ) : ℂ :=
  p + Complex.exp (ang c (Complex.normSq (z - p)) * Complex.I) * (z - p)

theorem normSq_exp (x : ℝ) : Complex.normSq (Complex.exp (x * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem twist_sub (p : ℂ) (c : ℝ) (z : ℂ) : Complex.normSq (twist p c z - p) = Complex.normSq (z - p) := by
  rw [twist, add_sub_cancel_left, Complex.normSq_mul, normSq_exp, one_mul]

theorem twist_twist (p : ℂ) (c : ℝ) (z : ℂ) : twist p (-c) (twist p c z) = z := by
  rw [twist, twist_sub, twist, add_sub_cancel_left, ← mul_assoc, ← Complex.exp_add]
  have : (ang (-c) (Complex.normSq (z - p)) : ℂ) * Complex.I + ang c (Complex.normSq (z - p)) * Complex.I = 0 := by
    unfold ang; push_cast; ring
  rw [this, Complex.exp_zero, one_mul, add_sub_cancel]

theorem twist_contDiff (p : ℂ) (c : ℝ) : ContDiff ℝ ∞ (twist p c) := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => z - p := contDiff_id.sub contDiff_const
  have h2 : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq (z - p) := by
    have : (fun z : ℂ => Complex.normSq (z - p)) = fun z => Complex.reCLM (z - p) * Complex.reCLM (z - p) + Complex.imCLM (z - p) * Complex.imCLM (z - p) :=
      funext fun z => Complex.normSq_apply _
    rw [this]
    have a := Complex.reCLM.contDiff.comp h1; have b := Complex.imCLM.contDiff.comp h1
    exact (a.mul a).add (b.mul b)
  have h3 : ContDiff ℝ ∞ fun z : ℂ => (ang c (Complex.normSq (z - p)) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((ang_contDiff c).comp h2)
  exact contDiff_const.add ((h3.mul (contDiff_const (c := Complex.I))).cexp.mul h1)

theorem twist_det (p : ℂ) (c : ℝ) (z : ℂ) : LinearMap.det (fderiv ℝ (twist p c) z : ℂ →ₗ[ℝ] ℂ) = 1 := by
  obtain ⟨u, hu⟩ : ∃ u, u = z - p := ⟨_, rfl⟩
  obtain ⟨θ', hθ⟩ : ∃ θ', HasDerivAt (ang c) θ' (Complex.normSq u) :=
    ⟨_, ((ang_contDiff c).differentiable (by simp) _).hasDerivAt⟩
  obtain ⟨e, he⟩ : ∃ e, e = Complex.exp (ang c (Complex.normSq u) * Complex.I) := ⟨_, rfl⟩
  have hd := ((twist_contDiff p c).differentiable (by simp) z).hasFDerivAt
  -- the directional derivatives
  have key : ∀ v : ℂ, fderiv ℝ (twist p c) z v = e * (v + (2 * θ' * (u.re * v.re + u.im * v.im) : ℝ) * (Complex.I * u)) := fun v => by
    have l0 : HasDerivAt (fun t : ℝ => (t : ℂ) * v) v 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const v
    have l1 : HasDerivAt (fun t : ℝ => z + t * v) v 0 := l0.const_add z
    have l2 : HasDerivAt (fun t : ℝ => z + t * v - p) v 0 := l1.sub_const p
    have z0 : z + ((0:ℝ):ℂ) * v - p = u := by rw [hu]; simp
    have l3 : HasDerivAt (fun t : ℝ => Complex.normSq (z + t * v - p)) (2 * (u.re * v.re + u.im * v.im)) 0 := by
      have re : HasDerivAt (fun t : ℝ => (z + t * v - p).re) v.re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 l2
      have im : HasDerivAt (fun t : ℝ => (z + t * v - p).im) v.im 0 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 l2
      have := (re.mul re).add (im.mul im)
      rw [z0] at this
      refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => Complex.normSq_apply _)
    have l4 : HasDerivAt (fun t : ℝ => ((ang c (Complex.normSq (z + t * v - p)) : ℝ) : ℂ))
        ((θ' * (2 * (u.re * v.re + u.im * v.im)) : ℝ) : ℂ) 0 := by
      have l7 : HasDerivAt (ang c) θ' (Complex.normSq (z + ((0:ℝ):ℂ) * v - p)) := by rw [z0]; exact hθ
      exact (l7.comp (0:ℝ) l3).ofReal_comp
    have l5 := ((l4.mul_const Complex.I).cexp.mul l2).const_add p
    have l6 : HasDerivAt (fun t : ℝ => twist p c (z + t * v)) (fderiv ℝ (twist p c) z v) 0 := by
      have hd' : HasFDerivAt (twist p c) (fderiv ℝ (twist p c) z) (z + ((0:ℝ):ℂ) * v) := by
        rw [Complex.ofReal_zero, zero_mul, add_zero]; exact hd
      have := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => z + t * v) (l := twist p c) (0:ℝ) hd' l1
      exact this
    rw [l6.unique l5, z0, ← he]; push_cast; ring
  have h1 := cr_map (fderiv ℝ (twist p c) z : ℂ →ₗ[ℝ] ℂ) 1 Complex.I
  have h2 : cr 1 Complex.I = 1 := by simp [cr]
  rw [h2, mul_one] at h1
  rw [← h1, ContinuousLinearMap.coe_coe, key, key]
  have h3 : e.re * e.re + e.im * e.im = 1 := by rw [← Complex.normSq_apply, he, normSq_exp]
  simp only [cr, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.one_re, Complex.one_im]
  linear_combination h3

/-- The twist about `p` is the identity outside the unit disc about `p`. -/
theorem twist_fixed {p z : ℂ} {c : ℝ} (h : 1 ≤ Complex.normSq (z - p)) : twist p c z = z := by
  rw [twist, ang, flat_of_nonpos (by linarith)]; simp

/-- Twists are area-preserving diffeomorphisms with compact support. -/
theorem twist_isAreaDiffeo (p : ℂ) (c : ℝ) : IsAreaDiffeo (twist p c) where
  smooth := twist_contDiff p c
  inv := ⟨twist p (-c), twist_contDiff p (-c), twist_twist p c, fun z => by simpa using twist_twist p (-c) z⟩
  area := twist_det p c
  supp := by
    refine ⟨‖p‖ + 1, fun z hz => twist_fixed ?_⟩
    have h1 : 1 ≤ ‖z - p‖ := by linarith [norm_sub_norm_le z p]
    rw [Complex.normSq_eq_norm_sq]; nlinarith

/-- A twist that moves a point of the unit circle to a point outside of the circle. -/
theorem exists_twist : ∃ c, ∃ w ∈ Metric.sphere (0:ℂ) 1, twist 1 c w ∉ Metric.sphere (0:ℂ) 1 := by
  have hw : ‖(⟨4 / 5, 3 / 5⟩ : ℂ)‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  have hs : Complex.normSq (⟨4 / 5, 3 / 5⟩ - 1) = 2 / 5 := by rw [Complex.normSq_apply]; norm_num
  have hpos : 0 < flat 0 (1 - 2 / 5) := by rw [flat_of_pos (by norm_num)]; positivity
  refine ⟨Real.pi / flat 0 (1 - 2 / 5), ⟨4 / 5, 3 / 5⟩, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg (⟨4 / 5, 3 / 5⟩ : ℂ)]
  · rw [mem_sphere_zero_iff_norm]
    intro h
    have h1 : ‖twist 1 (Real.pi / flat 0 (1 - 2 / 5)) ⟨4 / 5, 3 / 5⟩‖ ^ 2 = 9 / 5 := by
      rw [twist, hs, ang, div_mul_cancel₀ _ hpos.ne', Complex.exp_pi_mul_I, Complex.sq_norm, Complex.normSq_apply]
      norm_num
    rw [h] at h1; norm_num at h1

/-- For some twist about `1` the image of the unit circle is not contained in any circle: the points `-1`, `i`, `-i` are fixed, and another
point leaves the unit circle. -/
theorem exists_twist_not_circle : ∃ c, ∀ (a : ℂ) (r : ℝ), ¬ twist 1 c '' Metric.sphere 0 1 ⊆ Metric.sphere a r := by
  obtain ⟨c, w, hw, hcw⟩ := exists_twist
  refine ⟨c, fun a r h => hcw ?_⟩
  have key : ∀ z : ℂ, ‖z‖ = 1 → 1 ≤ Complex.normSq (z - 1) → (z.re - a.re) ^ 2 + (z.im - a.im) ^ 2 = r ^ 2 := fun z hz h1 => by
    have h2 := h ⟨z, mem_sphere_zero_iff_norm.2 hz, twist_fixed h1⟩
    rw [mem_sphere_iff_norm] at h2
    rw [← h2, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  have k1 := key (-1) (by simp) (by rw [Complex.normSq_apply]; norm_num)
  have k2 := key Complex.I (by simp) (by rw [Complex.normSq_apply]; norm_num)
  have k3 := key (-Complex.I) (by simp) (by rw [Complex.normSq_apply]; norm_num)
  simp at k1 k2 k3
  have hy : a.im = 0 := by linarith
  have hx : a.re = 0 := by rw [hy] at k1 k2; linarith
  have h0 : a = 0 := Complex.ext hx hy
  have hr : 0 ≤ r := by have := h (mem_image_of_mem _ hw); rw [← Metric.mem_sphere.1 this]; exact dist_nonneg
  have h1 : r = 1 := by rw [hx, hy] at k2; nlinarith
  have := h (mem_image_of_mem _ hw)
  rwa [h0, h1] at this

/-! ## Primitives exist -/

/-- Every continuous function on the line has a primitive. -/
theorem exists_primitive {g : ℝ → ℝ} (hg : Continuous g) : ∃ G : ℝ → ℝ, ∀ t, HasDerivAt G (g t) t := by
  -- first the case of a non-negative function, with the Lebesgue integral
  have pos : ∀ g : ℝ → ℝ, Continuous g → (∀ t, 0 ≤ g t) → ∃ G : ℝ → ℝ, ∀ t, HasDerivAt G (g t) t := by
    intro g hg h0
    obtain ⟨I, hI⟩ : ∃ I : ℝ → ℝ → ℝ≥0∞, I = fun a b => ∫⁻ x in Ioc a b, ENNReal.ofReal (g x) := ⟨_, rfl⟩
    have up : ∀ a b C, (∀ x ∈ Ioc a b, g x ≤ C) → I a b ≤ ENNReal.ofReal C * ENNReal.ofReal (b - a) := fun a b C h => by
      rw [hI, ← Real.volume_Ioc, ← MeasureTheory.setLIntegral_const]
      exact MeasureTheory.setLIntegral_mono' measurableSet_Ioc fun x hx => ENNReal.ofReal_le_ofReal (h x hx)
    have lo : ∀ a b C, (∀ x ∈ Ioc a b, C ≤ g x) → ENNReal.ofReal C * ENNReal.ofReal (b - a) ≤ I a b := fun a b C h => by
      rw [hI, ← Real.volume_Ioc, ← MeasureTheory.setLIntegral_const]
      exact MeasureTheory.setLIntegral_mono' measurableSet_Ioc fun x hx => ENNReal.ofReal_le_ofReal (h x hx)
    have fin : ∀ a b, I a b ≠ ⊤ := fun a b => by
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg.continuousOn
      refine ((up a b C fun x hx => (le_abs_self _).trans (hC x (Ioc_subset_Icc_self hx))).trans_lt ?_).ne
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have add : ∀ a b c, a ≤ b → b ≤ c → (I a c).toReal = (I a b).toReal + (I b c).toReal := fun a b c h1 h2 => by
      rw [← ENNReal.toReal_add (fin a b) (fin b c), hI]
      dsimp only
      rw [← MeasureTheory.lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc h1 h2]
    have zero : ∀ a b, b ≤ a → (I a b).toReal = 0 := fun a b h => by rw [hI]; simp [Ioc_eq_empty (not_lt.2 h)]
    obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t => (I 0 t).toReal - (I t 0).toReal := ⟨_, rfl⟩
    have diff : ∀ s t, s ≤ t → G t - G s = (I s t).toReal := fun s t h => by
      rw [hG]; dsimp only
      rcases le_total 0 s with h1 | h1
      · rw [zero t 0 (h1.trans h), zero s 0 h1, add 0 s t h1 h]; ring
      · rcases le_total 0 t with h2 | h2
        · rw [zero t 0 h2, zero 0 s h1, add s 0 t h1 h2]; ring
        · rw [zero 0 t h2, zero 0 s h1, add s t 0 h h2]; ring
    have bd : ∀ s t C D, s ≤ t → (∀ x ∈ Icc s t, C ≤ g x ∧ g x ≤ D) → C * (t - s) ≤ G t - G s ∧ G t - G s ≤ D * (t - s) :=
      fun s t C D h hx => by
        have hD : 0 ≤ D := (h0 s).trans (hx s ⟨le_rfl, h⟩).2
        have ht : 0 ≤ t - s := sub_nonneg.2 h
        rw [diff s t h]
        constructor
        · rcases le_total C 0 with hC | hC
          · exact (mul_nonpos_of_nonpos_of_nonneg hC ht).trans ENNReal.toReal_nonneg
          · have := ENNReal.toReal_mono (fin s t) (lo s t C fun x hx' => (hx x (Ioc_subset_Icc_self hx')).1)
            rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal ht] at this
        · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
            (up s t D fun x hx' => (hx x (Ioc_subset_Icc_self hx')).2)
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD, ENNReal.toReal_ofReal ht] at this
    refine ⟨G, fun t => ?_⟩
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := t)) ε hε
    filter_upwards [Metric.ball_mem_nhds t hδ] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have h2 : ∀ x, |x - t| ≤ |y - t| → g t - ε ≤ g x ∧ g x ≤ g t + ε := fun x hx => by
      have h3 := h1 (x := x) (by rw [Real.dist_eq]; linarith)
      rw [Real.dist_eq] at h3
      have h4 := abs_lt.1 h3
      exact ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
    rcases le_total t y with h | h
    · have h3 := bd t y _ _ h fun x hx => h2 x (by rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]; linarith [hx.2])
      rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
    · have h3 := bd y t _ _ h fun x hx => h2 x (by rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]; linarith [hx.1])
      rw [abs_of_nonpos (sub_nonpos.2 h)]
      exact abs_le.2 ⟨by linarith [h3.1, h3.2], by linarith [h3.1, h3.2]⟩
  obtain ⟨G, hG⟩ := pos (fun t => max (g t) 0) (hg.max continuous_const) fun t => le_max_right _ _
  obtain ⟨H, hH⟩ := pos (fun t => max (-g t) 0) (hg.neg.max continuous_const) fun t => le_max_right _ _
  refine ⟨fun t => G t - H t, fun t => ((hG t).sub (hH t)).congr_deriv ?_⟩
  rcases le_total 0 (g t) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem circ_contDiff : ContDiff ℝ ∞ circ :=
  (Complex.ofRealCLM.contDiff.mul (contDiff_const (c := Complex.I))).cexp

/-- The image of the circle under an area-preserving diffeomorphism has a primitive.  So the condition `IsPrim` in `ActionBound` can always be met. -/
theorem exists_isPrim {φ : ℂ → ℂ} (h : IsAreaDiffeo φ) : ∃ U, IsPrim (φ ∘ circ) U := by
  have h1 : ContDiff ℝ ∞ (φ ∘ circ) := h.smooth.comp circ_contDiff
  have h2 : Continuous (φ ∘ circ) := h1.continuous
  have h3 : Continuous (deriv (φ ∘ circ)) := h1.continuous_deriv (by simp)
  obtain ⟨G, hG⟩ := exists_primitive (g := fun t => (((φ ∘ circ) t).re * (deriv (φ ∘ circ) t).im - ((φ ∘ circ) t).im * (deriv (φ ∘ circ) t).re) / 2)
    ((((Complex.continuous_re.comp h2).mul (Complex.continuous_im.comp h3)).sub
      ((Complex.continuous_im.comp h2).mul (Complex.continuous_re.comp h3))).div_const 2)
  exact ⟨fun t => G t - G 0, sub_self _, fun t => (hG t).sub_const _⟩

/-! ## The hypotheses can be met -/

/-- A smooth curve is a limit in the sense of `IsLimit`. -/
theorem IsAreaDiffeo.isLimit {φ : ℂ → ℂ} (h : IsAreaDiffeo φ) {U : ℝ → ℝ} (hU : IsPrim (φ ∘ circ) U) : IsLimit φ U :=
  ⟨fun _ => φ, fun _ => U, fun _ => ⟨h, hU⟩, fun _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu,
    fun _ _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩

/-- **All hypotheses of `bounded_jump` other than `ActionBound` hold for a curve that is not a circle**, with the constant sequence.  (The jump of
one continuous primitive is `0`.) -/
theorem bounded_jump_hypotheses : ∃ (φ : ℂ → ℂ) (f : ℕ → ℂ → ℂ) (U : ℕ → ℝ → ℝ), IsAreaDiffeo φ ∧
    (∀ (a : ℂ) (r : ℝ), φ '' Metric.sphere 0 1 ≠ Metric.sphere a r) ∧ ContinuousOn φ (Metric.closedBall 0 2) ∧ InjOn φ (Metric.closedBall 0 2) ∧
    (∀ n, IsLimit (f n) (U n)) ∧ (∀ n, InjOn (f n) (Metric.closedBall 0 2)) ∧
    TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2) ∧
    ∀ t₀ ∈ Ico 0 (2 * Real.pi), JumpLt U t₀ (1 / 2 * (Real.pi / 2 * spread φ)) := by
  obtain ⟨c, hc⟩ := exists_twist_not_circle
  have h := twist_isAreaDiffeo 1 c
  obtain ⟨U, hU⟩ := exists_isPrim h
  have cφ := h.smooth.continuous.continuousOn (s := Metric.closedBall (0:ℂ) 2)
  obtain ⟨ψ, -, hψ, -⟩ := h.inv
  have hi := hψ.injective.injOn (s := Metric.closedBall (0:ℂ) 2)
  refine ⟨twist 1 c, fun _ => twist 1 c, fun _ => U, h, fun a r e => hc a r e.subset, cφ, hi, fun _ => h.isLimit hU,
    fun _ => hi, fun u hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu, fun t₀ _ => ?_⟩
  have hb : 0 < 1 / 2 * (Real.pi / 2 * spread (twist 1 c)) := by have := spread_pos cφ hi; positivity
  obtain ⟨b, hb'⟩ : ∃ b, b = 1 / 2 * (Real.pi / 2 * spread (twist 1 c)) := ⟨_, rfl⟩
  rw [← hb'] at hb ⊢
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (h.isLimit hU).continuous.2.continuousAt (b / 4) (by positivity)
  refine ⟨b / 2, by linarith, δ, hδ, Eventually.of_forall fun _ s t hs ht => ?_⟩
  have h2 := h1 (x := s) (by rwa [Real.dist_eq]); have h3 := h1 (x := t) (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at h2 h3
  have h4 := abs_lt.1 h2; have h5 := abs_lt.1 h3
  exact abs_le.2 ⟨by linarith, by linarith⟩

end InscribedSquare.Action

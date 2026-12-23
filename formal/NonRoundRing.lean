module

public import NonLiouville
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Slow arms with non-round homothetic turns contain squares

Corollary `cor:homothetic` of the manuscript.  Let `g > 0` be a `2π`-periodic function of class `C²` which is not
constant.  An arm that shrinks slowly and regularly and whose turns are homothetic copies of the curve `r = g(t)`
contains the vertices of a square, two on one turn and two on the next one.  This is false for circles.

* `homothetic_ring`: the arm `r = g(t)(R - c t)`, `t ∈ [α, ω]`, with `c > 0`, `α ≥ 0`, `ω ≥ α + 6π`, `c(1 + ω) ≤ ε R`.
* `slow_ring`: the arm `r = g(t) e^{-τ(t)}` on an interval of length `6π` with `τ' ∈ [(1 - ε) m, m]`, `0 < m ≤ ε`.
* `slow_ring_rho`: the arm `r = g(t) ρ(t)` with `0 < -(log ρ)' ≤ ε`, where `(log ρ)'` varies by a factor of at most `1 + ε` on an
  interval of length `6π`.
* `slow_ring_lipschitz`: the strongest form.  The interval has any length `ℓ > 4π` (slightly more than two turns), `τ` need not
  be differentiable, only its difference quotients are in `[(1 - ε) m, m]`, and the size and the place of the square are given.
* `nonround_gap`, `nonround_gap_signs`: the distance `g²/√(g² + g'²)` of the centre from the tangent is constant only if `g`
  is constant; otherwise its derivative takes both signs.

In all statements `ε > 0` depends on `g` only (and on `ℓ`).

Proof, as in the manuscript.  Put `L = log g` and `A(t) = e^{L(t) - τ(t) + it}`.  Complete `A(s), A(s + x)` to a square on the
inner side.  The fourth vertex moves inwards with positive speed when `x` grows (`mono`), so it is on the next turn for
exactly one small `x = x(s)`, and `x(s)` is continuous.  Let `D(s)` say how far the third vertex is from the next turn.  Then
`D(s) = x² (L'(L'' - 1 - L'²) + o(1))` (`expansion`), and `L'(L'' - 1 - L'²)/(1 + L'²)` is the derivative of the periodic function
`½ log(1 + L'²) - L`.  If this derivative did not take both signs, it would be zero everywhere; but at the extrema of `L'` it
is `-L'`, so `L' = 0` and `g` would be constant (`K_signs`).  So `D` has a zero by the intermediate value theorem.

Nothing is assumed: no fixed point theorem and no other hypothesis.  Not formalised: the more general `thm:nonround` for turns
that are level curves of an arbitrary function `F`.
No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Filter Topology Set

namespace InscribedSquare

open Complex (I)

namespace Nonround

/-! ### The logarithms of the vertices of a square -/

/-- `log (1 + i(e^z - 1))`: the fourth vertex of the square with first side `1, e^z`. -/
noncomputable def E3 (z : ℂ) : ℂ := Complex.log (1 + I * (Complex.exp z - 1))

/-- `log (e^z + i(e^z - 1))`: the third vertex of the square with first side `1, e^z`. -/
noncomputable def E2 (z : ℂ) : ℂ := Complex.log (Complex.exp z + I * (Complex.exp z - 1))

theorem E3_zero : E3 0 = 0 := by simp [E3]

theorem E2_zero : E2 0 = 0 := by simp [E2]

theorem near_slit : ∀ᶠ z in 𝓝 (0:ℂ), 1 + I * (Complex.exp z - 1) ∈ Complex.slitPlane ∧
    Complex.exp z + I * (Complex.exp z - 1) ∈ Complex.slitPlane := by
  have c1 : Continuous fun z : ℂ => 1 + I * (Complex.exp z - 1) := by fun_prop
  have c2 : Continuous fun z : ℂ => Complex.exp z + I * (Complex.exp z - 1) := by fun_prop
  refine (c1.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)).and
    (c2.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)) <;> simp

theorem clog_deriv {f : ℂ → ℂ} {f' x : ℂ} (h : HasStrictDerivAt f f' x) (hx : f x ∈ Complex.slitPlane) :
    HasStrictDerivAt (fun z => Complex.log (f z)) (f' / f x) x := by
  have h0 := Complex.slitPlane_ne_zero hx
  have h1 : HasStrictDerivAt Complex.log (f x)⁻¹ (f x) := by
    refine HasStrictDerivAt.of_local_left_inverse (f := Complex.exp) (continuousAt_clog hx) ?_ h0 ?_
    · simpa [Complex.exp_log h0] using Complex.hasStrictDerivAt_exp (Complex.log (f x))
    · filter_upwards [isOpen_ne.mem_nhds h0] with y hy using Complex.exp_log hy
  exact (h1.comp x h).congr_deriv (by rw [div_eq_inv_mul])

theorem E3_deriv {z : ℂ} (h : 1 + I * (Complex.exp z - 1) ∈ Complex.slitPlane) :
    HasStrictDerivAt E3 (I * Complex.exp z / (1 + I * (Complex.exp z - 1))) z := by
  have h1 : HasStrictDerivAt (fun z : ℂ => 1 + I * (Complex.exp z - 1)) (I * Complex.exp z) z :=
    (HasStrictDerivAt.const_mul I ((Complex.hasStrictDerivAt_exp z).sub_const 1)).const_add 1
  exact clog_deriv h1 h

theorem E2_deriv {z : ℂ} (h : Complex.exp z + I * (Complex.exp z - 1) ∈ Complex.slitPlane) :
    HasStrictDerivAt E2 ((Complex.exp z + I * Complex.exp z) / (Complex.exp z + I * (Complex.exp z - 1))) z := by
  have h1 : HasStrictDerivAt (fun z : ℂ => Complex.exp z + I * (Complex.exp z - 1))
      (Complex.exp z + I * Complex.exp z) z :=
    (Complex.hasStrictDerivAt_exp z).add (HasStrictDerivAt.const_mul I ((Complex.hasStrictDerivAt_exp z).sub_const 1))
  exact clog_deriv h1 h

theorem strict_small {f : ℂ → ℂ} {f' : ℂ} (h : HasStrictDerivAt f f' 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ z w : ℂ, ‖z‖ ≤ r → ‖w‖ ≤ r → ‖f z - f w - f' * (z - w)‖ ≤ κ * ‖z - w‖ := by
  have h1 := (hasStrictFDerivAt_iff_isLittleO.1 h.hasStrictFDerivAt).def hκ
  rw [show ((0:ℂ), (0:ℂ)) = 0 from rfl] at h1
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨r / 2, by positivity, fun z w hz hw => ?_⟩
  have := @h2 (z, w) (by
    rw [dist_zero_right, Prod.norm_def]
    exact max_lt (by simpa using by linarith) (by simpa using by linarith))
  simpa [mul_comm] using this

theorem E3_small {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ z w : ℂ, ‖z‖ ≤ r → ‖w‖ ≤ r → ‖E3 z - E3 w - I * (z - w)‖ ≤ κ * ‖z - w‖ := by
  have h := E3_deriv (z := 0) (by simp)
  simp only [Complex.exp_zero, sub_self, mul_zero, add_zero, mul_one, div_one] at h
  exact strict_small h hκ

theorem E2_small {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ z w : ℂ, ‖z‖ ≤ r → ‖w‖ ≤ r → ‖E2 z - E2 w - (1 + I) * (z - w)‖ ≤ κ * ‖z - w‖ := by
  have h := E2_deriv (z := 0) (by simp)
  simp only [Complex.exp_zero, sub_self, mul_zero, add_zero, mul_one, div_one] at h
  exact strict_small h hκ

/-- The derivative of `E2 z - E3 z - z + i z²`. -/
noncomputable def J' (z : ℂ) : ℂ :=
  Complex.exp z / ((Complex.exp z + I * (Complex.exp z - 1)) * (1 + I * (Complex.exp z - 1))) - 1 + 2 * I * z

theorem J_deriv {z : ℂ} (h : 1 + I * (Complex.exp z - 1) ∈ Complex.slitPlane)
    (h' : Complex.exp z + I * (Complex.exp z - 1) ∈ Complex.slitPlane) :
    HasDerivAt (fun z => E2 z - E3 z - z + I * z ^ 2) (J' z) z := by
  have h1 := (((E2_deriv h').hasDerivAt.sub (E3_deriv h).hasDerivAt).sub (hasDerivAt_id z)).add
    (((hasDerivAt_id z).pow 2).const_mul I)
  refine h1.congr_deriv ?_
  have n1 := Complex.slitPlane_ne_zero h
  have n2 := Complex.slitPlane_ne_zero h'
  unfold J'
  simp only [id]
  generalize Complex.exp z = e at *
  field_simp
  ring_nf

theorem J'_zero : J' 0 = 0 := by simp [J']

theorem J'_deriv : HasDerivAt J' 0 0 := by
  have he := Complex.hasDerivAt_exp 0
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp z + I * (Complex.exp z - 1)) _ 0 :=
    he.add ((he.sub_const 1).const_mul I)
  have h2 : HasDerivAt (fun z : ℂ => 1 + I * (Complex.exp z - 1)) _ 0 := ((he.sub_const 1).const_mul I).const_add 1
  have h3 := ((he.div (h1.mul h2) (by simp)).sub_const 1).add ((hasDerivAt_id (0:ℂ)).const_mul (2 * I))
  refine h3.congr_deriv ?_
  simp
  ring

/-- Second order expansion of the square. -/
theorem J_small {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ z : ℂ, ‖z‖ ≤ r → ‖E2 z - E3 z - z + I * z ^ 2‖ ≤ κ * ‖z‖ ^ 2 := by
  have h1 := (hasDerivAt_iff_isLittleO.1 J'_deriv).def hκ
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 (h1.and near_slit)
  refine ⟨r / 2, by positivity, fun z hz => ?_⟩
  have key := (convex_closedBall (0:ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => E2 z - E3 z - z + I * z ^ 2) (f' := J') (C := κ * ‖z‖) (x := 0) (y := z)
    (fun w hw => ?_) (fun w hw => ?_) (by simp) (by simp)
  · simp only [E2_zero, E3_zero] at key
    calc _ = ‖E2 z - E3 z - z + I * z ^ 2 - (0 - 0 - 0 + I * 0 ^ 2)‖ := by simp
      _ ≤ _ := key
      _ = _ := by simp; ring
  · have hw' : ‖w‖ ≤ ‖z‖ := by simpa using hw
    obtain ⟨-, h3, h4⟩ := @h2 w (by simpa using by linarith)
    exact (J_deriv h3 h4).hasDerivWithinAt
  · have hw' : ‖w‖ ≤ ‖z‖ := by simpa using hw
    obtain ⟨h3, -, -⟩ := @h2 w (by simpa using by linarith)
    simp only [J'_zero, sub_zero, smul_zero] at h3
    exact h3.trans (by gcongr)

/-- Near `0` the logarithms are honest. -/
theorem exp_E : ∃ r > 0, ∀ z : ℂ, ‖z‖ ≤ r → Complex.exp (E3 z) = 1 + I * (Complex.exp z - 1) ∧
    Complex.exp (E2 z) = Complex.exp z + I * (Complex.exp z - 1) := by
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 near_slit
  refine ⟨r / 2, by positivity, fun z hz => ?_⟩
  obtain ⟨h3, h4⟩ := @h2 z (by simpa using by linarith)
  exact ⟨Complex.exp_log (Complex.slitPlane_ne_zero h3), Complex.exp_log (Complex.slitPlane_ne_zero h4)⟩

/-! ### Periodic functions -/

theorem periodic_uc {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf : Continuous f) (hp : Function.Periodic f c) {κ : ℝ}
    (hκ : 0 < κ) : ∃ r > 0, ∀ s t : ℝ, |t - s| ≤ r → |f t - f s| ≤ κ := by
  have h1 := (isCompact_Icc (a := (-1:ℝ)) (b := c + 1)).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨r, hr, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 κ hκ
  refine ⟨min 1 (r / 2), by positivity, fun s t hst => ?_⟩
  have m := toIcoMod_mem_Ico hc 0 s
  set k := toIcoDiv hc 0 s
  have e : s - k • c = toIcoMod hc 0 s := self_sub_toIcoDiv_zsmul hc 0 s
  rw [← e] at m
  have h3 := abs_le.1 (hst.trans (min_le_left _ _))
  have h4 := hst.trans (min_le_right _ _)
  have := h2 (t - k • c) ⟨by linarith [m.1], by linarith [m.2]⟩ (s - k • c) ⟨by linarith [m.1], by linarith [m.2]⟩
    (by rw [Real.dist_eq]; ring_nf; ring_nf at h4; linarith)
  rw [hp.sub_zsmul_eq, hp.sub_zsmul_eq, Real.dist_eq] at this
  exact this.le

theorem periodic_bdd {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf : Continuous f) (hp : Function.Periodic f c) :
    ∃ B > 0, ∀ t, |f t| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := c)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 1, by positivity, fun t => ?_⟩
  obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico₀ hc t
  rw [e]
  exact (hB y ⟨hy.1, hy.2.le⟩).trans (le_max_left _ _)

theorem deriv_periodic {f f' : ℝ → ℝ} {c : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hp : Function.Periodic f c) :
    Function.Periodic f' c := fun t => by
  have h1 := (hf (t + c)).comp_add_const t c
  exact h1.unique (by simpa only [hp _] using hf t)

/-- First order expansion, uniformly in the base point. -/
theorem taylor1 {L L1 : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (h1 : ∀ t, HasDerivAt L (L1 t) t) (hL1 : Continuous L1)
    (hp : Function.Periodic L c) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ s a b : ℝ, |a| ≤ r → |b| ≤ r → |L (s + a) - L (s + b) - L1 s * (a - b)| ≤ κ * |a - b| := by
  obtain ⟨r, hr, h⟩ := periodic_uc hc hL1 (deriv_periodic h1 hp) hκ
  refine ⟨r, hr, fun s a b ha hb => ?_⟩
  have key := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => L (s + u) - L1 s * u) (f' := fun u => L1 (s + u) - L1 s) (C := κ) (x := b) (y := a)
    (fun u _ => (((h1 (s + u)).comp_const_add s u).sub
      ((hasDerivAt_id u).const_mul (L1 s))).hasDerivWithinAt.congr_deriv (by simp))
    (fun u hu => h s (s + u) (by simpa using abs_le.2 hu)) (abs_le.1 hb) (abs_le.1 ha)
  simp only [Real.norm_eq_abs] at key
  convert key using 2
  ring

/-- Second order expansion, uniformly in the base point. -/
theorem taylor2 {L L1 L2 : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (h1 : ∀ t, HasDerivAt L (L1 t) t)
    (h2 : ∀ t, HasDerivAt L1 (L2 t) t) (hL2 : Continuous L2)
    (hp : Function.Periodic L c) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ s b : ℝ, |b| ≤ r → |L (s + b) - L s - L1 s * b - L2 s / 2 * b ^ 2| ≤ κ * b ^ 2 := by
  obtain ⟨r, hr, h⟩ := taylor1 hc h2 hL2 (deriv_periodic h1 hp) hκ
  refine ⟨r, hr, fun s b hb => ?_⟩
  have key := (convex_Icc (-|b|) |b|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => L (s + u) - L1 s * u - L2 s / 2 * u ^ 2) (f' := fun u => L1 (s + u) - L1 s - L2 s * u)
    (C := κ * |b|) (x := 0) (y := b)
    (fun u _ => ((((h1 (s + u)).comp_const_add s u).sub
      ((hasDerivAt_id u).const_mul (L1 s))).sub (((hasDerivAt_id u).pow 2).const_mul (L2 s / 2))).hasDerivWithinAt.congr_deriv
        (by simp; ring))
    (fun u hu => by
      have hu' := abs_le.2 hu
      have := h s u 0 (hu'.trans hb) (by simpa using hr.le)
      simp only [add_zero, sub_zero] at this
      exact this.trans (by gcongr)) (by simp) (abs_le.1 le_rfl)
  simp only [Real.norm_eq_abs, add_zero, sub_zero, mul_zero] at key
  calc _ = |L (s + b) - L1 s * b - L2 s / 2 * b ^ 2 - (L s - L2 s / 2 * 0 ^ 2)| := by congr 1; ring
    _ ≤ _ := key
    _ = _ := by rw [mul_assoc, abs_mul_abs_self]; ring

/-- A periodic function with a derivative of constant sign is constant. -/
theorem periodic_monotone_const {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf : Monotone f) (hp : Function.Periodic f c)
    (s t : ℝ) : f s = f t := by
  have key : ∀ s t, f s ≤ f t := fun s t => by
    obtain ⟨n, hn⟩ := exists_nat_gt ((s - t) / c)
    rw [div_lt_iff₀ hc] at hn
    calc f s ≤ f (t + n * c) := hf (by linarith)
      _ = f t := hp.nat_mul n t
  exact le_antisymm (key s t) (key t s)

/-- The derivative of `log |∇F|` along the curve `r = e^{L(θ)}` is `K / (1 + L'^2)`. -/
def K (L1 L2 : ℝ → ℝ) (t : ℝ) : ℝ := L1 t * (L2 t - 1 - L1 t ^ 2)

theorem K_deriv {L L1 L2 : ℝ → ℝ} (h1 : ∀ t, HasDerivAt L (L1 t) t) (h2 : ∀ t, HasDerivAt L1 (L2 t) t) (t : ℝ) :
    HasDerivAt (fun t => Real.log (1 + L1 t ^ 2) / 2 - L t) (K L1 L2 t / (1 + L1 t ^ 2)) t := by
  have pos : 1 + L1 t ^ 2 ≠ 0 := by positivity
  refine (((((h2 t).pow 2).const_add 1).log pos).div_const 2 |>.sub (h1 t)).congr_deriv ?_
  unfold K
  simp only [Pi.pow_apply]
  field_simp
  push_cast
  ring

/-- If `L'(L'' - 1 - L'^2) = 0` everywhere, then `L` is constant. -/
theorem const_of_K_zero {L L1 L2 : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (h1 : ∀ t, HasDerivAt L (L1 t) t)
    (h2 : ∀ t, HasDerivAt L1 (L2 t) t) (hp : Function.Periodic L c) (h0 : ∀ t, K L1 L2 t = 0) (s t : ℝ) :
    L s = L t := by
  have hp1 := deriv_periodic h1 hp
  have c1 : Continuous L1 := continuous_iff_continuousAt.2 fun t => (h2 t).continuousAt
  have crit : ∀ t, L2 t = 0 → L1 t = 0 := fun t ht => by
    have := h0 t
    unfold K at this
    rw [ht] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · nlinarith [sq_nonneg (L1 t)]
  have ne : (Icc (0:ℝ) c).Nonempty := ⟨0, le_rfl, hc.le⟩
  obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_isMaxOn ne c1.continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_Icc.exists_isMinOn ne c1.continuousOn
  have ha' : ∀ t, L1 t ≤ L1 a := fun t => by
    obtain ⟨y, hy, e⟩ := hp1.exists_mem_Ico₀ hc t
    rw [e]; exact ha ⟨hy.1, hy.2.le⟩
  have hb' : ∀ t, L1 b ≤ L1 t := fun t => by
    obtain ⟨y, hy, e⟩ := hp1.exists_mem_Ico₀ hc t
    rw [e]; exact hb ⟨hy.1, hy.2.le⟩
  have a0 := crit a (IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall ha') (h2 a))
  have b0 := crit b (IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hb') (h2 b))
  have z : ∀ t, L1 t = 0 := fun t => le_antisymm (a0 ▸ ha' t) (b0 ▸ hb' t)
  exact is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => by rw [(h1 t).deriv, z t]) s t

/-- If `L` is not constant, the derivative of `|∇F|` takes both signs. -/
theorem K_signs {L L1 L2 : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (h1 : ∀ t, HasDerivAt L (L1 t) t)
    (h2 : ∀ t, HasDerivAt L1 (L2 t) t) (hp : Function.Periodic L c) (hn : ¬ ∀ s t, L s = L t) :
    (∃ s, 0 < K L1 L2 s) ∧ ∃ s, K L1 L2 s < 0 := by
  have hp1 := deriv_periodic h1 hp
  set M : ℝ → ℝ := fun t => Real.log (1 + L1 t ^ 2) / 2 - L t with hM
  have hMd := K_deriv h1 h2
  have hMp : Function.Periodic M c := fun t => by simp only [hM, hp t, hp1 t]
  have fin : (∀ s t, M s = M t) → False := fun h => hn <| const_of_K_zero hc h1 h2 hp fun t => by
    have e : M = fun _ => M 0 := funext fun s => h s 0
    have d := hMd t
    rw [show (fun t => Real.log (1 + L1 t ^ 2) / 2 - L t) = fun _ => M 0 from e] at d
    have := d.unique (hasDerivAt_const t (M 0))
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · nlinarith [sq_nonneg (L1 t)]
  constructor
  · by_contra H
    push Not at H
    refine fin fun s t => ?_
    have : Monotone fun t => - M t := monotone_of_hasDerivAt_nonneg (fun t => (hMd t).neg) fun t => by
      simpa using div_nonpos_of_nonpos_of_nonneg (H t) (by positivity)
    have := periodic_monotone_const hc this (fun t => by simp only [hMp t]) s t
    exact neg_injective this
  · by_contra H
    push Not at H
    exact fin <| periodic_monotone_const hc
      (monotone_of_hasDerivAt_nonneg hMd fun t => div_nonneg (H t) (by positivity)) hMp

/-! ### Slow functions and the closing condition -/

/-- All difference quotients of `τ` are in `[(1 - ε) m, m]`. -/
def Slow (τ : ℝ → ℝ) (ε m : ℝ) : Prop :=
  ∀ u v : ℝ, u ≤ v → (1 - ε) * m * (v - u) ≤ τ v - τ u ∧ τ v - τ u ≤ m * (v - u)

theorem Slow.abs {τ : ℝ → ℝ} {ε m : ℝ} (h : Slow τ ε m) (hε : ε ≤ 1) (hm : 0 ≤ m) (u v : ℝ) :
    |τ u - τ v| ≤ m * |u - v| := by
  have key : ∀ u v, u ≤ v → |τ v - τ u| ≤ m * |v - u| := fun u v huv => by
    obtain ⟨h1, h2⟩ := h u v huv
    have : 0 ≤ (1 - ε) * m * (v - u) := mul_nonneg (mul_nonneg (by linarith) hm) (by linarith)
    rw [abs_of_nonneg (this.trans h1), abs_of_nonneg (by linarith : 0 ≤ v - u)]
    exact h2
  rcases le_total u v with h' | h'
  · rw [abs_sub_comm, abs_sub_comm u]; exact key u v h'
  · exact key v u h'

theorem Slow.continuous {τ : ℝ → ℝ} {ε m : ℝ} (h : Slow τ ε m) (hε : ε ≤ 1) (hm : 0 ≤ m) : Continuous τ :=
  (LipschitzWith.of_dist_le_mul (K := m.toNNReal) fun u v => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal m hm]; exact h.abs hε hm u v).continuous

/-- The logarithm of `A(s + x) / A(s)` for the arm `A(t) = e^{L(t) - τ(t) + it}`. -/
noncomputable def Z (L τ : ℝ → ℝ) (s x : ℝ) : ℂ := ((L (s + x) - L s - (τ (s + x) - τ s) : ℝ) : ℂ) + (x : ℂ) * I

/-- `Psi L τ s w = 0` means that `A(s) e^w` is on the next turn of the arm `A(t) = e^{L(t) - τ(t) + it}`. -/
noncomputable def Psi (L τ : ℝ → ℝ) (s : ℝ) (w : ℂ) : ℝ :=
  L (s + w.im) - L s - w.re - (τ (s + 2 * Real.pi + w.im) - τ s)

theorem Z_re (L τ : ℝ → ℝ) (s x : ℝ) : (Z L τ s x).re = L (s + x) - L s - (τ (s + x) - τ s) := by
  simp [Z]

theorem Z_im (L τ : ℝ → ℝ) (s x : ℝ) : (Z L τ s x).im = x := by simp [Z]

theorem Z_zero (L τ : ℝ → ℝ) (s : ℝ) : Z L τ s 0 = 0 := by simp [Z]

theorem Z_continuous {L τ : ℝ → ℝ} (hL : Continuous L) (hτ : Continuous τ) {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) : Continuous fun a => Z L τ (f a) (g a) := by
  unfold Z
  fun_prop

/-- The error polynomial of the closing condition. -/
theorem poly_small (p q : ℝ) {η : ℝ} (hη : 0 < η) : ∃ κ > 0, ∀ x a b c d : ℝ, |x| ≤ κ → |a| ≤ κ → |b| ≤ κ →
    |c| ≤ κ → |d| ≤ κ →
    |p * (1 - (p + a) ^ 2 + c) + q / 2 * ((p + a + b + 1 + x * (1 - (p + a) ^ 2 + c)) ^ 2 - (p + a + b) ^ 2 - 1)
      - 2 * (p + a) + d - p * (q - 1 - p ^ 2)| < η := by
  set f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun v => |p * (1 - (p + v.2.1) ^ 2 + v.2.2.2.1) + q / 2 * ((p + v.2.1 + v.2.2.1 + 1 +
      v.1 * (1 - (p + v.2.1) ^ 2 + v.2.2.2.1)) ^ 2 - (p + v.2.1 + v.2.2.1) ^ 2 - 1)
      - 2 * (p + v.2.1) + v.2.2.2.2 - p * (q - 1 - p ^ 2)| with hf
  have c1 : Continuous f := by fun_prop
  have h0 : f 0 < η := by
    have : f 0 = |0| := by simp only [hf, Prod.fst_zero, Prod.snd_zero]; congr 1; ring
    rw [this, abs_zero]; exact hη
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (c1.continuousAt.eventually_lt continuousAt_const h0)
  refine ⟨r / 2, by positivity, fun x a b c d hx ha hb hc hd => @h (x, a, b, c, d) ?_⟩
  have hr' : r / 2 < r := by linarith
  rw [dist_zero_right]
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact max_lt (hx.trans_lt hr') (max_lt (ha.trans_lt hr') (max_lt (hb.trans_lt hr')
    (max_lt (hc.trans_lt hr') (hd.trans_lt hr'))))

/-- The conclusion of `mono`. -/
def MonoProp (L : ℝ → ℝ) (N r : ℝ) : Prop :=
  ∀ τ ε m, Slow τ ε m → ε ≤ 1 → 0 ≤ m → m ≤ r → ∀ s x y : ℝ, 0 ≤ x → x ≤ y → y ≤ r →
    (y - x) / 2 ≤ Psi L τ s (E3 (Z L τ s y)) - Psi L τ s (E3 (Z L τ s x)) ∧
    ‖Z L τ s y - Z L τ s x‖ ≤ N * (y - x) ∧ ‖E3 (Z L τ s y) - E3 (Z L τ s x)‖ ≤ N * (y - x)

/-- The fourth vertex moves inwards with speed at least `1/2` when the first side grows. -/
theorem mono {L L1 : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (h1 : ∀ t, HasDerivAt L (L1 t) t) (hL1 : Continuous L1)
    (hp : Function.Periodic L c) :
    ∃ N ≥ 1, (∀ t, |L1 t| ≤ N) ∧ ∃ r > 0, MonoProp L N r := by
  obtain ⟨B, hB, bB⟩ := periodic_bdd hc hL1 (deriv_periodic h1 hp)
  set N := B + 2 with hN
  set κ := min (1 / 2) (1 / (2 * (5 * N + B * (2 + N)))) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ2 : κ * (5 * N + B * (2 + N)) ≤ 1 / 2 := by
    have : κ ≤ 1 / (2 * (5 * N + B * (2 + N))) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨r1, hr1, t1⟩ := taylor1 hc h1 hL1 hp hκ0
  obtain ⟨r3, hr3, t3⟩ := E3_small hκ0
  refine ⟨2 * N, by linarith, fun t => (bB t).trans (by linarith), min κ (min r1 (min (r3 / N) (r1 / (2 * N)))),
    by positivity, fun τ ε m hτ hε hm hmr => ?_⟩
  have hmκ : m ≤ κ := hmr.trans (min_le_left _ _)
  have step1 : ∀ s x y : ℝ, 0 ≤ x → x ≤ y → y ≤ r1 →
      |(Z L τ s y).re - (Z L τ s x).re - L1 s * (y - x)| ≤ 2 * κ * (y - x) ∧
      ‖Z L τ s y - Z L τ s x‖ ≤ N * (y - x) := fun s x y hx hxy hy => by
    have e0 : |y - x| = y - x := abs_of_nonneg (by linarith)
    have a1 := t1 s y x (by rw [abs_of_nonneg (by linarith)]; exact hy)
      (by rw [abs_of_nonneg hx]; linarith)
    have a2 := hτ.abs hε hm (s + y) (s + x)
    rw [show s + y - (s + x) = y - x by ring] at a2
    rw [e0] at a1 a2
    have a3 : |(Z L τ s y).re - (Z L τ s x).re - L1 s * (y - x)| ≤ 2 * κ * (y - x) := by
      rw [Z_re, Z_re]
      calc _ = |(L (s + y) - L (s + x) - L1 s * (y - x)) - (τ (s + y) - τ (s + x))| := by congr 1; ring
        _ ≤ κ * (y - x) + m * (y - x) := (abs_sub _ _).trans (add_le_add a1 a2)
        _ ≤ κ * (y - x) + κ * (y - x) := by gcongr
        _ = _ := by ring
    refine ⟨a3, ?_⟩
    have a4 : |L1 s * (y - x)| ≤ B * (y - x) := by
      rw [abs_mul, e0]; exact mul_le_mul_of_nonneg_right (bB s) (by linarith)
    have a5 : |(Z L τ s y).re - (Z L τ s x).re| ≤ (B + 1) * (y - x) := by
      calc _ = |((Z L τ s y).re - (Z L τ s x).re - L1 s * (y - x)) + L1 s * (y - x)| := by congr 1; ring
        _ ≤ 2 * κ * (y - x) + B * (y - x) := (abs_add_le _ _).trans (add_le_add a3 a4)
        _ ≤ 2 * (1 / 2) * (y - x) + B * (y - x) := by gcongr
        _ = _ := by ring
    calc _ ≤ |(Z L τ s y - Z L τ s x).re| + |(Z L τ s y - Z L τ s x).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (B + 1) * (y - x) + (y - x) := by
        refine add_le_add ?_ ?_
        · rw [Complex.sub_re]; exact a5
        · rw [Complex.sub_im, Z_im, Z_im, e0]
      _ = _ := by rw [hN]; ring
  have rad : ∀ s x : ℝ, 0 ≤ x → x ≤ min κ (min r1 (min (r3 / N) (r1 / (2 * N)))) →
      x ≤ r1 ∧ ‖Z L τ s x‖ ≤ r3 ∧ ‖E3 (Z L τ s x)‖ ≤ r1 := fun s x hx hxr => by
    have b1 : x ≤ r1 := hxr.trans ((min_le_right _ _).trans (min_le_left _ _))
    have b2 : x ≤ r3 / N := hxr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have b3 : x ≤ r1 / (2 * N) := hxr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at b2 b3
    have b4 := (step1 s 0 x le_rfl hx b1).2
    rw [Z_zero, sub_zero, sub_zero] at b4
    have b5 : ‖Z L τ s x‖ ≤ r3 := by linarith
    refine ⟨b1, b5, ?_⟩
    have b6 := t3 (Z L τ s x) 0 b5 (by simpa using hr3.le)
    rw [E3_zero, sub_zero, sub_zero] at b6
    calc _ = ‖(E3 (Z L τ s x) - I * Z L τ s x) + I * Z L τ s x‖ := by congr 1; ring
      _ ≤ κ * ‖Z L τ s x‖ + ‖Z L τ s x‖ := (norm_add_le _ _).trans (add_le_add b6 (by simp))
      _ ≤ 1 * ‖Z L τ s x‖ + ‖Z L τ s x‖ := by gcongr; linarith
      _ ≤ _ := by linarith
  intro s x y hx hxy hy
  obtain ⟨x1, x2, x3⟩ := rad s x hx (hxy.trans hy)
  obtain ⟨y1, y2, y3⟩ := rad s y (hx.trans hxy) hy
  obtain ⟨z1, z2⟩ := step1 s x y hx hxy y1
  have d0 : 0 ≤ y - x := by linarith
  set d := y - x with hd
  set w := E3 (Z L τ s y) with hw
  set v := E3 (Z L τ s x) with hv
  set f := w - v - I * (Z L τ s y - Z L τ s x) with hf
  have f1 : ‖f‖ ≤ κ * (N * d) := (t3 _ _ y2 x2).trans (by gcongr)
  have fre : f.re = w.re - v.re + d := by
    simp [hf, Complex.sub_re, Complex.mul_re, Z_im, hd]
    ring
  have fim : f.im = w.im - v.im - ((Z L τ s y).re - (Z L τ s x).re) := by
    simp [hf, Complex.sub_im, Complex.mul_im]
  have f2 := (Complex.abs_re_le_norm f).trans f1
  have f3 := (Complex.abs_im_le_norm f).trans f1
  have wv : ‖w - v‖ ≤ 2 * N * d := by
    calc _ = ‖f + I * (Z L τ s y - Z L τ s x)‖ := by rw [hf]; congr 1; ring
      _ ≤ κ * (N * d) + N * d := (norm_add_le _ _).trans (add_le_add f1 (by simpa using z2))
      _ ≤ 1 * (N * d) + N * d := by gcongr; linarith
      _ = _ := by ring
  have wvi : |w.im - v.im| ≤ 2 * N * d := by
    have := (Complex.abs_im_le_norm (w - v)).trans wv
    rwa [Complex.sub_im] at this
  refine ⟨?_, z2.trans (by nlinarith), wv⟩
  have l1 := t1 s w.im v.im ((Complex.abs_im_le_norm w).trans y3) ((Complex.abs_im_le_norm v).trans x3)
  have l2 := hτ.abs hε hm (s + 2 * Real.pi + w.im) (s + 2 * Real.pi + v.im)
  rw [show s + 2 * Real.pi + w.im - (s + 2 * Real.pi + v.im) = w.im - v.im by ring] at l2
  have l1' : |L (s + w.im) - L (s + v.im) - L1 s * (w.im - v.im)| ≤ κ * (2 * N * d) := l1.trans (by gcongr)
  have l2' : |τ (s + 2 * Real.pi + w.im) - τ (s + 2 * Real.pi + v.im)| ≤ κ * (2 * N * d) := l2.trans (by gcongr)
  -- the product `L1 s * (w.im - v.im)`
  have l3 : -(B * (κ * (2 + N) * d)) ≤ L1 s * (w.im - v.im - L1 s * d) := by
    have g1 : |w.im - v.im - L1 s * d| ≤ κ * (2 + N) * d := by
      calc _ = |f.im + ((Z L τ s y).re - (Z L τ s x).re - L1 s * d)| := by rw [fim]; congr 1; ring
        _ ≤ κ * (N * d) + 2 * κ * d := (abs_add_le _ _).trans (add_le_add f3 z1)
        _ = _ := by ring
    have g2 : |L1 s * (w.im - v.im - L1 s * d)| ≤ B * (κ * (2 + N) * d) := by
      rw [abs_mul]; exact mul_le_mul (bB s) g1 (abs_nonneg _) hB.le
    exact (abs_le.1 g2).1
  have l4 : Psi L τ s w - Psi L τ s v = (L (s + w.im) - L (s + v.im) - L1 s * (w.im - v.im)) +
      L1 s * (w.im - v.im - L1 s * d) + L1 s ^ 2 * d + d - f.re -
      (τ (s + 2 * Real.pi + w.im) - τ (s + 2 * Real.pi + v.im)) := by
    rw [fre]; unfold Psi; ring
  have l5 := mul_le_mul_of_nonneg_right hκ2 d0
  have l6 : 0 ≤ L1 s ^ 2 * d := by positivity
  rw [l4]
  linarith [(abs_le.1 l1').1, (abs_le.1 l2').2, (abs_le.1 f2).2]

/-! ### Expansion of the closing condition -/

theorem aux_b2 {κ N x z b2 b3 : ℝ} (hκ : κ ≤ 1) (hx : 0 < x) (hx1 : x ≤ 1) (hz : |z| ≤ N * x)
    (h3 : |b3| ≤ N * x) (h : |b2 - b3 - x - (x ^ 2 - z ^ 2)| ≤ κ * N ^ 2 * x ^ 2) :
    |b2 - b3 - x| ≤ (1 + 2 * N ^ 2) * x ^ 2 ∧ |b2| ≤ (2 + N + 2 * N ^ 2) * x := by
  have h' : z ^ 2 ≤ N ^ 2 * x ^ 2 := by
    rw [← sq_abs, ← mul_pow]; gcongr
  have h'' : κ * N ^ 2 * x ^ 2 ≤ 1 * N ^ 2 * x ^ 2 := by gcongr
  have hzz := sq_nonneg z
  have hxx := sq_nonneg x
  have key : |b2 - b3 - x| ≤ (1 + 2 * N ^ 2) * x ^ 2 := by
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  refine ⟨key, ?_⟩
  have hxx : x ^ 2 ≤ x := by rw [pow_two]; exact mul_le_of_le_one_left hx.le hx1
  have g : (1 + 2 * N ^ 2) * x ^ 2 ≤ (1 + 2 * N ^ 2) * x := by gcongr
  rw [abs_le] at key h3 ⊢
  constructor <;> linarith [key.1, key.2, h3.1, h3.2]

theorem aux_tau {τ : ℝ → ℝ} {ε m ρ M C x b δ u : ℝ} (hτ : Slow τ ε m) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hm : 0 ≤ m)
    (hε : ε ≤ ρ) (hmρ : m ≤ ρ) (hx : 0 < x) (hM : M * x ≤ 1) (hδ : |δ| ≤ M * x ^ 2) (hC : m ≤ C * x) :
    |(τ (b + x + δ) - τ b) - (τ (u + x) - τ u)| ≤ ρ * (M + C) * x ^ 2 := by
  have o2 : M * x ^ 2 ≤ x := by
    calc _ = M * x * x := by ring
      _ ≤ 1 * x := by gcongr
      _ = x := one_mul x
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  obtain ⟨g1, g2⟩ := hτ b (b + x + δ) (by linarith)
  obtain ⟨g3, g4⟩ := hτ u (u + x) (by linarith)
  rw [show b + x + δ - b = x + δ by ring] at g1 g2
  rw [show u + x - u = x by ring] at g3 g4
  have hρ : 0 ≤ ρ := hm.trans hmρ
  have i1 : m * |δ| ≤ ρ * (M * x ^ 2) := by gcongr
  have i2 : ε * m * x ≤ ρ * (C * x) * x := by gcongr
  have i3 : |(1 - ε) * m * δ| ≤ m * |δ| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith) hm)]
    gcongr
    exact mul_le_of_le_one_left hm (by linarith)
  have i5 : m * δ ≤ m * |δ| := by gcongr; exact le_abs_self _
  rw [abs_le]
  constructor
  · linarith [(abs_le.1 i3).1]
  · linarith

theorem aux_m {ε m N x κ b p V a A : ℝ} (h1 : ε ≤ 1 / 2) (hm : 0 ≤ m) (hκ1 : κ ≤ 1)
    (hN : 1 ≤ N) (hb : |b| ≤ N * x) (hb1 : |b| ≤ 1) (hp : |p| ≤ N) (hV : |V - p * b| ≤ κ * |b|) (ha : |a| ≤ N * x)
    (hA : (1 - ε) * m * (2 * Real.pi + b) ≤ A) (e : A = V - a) : m ≤ N * (N + 2) * x := by
  have pi3 := Real.two_le_pi
  have k3 : |p * b| ≤ N * (N * x) := by
    rw [abs_mul]; exact mul_le_mul hp hb (abs_nonneg _) (by linarith)
  have k4 : κ * |b| ≤ 1 * (N * x) := by gcongr
  have k6 : m ≤ (1 - ε) * m * (2 * Real.pi + b) := by
    have g1 : 2 ≤ 2 * Real.pi + b := by linarith [(abs_le.1 hb1).1]
    have g2 : 1 / 2 * m ≤ (1 - ε) * m := by gcongr; linarith
    calc m = 1 / 2 * m * 2 := by ring
      _ ≤ (1 - ε) * m * (2 * Real.pi + b) := mul_le_mul g2 g1 (by norm_num) (mul_nonneg (by linarith) hm)
  linarith [(abs_le.1 hV).2, (abs_le.1 k3).2, (abs_le.1 ha).1]

/-- The algebra of the expansion. -/
theorem aux_final {p q η κ0 κ C₂ N x z b2 b3 g4 T V1 V2 V3 : ℝ} (hx : 0 < x) (hκ : 0 ≤ κ) (hN : 0 ≤ N)
    (hκA : κ * (C₂ ^ 2 + 2 * N ^ 2 + N + 2) ≤ κ0) (hxκ : x ≤ κ0)
    (hpoly : ∀ x a b c d : ℝ, |x| ≤ κ0 → |a| ≤ κ0 → |b| ≤ κ0 → |c| ≤ κ0 → |d| ≤ κ0 →
      |p * (1 - (p + a) ^ 2 + c) + q / 2 * ((p + a + b + 1 + x * (1 - (p + a) ^ 2 + c)) ^ 2 - (p + a + b) ^ 2 - 1)
        - 2 * (p + a) + d - p * (q - 1 - p ^ 2)| < η)
    (w1 : |z - p * x| ≤ 2 * κ * x) (w3 : |b3 - z| ≤ κ * N * x) (w5 : |g4| ≤ κ * N ^ 2 * x ^ 2)
    (w6 : |b2 - b3 - x - (x ^ 2 - z ^ 2)| ≤ κ * N ^ 2 * x ^ 2) (w8 : |T| ≤ κ * x ^ 2)
    (l1 : |V1 - p * x - q / 2 * x ^ 2| ≤ κ * x ^ 2) (l3 : |V3 - p * b3 - q / 2 * b3 ^ 2| ≤ κ * N ^ 2 * x ^ 2)
    (l2 : |V2 - p * b2 - q / 2 * b2 ^ 2| ≤ κ * C₂ ^ 2 * x ^ 2) :
    |(V2 - V3 - V1) - (2 * z * x + g4) - T - p * (q - 1 - p ^ 2) * x ^ 2| ≤ η * x ^ 2 := by
  have pow_x : 0 < x ^ 2 := by positivity
  have p1 : 0 ≤ κ * C₂ ^ 2 := by positivity
  have p2 : 0 ≤ κ * N ^ 2 := by positivity
  have p3 : 0 ≤ κ * N := by positivity
  set H1 := V1 - p * x - q / 2 * x ^ 2 with hH1
  set H3 := V3 - p * b3 - q / 2 * b3 ^ 2 with hH3
  set H2 := V2 - p * b2 - q / 2 * b2 ^ 2 with hH2
  set g5 := b2 - b3 - x - (x ^ 2 - z ^ 2) with hg5
  have key := hpoly x (z / x - p) ((b3 - z) / x) (g5 / x ^ 2) ((H2 - H3 - H1 - g4 - T) / x ^ 2)
    (by rw [abs_of_pos hx]; exact hxκ)
    (by
      rw [show z / x - p = (z - p * x) / x by field_simp, abs_div, abs_of_pos hx, div_le_iff₀ hx]
      refine w1.trans ?_
      gcongr
      linarith)
    (by
      rw [abs_div, abs_of_pos hx, div_le_iff₀ hx]
      refine w3.trans ?_
      gcongr
      linarith)
    (by
      rw [abs_div, abs_of_pos pow_x, div_le_iff₀ pow_x]
      refine w6.trans ?_
      gcongr
      linarith)
    (by
      rw [abs_div, abs_of_pos pow_x, div_le_iff₀ pow_x]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hκA pow_x.le)
      have : κ * (C₂ ^ 2 + 2 * N ^ 2 + N + 2) * x ^ 2 = κ * C₂ ^ 2 * x ^ 2 + κ * N ^ 2 * x ^ 2 + κ * N ^ 2 * x ^ 2 +
        κ * N * x ^ 2 + κ * x ^ 2 + κ * x ^ 2 := by ring
      rw [this]
      have : 0 ≤ κ * N * x ^ 2 := by positivity
      rw [abs_le] at l1 l2 l3 w5 w8 ⊢
      constructor <;> linarith [l1.1, l1.2, l2.1, l2.2, l3.1, l3.2, w5.1, w5.2, w8.1, w8.2])
  have e1 : p + (z / x - p) = z / x := by ring
  have e2 : z / x + (b3 - z) / x = b3 / x := by ring
  have e3 : b3 / x + 1 + x * (1 - (z / x) ^ 2 + g5 / x ^ 2) = b2 / x := by
    rw [hg5]; field_simp; ring
  rw [e1, e2, e3] at key
  have eq : (V2 - V3 - V1) - (2 * z * x + g4) - T - p * (q - 1 - p ^ 2) * x ^ 2 =
      x ^ 2 * (p * (1 - (z / x) ^ 2 + g5 / x ^ 2) + q / 2 * ((b2 / x) ^ 2 - (b3 / x) ^ 2 - 1) - 2 * (z / x) +
          (H2 - H3 - H1 - g4 - T) / x ^ 2 - p * (q - 1 - p ^ 2)) := by
    rw [hH1, hH2, hH3, hg5]
    field_simp
    ring
  rw [eq, abs_mul, abs_of_pos pow_x, mul_comm]
  gcongr

/-- **Second order expansion** of the closing condition: `D = x² (K + o(1))`. -/
theorem expansion {L L1 L2 : ℝ → ℝ} {c N r₀ : ℝ} (hc : 0 < c) (h1 : ∀ t, HasDerivAt L (L1 t) t)
    (h2 : ∀ t, HasDerivAt L1 (L2 t) t) (hL2 : Continuous L2) (hp : Function.Periodic L c) (hN : 1 ≤ N)
    (bN : ∀ t, |L1 t| ≤ N) (hr₀ : 0 < r₀) (hM : MonoProp L N r₀) (p q : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ τ ε m, Slow τ ε m → 0 ≤ ε → ε ≤ r → 0 ≤ m → m ≤ r → ∀ s x : ℝ, L1 s = p → L2 s = q → 0 < x → x ≤ r →
      Psi L τ s (E3 (Z L τ s x)) = 0 → |Psi L τ s (E2 (Z L τ s x)) - p * (q - 1 - p ^ 2) * x ^ 2| ≤ η * x ^ 2 := by
  have hL1 : Continuous L1 := continuous_iff_continuousAt.2 fun t => (h2 t).continuousAt
  obtain ⟨κ0, hκ0, hpoly⟩ := poly_small p q hη
  have N0 : 0 < N := by linarith
  have N2 : 0 ≤ N ^ 2 := by positivity
  set C₂ := 2 + N + 2 * N ^ 2 with hC₂
  have C1 : 1 ≤ C₂ := by linarith
  have CN : N ≤ C₂ := by linarith
  have pC : 0 < C₂ := by linarith
  set A := C₂ ^ 2 + 2 * N ^ 2 + N + 2 with hA
  have A1 : 1 ≤ A := by linarith [sq_nonneg C₂]
  set κ := min 1 (κ0 / A) with hκdef
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκA : κ * A ≤ κ0 := by
    have : κ ≤ κ0 / A := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have κκ : κ ≤ κ0 := (le_mul_of_one_le_right hκ.le A1).trans hκA
  obtain ⟨r1, hr1, t1⟩ := taylor1 hc h1 hL1 hp hκ
  obtain ⟨r2, hr2, t2⟩ := taylor2 hc h1 h2 hL2 hp hκ
  obtain ⟨r3, hr3, t3⟩ := E3_small hκ
  obtain ⟨r4, hr4, t4⟩ := J_small hκ
  set C := N * (N + 2) with hC
  have C0 : 0 < C := by positivity
  have pD : 0 < 1 + 2 * N ^ 2 + C := by positivity
  set ρ := κ / (1 + 2 * N ^ 2 + C) with hρ
  have hρκ : ρ ≤ κ := div_le_self hκ.le (by linarith)
  refine ⟨min (min r₀ (1 / 2)) (min (min (min r1 r2 / C₂) (min r3 r4 / C₂)) (min (1 / C₂) ρ)),
    by positivity, fun τ ε m hτ hε0 hε hm hmr s x hp1 hq1 hx hxr hH => ?_⟩
  have split : ∀ y : ℝ, y ≤ min (min r₀ (1 / 2)) (min (min (min r1 r2 / C₂) (min r3 r4 / C₂))
      (min (1 / C₂) ρ)) → y ≤ r₀ ∧ y ≤ 1 / 2 ∧ C₂ * y ≤ r1 ∧ C₂ * y ≤ r2 ∧ C₂ * y ≤ r3 ∧
        C₂ * y ≤ r4 ∧ C₂ * y ≤ 1 ∧ y ≤ ρ := fun y hy => by
    simp only [le_min_iff, le_div_iff₀' pC] at hy
    tauto
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := split x hxr
  obtain ⟨m0, -, -, -, -, -, -, m7⟩ := split m hmr
  obtain ⟨-, ε1, -, -, -, -, -, ε7⟩ := split ε hε
  clear split hxr hmr hε
  have hM' := (hM τ ε m hτ (by linarith) hm m0 s 0 x le_rfl hx.le x0).2
  rw [Z_zero, E3_zero, sub_zero, sub_zero, sub_zero] at hM'
  obtain ⟨n1, n3⟩ := hM'
  have xN : N * x ≤ C₂ * x := by gcongr
  have xx : x ≤ C₂ * x := le_mul_of_one_le_left hx.le C1
  set z := Z L τ s x with hz
  have zim : z.im = x := Z_im L τ s x
  have zre : z.re = L (s + x) - L s - (τ (s + x) - τ s) := Z_re L τ s x
  have a3N : |(E3 z).re| ≤ N * x := (Complex.abs_re_le_norm _).trans n3
  have b3N : |(E3 z).im| ≤ N * x := (Complex.abs_im_le_norm _).trans n3
  have zN : |z.re| ≤ N * x := (Complex.abs_re_le_norm _).trans n1
  -- `e1`
  have u0 := t1 s x 0 (by rw [abs_of_pos hx]; linarith) (by simpa using hr1.le)
  rw [add_zero, sub_zero, abs_of_pos hx, hp1] at u0
  have v0 := hτ.abs (by linarith) hm (s + x) s
  rw [add_sub_cancel_left, abs_of_pos hx] at v0
  have mκ : m ≤ κ := m7.trans hρκ
  have w1 : |z.re - p * x| ≤ 2 * κ * x := by
    rw [zre]
    calc _ = |(L (s + x) - L s - p * x) - (τ (s + x) - τ s)| := by congr 1; ring
      _ ≤ κ * x + m * x := (abs_sub _ _).trans (add_le_add u0 v0)
      _ ≤ κ * x + κ * x := by gcongr
      _ = _ := by ring
  -- `e3`
  have w3 : |(E3 z).im - z.re| ≤ κ * N * x := by
    have h := t3 z 0 (by linarith) (by simpa using hr3.le)
    rw [E3_zero, sub_zero, sub_zero] at h
    have h' := (Complex.abs_im_le_norm _).trans h
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h'
    exact h'.trans (by rw [mul_assoc]; gcongr)
  -- `e4`, `e5`
  have w4 := t4 z (by linarith)
  have w4' : κ * ‖z‖ ^ 2 ≤ κ * N ^ 2 * x ^ 2 := by
    calc _ ≤ κ * (N * x) ^ 2 := by gcongr
      _ = _ := by ring
  have w5 : |(E2 z).re - (E3 z).re - z.re - 2 * z.re * x| ≤ κ * N ^ 2 * x ^ 2 := by
    have h' := (Complex.abs_re_le_norm _).trans (w4.trans w4')
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      pow_two z, Complex.mul_im, zero_sub, zim] at h'
    convert h' using 2
    ring
  have w6 : |(E2 z).im - (E3 z).im - x - (x ^ 2 - z.re ^ 2)| ≤ κ * N ^ 2 * x ^ 2 := by
    have h' := (Complex.abs_im_le_norm _).trans (w4.trans w4')
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      pow_two z, Complex.mul_re, zero_add, zim] at h'
    convert h' using 2
    ring
  obtain ⟨w7, b2N⟩ := aux_b2 hκ1 hx (by linarith) zN b3N w6
  have b31 : |(E3 z).im| ≤ 1 := by linarith
  have k2 := t1 s (E3 z).im 0 (by linarith) (by simpa using hr1.le)
  rw [add_zero, sub_zero] at k2
  have mx : m ≤ C * x := aux_m (V := L (s + (E3 z).im) - L s) (A := τ (s + 2 * Real.pi + (E3 z).im) - τ s)
    (κ := κ) ε1 hm hκ1 hN b3N b31 (bN s) k2 a3N
    (by
      have := (hτ s (s + 2 * Real.pi + (E3 z).im) (by linarith [(abs_le.1 b31).1, Real.two_le_pi])).1
      rwa [show s + 2 * Real.pi + (E3 z).im - s = 2 * Real.pi + (E3 z).im by ring] at this)
    (by unfold Psi at hH; linarith)
  have w8 := aux_tau (b := s + 2 * Real.pi + (E3 z).im) (u := s) hτ hε0 (by linarith) hm ε7 m7 hx
    ((mul_le_mul_of_nonneg_right (by linarith) hx.le).trans x6) w7 mx
  rw [show s + 2 * Real.pi + (E3 z).im + x + ((E2 z).im - (E3 z).im - x) = s + 2 * Real.pi + (E2 z).im by ring,
    hρ, div_mul_cancel₀ _ pD.ne'] at w8
  have l1 := t2 s x (by rw [abs_of_pos hx]; linarith)
  have l3 := t2 s (E3 z).im (by linarith)
  have l2 := t2 s (E2 z).im (by linarith)
  rw [hp1, hq1] at l1 l2 l3
  have l3' : κ * (E3 z).im ^ 2 ≤ κ * N ^ 2 * x ^ 2 := by
    rw [← sq_abs, mul_assoc, ← mul_pow]; gcongr
  have l2' : κ * (E2 z).im ^ 2 ≤ κ * C₂ ^ 2 * x ^ 2 := by
    rw [← sq_abs, mul_assoc, ← mul_pow]; gcongr
  have fin := aux_final hx hκ.le N0.le hκA (x7.trans (hρκ.trans κκ)) hpoly w1 w3 w5 w6 w8 l1 (l3.trans l3') (l2.trans l2')
  convert fin using 2
  have e4 : Psi L τ s (E2 z) = Psi L τ s (E2 z) - Psi L τ s (E3 z) := by rw [hH, sub_zero]
  rw [e4]
  unfold Psi
  linear_combination -zre

/-! ### Two turns contain a square -/

/-- The arm `t ↦ e^{L(t) - τ(t) + it}`. -/
noncomputable def arm (L τ : ℝ → ℝ) (t : ℝ) : ℂ := Complex.exp (((L t - τ t : ℝ) : ℂ) + (t : ℂ) * I)

theorem arm_Z (L τ : ℝ → ℝ) (s x : ℝ) : arm L τ (s + x) = arm L τ s * Complex.exp (Z L τ s x) := by
  unfold arm Z
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem arm_Psi {L τ : ℝ → ℝ} (hp : Function.Periodic L (2 * Real.pi)) {s : ℝ} {w : ℂ} (h : Psi L τ s w = 0) :
    arm L τ (s + 2 * Real.pi + w.im) = arm L τ s * Complex.exp w := by
  unfold arm
  rw [← Complex.exp_add]
  unfold Psi at h
  have e : L (s + 2 * Real.pi + w.im) = L (s + w.im) := by
    rw [show s + 2 * Real.pi + w.im = s + w.im + 2 * Real.pi by ring, hp]
  have e' : L (s + 2 * Real.pi + w.im) - τ (s + 2 * Real.pi + w.im) = L s - τ s + w.re := by rw [e]; linarith
  rw [e', Complex.exp_eq_exp_iff_exists_int]
  refine ⟨1, ?_⟩
  conv_rhs => rw [← Complex.re_add_im w]
  push_cast
  ring

theorem exp_Z_ne {L τ : ℝ → ℝ} {s x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : Complex.exp (Z L τ s x) ≠ 1 := fun h => by
  have := congrArg Complex.im h
  rw [Complex.exp_im, Z_im, Complex.one_im] at this
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.two_le_pi])
  have := mul_pos (Real.exp_pos (Z L τ s x).re) hs
  linarith

/-- Four consecutive vertices of a non-degenerate square in the complex plane, counter-clockwise. -/
def SqC (A B C D : ℂ) : Prop := B ≠ A ∧ C = B + I * (B - A) ∧ D = A + I * (B - A)

theorem square_of_zero {L τ : ℝ → ℝ} (hp : Function.Periodic L (2 * Real.pi)) {s x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (e3 : Complex.exp (E3 (Z L τ s x)) = 1 + I * (Complex.exp (Z L τ s x) - 1))
    (e2 : Complex.exp (E2 (Z L τ s x)) = Complex.exp (Z L τ s x) + I * (Complex.exp (Z L τ s x) - 1))
    (h3 : Psi L τ s (E3 (Z L τ s x)) = 0) (h2 : Psi L τ s (E2 (Z L τ s x)) = 0) :
    SqC (arm L τ s) (arm L τ (s + x)) (arm L τ (s + 2 * Real.pi + (E2 (Z L τ s x)).im))
      (arm L τ (s + 2 * Real.pi + (E3 (Z L τ s x)).im)) := by
  rw [arm_Psi hp h3, arm_Psi hp h2, arm_Z, e3, e2]
  refine ⟨fun h => exp_Z_ne (L := L) (τ := τ) (s := s) hx hx1 ?_, by ring, by ring⟩
  have h0 : arm L τ s ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ h0 (by rw [h, mul_one])

theorem lift_point {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hp : Function.Periodic f c) (s a : ℝ) :
    ∃ t ∈ Icc a (a + c), (∃ k : ℤ, t = s - k • c) ∧ f t = f s :=
  ⟨s - toIcoDiv hc a s • c, by
    have m := toIcoMod_mem_Ico hc a s
    rw [← self_sub_toIcoDiv_zsmul] at m
    exact ⟨m.1, m.2.le⟩, ⟨_, rfl⟩, hp.sub_zsmul_eq _⟩

/-- The slow case for functions defined on the whole line. -/
theorem core {L L1 L2 : ℝ → ℝ} (h1 : ∀ t, HasDerivAt L (L1 t) t) (h2 : ∀ t, HasDerivAt L1 (L2 t) t)
    (hL2 : Continuous L2) (hp : Function.Periodic L (2 * Real.pi)) (hn : ¬ ∀ s t, L s = L t) :
    ∃ ε > 0, ∃ C > 0, ∀ m, 0 < m → m ≤ ε → ∀ τ, Slow τ ε m → ∀ a, ∃ s ∈ Icc a (a + 2 * Real.pi), ∃ x b₂ b₃ : ℝ,
      0 < x ∧ x ≤ C * m ∧ |b₂| ≤ C * m ∧ |b₃| ≤ C * m ∧ ‖arm L τ (s + x) - arm L τ s‖ ≤ C * m * ‖arm L τ s‖ ∧
      SqC (arm L τ s) (arm L τ (s + x)) (arm L τ (s + 2 * Real.pi + b₂)) (arm L τ (s + 2 * Real.pi + b₃)) := by
  have hc : 0 < 2 * Real.pi := Real.two_pi_pos
  have hp1 := deriv_periodic h1 hp
  have hp2 := deriv_periodic h2 hp1
  have cL : Continuous L := continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt
  have cL1 : Continuous L1 := continuous_iff_continuousAt.2 fun t => (h2 t).continuousAt
  obtain ⟨⟨sp, hsp⟩, ⟨sn, hsn⟩⟩ := K_signs hc h1 h2 hp hn
  obtain ⟨N, hN, bN, r₀, hr₀, hM⟩ := mono hc h1 cL1 hp
  obtain ⟨rp, hrp, Ep⟩ := expansion hc h1 h2 hL2 hp hN bN hr₀ hM (L1 sp) (L2 sp) (half_pos hsp)
  obtain ⟨rn, hrn, En⟩ := expansion hc h1 h2 hL2 hp hN bN hr₀ hM (L1 sn) (L2 sn) (half_pos (neg_pos.2 hsn))
  obtain ⟨re, hre, Ee⟩ := exp_E
  obtain ⟨r3, hr3, t3⟩ := E3_small one_pos
  obtain ⟨r2, hr2, t2⟩ := E2_small one_pos
  -- the size of the first side
  set r := min (min r₀ (min rp rn)) (min (min 1 re) (min r3 r2)) / (4 * N) with hr
  have r0 : 0 < r := by positivity
  have r41 : r * (4 * N) ≤ min (min r₀ (min rp rn)) (min (min 1 re) (min r3 r2)) := by
    rw [hr, div_mul_cancel₀ _ (by positivity)]
  have rr : r * (4 * N) ≤ r₀ ∧ r * (4 * N) ≤ rp ∧ r * (4 * N) ≤ rn ∧ r * (4 * N) ≤ 1 ∧ r * (4 * N) ≤ re ∧
      r * (4 * N) ≤ r3 ∧ r * (4 * N) ≤ r2 := by
    simp only [le_min_iff] at r41; tauto
  clear r41
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := rr
  have rN : r ≤ r * N := le_mul_of_one_le_right r0.le hN
  refine ⟨r / 32, by positivity, 64 * N, by positivity, fun m hm hmr τ hτ a => ?_⟩
  have ε1 : r / 32 ≤ 1 := by linarith
  have cτ : Continuous τ := hτ.continuous ε1 hm.le
  have M := hM τ (r / 32) m hτ ε1 hm.le (by linarith)
  have zN : ∀ s x, 0 ≤ x → x ≤ r → ‖Z L τ s x‖ ≤ N * x := fun s x hx hxr => by
    have := (M s 0 x le_rfl hx (by linarith)).2.1
    rwa [Z_zero, sub_zero, sub_zero] at this
  have xN : ∀ x, 0 ≤ x → x ≤ r → N * x ≤ r * N := fun x hx hxr => by rw [mul_comm]; gcongr
  have cE3 : ContinuousOn E3 (Metric.closedBall 0 (r * N)) := by
    refine LipschitzOnWith.continuousOn (K := 2) (LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_)
    have hz' : ‖z‖ ≤ r * N := by simpa using hz
    have hw' : ‖w‖ ≤ r * N := by simpa using hw
    have := t3 z w (by linarith) (by linarith)
    rw [dist_eq_norm, dist_eq_norm]
    calc _ = ‖(E3 z - E3 w - I * (z - w)) + I * (z - w)‖ := by congr 1; ring
      _ ≤ 1 * ‖z - w‖ + ‖z - w‖ := (norm_add_le _ _).trans (add_le_add this (by simp))
      _ = _ := by push_cast; ring
  have E2lip : ∀ z w : ℂ, ‖z‖ ≤ r * N → ‖w‖ ≤ r * N → ‖E2 z - E2 w‖ ≤ 3 * ‖z - w‖ := fun z w hz' hw' => by
    have := t2 z w (by linarith) (by linarith)
    have n2 : ‖(1 + I) * (z - w)‖ ≤ 2 * ‖z - w‖ := by
      rw [norm_mul]; gcongr
      exact (norm_add_le _ _).trans (by simp; norm_num)
    calc _ = ‖(E2 z - E2 w - (1 + I) * (z - w)) + (1 + I) * (z - w)‖ := by congr 1; ring
      _ ≤ 1 * ‖z - w‖ + 2 * ‖z - w‖ := (norm_add_le _ _).trans (add_le_add this n2)
      _ = _ := by ring
  have cE2 : ContinuousOn E2 (Metric.closedBall 0 (r * N)) :=
    LipschitzOnWith.continuousOn (K := 3) (LipschitzOnWith.of_dist_le_mul fun z hz w hw => by
      rw [dist_eq_norm, dist_eq_norm]
      exact E2lip z w (by simpa using hz) (by simpa using hw))
  have cPsi : ∀ {X : Type} [TopologicalSpace X] {f : X → ℝ} {g : X → ℂ} {S : Set X}, Continuous f →
      ContinuousOn g S → ContinuousOn (fun y => Psi L τ (f y) (g y)) S := fun {X} _ {f g S} hf hg => by
    unfold Psi
    have hf' : ContinuousOn f S := hf.continuousOn
    have g1 : ContinuousOn (fun y => (g y).im) S := Complex.continuous_im.comp_continuousOn hg
    have g2 : ContinuousOn (fun y => (g y).re) S := Complex.continuous_re.comp_continuousOn hg
    exact ((((cL.comp_continuousOn (hf'.add g1)).sub (cL.comp_continuousOn hf')).sub g2).sub
      ((cτ.comp_continuousOn ((hf'.add continuousOn_const).add g1)).sub (cτ.comp_continuousOn hf')))
  -- the first side as a function of the first vertex
  have pi4 := Real.pi_le_four
  have ex : ∀ s, ∃ x, 0 < x ∧ x ≤ r ∧ x ≤ 16 * m ∧ Psi L τ s (E3 (Z L τ s x)) = 0 := fun s => by
    obtain ⟨g1, g2⟩ := hτ s (s + 2 * Real.pi) (by linarith)
    have g0 : 0 < (1 - r / 32) * m * (s + 2 * Real.pi - s) := by
      have : 0 < 1 - r / 32 := by linarith
      have : 0 < s + 2 * Real.pi - s := by linarith
      positivity
    have P0 : Psi L τ s (E3 (Z L τ s 0)) = -(τ (s + 2 * Real.pi) - τ s) := by
      rw [Z_zero, E3_zero]; unfold Psi; simp
    have g3 : m * (s + 2 * Real.pi - s) ≤ 8 * m := by
      rw [add_sub_cancel_left, mul_comm]; gcongr; linarith
    have Pr := (M s 0 r le_rfl r0.le (by linarith)).1
    have cont : ContinuousOn (fun x => Psi L τ s (E3 (Z L τ s x))) (Icc 0 r) := by
      refine cPsi continuous_const (cE3.comp
        (Z_continuous cL cτ continuous_const continuous_id).continuousOn fun x hx => ?_)
      simpa using (zN s x hx.1 hx.2).trans (xN x hx.1 hx.2)
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc r0.le cont (show (0:ℝ) ∈ Icc _ _ from ⟨by simp only [P0]; linarith,
      by linarith⟩)
    have x0 : x ≠ 0 := fun h => by
      rw [h] at hx0
      simp only [P0] at hx0
      linarith
    refine ⟨x, lt_of_le_of_ne hx.1 x0.symm, hx.2, ?_, hx0⟩
    have := (M s 0 x le_rfl hx.1 (by linarith [hx.2])).1
    simp only at hx0
    rw [hx0, P0] at this
    linarith
  choose x x0 xr xm hx using ex
  have cx : Continuous x := by
    refine continuous_iff_continuousAt.2 fun s₀ => ?_
    have c1 : Continuous fun s => Psi L τ s (E3 (Z L τ s (x s₀))) := by
      rw [← continuousOn_univ]
      refine cPsi continuous_id (cE3.comp
        (Z_continuous cL cτ continuous_id continuous_const).continuousOn fun s _ => ?_)
      simpa using (zN s (x s₀) (x0 s₀).le (xr s₀)).trans (xN _ (x0 s₀).le (xr s₀))
    have c2 : Tendsto (fun s => 2 * |Psi L τ s (E3 (Z L τ s (x s₀)))|) (𝓝 s₀) (𝓝 0) := by
      have := ((c1.abs).const_mul 2).tendsto s₀
      rwa [hx s₀, abs_zero, mul_zero] at this
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) c2)
    rw [Real.dist_eq]
    rcases le_total (x s) (x s₀) with h | h
    · have := (M s (x s) (x s₀) (x0 s).le h (by linarith [xr s₀])).1
      rw [hx s] at this
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith [le_abs_self (Psi L τ s (E3 (Z L τ s (x s₀))))]
    · have := (M s (x s₀) (x s) (x0 s₀).le h (by linarith [xr s])).1
      rw [hx s] at this
      rw [abs_of_nonneg (by linarith)]
      linarith [neg_abs_le (Psi L τ s (E3 (Z L τ s (x s₀))))]
  have cD : Continuous fun s => Psi L τ s (E2 (Z L τ s (x s))) := by
    rw [← continuousOn_univ]
    refine cPsi continuous_id (cE2.comp (Z_continuous cL cτ continuous_id cx).continuousOn fun s _ => ?_)
    simpa using (zN s (x s) (x0 s).le (xr s)).trans (xN _ (x0 s).le (xr s))
  -- the two signs
  obtain ⟨tp, mp, ⟨kp, ep⟩, -⟩ := lift_point hc hp sp a
  obtain ⟨tn, mn, ⟨kn, en⟩, -⟩ := lift_point hc hp sn a
  have dp := Ep τ (r / 32) m hτ (by positivity) (by linarith) hm.le (by linarith) tp (x tp)
    (by rw [ep, hp1.sub_zsmul_eq]) (by rw [ep, hp2.sub_zsmul_eq]) (x0 tp) (by linarith [xr tp]) (hx tp)
  have dn := En τ (r / 32) m hτ (by positivity) (by linarith) hm.le (by linarith) tn (x tn)
    (by rw [en, hp1.sub_zsmul_eq]) (by rw [en, hp2.sub_zsmul_eq]) (x0 tn) (by linarith [xr tn]) (hx tn)
  have sp' : 0 ≤ Psi L τ tp (E2 (Z L τ tp (x tp))) := by
    have : 0 ≤ K L1 L2 sp / 2 * x tp ^ 2 := by positivity
    have := (abs_le.1 dp).1
    unfold K at *
    linarith
  have sn' : Psi L τ tn (E2 (Z L τ tn (x tn))) ≤ 0 := by
    have : 0 ≤ -K L1 L2 sn / 2 * x tn ^ 2 := by have := neg_pos.2 hsn; positivity
    have := (abs_le.1 dn).2
    unfold K at *
    linarith
  obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc (f := fun s => Psi L τ s (E2 (Z L τ s (x s)))) (a := tn) (b := tp)
    cD.continuousOn (by rw [uIcc_of_le (sn'.trans sp')]; exact ⟨sn', sp'⟩)
  have hsa : s ∈ Icc a (a + 2 * Real.pi) := (uIcc_subset_Icc mn mp) hs
  have z1 := zN s (x s) (x0 s).le (xr s)
  have z2 := xN (x s) (x0 s).le (xr s)
  obtain ⟨X3, X2⟩ := Ee (Z L τ s (x s)) (by linarith)
  have b3 : |(E3 (Z L τ s (x s))).im| ≤ N * x s := by
    have := (M s 0 (x s) le_rfl (x0 s).le (by linarith [xr s])).2.2
    rw [Z_zero, E3_zero, sub_zero, sub_zero] at this
    exact (Complex.abs_im_le_norm _).trans this
  have b2 : |(E2 (Z L τ s (x s))).im| ≤ 3 * (N * x s) := by
    have := E2lip (Z L τ s (x s)) 0 (z1.trans z2) (by simpa using by positivity)
    rw [E2_zero, sub_zero, sub_zero] at this
    exact (Complex.abs_im_le_norm _).trans (this.trans (by gcongr))
  have Nm : N * x s ≤ N * (16 * m) := by have := xm s; gcongr
  have Nx : x s ≤ N * x s := le_mul_of_one_le_left (x0 s).le hN
  have Nm0 : 0 < N * m := by positivity
  have side : ‖arm L τ (s + x s) - arm L τ s‖ ≤ 64 * N * m * ‖arm L τ s‖ := by
    have h := Complex.norm_exp_sub_one_le (x := Z L τ s (x s)) (by linarith)
    calc _ = ‖Complex.exp (Z L τ s (x s)) - 1‖ * ‖arm L τ s‖ := by rw [arm_Z, ← norm_mul]; congr 1; ring
      _ ≤ 64 * N * m * ‖arm L τ s‖ := by gcongr; linarith
  exact ⟨s, hsa, x s, _, _, x0 s, by linarith, by linarith, by linarith, side,
    square_of_zero hp (x0 s) (by linarith [xr s]) X3 X2 (hx s) hs0⟩

end Nonround

open Nonround Spiral

/-! ### The main theorems -/

namespace Nonround

/-- The logarithm of `g` and its two derivatives. -/
theorem log_data {g : ℝ → ℝ} {c : ℝ} (hg : ContDiff ℝ 2 g) (g0 : ∀ t, 0 < g t) (gp : Function.Periodic g c)
    (gn : ¬ ∀ s t, g s = g t) : ∃ L1 L2 : ℝ → ℝ, (∀ t, HasDerivAt (fun t => Real.log (g t)) (L1 t) t) ∧
      (∀ t, HasDerivAt L1 (L2 t) t) ∧ Continuous L2 ∧ Function.Periodic (fun t => Real.log (g t)) c ∧
      (¬ ∀ s t, Real.log (g s) = Real.log (g t)) ∧ ∀ t, deriv g t = L1 t * g t := by
  have hL : ContDiff ℝ 2 fun t => Real.log (g t) := contDiff_iff_contDiffAt.2 fun t =>
    hg.contDiffAt.log (g0 t).ne'
  have hL1 : ContDiff ℝ 1 (deriv fun t => Real.log (g t)) :=
    (contDiff_succ_iff_deriv (n := 1).1 (by simpa [one_add_one_eq_two] using hL)).2.2
  refine ⟨_, _, fun t => (hL.differentiable (by norm_num) t).hasDerivAt,
    fun t => (hL1.differentiable (by norm_num) t).hasDerivAt, hL1.continuous_deriv_one, fun t => by simp only [gp t],
    fun h => gn fun s t => Real.log_injOn_pos (g0 s) (g0 t) (h s t), fun t => ?_⟩
  have h := ((hg.differentiable (by norm_num) t).hasDerivAt.log (g0 t).ne').deriv
  rw [h, div_mul_cancel₀ _ (g0 t).ne']

theorem arm_eq {g : ℝ → ℝ} (g0 : ∀ t, 0 < g t) (τ : ℝ → ℝ) (t : ℝ) :
    arm (fun t => Real.log (g t)) τ t = ((g t * Real.exp (-τ t) : ℝ) : ℂ) * Complex.exp (t * I) := by
  unfold arm
  rw [Complex.exp_add, ← Complex.ofReal_exp, sub_eq_add_neg, Real.exp_add, Real.exp_log (g0 t)]

/-- Extension of a slow function by slope `m`. -/
theorem extend {τ : ℝ → ℝ} {ε m a b : ℝ} (hab : a ≤ b) (hε : 0 ≤ ε) (hm : 0 ≤ m)
    (h : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → (1 - ε) * m * (v - u) ≤ τ v - τ u ∧ τ v - τ u ≤ m * (v - u)) :
    ∃ τ' : ℝ → ℝ, Slow τ' ε m ∧ ∀ t ∈ Icc a b, τ' t = τ t := by
  refine ⟨fun t => τ (projIcc a b hab t) + m * (t - projIcc a b hab t), fun u v huv => ?_, fun t ht => ?_⟩
  · have h1 : (projIcc a b hab u : ℝ) ≤ projIcc a b hab v := monotone_projIcc hab huv
    have h2 : (projIcc a b hab v : ℝ) - projIcc a b hab u ≤ v - u := by
      simp only [coe_projIcc]
      rcases le_total b u with p | p <;> rcases le_total b v with p' | p' <;>
        simp only [p, p', min_eq_left, min_eq_right] <;>
        rcases max_cases a u with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases max_cases a v with ⟨e', _⟩ | ⟨e', _⟩ <;>
        rcases max_cases a b with ⟨e'', _⟩ | ⟨e'', _⟩ <;> simp only [e, e', e''] <;> linarith
    obtain ⟨g1, g2⟩ := h _ (projIcc a b hab u).2 _ (projIcc a b hab v).2 h1
    have g3 : 0 ≤ ε * m * (v - u - ((projIcc a b hab v : ℝ) - projIcc a b hab u)) :=
      mul_nonneg (mul_nonneg hε hm) (by linarith)
    constructor <;> linarith
  · simp only [projIcc_of_mem hab ht]
    ring

end Nonround

/-- **Slow non-round arms, difference quotients.**  Let `g > 0` be of class `C²`, `2π`-periodic and not constant, and let
`ℓ > 4π`.  There are `ε, C > 0`, depending on `g` and `ℓ` only, such that the arm `r = g(t) e^{-τ(t)}`, `t ∈ [α, α + ℓ]`,
contains the vertices of a non-degenerate square whenever all difference quotients of `τ` are in `[(1 - ε) m, m]` with
`0 < m ≤ ε`.  Two vertices are on one turn, two on the next, and the side is at most `C m` times the distance of the first
vertex from the centre. -/
theorem slow_ring_lipschitz {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (g0 : ∀ t, 0 < g t)
    (gp : Function.Periodic g (2 * Real.pi)) (gn : ¬ ∀ s t, g s = g t) {ℓ : ℝ} (hℓ : 4 * Real.pi < ℓ) :
    ∃ ε > 0, ∃ C > 0, ∀ m, 0 < m → m ≤ ε → ∀ (α : ℝ) (τ : ℝ → ℝ),
      (∀ u ∈ Icc α (α + ℓ), ∀ v ∈ Icc α (α + ℓ), u ≤ v →
        (1 - ε) * m * (v - u) ≤ τ v - τ u ∧ τ v - τ u ≤ m * (v - u)) →
      ∃ t₀ ∈ Icc α (α + ℓ), ∃ t₁ ∈ Icc α (α + ℓ), ∃ t₂ ∈ Icc α (α + ℓ), ∃ t₃ ∈ Icc α (α + ℓ),
        t₀ < t₁ ∧ t₁ - t₀ ≤ C * m ∧ |t₂ - (t₁ + 2 * Real.pi)| ≤ C * m ∧ |t₃ - (t₀ + 2 * Real.pi)| ≤ C * m ∧
        sqd (polar (g t₀ * Real.exp (-τ t₀)) t₀) (polar (g t₁ * Real.exp (-τ t₁)) t₁) ≤
          (C * m * (g t₀ * Real.exp (-τ t₀))) ^ 2 ∧
        IsSquare4 (polar (g t₀ * Real.exp (-τ t₀)) t₀) (polar (g t₁ * Real.exp (-τ t₁)) t₁)
          (polar (g t₂ * Real.exp (-τ t₂)) t₂) (polar (g t₃ * Real.exp (-τ t₃)) t₃) := by
  obtain ⟨L1, L2, h1, h2, c2, hp, hn, -⟩ := log_data hg g0 gp gn
  obtain ⟨ε, hε, C, hC, H⟩ := core h1 h2 c2 hp hn
  set ε' := min ε ((ℓ - 4 * Real.pi) / 2 / C) with hε'
  have pos : 0 < ℓ - 4 * Real.pi := by linarith
  have e0 : 0 < ε' := by positivity
  refine ⟨ε', e0, 2 * C, by positivity, fun m hm hmε α τ hτ => ?_⟩
  have mC : C * m ≤ (ℓ - 4 * Real.pi) / 2 := by
    have := hmε.trans (min_le_right _ _)
    rwa [le_div_iff₀ hC, mul_comm] at this
  have pi0 := Real.pi_pos
  have Cm : 0 < C * m := by positivity
  obtain ⟨τ', hs, he⟩ := extend (by linarith) e0.le hm.le hτ
  have hs' : Slow τ' ε m := fun u v huv => by
    obtain ⟨i1, i2⟩ := hs u v huv
    refine ⟨le_trans ?_ i1, i2⟩
    have : ε' ≤ ε := min_le_left _ _
    have : 0 ≤ v - u := by linarith
    gcongr
  obtain ⟨s, ⟨sa, sb⟩, x, b₂, b₃, x0, x1, hb2, hb3, side, sq⟩ :=
    H m hm (hmε.trans (min_le_left _ _)) τ' hs' (α + (ℓ - 4 * Real.pi) / 2)
  have hb2' := abs_le.1 hb2
  have hb3' := abs_le.1 hb3
  have m0 : s ∈ Icc α (α + ℓ) := ⟨by linarith, by linarith⟩
  have m1 : s + x ∈ Icc α (α + ℓ) := ⟨by linarith, by linarith⟩
  have m2 : s + 2 * Real.pi + b₂ ∈ Icc α (α + ℓ) := ⟨by linarith, by linarith⟩
  have m3 : s + 2 * Real.pi + b₃ ∈ Icc α (α + ℓ) := ⟨by linarith, by linarith⟩
  rw [arm_eq g0, arm_eq g0, arm_eq g0, arm_eq g0, he _ m0, he _ m1, he _ m2, he _ m3] at sq
  rw [arm_eq g0, arm_eq g0, he _ m0, he _ m1] at side
  refine ⟨s, m0, s + x, m1, _, m2, _, m3, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · have p0 : 0 < g s * Real.exp (-τ s) := mul_pos (g0 s) (Real.exp_pos _)
    rw [polar_eq, polar_eq]
    set A := ((g s * Real.exp (-τ s) : ℝ) : ℂ) * Complex.exp (s * I) with hA
    set B := ((g (s + x) * Real.exp (-τ (s + x)) : ℝ) : ℂ) * Complex.exp ((s + x : ℝ) * I) with hB
    have nA : ‖A‖ = g s * Real.exp (-τ s) := by
      rw [hA, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg p0.le]
    have e : sqd (A.re, A.im) (B.re, B.im) = ‖B - A‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [sqd, Complex.sub_re, Complex.sub_im]; ring
    rw [e]
    rw [nA] at side
    have : C * m * (g s * Real.exp (-τ s)) ≤ 2 * C * m * (g s * Real.exp (-τ s)) := by gcongr; linarith
    gcongr
    exact side.trans this
  · rw [polar_eq, polar_eq, polar_eq, polar_eq]
    obtain ⟨n, e2, e3⟩ := sq
    exact square_of_complex (sub_ne_zero.2 n) (by ring) (by rw [e2]; ring) e3

/-- **Slow non-round rings** (second half of `cor:homothetic`).  The arm `r = g(t) e^{-τ(t)}` on an interval of length `6π`
contains the vertices of a square if `τ' ∈ [(1 - ε) m, m]` there, `0 < m ≤ ε`, with `ε` depending on `g` only. -/
theorem slow_ring {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (g0 : ∀ t, 0 < g t)
    (gp : Function.Periodic g (2 * Real.pi)) (gn : ¬ ∀ s t, g s = g t) :
    ∃ ε > 0, ∀ m, 0 < m → m ≤ ε → ∀ (α : ℝ) (τ τ' : ℝ → ℝ),
      (∀ t ∈ Icc α (α + 6 * Real.pi), HasDerivWithinAt τ (τ' t) (Icc α (α + 6 * Real.pi)) t) →
      (∀ t ∈ Icc α (α + 6 * Real.pi), (1 - ε) * m ≤ τ' t ∧ τ' t ≤ m) →
      ∃ t₀ ∈ Icc α (α + 6 * Real.pi), ∃ t₁ ∈ Icc α (α + 6 * Real.pi), ∃ t₂ ∈ Icc α (α + 6 * Real.pi),
        ∃ t₃ ∈ Icc α (α + 6 * Real.pi),
        IsSquare4 (polar (g t₀ * Real.exp (-τ t₀)) t₀) (polar (g t₁ * Real.exp (-τ t₁)) t₁)
          (polar (g t₂ * Real.exp (-τ t₂)) t₂) (polar (g t₃ * Real.exp (-τ t₃)) t₃) := by
  obtain ⟨ε, hε, C, -, H⟩ := slow_ring_lipschitz hg g0 gp gn (ℓ := 6 * Real.pi) (by linarith [Real.pi_pos])
  refine ⟨ε, hε, fun m hm hmε α τ τ' hd hb => ?_⟩
  have hD : Convex ℝ (Icc α (α + 6 * Real.pi)) := convex_Icc α (α + 6 * Real.pi)
  have hc : ContinuousOn τ (Icc α (α + 6 * Real.pi)) := fun t ht => (hd t ht).continuousWithinAt
  have hd' : ∀ t ∈ interior (Icc α (α + 6 * Real.pi)), HasDerivAt τ (τ' t) t := fun t ht =>
    (hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.1 ht)
  have hdf : DifferentiableOn ℝ τ (interior (Icc α (α + 6 * Real.pi))) := fun t ht =>
    (hd' t ht).differentiableAt.differentiableWithinAt
  obtain ⟨t₀, m₀, t₁, m₁, t₂, m₂, t₃, m₃, -, -, -, -, -, sq⟩ := H m hm hmε α τ fun u hu v hv huv =>
    ⟨hD.mul_sub_le_image_sub_of_le_deriv hc hdf
        (fun t ht => by rw [(hd' t ht).deriv]; exact (hb t (interior_subset ht)).1) u hu v hv huv,
      hD.image_sub_le_mul_sub_of_deriv_le hc hdf
        (fun t ht => by rw [(hd' t ht).deriv]; exact (hb t (interior_subset ht)).2) u hu v hv huv⟩
  exact ⟨t₀, m₀, t₁, m₁, t₂, m₂, t₃, m₃, sq⟩

/-- `slow_ring` in the notation of `cor:homothetic`: `r = g ρ` with `0 < -(log ρ)' ≤ ε`, where `-(log ρ)' = -ρ'/ρ` varies by a
factor of at most `1 + ε` on an interval of length `6π`. -/
theorem slow_ring_rho {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (g0 : ∀ t, 0 < g t)
    (gp : Function.Periodic g (2 * Real.pi)) (gn : ¬ ∀ s t, g s = g t) :
    ∃ ε > 0, ∀ (α : ℝ) (ρ ρ' : ℝ → ℝ),
      (∀ t ∈ Icc α (α + 6 * Real.pi), HasDerivWithinAt ρ (ρ' t) (Icc α (α + 6 * Real.pi)) t) →
      (∀ t ∈ Icc α (α + 6 * Real.pi), 0 < ρ t ∧ 0 < -(ρ' t / ρ t) ∧ -(ρ' t / ρ t) ≤ ε) →
      (∀ s ∈ Icc α (α + 6 * Real.pi), ∀ t ∈ Icc α (α + 6 * Real.pi), -(ρ' s / ρ s) ≤ (1 + ε) * -(ρ' t / ρ t)) →
      ∃ t₀ ∈ Icc α (α + 6 * Real.pi), ∃ t₁ ∈ Icc α (α + 6 * Real.pi), ∃ t₂ ∈ Icc α (α + 6 * Real.pi),
        ∃ t₃ ∈ Icc α (α + 6 * Real.pi),
        IsSquare4 (polar (g t₀ * ρ t₀) t₀) (polar (g t₁ * ρ t₁) t₁) (polar (g t₂ * ρ t₂) t₂) (polar (g t₃ * ρ t₃) t₃) := by
  obtain ⟨ε, hε, H⟩ := slow_ring hg g0 gp gn
  set δ := min 1 (ε / 3) with hδ
  have d0 : 0 < δ := by positivity
  have d1 : δ ≤ 1 := min_le_left _ _
  have d2 : δ ≤ ε / 3 := min_le_right _ _
  refine ⟨δ, d0, fun α ρ ρ' hd hb hv => ?_⟩
  have pi0 := Real.pi_pos
  have ma : α ∈ Icc α (α + 6 * Real.pi) := ⟨le_rfl, by linarith⟩
  obtain ⟨-, a1, a2⟩ := hb α ma
  set σ := -(ρ' α / ρ α) with hσ
  obtain ⟨t₀, m₀, t₁, m₁, t₂, m₂, t₃, m₃, sq⟩ := H ((1 + δ) * σ) (by positivity)
    (by
      calc (1 + δ) * σ ≤ (1 + 1) * (ε / 3) := by gcongr; exact a2.trans d2
        _ ≤ ε := by linarith)
    α (fun t => -Real.log (ρ t)) (fun t => -(ρ' t / ρ t))
    (fun t ht => ((hd t ht).log (hb t ht).1.ne').neg)
    (fun t ht => ⟨by
      have h1 := hv α ma t ht
      have h2 : (1 - ε) * ((1 + δ) * (1 + δ)) ≤ 1 := by
        have : (1 - ε) * ((1 + δ) * (1 + δ)) ≤ (1 - 3 * δ) * ((1 + δ) * (1 + δ)) := by gcongr; linarith
        nlinarith [mul_nonneg d0.le d0.le, mul_nonneg (mul_nonneg d0.le d0.le) d0.le]
      have h3 := (hb t ht).2.1
      rcases le_total (1 - ε) 0 with h | h
      · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans h3.le
      · calc (1 - ε) * ((1 + δ) * σ) ≤ (1 - ε) * ((1 + δ) * ((1 + δ) * -(ρ' t / ρ t))) := by gcongr
          _ = (1 - ε) * ((1 + δ) * (1 + δ)) * -(ρ' t / ρ t) := by ring
          _ ≤ 1 * -(ρ' t / ρ t) := by gcongr
          _ = _ := one_mul _, hv t ht α ma⟩)
  simp only [neg_neg] at sq
  rw [Real.exp_log (hb _ m₀).1, Real.exp_log (hb _ m₁).1, Real.exp_log (hb _ m₂).1, Real.exp_log (hb _ m₃).1] at sq
  exact ⟨t₀, m₀, t₁, m₁, t₂, m₂, t₃, m₃, sq⟩

/-- **Homothetic turns** (`cor:homothetic`).  Let `g > 0` be of class `C²`, `2π`-periodic and not constant.  There is `ε > 0`,
depending on `g` only, such that every arm `r = g(t)(R - c t)`, `t ∈ [α, ω]`, with `c > 0`, `α ≥ 0`, `ω ≥ α + 6π` and
`c (1 + ω) ≤ ε R` contains the four vertices of a non-degenerate square. -/
theorem homothetic_ring {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (g0 : ∀ t, 0 < g t)
    (gp : Function.Periodic g (2 * Real.pi)) (gn : ¬ ∀ s t, g s = g t) :
    ∃ ε > 0, ∀ R c α ω : ℝ, 0 < c → 0 ≤ α → α + 6 * Real.pi ≤ ω → c * (1 + ω) ≤ ε * R →
      ∃ t₀ ∈ Icc α ω, ∃ t₁ ∈ Icc α ω, ∃ t₂ ∈ Icc α ω, ∃ t₃ ∈ Icc α ω,
        IsSquare4 (polar (g t₀ * (R - c * t₀)) t₀) (polar (g t₁ * (R - c * t₁)) t₁)
          (polar (g t₂ * (R - c * t₂)) t₂) (polar (g t₃ * (R - c * t₃)) t₃) := by
  obtain ⟨ε, hε, H⟩ := slow_ring_rho hg g0 gp gn
  set δ := min 1 ε / 2 with hδ
  have d0 : 0 < δ := by positivity
  have d1 : δ ≤ 1 / 2 := by have := min_le_left 1 ε; linarith
  have d2 : 2 * δ ≤ ε := by have := min_le_right 1 ε; linarith
  refine ⟨δ, d0, fun R c α ω hc hα hω h => ?_⟩
  have pi0 := Real.pi_pos
  have R0 : 0 < R := by
    have : 0 < δ * R := lt_of_lt_of_le (by have : 0 < 1 + ω := by linarith
                                           positivity) h
    exact (mul_pos_iff_of_pos_left d0).1 this
  have low : ∀ t ≤ α + 6 * Real.pi, R / 2 ≤ R - c * t ∧ 0 < R - c * t := fun t ht => by
    have h1 : c * t ≤ c * (1 + ω) := by gcongr; linarith
    have h2 : δ * R ≤ 1 / 2 * R := by gcongr
    constructor <;> linarith
  have cR : c ≤ δ * R := le_trans (le_mul_of_one_le_right hc.le (by linarith)) h
  have quot : ∀ t, -(-c / (R - c * t)) = c / (R - c * t) := fun t => by rw [neg_div, neg_neg]
  obtain ⟨t₀, m₀, t₁, m₁, t₂, m₂, t₃, m₃, sq⟩ := H α (fun t => R - c * t) (fun _ => -c)
    (fun t _ => (((hasDerivAt_id t).const_mul c).const_sub R).hasDerivWithinAt.congr_deriv (by simp))
    (fun t ht => by
      obtain ⟨l1, l2⟩ := low t ht.2
      rw [quot]
      refine ⟨l2, by positivity, ?_⟩
      rw [div_le_iff₀ l2]
      calc c ≤ δ * R := cR
        _ = 2 * δ * (R / 2) := by ring
        _ ≤ ε * (R - c * t) := by gcongr)
    (fun s hs t ht => by
      obtain ⟨l1, l2⟩ := low t ht.2
      obtain ⟨l3, l4⟩ := low s hs.2
      rw [quot, quot, div_le_iff₀ l4, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ l2]
      have k : R - c * t ≤ (1 + ε) * (R - c * s) := by
        have k1 : ε * (R / 2) ≤ ε * (R - c * s) := by gcongr
        have k2 : 2 * δ * (R / 2) ≤ ε * (R / 2) := by gcongr
        have k3 : c * s ≤ c * (1 + ω) := by gcongr; linarith [hs.2]
        have k4 : 0 ≤ c * t := mul_nonneg hc.le (hα.trans ht.1)
        linarith
      calc c * (R - c * t) ≤ c * ((1 + ε) * (R - c * s)) := by gcongr
        _ = _ := by ring)
  have sub : Icc α (α + 6 * Real.pi) ⊆ Icc α ω := Icc_subset_Icc_right hω
  exact ⟨t₀, sub m₀, t₁, sub m₁, t₂, sub m₂, t₃, sub m₃, sq⟩

/-- The hypotheses are satisfied by the fourfold symmetric curve `r = 2 + cos 4t`. -/
example : ∃ ε > 0, ∀ R c α ω : ℝ, 0 < c → 0 ≤ α → α + 6 * Real.pi ≤ ω → c * (1 + ω) ≤ ε * R →
    ∃ t₀ ∈ Icc α ω, ∃ t₁ ∈ Icc α ω, ∃ t₂ ∈ Icc α ω, ∃ t₃ ∈ Icc α ω,
      IsSquare4 (polar ((2 + Real.cos (4 * t₀)) * (R - c * t₀)) t₀) (polar ((2 + Real.cos (4 * t₁)) * (R - c * t₁)) t₁)
        (polar ((2 + Real.cos (4 * t₂)) * (R - c * t₂)) t₂) (polar ((2 + Real.cos (4 * t₃)) * (R - c * t₃)) t₃) := by
  refine homothetic_ring (g := fun t => 2 + Real.cos (4 * t))
    (contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
    (fun t => by linarith [Real.neg_one_le_cos (4 * t)]) (fun t => ?_) fun h => ?_
  · have := Real.cos_add_nat_mul_two_pi (4 * t) 4
    simp only
    rw [← this]
    push_cast
    ring_nf
  · have := h 0 (Real.pi / 4)
    rw [mul_zero, Real.cos_zero, mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0), Real.cos_pi] at this
    norm_num at this

/-! ### The distance of the centre from the tangent -/

/-- The distance `p = g²/√(g² + g'²)` of `0` from the tangent of `r = g(t)`. -/
noncomputable def tangentDist (g : ℝ → ℝ) (t : ℝ) : ℝ := g t ^ 2 / √(g t ^ 2 + deriv g t ^ 2)

namespace Nonround

theorem tangentDist_eq {g L1 : ℝ → ℝ} (g0 : ∀ t, 0 < g t) (hd : ∀ t, deriv g t = L1 t * g t) :
    tangentDist g = fun t => Real.exp (-(Real.log (1 + L1 t ^ 2) / 2 - Real.log (g t))) := by
  funext t
  have pos : 0 < 1 + L1 t ^ 2 := by positivity
  have e : g t ^ 2 + deriv g t ^ 2 = g t ^ 2 * (1 + L1 t ^ 2) := by rw [hd]; ring
  have h := g0 t
  rw [tangentDist, e, Real.sqrt_mul (by positivity), Real.sqrt_sq h.le, neg_sub, Real.exp_sub, Real.exp_log h,
    ← Real.log_sqrt pos.le, Real.exp_log (Real.sqrt_pos.2 pos)]
  field_simp

end Nonround

/-- If `g` is not constant, the derivative of `p = g²/√(g² + g'²)` takes a positive and a negative value. -/
theorem nonround_gap_signs {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (g0 : ∀ t, 0 < g t)
    (gp : Function.Periodic g (2 * Real.pi)) (gn : ¬ ∀ s t, g s = g t) :
    (∃ t, 0 < deriv (tangentDist g) t) ∧ ∃ t, deriv (tangentDist g) t < 0 := by
  obtain ⟨L1, L2, h1, h2, c2, hp, hn, hd⟩ := log_data hg g0 gp gn
  obtain ⟨⟨s, hs⟩, t, ht⟩ := K_signs Real.two_pi_pos h1 h2 hp hn
  have key : ∀ t, deriv (tangentDist g) t =
      Real.exp (-(Real.log (1 + L1 t ^ 2) / 2 - Real.log (g t))) * -(K L1 L2 t / (1 + L1 t ^ 2)) := fun t => by
    rw [tangentDist_eq g0 hd]
    exact (K_deriv h1 h2 t).neg.exp.deriv
  refine ⟨⟨t, ?_⟩, s, ?_⟩
  · rw [key]
    exact mul_pos (Real.exp_pos _) (neg_pos.2 (div_neg_of_neg_of_pos ht (by positivity)))
  · rw [key]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_neg_of_pos (div_pos hs (by positivity)))

/-- **A curve with constant distance of the tangents from `0` is a circle.**  If `g > 0` is of class `C²` and `2π`-periodic
and `g²/√(g² + g'²)` is constant, then `g` is constant. -/
theorem nonround_gap {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (g0 : ∀ t, 0 < g t) (gp : Function.Periodic g (2 * Real.pi))
    (h : ∀ s t, tangentDist g s = tangentDist g t) (s t : ℝ) : g s = g t := by
  by_contra H
  obtain ⟨⟨u, hu⟩, -⟩ := nonround_gap_signs hg g0 gp fun h' => H (h' s t)
  rw [show tangentDist g = fun _ => tangentDist g 0 from funext fun v => h v 0, deriv_const] at hu
  exact lt_irrefl _ hu


end InscribedSquare

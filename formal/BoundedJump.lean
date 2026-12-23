module

public import ActionFilter
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bounded jumps

The paper's Theorem `thm:jump`.  Let `φ` be continuous and injective on the disc of radius `2`, and let the maps `f n → φ` uniformly there, where
`f n ∘ circ` are Liouville regular curves with primitives `U n` (`IsLimit`, from `ActionFilter.lean`).  Let `J(t₀)` be the oscillation of the `U n` near the
parameter `t₀` that survives in the limit (`jump`; `JumpLt U t₀ b` is `J(t₀) < b` written out, and `jump_lt_iff` says that the two agree).

* `bounded_jump`: if `J(t₀) < ½ · (π/2) c(φ)` for all `t₀`, then `φ ∘ circ` inscribes a square.  Hypothesis from symplectic topology: `ActionBound`
  (Theorem 17.1).
* `bounded_jump_canonical`: the sharp form.  If the `f n ∘ circ` have squares whose actions tend to `± a` modulo `π` (`HasAction`, the
  hypothesis that Theorem `thm:canon` provides with `a = a*(γ)`), and `J(t₀) < ½ min (a, π - a)` for all `t₀`, then `φ ∘ circ` inscribes a square.
  `ActionBound` is not used.
* `enclosed_area`, `IsLimit.area`: the primitive increases by exactly `π` after one turn.  This is proved here, without integrals.  So another choice of the
  four angles modulo `2 π` changes the action by a multiple of `π` (`IsLimit.alt_lift`).  This is needed because the four angles of a small square are
  close to each other only after a shift by multiples of `2 π`.  For the same reason `U n` is a function on the whole line, and `J(0)` compares
  the values just after `0` with the values just before `0`, not with those just before `2 π`.
* `jumpLt_of_coils`, `small_coils`: coils with partial areas in `[-p, q]` have jump at most `p + q`.  So the condition is `p + q < ½ min (a, π - a)`.  If
  coils of both signs accumulate at a point, a bound for `sup |S k|` alone gives only `p + q = 2 sup |S k|`.

The approximations are given as maps of the disc and not only as curves; that curves `γ_n → γ` come from such maps is Lemma `lem:approx`, on paper only.

In `IsAreaDiffeo` "smooth" has to mean `C^∞`, that is `ContDiff ℝ ∞`.  (`ContDiff ℝ ⊤` means analytic in this version of Mathlib.  An analytic map that is
the identity near infinity is the identity, and then `ActionBound` and `IsLimit` would only speak about the circle.)  The proofs in this
file use two derivatives and work with both readings.

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Filter Topology Set
open scoped ENNReal

namespace InscribedSquare.Action

/-! ## The jump of a sequence of primitives -/

/-- `J(t₀) = lim_{δ → 0} limsup_n sup {|U n t - U n s| : |t - t₀|, |s - t₀| < δ}`; the supremum is the diameter of the image of the interval. -/
noncomputable def jump (U : ℕ → ℝ → ℝ) (t₀ : ℝ) : ℝ≥0∞ :=
  ⨅ δ : ℝ, ⨅ _ : 0 < δ, limsup (fun n => Metric.ediam (U n '' Metric.ball t₀ δ)) atTop

/-- `J(t₀) < b`, written out (see `jump_lt_iff`). -/
def JumpLt (U : ℕ → ℝ → ℝ) (t₀ b : ℝ) : Prop :=
  ∃ j < b, ∃ δ > 0, ∀ᶠ n in atTop, ∀ s t, |s - t₀| < δ → |t - t₀| < δ → |U n t - U n s| ≤ j

theorem jump_lt_iff {U : ℕ → ℝ → ℝ} {t₀ b : ℝ} : jump U t₀ < ENNReal.ofReal b ↔ JumpLt U t₀ b := by
  constructor
  · intro h
    obtain ⟨δ, h⟩ := iInf_lt_iff.1 h
    obtain ⟨hδ, h⟩ := iInf_lt_iff.1 h
    obtain ⟨y, h1, h2⟩ := exists_between h
    refine ⟨y.toReal, ENNReal.toReal_lt_of_lt_ofReal h2, δ, hδ, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt h1] with n hn s t hs ht
    have h3 := (Metric.edist_le_ediam_of_mem (mem_image_of_mem (U n) (Metric.mem_ball.2 ht))
      (mem_image_of_mem (U n) (Metric.mem_ball.2 hs))).trans hn.le
    rw [edist_dist, Real.dist_eq] at h3
    exact (ENNReal.ofReal_le_iff_le_toReal (h2.trans_le le_top).ne).1 h3
  · rintro ⟨j, hj, δ, hδ, h⟩
    have hj0 : 0 ≤ j := by
      obtain ⟨n, hn⟩ := h.exists
      simpa using hn t₀ t₀ (by simpa using hδ) (by simpa using hδ)
    refine (iInf₂_le δ hδ).trans_lt (lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_)
      ((ENNReal.ofReal_lt_ofReal_iff (hj0.trans_lt hj)).2 hj))
    filter_upwards [h] with n hn
    refine Metric.ediam_le ?_
    rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hn s t (Metric.mem_ball.1 hs) (Metric.mem_ball.1 ht))

/-- A bound for the jump at all points of a compact set gives a uniform bound. -/
theorem uniform_jump {U : ℕ → ℝ → ℝ} {b : ℝ} {K : Set ℝ} (hK : IsCompact K) (h : ∀ t₀ ∈ K, JumpLt U t₀ b) :
    ∃ j < b, ∃ δ > 0, ∀ᶠ n in atTop, ∀ s ∈ K, ∀ t, |t - s| < δ → |U n t - U n s| ≤ j := by
  refine hK.induction_on (p := fun S => ∃ j < b, ∃ δ > 0, ∀ᶠ n in atTop, ∀ s ∈ S, ∀ t, |t - s| < δ → |U n t - U n s| ≤ j)
    ⟨b - 1, by linarith, 1, one_pos, Eventually.of_forall fun _ _ hs => absurd hs (notMem_empty _)⟩ ?_ ?_ ?_
  · rintro S T hST ⟨j, hj, δ, hδ, h⟩
    exact ⟨j, hj, δ, hδ, h.mono fun n hn s hs => hn s (hST hs)⟩
  · rintro S T ⟨j, hj, δ, hδ, h⟩ ⟨j', hj', δ', hδ', h'⟩
    refine ⟨max j j', max_lt hj hj', min δ δ', lt_min hδ hδ', ?_⟩
    filter_upwards [h, h'] with n hn hn' s hs t ht
    rcases hs with hs | hs
    · exact (hn s hs t (ht.trans_le (min_le_left _ _))).trans (le_max_left _ _)
    · exact (hn' s hs t (ht.trans_le (min_le_right _ _))).trans (le_max_right _ _)
  · intro t₀ ht₀
    obtain ⟨j, hj, δ, hδ, h⟩ := h t₀ ht₀
    refine ⟨Metric.ball t₀ (δ / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity)), j, hj, δ / 2, by positivity, ?_⟩
    filter_upwards [h] with n hn s hs t ht
    rw [Metric.mem_ball, Real.dist_eq] at hs
    refine hn s t (by linarith) ?_
    have := abs_add_le (t - s) (s - t₀)
    rw [sub_add_sub_cancel] at this; linarith

/-! ## The primitives after one turn -/

/-- The primitive along a closed curve increases by a constant after one turn. -/
theorem IsPrim.turn {Γ : ℝ → ℂ} {U : ℝ → ℝ} (hΓ : ∀ t, Γ (t + 2 * Real.pi) = Γ t) (h : IsPrim Γ U) (t : ℝ) :
    U (t + 2 * Real.pi) = U t + U (2 * Real.pi) := by
  have hd : ∀ t, deriv Γ (t + 2 * Real.pi) = deriv Γ t := fun t => by
    rw [← deriv_comp_add_const]; exact congrArg (deriv · t) (funext hΓ)
  have h1 : ∀ t, HasDerivAt (fun t => U (t + 2 * Real.pi) - U t) 0 t := fun t => by
    have h2 := (h.2 (t + 2 * Real.pi)).comp_add_const t (2 * Real.pi)
    rw [hΓ, hd] at h2
    have h3 := h2.sub (h.2 t)
    rw [sub_self] at h3; exact h3
  have h3 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
  rw [zero_add, h.1] at h3; linarith

theorem circ_turn (φ : ℂ → ℂ) (t : ℝ) : (φ ∘ circ) (t + 2 * Real.pi) = (φ ∘ circ) t := by
  have := circ_add t 1
  rw [Int.cast_one, one_mul] at this
  rw [Function.comp, Function.comp, this]

theorem IsLimit.turn {φ : ℂ → ℂ} {U : ℝ → ℝ} (h : IsLimit φ U) (t : ℝ) : U (t + 2 * Real.pi) = U t + U (2 * Real.pi) := by
  obtain ⟨f, V, hf, -, h2⟩ := h
  have hp : ∀ x : ℝ, Tendsto (fun n => V n x) atTop (𝓝 (U x)) := fun x =>
    (h2 |x|).tendsto_at ⟨neg_abs_le x, le_abs_self x⟩
  refine tendsto_nhds_unique (hp _) ?_
  simp_rw [fun n => (hf n).2.turn (circ_turn (f n)) t]
  exact (hp t).add (hp _)

/-- Any number of turns. -/
theorem IsLimit.turns {φ : ℂ → ℂ} {U : ℝ → ℝ} (h : IsLimit φ U) (t : ℝ) (m : ℤ) :
    U (t + m * (2 * Real.pi)) = U t + m * U (2 * Real.pi) := by
  have hper : Function.Periodic (fun t => U t - t / (2 * Real.pi) * U (2 * Real.pi)) (2 * Real.pi) := fun t => by
    dsimp only
    rw [h.turn, add_div, div_self Real.two_pi_pos.ne']; ring
  have h1 := hper.int_mul m t
  rw [add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne'] at h1
  linarith

/-- The jump is the same at `t₀` and at `t₀ + 2 π m`. -/
theorem JumpLt.turns {f : ℕ → ℂ → ℂ} {U : ℕ → ℝ → ℝ} (hf : ∀ n, IsLimit (f n) (U n)) {t₀ b : ℝ} (h : JumpLt U t₀ b) (m : ℤ) :
    JumpLt U (t₀ + m * (2 * Real.pi)) b := by
  obtain ⟨j, hj, δ, hδ, h⟩ := h
  refine ⟨j, hj, δ, hδ, h.mono fun n hn s t hs ht => ?_⟩
  have h1 := hn (s - m * (2 * Real.pi)) (t - m * (2 * Real.pi)) (by rwa [sub_sub, add_comm (_ * _)])
    (by rwa [sub_sub, add_comm (_ * _)])
  have h2 := (hf n).turns (s - m * (2 * Real.pi)) m
  have h3 := (hf n).turns (t - m * (2 * Real.pi)) m
  rw [sub_add_cancel] at h2 h3
  rwa [h2, h3, add_sub_add_right_eq_sub]

/-! ## The enclosed area is `π` -/

/-- The cross product. -/
def cr (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

theorem abs_cr_le (z w : ℂ) : |cr z w| ≤ ‖z‖ * ‖w‖ := by
  have h : cr z w = ((starRingEnd ℂ) z * w).im := by simp only [cr, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [h]; refine (Complex.abs_im_le_norm _).trans_eq ?_
  rw [norm_mul, Complex.norm_conj]

theorem cr_map (L : ℂ →ₗ[ℝ] ℂ) (z w : ℂ) : cr (L z) (L w) = LinearMap.det L * cr z w := by
  have h : ∀ z, L z = z.re • L 1 + z.im • L Complex.I := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1
    simp only [Complex.real_smul, mul_one]; exact (Complex.re_add_im z).symm
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, h z, h w]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, cr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

theorem hasDerivAt_circ (t : ℝ) : HasDerivAt circ (circ t * Complex.I) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  exact h1.cexp

/-- Taylor's formula of order one for a curve with Lipschitz derivative. -/
theorem taylor_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g g' : ℝ → E} {C : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hC : ∀ t s, ‖g' s - g' t‖ ≤ C * |s - t|) (t s : ℝ) :
    ‖g s - g t - (s - t) • g' t‖ ≤ C * (s - t) ^ 2 := by
  have hC0 : 0 ≤ C := by have := (norm_nonneg _).trans (hC 0 1); simpa using this
  have h1 : ∀ x ∈ uIcc t s, HasDerivWithinAt (fun x => g x - x • g' t) (g' x - g' t) (uIcc t s) x := fun x _ => by
    have := (hg x).sub ((hasDerivAt_id x).smul_const (g' t))
    rw [one_smul] at this; exact this.hasDerivWithinAt
  have h2 := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C * |s - t|) h1
    (fun x hx => (hC t x).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hx) hC0)) left_mem_uIcc right_mem_uIcc
  have e : g s - g t - (s - t) • g' t = (g s - s • g' t) - (g t - t • g' t) := by rw [sub_smul]; abel
  rw [e]
  refine h2.trans_eq ?_
  rw [Real.norm_eq_abs, mul_assoc, abs_mul_abs_self, sq]

/-- The image of the unit circle under a `C²` map of the plane with Jacobian determinant `1` encloses the area `π`: this is the increase of the
primitive after one turn.  (Without integrals: the area of the polygon with vertices `φ (r e^{2 π i k / N})` has the derivative `2 π r + O (1 / N)` in `r`.) -/
theorem enclosed_area {φ : ℂ → ℂ} (h2 : ContDiff ℝ 2 φ) (hdet : ∀ z, LinearMap.det (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) = 1)
    {U : ℝ → ℝ} (hU : IsPrim (φ ∘ circ) U) : U (2 * Real.pi) = Real.pi := by
  -- bounds for the first derivative
  have hD1 : ContDiff ℝ 1 (fderiv ℝ φ) := h2.fderiv_right (by norm_num)
  have hdφ : ∀ z, HasFDerivAt φ (fderiv ℝ φ z) z := fun z => (h2.differentiable (by norm_num) z).hasFDerivAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hD1.continuous.continuousOn
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (hD1.continuous_fderiv (by norm_num)).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
  have hKl : ∀ z ∈ Metric.closedBall (0:ℂ) 1, ∀ w ∈ Metric.closedBall (0:ℂ) 1, ‖fderiv ℝ φ w - fderiv ℝ φ z‖ ≤ K * ‖w - z‖ :=
    fun z hz w hw => (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hD1.differentiable (by norm_num) x) hK hz hw
  -- polar coordinates
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℂ, F = fun (r t : ℝ) => φ (r * circ t) := ⟨_, rfl⟩
  obtain ⟨Fr, hFr⟩ : ∃ Fr : ℝ → ℝ → ℂ, Fr = fun (r t : ℝ) => fderiv ℝ φ (r * circ t) (circ t) := ⟨_, rfl⟩
  obtain ⟨Ft, hFt⟩ : ∃ Ft : ℝ → ℝ → ℂ, Ft = fun (r t : ℝ) => fderiv ℝ φ (r * circ t) (r * (circ t * Complex.I)) := ⟨_, rfl⟩
  have dr : ∀ r t, HasDerivAt (fun r => F r t) (Fr r t) r := fun r t => by
    have h1 : HasDerivAt (fun r : ℝ => (r:ℂ) * circ t) (circ t) r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (circ t)
    rw [hF, hFr]; exact (hdφ _).comp_hasDerivAt r h1
  have dt : ∀ r t, HasDerivAt (F r) (Ft r t) t := fun r t => by
    rw [hF, hFt]; exact (hdφ _).comp_hasDerivAt t ((hasDerivAt_circ t).const_mul (r:ℂ))
  have mem : ∀ r ∈ Icc (0:ℝ) 1, ∀ t, (r:ℂ) * circ t ∈ Metric.closedBall (0:ℂ) 1 := fun r hr t => by
    rw [mem_closedBall_zero_iff, norm_mul, norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]; exact hr.2
  have nv : ∀ r ∈ Icc (0:ℝ) 1, ∀ t, ‖(r:ℂ) * (circ t * Complex.I)‖ ≤ 1 := fun r hr t => by
    rw [norm_mul, norm_mul, norm_circ, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]; linarith [hr.2]
  have hcl : ∀ t s, ‖circ s - circ t‖ ≤ 1 * |s - t| := fun t s =>
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (hasDerivAt_circ x).hasDerivWithinAt)
      (fun x _ => by rw [norm_mul, norm_circ, Complex.norm_I, one_mul]) (mem_univ t) (mem_univ s)
  have bFr : ∀ r ∈ Icc (0:ℝ) 1, ∀ t, ‖Fr r t‖ ≤ B := fun r hr t => by
    rw [hFr]; refine ((fderiv ℝ φ _).le_opNorm _).trans ?_
    rw [norm_circ, mul_one]; exact hB _ (mem r hr t)
  have bFt : ∀ r ∈ Icc (0:ℝ) 1, ∀ t, ‖Ft r t‖ ≤ B := fun r hr t => by
    rw [hFt]; refine ((fderiv ℝ φ _).le_opNorm _).trans ?_
    exact (mul_le_mul (hB _ (mem r hr t)) (nv r hr t) (norm_nonneg _) hB0).trans_eq (mul_one B)
  have lFt : ∀ r ∈ Icc (0:ℝ) 1, ∀ t s, ‖Ft r s - Ft r t‖ ≤ (K + B) * |s - t| := fun r hr t s => by
    have hrn : ‖(r:ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]; exact hr.2
    have e : Ft r s - Ft r t = (fderiv ℝ φ (r * circ s) - fderiv ℝ φ (r * circ t)) (r * (circ s * Complex.I)) +
        fderiv ℝ φ (r * circ t) (r * (circ s * Complex.I) - r * (circ t * Complex.I)) := by
      rw [hFt, map_sub, sub_apply]; ring
    have h1 : ‖(r:ℂ) * circ s - r * circ t‖ ≤ |s - t| := by
      rw [← mul_sub, norm_mul]
      calc _ ≤ 1 * (1 * |s - t|) := mul_le_mul hrn (hcl t s) (norm_nonneg _) zero_le_one
        _ = _ := by ring
    have h3 : ‖(r:ℂ) * (circ s * Complex.I) - r * (circ t * Complex.I)‖ ≤ |s - t| := by
      have : (r:ℂ) * (circ s * Complex.I) - r * (circ t * Complex.I) = (r * circ s - r * circ t) * Complex.I := by ring
      rw [this, norm_mul, Complex.norm_I, mul_one]; exact h1
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h4 := ((fderiv ℝ φ (r * circ s) - fderiv ℝ φ (r * circ t)).le_opNorm (r * (circ s * Complex.I))).trans
      (mul_le_mul ((hKl _ (mem r hr t) _ (mem r hr s)).trans (mul_le_mul_of_nonneg_left h1 hK0)) (nv r hr s) (norm_nonneg _) (by positivity))
    have h5 := ((fderiv ℝ φ (r * circ t)).le_opNorm (r * (circ s * Complex.I) - r * (circ t * Complex.I))).trans
      (mul_le_mul (hB _ (mem r hr t)) h3 (norm_nonneg _) hB0)
    linarith
  have area : ∀ r t, cr (Fr r t) (Ft r t) = r := fun r t => by
    have h1 := cr_map (fderiv ℝ φ (r * circ t) : ℂ →ₗ[ℝ] ℂ) (circ t) (r * (circ t * Complex.I))
    rw [hdet, one_mul] at h1
    have h3 : (circ t).re ^ 2 + (circ t).im ^ 2 = 1 := by
      have := Complex.sq_norm (circ t)
      rw [norm_circ, Complex.normSq_apply] at this; linarith
    rw [hFr, hFt]
    refine h1.trans ?_
    simp only [cr, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination r * h3
  -- the polygon with `N` vertices
  obtain ⟨A, hA⟩ : ∃ A, A = (2 * Real.pi) ^ 2 * (2 * B * (K + B) + B ^ 2) := ⟨_, rfl⟩
  have main : ∀ N : ℕ, 0 < N → |2 * U (2 * Real.pi) - 2 * Real.pi| ≤ A / N := by
    intro N hN
    have hN0 : (0:ℝ) < N := Nat.cast_pos.2 hN
    obtain ⟨h, hh⟩ : ∃ h, h = 2 * Real.pi / N := ⟨_, rfl⟩
    have hNh : N * h = 2 * Real.pi := by rw [hh]; field_simp
    have hh0 : 0 ≤ h := by rw [hh]; positivity
    obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, S = fun r => ∑ k ∈ Finset.range N, cr (F r (k * h)) (F r ((k + 1 : ℕ) * h)) := ⟨_, rfl⟩
    have step : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * h = k * h + h := fun k => by push_cast; ring
    -- comparison with the primitive
    have c1 : |2 * U (2 * Real.pi) - S 1| ≤ N * (B ^ 2 * h ^ 2) := by
      have hΓ : ∀ t, (φ ∘ circ) t = F 1 t := fun t => by rw [hF]; simp
      have hΓ' : ∀ t, deriv (φ ∘ circ) t = Ft 1 t := fun t => by rw [funext hΓ]; exact (dt 1 t).deriv
      have hU' : ∀ t, HasDerivAt U (cr (F 1 t) (Ft 1 t) / 2) t := fun t => by
        have := hU.2 t; rw [hΓ, hΓ'] at this; exact this
      have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hl : ∀ t s, ‖F 1 s - F 1 t‖ ≤ B * |s - t| := fun t s =>
        convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (dt 1 x).hasDerivWithinAt)
          (fun x _ => bFt 1 one x) (mem_univ t) (mem_univ s)
      have loc : ∀ t, |2 * U (t + h) - 2 * U t - cr (F 1 t) (F 1 (t + h))| ≤ B ^ 2 * h ^ 2 := fun t => by
        have d1 : ∀ x ∈ Icc t (t + h), HasDerivWithinAt (fun x => 2 * U x - cr (F 1 t) (F 1 x)) (cr (F 1 x - F 1 t) (Ft 1 x))
            (Icc t (t + h)) x := fun x _ => by
          have hre : HasDerivAt (fun x => (F 1 x).re) (Ft 1 x).re x := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (dt 1 x))
          have him : HasDerivAt (fun x => (F 1 x).im) (Ft 1 x).im x := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (dt 1 x))
          have := ((hU' x).const_mul 2).sub ((him.const_mul (F 1 t).re).sub (hre.const_mul (F 1 t).im))
          refine (this.congr_deriv ?_).hasDerivWithinAt
          simp only [cr, Complex.sub_re, Complex.sub_im]; ring
        have d2 := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := B * h * B) d1 (fun x hx => by
          rw [Real.norm_eq_abs]
          refine (abs_cr_le _ _).trans (mul_le_mul ((hl t x).trans (mul_le_mul_of_nonneg_left ?_ hB0)) (bFt 1 one x) (norm_nonneg _)
            (by positivity))
          rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
          (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        have z : cr (F 1 t) (F 1 t) = 0 := by simp only [cr]; ring
        rw [z, sub_zero, add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh0] at d2
        calc _ = |2 * U (t + h) - cr (F 1 t) (F 1 (t + h)) - 2 * U t| := by congr 1; ring
          _ ≤ _ := d2
          _ = _ := by ring
      have e : 2 * U (2 * Real.pi) - S 1 =
          ∑ k ∈ Finset.range N, (2 * U (k * h + h) - 2 * U (k * h) - cr (F 1 (k * h)) (F 1 (k * h + h))) := by
        rw [Finset.sum_sub_distrib]
        have := Finset.sum_range_sub (fun k : ℕ => 2 * U (k * h)) N
        simp only [step, Nat.cast_zero, zero_mul, hU.1, hNh, mul_zero, sub_zero] at this
        rw [this, hS]; simp only [step]
      rw [e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun (k : ℕ) _ => loc (k * h)).trans_eq ?_)
      rw [Finset.card_range, nsmul_eq_mul]
    -- the derivative in `r`
    have c2 : |S 1 - 2 * Real.pi| ≤ N * (2 * B * ((K + B) * h ^ 2)) := by
      obtain ⟨S', hS'⟩ : ∃ S' : ℝ → ℝ, S' = fun r => ∑ k ∈ Finset.range N,
        (cr (Fr r (k * h)) (F r (k * h + h)) + cr (F r (k * h)) (Fr r (k * h + h))) := ⟨_, rfl⟩
      have d1 : ∀ r, HasDerivAt S (S' r) r := fun r => by
        rw [hS, hS']
        refine HasDerivAt.fun_sum fun k _ => ?_
        rw [step]
        have re : ∀ t, HasDerivAt (fun r => (F r t).re) (Fr r t).re r := fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (dr r t)
        have im : ∀ t, HasDerivAt (fun r => (F r t).im) (Fr r t).im r := fun t => Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (dr r t)
        refine (((re _).mul (im _)).sub ((im _).mul (re _))).congr_deriv ?_
        simp only [cr]; ring
      have d2 : ∀ r ∈ Icc (0:ℝ) 1, |S' r - 4 * Real.pi * r| ≤ N * (2 * B * ((K + B) * h ^ 2)) := fun r hr => by
        obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, q = fun (k : ℕ) => cr (Fr r (k * h)) (F r (k * h)) := ⟨_, rfl⟩
        have hq0 : ∑ k ∈ Finset.range N, (q k - q (k + 1)) = 0 := by
          rw [Finset.sum_range_sub', hq]
          have hc : circ (2 * Real.pi) = circ 0 := by have := circ_add 0 1; simpa using this
          simp only [Nat.cast_zero, zero_mul, hNh, hF, hFr, hc, sub_self]
        have e : S' r - 4 * Real.pi * r = ∑ k ∈ Finset.range N,
            (cr (Fr r (k * h)) (F r (k * h + h) - F r (k * h) - (k * h + h - k * h) • Ft r (k * h)) -
              cr (Fr r (k * h + h)) (F r (k * h) - F r (k * h + h) - (k * h - (k * h + h)) • Ft r (k * h + h))) := by
          have e1 : 4 * Real.pi * r = ∑ k ∈ Finset.range N, (2 * h * r) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linear_combination (-2 * r) * hNh
          rw [e1, ← sub_zero (S' r - _), ← hq0, hS', ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have a1 := area r (k * h); have a2 := area r (k * h + h)
          simp only [hq, step]
          simp only [cr, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at a1 a2 ⊢
          linear_combination h * a1 + h * a2
        rw [e]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * B * ((K + B) * h ^ 2)) fun (k : ℕ) _ => ?_).trans_eq ?_)
        · have t1 := taylor_one (dt r) (lFt r hr) (k * h) (k * h + h)
          have t2 := taylor_one (dt r) (lFt r hr) (k * h + h) (k * h)
          have e2 : (k * h + h - k * h) ^ 2 = h ^ 2 := by ring
          have e3 : (k * h - (k * h + h)) ^ 2 = h ^ 2 := by ring
          rw [e2] at t1; rw [e3] at t2
          have u1 := (abs_cr_le (Fr r (k * h)) _).trans (mul_le_mul (bFr r hr (k * h)) t1 (norm_nonneg _) hB0)
          have u2 := (abs_cr_le (Fr r (k * h + h)) _).trans (mul_le_mul (bFr r hr (k * h + h)) t2 (norm_nonneg _) hB0)
          refine (abs_sub _ _).trans ?_
          linarith
        · rw [Finset.card_range, nsmul_eq_mul]
      have d3 := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => S r - 2 * Real.pi * r ^ 2)
        (f' := fun r => S' r - 4 * Real.pi * r) (C := N * (2 * B * ((K + B) * h ^ 2)))
        (fun r _ => ((((d1 r).sub (((hasDerivAt_id r).pow 2).const_mul (2 * Real.pi))).congr_deriv (by simp; ring)).hasDerivWithinAt))
        (fun r hr => by rw [Real.norm_eq_abs]; exact d2 r hr) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      have s0 : S 0 = 0 := by
        rw [hS]; refine Finset.sum_eq_zero fun k _ => ?_
        rw [hF]; simp only [Complex.ofReal_zero, zero_mul, cr]; ring
      simpa [s0] using d3
    have e : A / N = N * (B ^ 2 * h ^ 2) + N * (2 * B * ((K + B) * h ^ 2)) := by rw [hA, hh]; field_simp; ring
    rw [e]
    have := abs_add_le (2 * U (2 * Real.pi) - S 1) (S 1 - 2 * Real.pi)
    rw [sub_add_sub_cancel] at this; linarith
  by_contra hne
  have hpos : 0 < |2 * U (2 * Real.pi) - 2 * Real.pi| := abs_pos.2 fun h => hne (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (A / |2 * U (2 * Real.pi) - 2 * Real.pi|)
  have hN0 : 0 < N + 1 := N.succ_pos
  have h3 := main (N + 1) hN0
  rw [le_div_iff₀ (by exact_mod_cast hN0)] at h3
  rw [div_lt_iff₀ hpos] at hN
  push_cast at h3
  nlinarith

/-- The primitive of a limit curve increases by `π` after one turn. -/
theorem IsLimit.area {φ : ℂ → ℂ} {U : ℝ → ℝ} (h : IsLimit φ U) : U (2 * Real.pi) = Real.pi := by
  obtain ⟨f, V, hf, -, h2⟩ := h
  have h3 : Tendsto (fun n => V n (2 * Real.pi)) atTop (𝓝 (U (2 * Real.pi))) :=
    (h2 (2 * Real.pi)).tendsto_at ⟨by linarith [Real.pi_pos], le_rfl⟩
  have h4 : ∀ n, V n (2 * Real.pi) = Real.pi := fun n =>
    enclosed_area ((hf n).1.smooth.of_le (by simp)) (hf n).1.area (hf n).2
  simp_rw [h4] at h3
  exact tendsto_nhds_unique h3 tendsto_const_nhds

/-- Another choice of the angles changes the action by a multiple of `π`. -/
theorem IsLimit.alt_lift {φ : ℂ → ℂ} {U : ℝ → ℝ} (h : IsLimit φ U) {t s : Fin 4 → ℝ} (hl : Lift t s) :
    ∃ m : ℤ, alt U s = alt U t + m * Real.pi := by
  choose m hm using hl
  refine ⟨m 1 - m 0 + m 3 - m 2, ?_⟩
  unfold alt
  rw [hm 0, hm 1, hm 2, hm 3, h.turns, h.turns, h.turns, h.turns, h.area]; push_cast; ring

/-! ## Squares on the approximations have small action -/

/-- If `φ ∘ circ` has no square and the jump is less than `b` everywhere, then for large `n` every square on `f n ∘ circ` has, for a suitable
choice of the angles modulo `2 π`, an action of absolute value at most `2 j`, with a fixed `j < b`. -/
theorem collapsed_action {φ : ℂ → ℂ} {f : ℕ → ℂ → ℂ} {U : ℕ → ℝ → ℝ} (cφ : ContinuousOn φ (Metric.closedBall 0 2))
    (hi : InjOn φ (Metric.closedBall 0 2)) (hno : ∀ t, ¬ Sq (φ ∘ circ) t) (hf : ∀ n, IsLimit (f n) (U n))
    (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2)) {b : ℝ} (hJ : ∀ t₀ ∈ Ico 0 (2 * Real.pi), JumpLt U t₀ b) :
    ∃ j < b, ∀ᶠ n in atTop, ∀ t, Sq (f n ∘ circ) t → ∃ s, Lift t s ∧ |alt (U n) s| ≤ 2 * j := by
  have hJ' : ∀ t₀, JumpLt U t₀ b := fun t₀ => by
    have h1 := (hJ _ (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t₀)).turns hf (toIcoDiv Real.two_pi_pos 0 t₀)
    have h2 := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t₀
    rw [zsmul_eq_mul] at h2
    rwa [h2] at h1
  obtain ⟨j, hj, δ, hδ, h⟩ := uniform_jump (isCompact_Icc (a := -(4 * Real.pi)) (b := 4 * Real.pi)) fun t₀ _ => hJ' t₀
  refine ⟨j, hj, ?_⟩
  filter_upwards [h, collapse cφ hi hno hlim hδ] with n hn hcol t ht
  obtain ⟨t', ht', htI⟩ := reduce t
  obtain ⟨s, hs, hclose, hsI⟩ := hcol t' htI (ht'.sq ht)
  refine ⟨s, ht'.trans hs, ?_⟩
  have h1 := abs_le.1 (hn _ (hsI 0) _ (hclose 1 0)); have h2 := abs_le.1 (hn _ (hsI 2) _ (hclose 3 2))
  unfold alt
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## Theorem `thm:jump` -/

/-- **Bounded jump**, from Theorem 17.1 (`ActionBound`).  Let `φ ∘ circ` be the uniform limit of Liouville regular curves `f n ∘ circ` with primitives
`U n`.  If `J(t₀) < ½ · (π/2) c(φ)` for every `t₀`, then `φ ∘ circ` inscribes a square. -/
theorem bounded_jump (hA : ActionBound) {φ : ℂ → ℂ} {f : ℕ → ℂ → ℂ} {U : ℕ → ℝ → ℝ}
    (cφ : ContinuousOn φ (Metric.closedBall 0 2)) (hi : InjOn φ (Metric.closedBall 0 2))
    (hf : ∀ n, IsLimit (f n) (U n)) (hfi : ∀ n, InjOn (f n) (Metric.closedBall 0 2))
    (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2))
    (hJ : ∀ t₀ ∈ Ico 0 (2 * Real.pi), JumpLt U t₀ (1 / 2 * (Real.pi / 2 * spread φ))) : ∃ t, Sq (φ ∘ circ) t := by
  by_contra hno
  push Not at hno
  obtain ⟨j, hj, h⟩ := collapsed_action cφ hi hno hf hlim hJ
  obtain ⟨η, hη⟩ : ∃ η, η = 1 / 2 * (Real.pi / 2 * spread φ) - j := ⟨_, rfl⟩
  have hη0 : 0 < η := by linarith
  obtain ⟨n, h1, h2⟩ := (h.and (spread_limit cφ hlim (η := 2 * η / Real.pi) (by positivity))).exists
  obtain ⟨t, -, ht, hb⟩ := limit_square hA (hf n) (hfi n)
  obtain ⟨s, hs, hsj⟩ := h1 t ht
  have h3 := (hb s hs).trans hsj
  have h4 := mul_le_mul_of_nonneg_left h2 (half_pos Real.pi_pos).le
  have h5 : Real.pi / 2 * (spread φ - 2 * η / Real.pi) = Real.pi / 2 * spread φ - η := by field_simp
  linarith

/-- The same statement with `J(t₀)` in place of the written-out bound. -/
theorem bounded_jump' (hA : ActionBound) {φ : ℂ → ℂ} {f : ℕ → ℂ → ℂ} {U : ℕ → ℝ → ℝ}
    (cφ : ContinuousOn φ (Metric.closedBall 0 2)) (hi : InjOn φ (Metric.closedBall 0 2))
    (hf : ∀ n, IsLimit (f n) (U n)) (hfi : ∀ n, InjOn (f n) (Metric.closedBall 0 2))
    (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2))
    (hJ : ∀ t₀ ∈ Ico 0 (2 * Real.pi), jump U t₀ < ENNReal.ofReal (1 / 2 * (Real.pi / 2 * spread φ))) : ∃ t, Sq (φ ∘ circ) t :=
  bounded_jump hA cφ hi hf hfi hlim fun t₀ ht₀ => jump_lt_iff.1 (hJ t₀ ht₀)

/-- `x` has distance less than `η` from `a + π ℤ` or from `- a + π ℤ`. -/
def NearMod (a η x : ℝ) : Prop := ∃ m : ℤ, |x - (a + m * Real.pi)| < η ∨ |x - (-a + m * Real.pi)| < η

/-- On infinitely many `f n ∘ circ` there are squares whose actions, modulo `π` and up to sign, are as close to `a` as we like. -/
def HasAction (f : ℕ → ℂ → ℂ) (U : ℕ → ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ η > 0, ∃ᶠ n in atTop, ∃ t, Sq (f n ∘ circ) t ∧ NearMod a η (alt (U n) t)

theorem dist_mul_pi (a : ℝ) (m : ℤ) : min a (Real.pi - a) ≤ |a + m * Real.pi| := by
  rcases le_or_gt 0 m with h | h
  · have h1 : (0:ℝ) ≤ m := by exact_mod_cast h
    exact (min_le_left _ _).trans ((le_add_of_nonneg_right (mul_nonneg h1 Real.pi_pos.le)).trans (le_abs_self _))
  · have h1 : (m:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    refine (min_le_right _ _).trans (le_trans ?_ (neg_abs_le _ |> neg_le.1))
    nlinarith [Real.pi_pos]

/-- **Bounded jump, sharp form** (Theorem `thm:jump`).  `a` is the canonical action `a*(φ ∘ circ)`.  That squares with this action exist on the approximations
is the hypothesis `hcan` (Theorem `thm:canon`).  If `J(t₀) < ½ min (a, π - a)` for every `t₀`, then `φ ∘ circ` inscribes a square. -/
theorem bounded_jump_canonical {φ : ℂ → ℂ} {f : ℕ → ℂ → ℂ} {U : ℕ → ℝ → ℝ} {a : ℝ}
    (cφ : ContinuousOn φ (Metric.closedBall 0 2)) (hi : InjOn φ (Metric.closedBall 0 2))
    (hf : ∀ n, IsLimit (f n) (U n)) (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2))
    (hcan : HasAction f U a)
    (hJ : ∀ t₀ ∈ Ico 0 (2 * Real.pi), JumpLt U t₀ (1 / 2 * min a (Real.pi - a))) : ∃ t, Sq (φ ∘ circ) t := by
  by_contra hno
  push Not at hno
  obtain ⟨j, hj, h⟩ := collapsed_action cφ hi hno hf hlim hJ
  obtain ⟨n, ⟨t, ht, m, hm⟩, h1⟩ := ((hcan (min a (Real.pi - a) - 2 * j) (by linarith)).and_eventually h).exists
  obtain ⟨s, hs, hsj⟩ := h1 t ht
  obtain ⟨m', hm'⟩ := (hf n).alt_lift hs
  have h2 := abs_le.1 hsj
  rcases hm with hm | hm
  · have h3 := dist_mul_pi a (m + m')
    have h4 : |a + ((m + m' : ℤ) : ℝ) * Real.pi| < min a (Real.pi - a) := by
      have h5 := abs_lt.1 hm
      push_cast
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  · have h3 := dist_mul_pi a (-(m + m'))
    have h4 : |a + ((-(m + m') : ℤ) : ℝ) * Real.pi| < min a (Real.pi - a) := by
      have h5 := abs_lt.1 hm
      push_cast
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    linarith

/-- The same statement with `J(t₀)` in place of the written-out bound. -/
theorem bounded_jump_canonical' {φ : ℂ → ℂ} {f : ℕ → ℂ → ℂ} {U : ℕ → ℝ → ℝ} {a : ℝ}
    (cφ : ContinuousOn φ (Metric.closedBall 0 2)) (hi : InjOn φ (Metric.closedBall 0 2))
    (hf : ∀ n, IsLimit (f n) (U n)) (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2))
    (hcan : HasAction f U a)
    (hJ : ∀ t₀ ∈ Ico 0 (2 * Real.pi), jump U t₀ < ENNReal.ofReal (1 / 2 * min a (Real.pi - a))) : ∃ t, Sq (φ ∘ circ) t :=
  bounded_jump_canonical cφ hi hf hlim hcan fun t₀ ht₀ => jump_lt_iff.1 (hJ t₀ ht₀)

/-! ## Coils of small area -/

/-- Coils with disjoint parameter sets `I k`, whose partial areas `S k` have, up to finitely many `k ∈ K`, values in `[-p, q]`: the jump is at most `p + q`.
(It can be `p + q`, not just `max p q`, if coils of both signs accumulate at one point.) -/
theorem jumpLt_of_coils {W : ℝ → ℝ} {S : ℕ → ℝ → ℝ} {I : ℕ → Set ℝ} (F : ℕ → Finset ℕ) (hW : Continuous W)
    (hS : ∀ k, Continuous (S k)) (hSI : ∀ k t, t ∉ I k → S k t = 0) (hI : ∀ j k, j ≠ k → Disjoint (I j) (I k)) (K : Finset ℕ)
    {p q b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : ∀ k, k ∉ K → ∀ t, S k t ∈ Icc (-p) q) (hb : p + q < b) (t₀ : ℝ) :
    JumpLt (fun n t => W t + ∑ k ∈ F n, S k t) t₀ b := by
  obtain ⟨η, hη⟩ : ∃ η, η = (b - (p + q)) / 5 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; linarith
  -- the fixed continuous part
  have hG : Continuous fun t => |W t - W t₀| + ∑ k ∈ K, |S k t - S k t₀| := by fun_prop
  have hG0 : ∀ᶠ t in 𝓝 t₀, |W t - W t₀| + ∑ k ∈ K, |S k t - S k t₀| < η :=
    hG.continuousAt.eventually_lt_const (by simpa using hη0)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hG0
  refine ⟨p + q + 2 * η, by linarith, δ, hδ, Eventually.of_forall fun n s t hs ht => ?_⟩
  have hs' := hδ' (y := s) (by rwa [Real.dist_eq]); have ht' := hδ' (y := t) (by rwa [Real.dist_eq])
  -- the remaining coils
  have hR : ∀ x, ∑ k ∈ F n \ K, S k x ∈ Icc (-p) q := fun x => by
    by_cases hex : ∃ k ∈ F n \ K, x ∈ I k
    · obtain ⟨k, hk, hm⟩ := hex
      rw [Finset.sum_eq_single_of_mem k hk fun j _ hjk => hSI j _ fun hj => (Set.disjoint_left.1 (hI j k hjk)) hj hm]
      exact hpq k (Finset.mem_sdiff.1 hk).2 x
    · push Not at hex
      rw [Finset.sum_eq_zero fun k hk => hSI k _ (hex k hk)]
      exact ⟨by linarith, hq⟩
  have hB : ∀ x, |∑ k ∈ F n ∩ K, S k x - ∑ k ∈ F n ∩ K, S k t₀| ≤ ∑ k ∈ K, |S k x - S k t₀| := fun x => by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => abs_nonneg _)
  have hdec := fun x => Finset.sum_inter_add_sum_sdiff (F n) K fun k => S k x
  have r1 := hR s; have r2 := hR t; have b1 := abs_le.1 (hB s); have b2 := abs_le.1 (hB t)
  have w1 := abs_le.1 (le_refl |W s - W t₀|); have w2 := abs_le.1 (le_refl |W t - W t₀|)
  dsimp only
  rw [← hdec s, ← hdec t]
  exact abs_le.2 ⟨by linarith [r1.1, r1.2, r2.1, r2.2], by linarith [r1.1, r1.2, r2.1, r2.2]⟩

/-- **Coils of small area.**  The approximations have the primitives `W + ∑_{k ∈ F n} S k`, where the partial areas `S k` have disjoint supports and, up to
finitely many `k`, values in `[-p, q]`.  If `p + q < ½ min (a, π - a)`, then `φ ∘ circ` inscribes a square. -/
theorem small_coils {φ : ℂ → ℂ} {W : ℝ → ℝ} {S : ℕ → ℝ → ℝ} {I : ℕ → Set ℝ} {F : ℕ → Finset ℕ} {f : ℕ → ℂ → ℂ} {a p q : ℝ}
    (cφ : ContinuousOn φ (Metric.closedBall 0 2)) (hi : InjOn φ (Metric.closedBall 0 2)) (hW : Continuous W)
    (hS : ∀ k, Continuous (S k)) (hSI : ∀ k t, t ∉ I k → S k t = 0) (hI : ∀ j k, j ≠ k → Disjoint (I j) (I k))
    (hf : ∀ n, IsLimit (f n) fun t => W t + ∑ k ∈ F n, S k t) (hlim : TendstoUniformlyOn f φ atTop (Metric.closedBall 0 2))
    (hcan : HasAction f (fun n t => W t + ∑ k ∈ F n, S k t) a) (K : Finset ℕ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : ∀ k, k ∉ K → ∀ t, S k t ∈ Icc (-p) q) (hsmall : p + q < 1 / 2 * min a (Real.pi - a)) : ∃ t, Sq (φ ∘ circ) t :=
  bounded_jump_canonical cφ hi hf hlim hcan fun t₀ _ => jumpLt_of_coils F hW hS hSI hI K hp hq hpq hsmall t₀

end InscribedSquare.Action

module

public import NonRoundRing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Thin rings that are not round: area at small scales

Proposition `prop:ringarea` of the manuscript.  `Γ` is the convex curve with support function `H(θ) = 1 - (1/50) cos 4θ`, and
`P(x) = (H(θ) - τ(x) + i H'(θ)) e^{iθ}`, `θ = 2πx`, `τ(x) = p x - p² x²/4`, `0 ≤ x ≤ N`, is an arm of `N` turns inside `Γ`.  `Adm N p` means
`N ≥ 1`, `p > 0`, `p N ≤ 1/100`, `p N² ≤ 2/5`.  As in the text of `prop:nonroundfree` the parameter is the number `x` of turns; the area does not depend
on this (`signedArea_comp_mul`), and `Adm.area_text` is the statement with the parameter `θ ∈ [0, 2πN]`.

Proved without any hypothesis
* `hasDerivAt_arm`, `cross_arm`, `Adm.cross_pos`: `P' = (-τ' + 2πi(ρ - τ)) e^{iθ}` and `P × P' > 0`; `Adm.angle_strictMono`: `arg P` is strictly increasing.
* `Adm.norm_arm`: `0.97 ≤ |P| < 1.0232`; `Adm.radial`: the points `P(0), P(1), ..., P(N)` are on one ray from `0`, with decreasing modulus.
* `Adm.injOn`: the arm is injective.
* `Adm.winding`: the arm, closed by its chord, has winding number `N` around every point `z` with `|z| < 0.97`.
* `closedArea_arm`: the closing chord contributes `0` to the signed area.
* `Adm.area_sharp`, `Adm.area`: `0.9852 π N ≤ S ≤ 0.997 π N`, hence `3.095 N ≤ S ≤ 3.133 N`.
* `sqC_similar`, `squareFree_similar`: similarities preserve squares.
* `scaling`: for all `a, R > 0` the arm `(R/1.0232) P` with `N = ⌈a/(2.82 R²)⌉` and `p = min(1/(100 N), 2/(5 N²))` is in the open ball `B(0, R)` and has signed
  area at least `a`; the depth below `(R/1.0232) Γ` is at most `(2/5) R/N` and at most `1.13 R³/a`; all gaps are between `0.99` and `1` times the largest one.
* `Adm.short_arc_free`: arcs of `23/100` turns contain no square.

Proved with the hypothesis `NonRoundFree`
* `scaled_free`, `area_at_small_scales`: the scaled arm contains no square.

`NonRoundFree` is the statement of Proposition `prop:nonroundfree`.  Its proof in the manuscript is a certified computation with interval arithmetic
(`s3b_theorem.py`), which is NOT formalized.  By `nonRoundFree_iff` only the absence of squares is assumed, the rest of that proposition is proved here.  That the
hypothesis is satisfied is known from this computation only; in Lean only the case of short arcs (`Adm.short_arc_free`) is shown.  It is not a triviality: the curve `Γ`
itself, the limit `p → 0`, has inscribed squares (`gam_square`).

Differences from the text.  The area is computed by integration of `P × P'`, not by adding up star-shaped discs.  This gives the better lower bound `3.095 N` instead of
`2.955 N`, so `2.82` could be replaced by `2.95`, if `1.13 R³/a` is replaced by `1.16 R³/a`; the text's `2.82` is kept.  The ratio of the gaps, the radial width and the ball are as in the text.

Not formalized: that the winding function of the closed arm is `≥ 0` everywhere (only the value `N` on `B(0, 0.97)` is proved), and that the signed area is
the integral of the winding function; `signedArea` is defined by the integral `(1/2) ∫ P × P'`.
No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace InscribedSquare

open Complex (I)

namespace RingArea

/-! ### The curve `Γ` and the arm -/

/-- The support function `H(θ) = 1 - (1/50) cos 4θ` of the convex curve `Γ`. -/
noncomputable def H (θ : ℝ) : ℝ := 1 - 1 / 50 * Real.cos (4 * θ)

/-- The derivative `H'(θ) = (2/25) sin 4θ`. -/
noncomputable def dH (θ : ℝ) : ℝ := 2 / 25 * Real.sin (4 * θ)

/-- The radius of curvature `ρ = H + H'' = 1 + (3/10) cos 4θ` of `Γ`. -/
noncomputable def rho (θ : ℝ) : ℝ := 1 + 3 / 10 * Real.cos (4 * θ)

/-- The depth `τ(x) = p x - p² x² / 4` of the arm below `Γ`. -/
noncomputable def tau (p x : ℝ) : ℝ := p * x - 1 / 4 * p ^ 2 * x ^ 2

/-- The derivative `τ'(x) = p - p² x / 2`. -/
noncomputable def dtau (p x : ℝ) : ℝ := p - 1 / 2 * p ^ 2 * x

/-- The point with coordinates `a`, `b` in the frame `e^{iθ}`, `i e^{iθ}`. -/
noncomputable def fr (a b θ : ℝ) : ℂ := ((a : ℂ) + (b : ℂ) * I) * Complex.exp ((θ : ℂ) * I)

/-- The convex curve `Γ(θ) = (H(θ) + i H'(θ)) e^{iθ}`; `e^{iθ}` is its outer unit normal at `Γ(θ)`. -/
noncomputable def Gam (θ : ℝ) : ℂ := fr (H θ) (dH θ) θ

/-- The arm `P(x) = (H(θ) - τ(x) + i H'(θ)) e^{iθ}`, `θ = 2πx`; one unit of `x` is one turn. -/
noncomputable def arm (p x : ℝ) : ℂ := fr (H (2 * π * x) - tau p x) (dH (2 * π * x)) (2 * π * x)

/-- The derivative of the arm: `P'(x) = (-τ'(x) + 2π i (ρ(θ) - τ(x))) e^{iθ}`. -/
noncomputable def darm (p x : ℝ) : ℂ := fr (-dtau p x) (2 * π * (rho (2 * π * x) - tau p x)) (2 * π * x)

/-- The cross product `z × w = Im (z̄ w)`. -/
def cross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- The hypotheses `p > 0`, `N ≥ 1` (a real number), `p N ≤ 1/100`, `p N² ≤ 2/5` of Proposition `prop:nonroundfree`. -/
structure Adm (N p : ℝ) : Prop where
  one_le : 1 ≤ N
  pos : 0 < p
  width : p * N ≤ 1 / 100
  sq : p * N ^ 2 ≤ 2 / 5

/-! ### The frame -/

theorem fr_re (a b θ : ℝ) : (fr a b θ).re = a * Real.cos θ - b * Real.sin θ := by
  simp [fr, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem fr_im (a b θ : ℝ) : (fr a b θ).im = a * Real.sin θ + b * Real.cos θ := by
  simp [fr, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem cross_fr (a b c d θ : ℝ) : cross (fr a b θ) (fr c d θ) = a * d - b * c := by
  simp only [cross, fr_re, fr_im]
  linear_combination (a * d - b * c) * Real.sin_sq_add_cos_sq θ

theorem norm_fr (a b θ : ℝ) : ‖fr a b θ‖ = √(a ^ 2 + b ^ 2) := by
  rw [fr, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_add_mul_I]

theorem fr_add_two_pi (a b θ : ℝ) (n : ℤ) : fr a b (θ + n * (2 * π)) = fr a b θ := by
  apply Complex.ext <;> simp [fr_re, fr_im, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem hasDerivAt_fr {a b θ : ℝ → ℝ} {a' b' θ' x : ℝ} (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x)
    (hθ : HasDerivAt θ θ' x) :
    HasDerivAt (fun x => fr (a x) (b x) (θ x)) (fr (a' - θ' * b x) (b' + θ' * a x) (θ x)) x := by
  have h := (ha.ofReal_comp.add (hb.ofReal_comp.mul_const I)).mul (hθ.ofReal_comp.mul_const I).cexp
  refine h.congr_deriv ?_
  simp only [fr, Pi.add_apply]
  push_cast
  linear_combination (-(b x : ℂ) * θ' * Complex.exp (θ x * I)) * -Complex.I_sq

/-! ### Derivatives -/

theorem hasDerivAt_H (θ : ℝ) : HasDerivAt H (dH θ) θ := by
  have h := ((((hasDerivAt_id θ).const_mul 4).cos).const_mul (1 / 50)).const_sub 1
  refine h.congr_deriv ?_
  simp only [dH, id]; ring

theorem hasDerivAt_dH (θ : ℝ) : HasDerivAt dH (rho θ - H θ) θ := by
  have h := (((hasDerivAt_id θ).const_mul 4).sin).const_mul (2 / 25)
  refine h.congr_deriv ?_
  simp only [rho, H, id]; ring

theorem hasDerivAt_tau (p x : ℝ) : HasDerivAt (tau p) (dtau p x) x := by
  have h := ((hasDerivAt_id x).const_mul p).sub (((hasDerivAt_id x).pow 2).const_mul (1 / 4 * p ^ 2))
  refine h.congr_deriv ?_
  simp only [dtau, id]; push_cast; ring

theorem hasDerivAt_theta (x : ℝ) : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) x := by
  simpa using (hasDerivAt_id x).const_mul (2 * π)

/-- `Γ'(θ) = i ρ(θ) e^{iθ}`: so `e^{iθ}` is the outer unit normal and `ρ` the radius of curvature. -/
theorem hasDerivAt_Gam (θ : ℝ) : HasDerivAt Gam (fr 0 (rho θ) θ) θ := by
  refine (hasDerivAt_fr (hasDerivAt_H θ) (hasDerivAt_dH θ) (hasDerivAt_id θ)).congr_deriv ?_
  simp only [id]; congr 1 <;> ring

/-- The derivative of the arm. -/
theorem hasDerivAt_arm (p x : ℝ) : HasDerivAt (arm p) (darm p x) x := by
  have h1 : HasDerivAt (fun x => H (2 * π * x)) (dH (2 * π * x) * (2 * π)) x := (hasDerivAt_H _).comp x (hasDerivAt_theta x)
  have h2 : HasDerivAt (fun x => dH (2 * π * x)) ((rho (2 * π * x) - H (2 * π * x)) * (2 * π)) x :=
    (hasDerivAt_dH _).comp x (hasDerivAt_theta x)
  refine (hasDerivAt_fr (h1.sub (hasDerivAt_tau p x)) h2 (hasDerivAt_theta x)).congr_deriv ?_
  simp only [darm]; congr 1 <;> (try simp only [Pi.sub_apply]) <;> ring

theorem continuous_arm (p : ℝ) : Continuous (arm p) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_arm p x).continuousAt

/-- `P × P' = 2π (H - τ)(ρ - τ) + H' τ'`. -/
theorem cross_arm (p x : ℝ) : cross (arm p x) (darm p x) =
    2 * π * ((H (2 * π * x) - tau p x) * (rho (2 * π * x) - tau p x)) + dH (2 * π * x) * dtau p x := by
  rw [arm, darm, cross_fr]; ring

/-! ### Elementary bounds -/

theorem H_mem (θ : ℝ) : H θ ∈ Icc (0.98 : ℝ) 1.02 := by
  have h1 := Real.neg_one_le_cos (4 * θ); have h2 := Real.cos_le_one (4 * θ)
  constructor <;> simp only [H] <;> norm_num <;> linarith

theorem dH_mem (θ : ℝ) : dH θ ∈ Icc (-0.08 : ℝ) 0.08 := by
  have h1 := Real.neg_one_le_sin (4 * θ); have h2 := Real.sin_le_one (4 * θ)
  constructor <;> simp only [dH] <;> norm_num <;> linarith

theorem rho_mem (θ : ℝ) : rho θ ∈ Icc (0.7 : ℝ) 1.3 := by
  have h1 := Real.neg_one_le_cos (4 * θ); have h2 := Real.cos_le_one (4 * θ)
  constructor <;> simp only [rho] <;> norm_num <;> linarith

section
variable {N p x : ℝ}

theorem Adm.p_le (h : Adm N p) : p ≤ 1 / 100 := by nlinarith [h.one_le, h.pos, h.width]

theorem Adm.px (h : Adm N p) (hx : x ∈ Icc 0 N) : p * x ∈ Icc (0 : ℝ) (1 / 100) :=
  ⟨mul_nonneg h.pos.le hx.1, (mul_le_mul_of_nonneg_left hx.2 h.pos.le).trans h.width⟩

theorem Adm.tau_nonneg (h : Adm N p) (hx : x ∈ Icc 0 N) : 0.99 * (p * x) ≤ tau p x := by
  have := h.px hx
  simp only [tau]; norm_num; nlinarith [this.1, this.2]

theorem tau_le (p x : ℝ) : tau p x ≤ p * x := by
  simp only [tau]; nlinarith [sq_nonneg (p * x)]

theorem Adm.tau_mem (h : Adm N p) (hx : x ∈ Icc 0 N) : tau p x ∈ Icc (0 : ℝ) 0.01 := by
  have h1 := h.px hx
  have h2 := h.tau_nonneg hx
  have h3 := tau_le p x
  constructor
  · nlinarith [h1.1]
  · norm_num at h1 ⊢; linarith [h1.2]

theorem Adm.dtau_mem (h : Adm N p) (hx : x ∈ Icc 0 N) : dtau p x ∈ Ioc (0 : ℝ) p := by
  have h1 := h.px hx
  have h2 := h.pos
  constructor <;> simp only [dtau] <;> nlinarith [h1.1, h1.2, mul_nonneg h2.le h1.1, mul_le_mul_of_nonneg_left h1.2 h2.le]

/-- **`P × P' > 0`**: the argument of `P` is strictly increasing (see also `angle_strictMono`). -/
theorem Adm.cross_pos (h : Adm N p) (hx : x ∈ Icc 0 N) : 0 < cross (arm p x) (darm p x) := by
  rw [cross_arm]
  have h1 := H_mem (2 * π * x); have h2 := rho_mem (2 * π * x); have h3 := dH_mem (2 * π * x)
  have h4 := h.tau_mem hx; have h5 := h.dtau_mem hx; have h6 := h.p_le
  have hπ := Real.pi_gt_three
  set a := H (2 * π * x) - tau p x with ha
  set b := rho (2 * π * x) - tau p x with hb
  have a1 : (0.97 : ℝ) ≤ a := by have := h1.1; have := h4.2; norm_num at *; linarith
  have b1 : (0.69 : ℝ) ≤ b := by have := h2.1; have := h4.2; norm_num at *; linarith
  have ab : (0.6 : ℝ) ≤ a * b := by norm_num at *; nlinarith
  have c1 : -(0.08 * p) ≤ dH (2 * π * x) * dtau p x := by
    have := h3.1; have := h5.1; have := h5.2; norm_num at *; nlinarith
  norm_num at *
  nlinarith

/-- **Bounds for `|P|`**: `0.97 ≤ |P| < 1.0232`. -/
theorem Adm.norm_arm (h : Adm N p) (hx : x ∈ Icc 0 N) : 0.97 ≤ ‖arm p x‖ ∧ ‖arm p x‖ < 1.0232 := by
  have h1 := H_mem (2 * π * x); have h3 := dH_mem (2 * π * x); have h4 := h.tau_mem hx
  rw [arm, norm_fr]
  obtain ⟨h1, h1'⟩ := h1; obtain ⟨h3, h3'⟩ := h3; obtain ⟨h4, h4'⟩ := h4
  norm_num at *
  constructor
  · apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg (dH (2 * π * x))]
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- `τ` is strictly increasing on `[0, N]`. -/
theorem Adm.tau_strictMono (h : Adm N p) : StrictMonoOn (tau p) (Icc 0 N) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 N) (fun x _ => (hasDerivAt_tau p x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_tau p x).hasDerivWithinAt) fun x hx => (h.dtau_mem (interior_subset hx)).1

end

/-! ### The arm at integers: the closing chord is radial -/

theorem trig_nat (n : ℕ) : Real.cos (4 * (2 * π * n)) = 1 ∧ Real.sin (4 * (2 * π * n)) = 0 ∧
    Real.cos (2 * π * n) = 1 ∧ Real.sin (2 * π * n) = 0 := by
  have e1 : 4 * (2 * π * n) = ((4 * n : ℕ) : ℝ) * (2 * π) := by push_cast; ring
  have e2 : 2 * π * n = (n : ℝ) * (2 * π) := by ring
  refine ⟨by rw [e1, Real.cos_nat_mul_two_pi], ?_, by rw [e2, Real.cos_nat_mul_two_pi], ?_⟩
  · rw [e1, ← Nat.cast_ofNat, ← mul_assoc]; exact_mod_cast Real.sin_nat_mul_pi (4 * n * 2)
  · rw [e2, ← mul_assoc]; exact_mod_cast Real.sin_nat_mul_pi (n * 2)

/-- `P(n) = 0.98 - τ(n)`, a real number, for every integer `n ≥ 0`. -/
theorem arm_nat (p : ℝ) (n : ℕ) : arm p n = ((0.98 - tau p n : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3, h4⟩ := trig_nat n
  apply Complex.ext
  · rw [arm, fr_re, h3, h4, H, h1, Complex.ofReal_re]; norm_num
  · rw [arm, fr_im, h3, h4, dH, h2, Complex.ofReal_im]; norm_num

/-- **The chord from `P(N)` to `P(0)` is radial**: the points `P(n)`, `n = 0, ..., N`, are on the positive real axis, with strictly
decreasing modulus. -/
theorem Adm.radial {N : ℕ} {p : ℝ} (h : Adm N p) :
    (∀ n : ℕ, n ≤ N → ∃ r : ℝ, 0.97 ≤ r ∧ arm p n = r) ∧
      ∀ m n : ℕ, m < n → n ≤ N → ‖arm p n‖ < ‖arm p m‖ := by
  have key : ∀ n : ℕ, n ≤ N → (0.97 : ℝ) ≤ 0.98 - tau p n := fun n hn => by
    have := (h.tau_mem (x := n) ⟨by positivity, by exact_mod_cast hn⟩).2
    norm_num at *; linarith
  refine ⟨fun n hn => ⟨_, key n hn, arm_nat p n⟩, fun m n hmn hn => ?_⟩
  have k1 := key n hn; have k2 := key m (hmn.le.trans hn)
  rw [arm_nat, arm_nat, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
  have := h.tau_strictMono (a := (m:ℝ)) (b := (n:ℝ)) ⟨by positivity, by exact_mod_cast hmn.le.trans hn⟩
    ⟨by positivity, by exact_mod_cast hn⟩ (by exact_mod_cast hmn)
  linarith

/-! ### The angle: `N` turns around `0` -/

/-- A continuous argument of `P(x)`. -/
noncomputable def angle (p x : ℝ) : ℝ := 2 * π * x + Real.arctan (dH (2 * π * x) / (H (2 * π * x) - tau p x))

section
variable {N p x : ℝ}

theorem Adm.radius_pos (h : Adm N p) (hx : x ∈ Icc 0 N) : 0.97 ≤ H (2 * π * x) - tau p x := by
  have h1 := (H_mem (2 * π * x)).1; have h4 := (h.tau_mem hx).2
  norm_num at *; linarith

/-- `P(x) = |P(x)| e^{i angle(x)}`. -/
theorem Adm.arm_polar (h : Adm N p) (hx : x ∈ Icc 0 N) :
    arm p x = (‖arm p x‖ : ℂ) * Complex.exp ((angle p x : ℂ) * I) := by
  have h1 := h.radius_pos hx
  rw [arm, norm_fr, angle]
  set a := H (2 * π * x) - tau p x
  set b := dH (2 * π * x)
  have ha : 0 < a := by norm_num at h1; linarith
  have e : √(a ^ 2 + b ^ 2) = a * √(1 + (b / a) ^ 2) := by
    rw [show a ^ 2 + b ^ 2 = a ^ 2 * (1 + (b / a) ^ 2) by field_simp, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hs : √(1 + (b / a) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [e]
  apply Complex.ext
  · rw [fr_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_add, Real.cos_arctan, Real.sin_arctan]
    field_simp
  · rw [fr_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_add, Real.cos_arctan, Real.sin_arctan]
    field_simp

/-- The derivative of the angle is `P × P' / |P|²`. -/
theorem Adm.hasDerivAt_angle (h : Adm N p) (hx : x ∈ Icc 0 N) :
    HasDerivAt (angle p) (cross (arm p x) (darm p x) / ‖arm p x‖ ^ 2) x := by
  have h1 : HasDerivAt (fun x => H (2 * π * x)) (dH (2 * π * x) * (2 * π)) x := (hasDerivAt_H _).comp x (hasDerivAt_theta x)
  have h2 : HasDerivAt (fun x => dH (2 * π * x)) ((rho (2 * π * x) - H (2 * π * x)) * (2 * π)) x :=
    (hasDerivAt_dH _).comp x (hasDerivAt_theta x)
  have ha : H (2 * π * x) - tau p x ≠ 0 := by have := h.radius_pos hx; norm_num at this; linarith
  refine ((hasDerivAt_theta x).add (h2.div (h1.sub (hasDerivAt_tau p x)) ha).arctan).congr_deriv ?_
  rw [cross_arm, arm, norm_fr, Real.sq_sqrt (by positivity)]
  simp only [Pi.sub_apply, Pi.div_apply]
  have h3 : (H (2 * π * x) - tau p x) ^ 2 + dH (2 * π * x) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **The argument of the arm is strictly increasing.** -/
theorem Adm.angle_strictMono (h : Adm N p) : StrictMonoOn (angle p) (Icc 0 N) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 N) (fun x hx => (h.hasDerivAt_angle hx).continuousAt.continuousWithinAt)
    (fun x hx => (h.hasDerivAt_angle (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
  have hx := interior_subset hx
  have h1 := (h.norm_arm hx).1
  have h2 : 0 < ‖arm p x‖ := by norm_num at h1; linarith
  exact div_pos (h.cross_pos hx) (by positivity)

end

/-- The arm makes exactly `N` turns around `0`. -/
theorem angle_nat (p : ℝ) (n : ℕ) : angle p n = 2 * π * n := by
  rw [angle, dH, (trig_nat n).2.1]; simp

/-! ### The arm is injective -/

/-- **The arm is injective.**  If `P(x) = P(y) = v`, the angles `θ`, `θ'` of the normals are both critical points of the function
`H(t) - ⟨v, e^{it}⟩`.  They are close to each other modulo `2π`, and the function is convex between them. -/
theorem Adm.injOn {N p : ℝ} (h : Adm N p) : InjOn (arm p) (Icc 0 N) := by
  intro x hx y hy hxy
  obtain ⟨a1, b1, ha1, hb1⟩ : ∃ a b, a = H (2 * π * x) - tau p x ∧ b = dH (2 * π * x) := ⟨_, _, rfl, rfl⟩
  obtain ⟨a2, b2, ha2, hb2⟩ : ∃ a b, a = H (2 * π * y) - tau p y ∧ b = dH (2 * π * y) := ⟨_, _, rfl, rfl⟩
  have A1 := h.radius_pos hx; have A2 := h.radius_pos hy
  have B1 := dH_mem (2 * π * x); have B2 := dH_mem (2 * π * y)
  have N1 := (h.norm_arm hx).2
  rw [← ha1] at A1; rw [← ha2] at A2; rw [← hb1] at B1; rw [← hb2] at B2
  -- the difference of the angles modulo `2π`
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 2 * π * y - 2 * π * x - n * (2 * π) ∈ Icc (-π) π := by
    refine ⟨toIocDiv Real.two_pi_pos (-π) (2 * π * y - 2 * π * x), ?_⟩
    have := sub_toIocDiv_zsmul_mem_Ioc Real.two_pi_pos (-π) (2 * π * y - 2 * π * x)
    rw [zsmul_eq_mul] at this
    exact ⟨this.1.le, this.2.trans (by linarith)⟩
  set δ := 2 * π * y - 2 * π * x - n * (2 * π) with hδ
  have per : ∀ f : ℝ → ℝ, (∀ t, f (t + n * (2 * π)) = f t) → f (2 * π * x + δ) = f (2 * π * y) := fun f hf => by
    rw [← hf (2 * π * x + δ), hδ]; congr 1; ring
  have pc : ∀ t, Real.cos (4 * (t + n * (2 * π))) = Real.cos (4 * t) := fun t => by
    rw [show 4 * (t + n * (2 * π)) = 4 * t + ((4 * n : ℤ) : ℝ) * (2 * π) by push_cast; ring, Real.cos_add_int_mul_two_pi]
  have ps : ∀ t, Real.sin (4 * (t + n * (2 * π))) = Real.sin (4 * t) := fun t => by
    rw [show 4 * (t + n * (2 * π)) = 4 * t + ((4 * n : ℤ) : ℝ) * (2 * π) by push_cast; ring, Real.sin_add_int_mul_two_pi]
  have pH : H (2 * π * x + δ) = H (2 * π * y) := per H fun t => by rw [H, H, pc]
  have pd : dH (2 * π * x + δ) = dH (2 * π * y) := per dH fun t => by rw [dH, dH, ps]
  have cy : Real.cos (2 * π * y) = Real.cos (2 * π * x + δ) := (per Real.cos fun t => Real.cos_add_int_mul_two_pi t n).symm
  have sy : Real.sin (2 * π * y) = Real.sin (2 * π * x + δ) := (per Real.sin fun t => Real.sin_add_int_mul_two_pi t n).symm
  have re := congrArg Complex.re hxy
  have im := congrArg Complex.im hxy
  simp only [arm] at re im
  rw [fr_re, fr_re, ← ha1, ← ha2, ← hb1, ← hb2, cy, sy, Real.cos_add, Real.sin_add] at re
  rw [fr_im, fr_im, ← ha1, ← ha2, ← hb1, ← hb2, cy, sy, Real.cos_add, Real.sin_add] at im
  have hcs := Real.sin_sq_add_cos_sq (2 * π * x)
  have hcd := Real.sin_sq_add_cos_sq δ
  -- the coordinates of the point in the frame at `x`
  have e1 : a1 = a2 * Real.cos δ - b2 * Real.sin δ := by
    linear_combination Real.cos (2 * π * x) * re + Real.sin (2 * π * x) * im - (a1 - (a2 * Real.cos δ - b2 * Real.sin δ)) * hcs
  have e2 : b1 = a2 * Real.sin δ + b2 * Real.cos δ := by
    linear_combination -Real.sin (2 * π * x) * re + Real.cos (2 * π * x) * im - (b1 - (a2 * Real.sin δ + b2 * Real.cos δ)) * hcs
  have e3 : a1 * Real.cos δ + b1 * Real.sin δ = a2 := by rw [e1, e2]; linear_combination a2 * hcd
  have e4 : b1 * Real.cos δ - a1 * Real.sin δ = b2 := by rw [e1, e2]; linear_combination b2 * hcd
  obtain ⟨B1, B1'⟩ := B1; obtain ⟨B2, B2'⟩ := B2
  have N2 : a1 ^ 2 + b1 ^ 2 < 1.0232 ^ 2 := by
    rw [arm, norm_fr, ← ha1, ← hb1, Real.sqrt_lt' (by norm_num)] at N1; exact N1
  norm_num at A1 A2 B1 B1' B2 B2' N2
  have hcos : 0.88 ≤ Real.cos δ := by
    have e5 : (a1 ^ 2 + b1 ^ 2) * Real.cos δ = a1 * a2 + b1 * b2 := by
      rw [← e3, ← e4]; ring
    by_contra hc
    push Not at hc
    norm_num at hc
    have : (a1 ^ 2 + b1 ^ 2) * Real.cos δ ≤ (a1 ^ 2 + b1 ^ 2) * (22 / 25) := mul_le_mul_of_nonneg_left hc.le (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 A1) (sub_nonneg.2 A2)]
  norm_num at hcos
  -- the critical points
  have hD : ∀ s, HasDerivAt (fun s => dH (2 * π * x + s) + a1 * Real.sin s - b1 * Real.cos s)
      (rho (2 * π * x + s) - H (2 * π * x + s) + a1 * Real.cos s + b1 * Real.sin s) s := fun s => by
    have k := (hasDerivAt_dH (2 * π * x + s)).comp_const_add (2 * π * x) s
    refine ((k.add ((Real.hasDerivAt_sin s).const_mul a1)).sub ((Real.hasDerivAt_cos s).const_mul b1)).congr_deriv ?_
    ring
  have hpos : ∀ s, |s| ≤ |δ| → 0 < rho (2 * π * x + s) - H (2 * π * x + s) + a1 * Real.cos s + b1 * Real.sin s := fun s hs => by
    have k1 : Real.cos δ ≤ Real.cos s := by
      rw [← Real.cos_abs δ, ← Real.cos_abs s]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) (abs_le.2 hn) hs
    have k2 := (rho_mem (2 * π * x + s)).1; have k3 := (H_mem (2 * π * x + s)).2
    have k4 := Real.neg_one_le_sin s; have k5 := Real.sin_le_one s
    norm_num at k2 k3
    nlinarith
  have z0 : dH (2 * π * x + 0) + a1 * Real.sin 0 - b1 * Real.cos 0 = 0 := by simp [hb1]
  have z1 : dH (2 * π * x + δ) + a1 * Real.sin δ - b1 * Real.cos δ = 0 := by rw [pd, ← hb2]; linarith
  have mono : StrictMonoOn (fun s => dH (2 * π * x + s) + a1 * Real.sin s - b1 * Real.cos s) (Icc (-|δ|) |δ|) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (fun s _ => (hD s).continuousAt.continuousWithinAt)
      (fun s _ => (hD s).hasDerivWithinAt) fun s hs => hpos s (abs_le.2 (interior_subset hs))
  have hδ0 : δ = 0 := mono.injOn ⟨neg_abs_le δ, le_abs_self δ⟩ ⟨by simp, by simp⟩ (z1.trans z0.symm)
  rw [hδ0, add_zero] at pH
  rw [hδ0] at e1
  simp only [Real.cos_zero, Real.sin_zero] at e1
  exact h.tau_strictMono.injOn hx hy (by linarith)

/-! ### Signed area -/

/-- The signed area `(1/2) ∫ c × c'` that a path `c` sweeps out as seen from `0`. -/
noncomputable def signedArea (c : ℝ → ℂ) (a b : ℝ) : ℝ := 1 / 2 * ∫ x in a..b, cross (c x) (deriv c x)

/-- The segment from `z` to `w`. -/
noncomputable def chord (z w : ℂ) (t : ℝ) : ℂ := z + (t : ℂ) * (w - z)

/-- The signed area of a path that is closed by its chord. -/
noncomputable def closedArea (c : ℝ → ℂ) (a b : ℝ) : ℝ := signedArea c a b + signedArea (chord (c b) (c a)) 0 1

/-- The signed area does not depend on the scale of the parameter, so `x` or `θ = 2πx` can be used. -/
theorem signedArea_comp_mul (c : ℝ → ℂ) (k a b : ℝ) :
    signedArea (fun t => c (k * t)) a b = signedArea c (k * a) (k * b) := by
  have h : ∀ t, cross (c (k * t)) (deriv (fun t => c (k * t)) t) = k * cross (c (k * t)) (deriv c (k * t)) := fun t => by
    rw [deriv_comp_mul_left]; simp only [cross, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
  simp only [signedArea, h]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  simpa using intervalIntegral.smul_integral_comp_mul_left (a := a) (b := b) (fun y => cross (c y) (deriv c y)) k

/-- The signed area is quadratic under scaling. -/
theorem signedArea_smul (c : ℝ → ℂ) (k a b : ℝ) :
    signedArea (fun t => (k : ℂ) * c t) a b = k ^ 2 * signedArea c a b := by
  have h : ∀ t, cross ((k : ℂ) * c t) (deriv (fun t => (k : ℂ) * c t) t) = k ^ 2 * cross (c t) (deriv c t) := fun t => by
    rw [deriv_const_mul_field]; simp only [cross, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring
  simp only [signedArea, h]
  rw [intervalIntegral.integral_const_mul]; ring

theorem signedArea_chord (z w : ℂ) : signedArea (chord z w) 0 1 = 1 / 2 * cross z w := by
  have hd : ∀ t : ℝ, HasDerivAt (chord z w) (w - z) t := fun t => by
    exact ((((hasDerivAt_id t).ofReal_comp).mul_const (w - z)).const_add z).congr_deriv (by simp)
  have h : ∀ t, cross (chord z w t) (deriv (chord z w) t) = cross z w := fun t => by
    rw [(hd t).deriv]
    simp only [cross, chord, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im]
    ring
  simp only [signedArea, h]; simp

/-- **A radial chord contributes nothing.** -/
theorem signedArea_chord_radial (r s : ℝ) (u : ℂ) : signedArea (chord (r * u) (s * u)) 0 1 = 0 := by
  rw [signedArea_chord]
  simp only [cross, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

theorem closedArea_smul (c : ℝ → ℂ) (k a b : ℝ) :
    closedArea (fun t => (k : ℂ) * c t) a b = k ^ 2 * closedArea c a b := by
  simp only [closedArea, signedArea_smul, signedArea_chord]
  simp only [cross, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

/-- For the arm with an integer number of turns the closing chord contributes `0`. -/
theorem closedArea_arm (p : ℝ) (N : ℕ) : closedArea (arm p) 0 N = signedArea (arm p) 0 N := by
  have h0 := arm_nat p 0
  rw [Nat.cast_zero] at h0
  rw [closedArea, h0, arm_nat]
  simpa using signedArea_chord_radial (0.98 - tau p N) (0.98 - tau p 0) 1

theorem continuous_integrand (p : ℝ) : Continuous fun x => cross (arm p x) (darm p x) := by
  simp only [cross_arm, H, dH, rho, tau, dtau]; fun_prop

/-- An antiderivative of `π (0.997 + 0.28 cos 8πx - 0.003 cos 16πx) - A x + B`. -/
noncomputable def prim (A B x : ℝ) : ℝ :=
  0.997 * π * x + 0.035 * Real.sin (4 * (2 * π * x)) - 0.0001875 * Real.sin (2 * (4 * (2 * π * x))) - A * x ^ 2 / 2 + B * x

/-- The derivative of `prim`. -/
noncomputable def dprim (A B x : ℝ) : ℝ :=
  π * (0.997 + 0.28 * Real.cos (4 * (2 * π * x)) - 0.003 * Real.cos (2 * (4 * (2 * π * x)))) - A * x + B

theorem hasDerivAt_prim (A B x : ℝ) : HasDerivAt (prim A B) (dprim A B x) x := by
  have t := (hasDerivAt_theta x).const_mul 4
  have h := ((((hasDerivAt_id x).const_mul (0.997 * π)).add (t.sin.const_mul 0.035)).sub ((t.const_mul 2).sin.const_mul 0.0001875)).sub
    ((((hasDerivAt_id x).pow 2).const_mul A).div_const 2) |>.add ((hasDerivAt_id x).const_mul B)
  refine h.congr_deriv ?_
  simp only [dprim, id]; push_cast; ring

theorem integral_dprim (A B : ℝ) (N : ℕ) : ∫ x in (0:ℝ)..N, dprim A B x = 0.997 * π * N - A * N ^ 2 / 2 + B * N := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_prim A B x)
    ((by unfold dprim; fun_prop : Continuous (dprim A B)).intervalIntegrable _ _)]
  have h := (trig_nat N).2.1
  simp [prim, Real.sin_two_mul, h]

/-- `H ρ = 0.997 + 0.28 cos 4θ - 0.003 cos 8θ`. -/
theorem H_mul_rho (θ : ℝ) : H θ * rho θ = 0.997 + 0.28 * Real.cos (4 * θ) - 0.003 * Real.cos (2 * (4 * θ)) := by
  rw [H, rho, Real.cos_two_mul]; ring

/-- **Area of the arm**, sharp form: `(0.997 π - 0.0118 π) N ≤ S ≤ 0.997 π N`, where `0.997 π` is the area of `Γ`. -/
theorem Adm.area_sharp {N : ℕ} {p : ℝ} (h : Adm N p) :
    0.9852 * π * N ≤ signedArea (arm p) 0 N ∧ signedArea (arm p) 0 N ≤ 0.997 * π * N := by
  have hN : (1 : ℝ) ≤ N := h.one_le
  have hp := h.pos
  have hπ := Real.pi_gt_three
  have e : signedArea (arm p) 0 N = ∫ x in (0:ℝ)..N, 1 / 2 * cross (arm p x) (darm p x) := by
    rw [intervalIntegral.integral_const_mul, signedArea]
    simp only [(hasDerivAt_arm p _).deriv]
  have ci : ∀ A B : ℝ, IntervalIntegrable (dprim A B) volume 0 N := fun A B =>
    (by unfold dprim; fun_prop : Continuous (dprim A B)).intervalIntegrable _ _
  have cj : IntervalIntegrable (fun x => 1 / 2 * cross (arm p x) (darm p x)) volume 0 N :=
    ((continuous_integrand p).const_mul (1 / 2)).intervalIntegrable _ _
  have pt : ∀ x ∈ Icc (0:ℝ) N, dprim (2.32 * π * p) (-(0.04 * p)) x ≤ 1 / 2 * cross (arm p x) (darm p x) ∧
      1 / 2 * cross (arm p x) (darm p x) ≤ dprim (0.99 * 1.67 * π * p) (0.04 * p) x := fun x hx => by
    rw [cross_arm, dprim, dprim, ← H_mul_rho]
    have h1 := H_mem (2 * π * x); have h2 := rho_mem (2 * π * x); have h3 := dH_mem (2 * π * x)
    have h4 := h.tau_mem hx; have h5 := h.dtau_mem hx; have h6 := h.tau_nonneg hx; have h7 := tau_le p x
    generalize H (2 * π * x) = u at *
    generalize rho (2 * π * x) = v at *
    generalize dH (2 * π * x) = w at *
    generalize tau p x = t at *
    generalize dtau p x = d at *
    obtain ⟨h1, h1'⟩ := h1; obtain ⟨h2, h2'⟩ := h2; obtain ⟨h3, h3'⟩ := h3; obtain ⟨h4, h4'⟩ := h4; obtain ⟨h5, h5'⟩ := h5
    norm_num at *
    have w1 : -(2 / 25 * p) ≤ w * d := by nlinarith
    have w2 : w * d ≤ 2 / 25 * p := by nlinarith
    have q1 : t * (u + v - t) ≤ 58 / 25 * (p * x) := by nlinarith
    have q3 : 167 / 100 * (99 / 100 * (p * x)) ≤ t * (u + v - t) := by nlinarith
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left q1 Real.pi_pos.le]
    · nlinarith [mul_le_mul_of_nonneg_left q3 Real.pi_pos.le]
  rw [e]
  constructor
  · refine le_trans ?_ (intervalIntegral.integral_mono_on (by positivity) (ci _ _) cj fun x hx => (pt x hx).1)
    rw [integral_dprim]
    have k1 : p * N * N ≤ 1 / 100 * N := mul_le_mul_of_nonneg_right h.width (by positivity)
    have k2 := h.width
    have k3 : 3 * (N:ℝ) ≤ π * N := mul_le_mul_of_nonneg_right hπ.le (by positivity)
    have k4 : (3:ℝ) ≤ π * N := by linarith
    norm_num at *
    nlinarith [mul_le_mul_of_nonneg_left k1 Real.pi_pos.le]
  · refine (intervalIntegral.integral_mono_on (by positivity) cj (ci _ _) fun x hx => (pt x hx).2).trans ?_
    rw [integral_dprim]
    have k1 : p * N ≤ p * N * N := le_mul_of_one_le_right (by positivity) hN
    have k2 : 0 ≤ p * N := by positivity
    norm_num at *
    nlinarith [mul_le_mul_of_nonneg_left k1 Real.pi_pos.le, mul_le_mul_of_nonneg_right hπ.le k2]

/-- **Area of the arm**: `3.095 N ≤ S ≤ 3.133 N`; the manuscript has the weaker lower bound `2.955 N`. -/
theorem Adm.area {N : ℕ} {p : ℝ} (h : Adm N p) :
    3.095 * N ≤ closedArea (arm p) 0 N ∧ closedArea (arm p) 0 N ≤ 3.133 * N := by
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  obtain ⟨h3, h4⟩ := h.area_sharp
  rw [closedArea_arm]
  norm_num at *
  constructor <;> nlinarith

/-- The bounds of Proposition `prop:ringarea` as they are in the text, with the angle `θ ∈ [0, 2πN]` as parameter. -/
theorem Adm.area_text {N : ℕ} {p : ℝ} (h : Adm N p) :
    2.955 * N ≤ signedArea (fun θ => arm p ((2 * π)⁻¹ * θ)) 0 (2 * π * N) ∧
      signedArea (fun θ => arm p ((2 * π)⁻¹ * θ)) 0 (2 * π * N) ≤ 3.133 * N := by
  have h1 := h.area
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  rw [signedArea_comp_mul, mul_zero, inv_mul_cancel_left₀ Real.two_pi_pos.ne', ← closedArea_arm]
  norm_num at *
  constructor <;> linarith [h1.1, h1.2]

/-! ### The winding number around the points of `B(0, 0.97)` -/

/-- If `|z| < r` and `w = r e^{iα}`, then `w - z` has the argument `α + arg (1 - z/w)`. -/
theorem sub_polar {w z : ℂ} {α : ℝ} (hw : w = (‖w‖ : ℂ) * Complex.exp ((α : ℂ) * I)) (h0 : w ≠ 0) :
    w - z = (‖w - z‖ : ℂ) * Complex.exp (((α + (1 - z / w).arg : ℝ) : ℂ) * I) := by
  have e : w - z = w * (1 - z / w) := by field_simp
  have k := Complex.norm_mul_exp_arg_mul_I (1 - z / w)
  have e2 : w * (1 - z / w) = ((‖w‖ : ℂ) * Complex.exp ((α : ℂ) * I)) * ((‖1 - z / w‖ : ℂ) * Complex.exp (((1 - z / w).arg : ℂ) * I)) := by
    rw [k, ← hw]
  rw [e, norm_mul, e2]
  push_cast
  rw [add_mul, Complex.exp_add]; ring

theorem one_sub_div_mem {w z : ℂ} (h : ‖z‖ < ‖w‖) : 1 - z / w ∈ Complex.slitPlane := by
  left
  have h1 : ‖z / w‖ < 1 := by rw [norm_div, div_lt_one ((norm_nonneg z).trans_lt h)]; exact h
  have h2 := Complex.re_le_norm (z / w)
  rw [Complex.sub_re, Complex.one_re]; linarith

/-- **The winding number is `N` on `B(0, 0.97)`.**  For `|z| < 0.97` there are continuous arguments `φ` of `P - z` on the arm and `ψ` of `Q - z` on the chord `Q`
from `P(N)` to `P(0)` that fit together at `P(N)`, and the total change is `2πN`. -/
theorem Adm.winding {N : ℕ} {p : ℝ} (h : Adm N p) {z : ℂ} (hz : ‖z‖ < 0.97) : ∃ φ ψ : ℝ → ℝ,
    ContinuousOn φ (Icc 0 N) ∧ ContinuousOn ψ (Icc 0 1) ∧
    (∀ x ∈ Icc (0:ℝ) N, arm p x - z = (‖arm p x - z‖ : ℂ) * Complex.exp ((φ x : ℂ) * I)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, chord (arm p N) (arm p 0) t - z = (‖chord (arm p N) (arm p 0) t - z‖ : ℂ) * Complex.exp ((ψ t : ℂ) * I)) ∧
    ψ 0 = φ N ∧ ψ 1 - φ 0 = 2 * π * N := by
  have hN : (0:ℝ) ≤ N := N.cast_nonneg
  have a0 := arm_nat p 0
  rw [Nat.cast_zero] at a0
  have aN := arm_nat p N
  have n0 : (0.97 : ℝ) ≤ 0.98 - tau p 0 := by simp only [tau]; norm_num
  have nN : (0.97 : ℝ) ≤ 0.98 - tau p N := by
    have := (h.tau_mem (x := N) ⟨hN, le_rfl⟩).2
    norm_num at *; linarith
  set r := 0.98 - tau p N
  set s := 0.98 - tau p 0
  -- the chord
  have hc : ∀ t ∈ Icc (0:ℝ) 1, ∃ u : ℝ, 0.97 ≤ u ∧ chord (arm p N) (arm p 0) t = u := fun t ht => by
    refine ⟨r + t * (s - r), ?_, by rw [chord, a0, aN]; push_cast; ring⟩
    nlinarith [mul_nonneg ht.1 (sub_nonneg.2 n0), mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 nN)]
  have pos : (0:ℝ) < 0.97 := by norm_num
  have cc : Continuous (chord (arm p N) (arm p 0)) := by unfold chord; fun_prop
  have cl : ∀ w : ℂ, 0.97 ≤ ‖w‖ → ContinuousAt (fun w => (1 - z / w).arg) w := fun w hw => by
    have hw0 : w ≠ 0 := norm_pos_iff.1 (pos.trans_le hw)
    have k : ContinuousAt (fun w : ℂ => 1 - z / w) w := by fun_prop (disch := exact hw0)
    exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (one_sub_div_mem (hz.trans_le hw))) k
  refine ⟨fun x => angle p x + (1 - z / arm p x).arg, fun t => 2 * π * N + (1 - z / chord (arm p N) (arm p 0) t).arg, fun x hx => ?_, fun t ht => ?_,
    fun x hx => ?_, fun t ht => ?_, ?_, ?_⟩
  · exact ((h.hasDerivAt_angle hx).continuousAt.add
      (ContinuousAt.comp (g := fun w => (1 - z / w).arg) (cl _ (h.norm_arm hx).1) (continuous_arm p).continuousAt)).continuousWithinAt
  · obtain ⟨u, hu, e⟩ := hc t ht
    have hn : 0.97 ≤ ‖chord (arm p N) (arm p 0) t‖ := by rw [e, Complex.norm_real]; exact hu.trans (le_abs_self u)
    exact (continuousAt_const.add (ContinuousAt.comp (g := fun w => (1 - z / w).arg) (cl _ hn) cc.continuousAt)).continuousWithinAt
  · exact sub_polar (h.arm_polar hx) (norm_pos_iff.1 (pos.trans_le (h.norm_arm hx).1))
  · obtain ⟨u, hu, e⟩ := hc t ht
    have hu0 : 0 < u := pos.trans_le hu
    refine sub_polar ?_ (by rw [e]; exact_mod_cast hu0.ne')
    have e3 : Complex.exp (((2 * π * N : ℝ) : ℂ) * I) = 1 := by
      have := trig_nat N
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re, this.2.2.1]; simp
      · rw [Complex.exp_ofReal_mul_I_im, this.2.2.2]; simp
    rw [e3, mul_one, e, Complex.norm_real, Real.norm_of_nonneg hu0.le]
  · simp [chord, angle_nat]
  · have := angle_nat p 0
    rw [Nat.cast_zero, mul_zero] at this
    simp [chord, this]

/-! ### Squares -/

open Nonround (SqC)

/-- A set without inscribed squares.  `SqC A B C D` lists the vertices counter-clockwise; see `SquareFree.clockwise`. -/
def SquareFree (S : Set ℂ) : Prop := ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, ∀ D ∈ S, ¬ SqC A B C D

/-- Squares whose vertices are listed clockwise are excluded, too. -/
theorem SquareFree.clockwise {S : Set ℂ} (h : SquareFree S) {A B C D : ℂ} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (hD : D ∈ S) :
    ¬ (B ≠ A ∧ C = B - I * (B - A) ∧ D = A - I * (B - A)) := fun ⟨h1, h2, h3⟩ =>
  h B hB A hA D hD C hC ⟨h1.symm, by rw [h3]; ring, by rw [h2]; ring⟩

theorem SquareFree.mono {S T : Set ℂ} (h : SquareFree T) (hST : S ⊆ T) : SquareFree S :=
  fun A hA B hB C hC D hD => h A (hST hA) B (hST hB) C (hST hC) D (hST hD)

/-- **Similarities preserve squares.** -/
theorem sqC_similar {k : ℂ} (hk : k ≠ 0) (b A B C D : ℂ) :
    SqC (k * A + b) (k * B + b) (k * C + b) (k * D + b) ↔ SqC A B C D := by
  have e : ∀ X Y Z W : ℂ, k * X + b = k * Y + b + I * (k * Z + b - (k * W + b)) ↔ X = Y + I * (Z - W) := fun X Y Z W => by
    rw [show k * Y + b + I * (k * Z + b - (k * W + b)) = k * (Y + I * (Z - W)) + b by ring, add_left_inj, mul_right_inj' hk]
  rw [SqC, SqC, e, e, ne_eq, add_left_inj, mul_right_inj' hk]

/-- **Similarities preserve square-free sets**; no hypothesis is needed for this. -/
theorem squareFree_similar {k : ℂ} (hk : k ≠ 0) (b : ℂ) (S : Set ℂ) :
    SquareFree ((fun z => k * z + b) '' S) ↔ SquareFree S := by
  constructor
  · intro h A hA B hB C hC D hD hs
    exact h _ (mem_image_of_mem _ hA) _ (mem_image_of_mem _ hB) _ (mem_image_of_mem _ hC) _ (mem_image_of_mem _ hD)
      ((sqC_similar hk b A B C D).2 hs)
  · rintro h _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hs
    exact h A hA B hB C hC D hD ((sqC_similar hk b A B C D).1 hs)

/-- **The statement of Proposition `prop:nonroundfree`**: for all real `N ≥ 1` and `p > 0` with `p N ≤ 1/100` and `p N² ≤ 2/5` the arm is
injective, is in the ring of width `1/100` inside `Γ`, and contains no square.

This is a *hypothesis* here.  In the manuscript the absence of squares is a certified computation (interval arithmetic, `s3b_theorem.py`); it is NOT
proved in Lean.  The other two parts are proved below (`nonRoundFree_iff`). -/
def NonRoundFree : Prop := ∀ N p : ℝ, Adm N p → InjOn (arm p) (Icc 0 N) ∧
  (∀ x ∈ Icc (0:ℝ) N, ∃ t ∈ Icc (0:ℝ) (1 / 100), arm p x = Gam (2 * π * x) - (t : ℂ) * Complex.exp (((2 * π * x : ℝ) : ℂ) * I)) ∧
  SquareFree (arm p '' Icc 0 N)

/-- The arm runs at depth `τ(x)` below `Γ`, along the normal `e^{iθ}`. -/
theorem arm_eq_Gam_sub (p x : ℝ) :
    arm p x = Gam (2 * π * x) - (tau p x : ℂ) * Complex.exp (((2 * π * x : ℝ) : ℂ) * I) := by
  simp only [arm, Gam, fr]; push_cast; ring

/-- Only the absence of squares is really assumed in `NonRoundFree`. -/
theorem nonRoundFree_iff : NonRoundFree ↔ ∀ N p : ℝ, Adm N p → SquareFree (arm p '' Icc 0 N) := by
  refine ⟨fun h N p hp => (h N p hp).2.2, fun h N p hp => ⟨hp.injOn, fun x hx => ⟨_, ?_, arm_eq_Gam_sub p x⟩, h N p hp⟩⟩
  have := hp.tau_mem hx
  norm_num at this ⊢; exact this

/-! ### A part of the hypothesis that is proved: arcs of `23/100` turns -/

/-- If two orthogonal coordinates increase along an arc, the arc contains no square: the angle between two chords is less than a right one. -/
theorem squareFree_of_mono {c : ℝ → ℂ} {S : Set ℝ} (α : ℝ)
    (h1 : StrictMonoOn (fun x => (c x).re * Real.cos α + (c x).im * Real.sin α) S)
    (h2 : StrictMonoOn (fun x => (c x).im * Real.cos α - (c x).re * Real.sin α) S) : SquareFree (c '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ - _ ⟨w, hw, rfl⟩ ⟨hne, -, hD⟩
  have r := congrArg Complex.re hD
  have i := congrArg Complex.im hD
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
    zero_mul, one_mul, zero_sub, zero_add] at r i
  have e1 : (c w).re * Real.cos α + (c w).im * Real.sin α - ((c x).re * Real.cos α + (c x).im * Real.sin α) =
      -((c y).im * Real.cos α - (c y).re * Real.sin α - ((c x).im * Real.cos α - (c x).re * Real.sin α)) := by rw [r, i]; ring
  have e2 : (c w).im * Real.cos α - (c w).re * Real.sin α - ((c x).im * Real.cos α - (c x).re * Real.sin α) =
      (c y).re * Real.cos α + (c y).im * Real.sin α - ((c x).re * Real.cos α + (c x).im * Real.sin α) := by rw [r, i]; ring
  have key : ∀ s ∈ S, ∀ t ∈ S, s < t → _ ∧ _ := fun s hs t ht hst => And.intro (h1 hs ht hst) (h2 hs ht hst)
  simp only at key
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have k1 := key x hx y hy hxy
    rcases lt_trichotomy x w with hw' | rfl | hw'
    · have k2 := key x hx w hw hw'; linarith [k1.1, k1.2, k2.1, k2.2]
    · linarith [k1.1, k1.2]
    · have k2 := key w hw x hx hw'; linarith [k1.1, k1.2, k2.1, k2.2]
  · exact hne rfl
  · have k1 := key y hy x hx hxy
    rcases lt_trichotomy x w with hw' | rfl | hw'
    · have k2 := key x hx w hw hw'; linarith [k1.1, k1.2, k2.1, k2.2]
    · linarith [k1.1, k1.2]
    · have k2 := key w hw x hx hw'; linarith [k1.1, k1.2, k2.1, k2.2]

/-- **A proved case**: no arc of `23/100` turns of the arm contains a square. -/
theorem Adm.short_arc_free {N p : ℝ} (h : Adm N p) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : x₀ + 0.23 ≤ N) :
    SquareFree (arm p '' Icc x₀ (x₀ + 0.23)) := by
  have hπ := Real.pi_gt_three
  have dre : ∀ x, HasDerivAt (fun x => (arm p x).re) (darm p x).re x := fun x =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_arm p x)
  have dim : ∀ x, HasDerivAt (fun x => (arm p x).im) (darm p x).im x := fun x =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_arm p x)
  have hsub : Icc x₀ (x₀ + 0.23) ⊆ Icc 0 N := Icc_subset_Icc hx₀ hx₁
  -- the derivative in the frame `-e^{iθ₀}`, `i e^{iθ₀}`
  have bd : ∀ x ∈ Icc x₀ (x₀ + 0.23), ∃ s, s = 2 * π * x - 2 * π * x₀ ∧ 0 ≤ Real.sin s ∧ 0.08 ≤ Real.cos s ∧ Real.sin s ≤ 1 ∧
      4 ≤ 2 * π * (rho (2 * π * x) - tau p x) ∧ 0 < dtau p x ∧ dtau p x ≤ 0.01 := fun x hx => by
    have h2 := (rho_mem (2 * π * x)).1; have h4 := (h.tau_mem (hsub hx)).2; have h5 := h.dtau_mem (hsub hx); have h6 := h.p_le
    have s0 : 0 ≤ 2 * π * x - 2 * π * x₀ := by nlinarith [hx.1]
    have s1 : 2 * π * x - 2 * π * x₀ ≤ 0.46 * π := by have := hx.2; norm_num at *; nlinarith
    refine ⟨_, rfl, Real.sin_nonneg_of_nonneg_of_le_pi s0 (by norm_num at s1; linarith), ?_, Real.sin_le_one _, ?_, h5.1, ?_⟩
    · have k := Real.one_sub_mul_le_cos s0 (by norm_num at s1; linarith)
      have k2 : 2 / π * (2 * π * x - 2 * π * x₀) ≤ 2 / π * (0.46 * π) := mul_le_mul_of_nonneg_left s1 (by positivity)
      rw [show 2 / π * (0.46 * π) = 0.92 by field_simp; norm_num] at k2
      norm_num at *; linarith
    · norm_num at *; nlinarith
    · norm_num at *; linarith [h5.2]
  have m1 : ∀ x, (darm p x).re * Real.cos (2 * π * x₀ + π / 2) + (darm p x).im * Real.sin (2 * π * x₀ + π / 2) =
      2 * π * (rho (2 * π * x) - tau p x) * Real.cos (2 * π * x - 2 * π * x₀) - dtau p x * Real.sin (2 * π * x - 2 * π * x₀) := fun x => by
    rw [darm, fr_re, fr_im, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub, Real.sin_sub]; ring
  have m2 : ∀ x, (darm p x).im * Real.cos (2 * π * x₀ + π / 2) - (darm p x).re * Real.sin (2 * π * x₀ + π / 2) =
      dtau p x * Real.cos (2 * π * x - 2 * π * x₀) + 2 * π * (rho (2 * π * x) - tau p x) * Real.sin (2 * π * x - 2 * π * x₀) := fun x => by
    rw [darm, fr_re, fr_im, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub, Real.sin_sub]; ring
  have d1 := fun x => ((dre x).mul_const (Real.cos (2 * π * x₀ + π / 2))).add ((dim x).mul_const (Real.sin (2 * π * x₀ + π / 2)))
  have d2 := fun x => ((dim x).mul_const (Real.cos (2 * π * x₀ + π / 2))).sub ((dre x).mul_const (Real.sin (2 * π * x₀ + π / 2)))
  refine squareFree_of_mono (2 * π * x₀ + π / 2) ?_ ?_
  · refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (fun x _ => (d1 x).continuousAt.continuousWithinAt)
      (fun x _ => (d1 x).hasDerivWithinAt) fun x hx => ?_
    obtain ⟨s, hs, h1, h2, h3, h4, h5, h6⟩ := bd x (interior_subset hx)
    rw [m1, ← hs]
    norm_num at h2 h6
    nlinarith
  · refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (fun x _ => (d2 x).continuousAt.continuousWithinAt)
      (fun x _ => (d2 x).hasDerivWithinAt) fun x hx => ?_
    obtain ⟨s, hs, h1, h2, h3, h4, h5, h6⟩ := bd x (interior_subset hx)
    rw [m2, ← hs]
    norm_num at h2 h6
    nlinarith

/-! ### Small scales -/

/-- The number of turns `N = ⌈a / (2.82 R²)⌉`. -/
noncomputable def turns (a R : ℝ) : ℕ := ⌈a / (2.82 * R ^ 2)⌉₊

/-- The pitch `p = min(1/(100 N), 2/(5 N²))`. -/
noncomputable def pitch (N : ℝ) : ℝ := min (1 / (100 * N)) (2 / (5 * N ^ 2))

/-- The scaled curve `(R / 1.0232) Γ`. -/
noncomputable def sGam (R θ : ℝ) : ℂ := ((R / 1.0232 : ℝ) : ℂ) * Gam θ

/-- The scaled arm `(R / 1.0232) P`. -/
noncomputable def sArm (R p x : ℝ) : ℂ := ((R / 1.0232 : ℝ) : ℂ) * arm p x

theorem adm_pitch {N : ℝ} (hN : 1 ≤ N) : Adm N (pitch N) := by
  have h0 : 0 < N := by linarith
  refine ⟨hN, lt_min (by positivity) (by positivity), ?_, ?_⟩
  · calc pitch N * N ≤ 1 / (100 * N) * N := mul_le_mul_of_nonneg_right (min_le_left _ _) h0.le
      _ = 1 / 100 := by field_simp
  · calc pitch N * N ^ 2 ≤ 2 / (5 * N ^ 2) * N ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 2 / 5 := by field_simp

/-- The scaled arm contains a square if and only if the arm does. -/
theorem squareFree_sArm {R : ℝ} (hR : 0 < R) (p : ℝ) (S : Set ℝ) : SquareFree (sArm R p '' S) ↔ SquareFree (arm p '' S) := by
  have hk : ((R / 1.0232 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [← squareFree_similar hk 0 (arm p '' S), image_image]
  simp only [add_zero]
  rfl

/-- **Scaling theorem** (Proposition `prop:ringarea` without the statement on squares; nothing is assumed).  Let `a, R > 0`, `N = ⌈a/(2.82 R²)⌉`,
`p = min(1/(100 N), 2/(5 N²))`.  Then the arm `(R/1.0232) P`, `0 ≤ x ≤ N`,
* is admissible, continuous and injective, and lies in the open ball `B(0, R)`;
* has signed area at least `a`;
* runs along the normals `e^{iθ}` of `(R/1.0232) Γ` at the depth `(R/1.0232) τ(x) ≥ 0`, the largest depth is `(R/1.0232) τ(N)`, and it
  is at most `(2/5) R/N` and at most `1.13 R³/a`;
* has gaps `|P(x+1) - P(x)|` between `0.99` and `1` times the gap at `x = 0`, which is the largest one. -/
theorem scaling {a R : ℝ} (ha : 0 < a) (hR : 0 < R) {N : ℕ} {p : ℝ} (hN : N = turns a R) (hp : p = pitch N) :
    Adm N p ∧ Continuous (sArm R p) ∧ InjOn (sArm R p) (Icc 0 N) ∧
    (∀ x ∈ Icc (0:ℝ) N, sArm R p x ∈ Metric.ball (0:ℂ) R) ∧
    a ≤ closedArea (sArm R p) 0 N ∧
    (∀ x, sArm R p x = sGam R (2 * π * x) - ((R / 1.0232 * tau p x : ℝ) : ℂ) * Complex.exp (((2 * π * x : ℝ) : ℂ) * I)) ∧
    (∀ x ∈ Icc (0:ℝ) N, 0 ≤ R / 1.0232 * tau p x) ∧
    IsGreatest ((fun x => R / 1.0232 * tau p x) '' Icc 0 N) (R / 1.0232 * tau p N) ∧
    R / 1.0232 * tau p N ≤ 2 / 5 * (R / N) ∧ R / 1.0232 * tau p N ≤ 1.13 * R ^ 3 / a ∧
    ∀ x : ℝ, 0 ≤ x → x + 1 ≤ N → 0 < ‖sArm R p (x + 1) - sArm R p x‖ ∧
      0.99 * ‖sArm R p 1 - sArm R p 0‖ ≤ ‖sArm R p (x + 1) - sArm R p x‖ ∧
      ‖sArm R p (x + 1) - sArm R p x‖ ≤ ‖sArm R p 1 - sArm R p 0‖ := by
  have hN0 : 0 < N := hN ▸ Nat.ceil_pos.2 (by positivity)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hNp : (0 : ℝ) < N := by linarith
  have hNa : a ≤ 2.82 * R ^ 2 * N := by
    have := Nat.le_ceil (a / (2.82 * R ^ 2))
    rw [div_le_iff₀ (by positivity)] at this
    rw [hN, turns]; linarith
  have h : Adm N p := hp ▸ adm_pitch hN1
  have hk : 0 < R / 1.0232 := by positivity
  have hk' : ((R / 1.0232 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  have top : (N : ℝ) ∈ Icc (0:ℝ) N := ⟨hNp.le, le_rfl⟩
  have width : R / 1.0232 * tau p N ≤ 1 / 1.0232 * (2 / 5 * (R / N)) := by
    have t1 : tau p N ≤ 2 / 5 / N := by
      rw [le_div_iff₀ hNp]; nlinarith [tau_le p N, h.sq]
    calc R / 1.0232 * tau p N ≤ R / 1.0232 * (2 / 5 / N) := mul_le_mul_of_nonneg_left t1 hk.le
      _ = 1 / 1.0232 * (2 / 5 * (R / N)) := by ring
  have rn : 0 < R / N := by positivity
  have gap : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ N → ‖sArm R p (x + 1) - sArm R p x‖ = R / 1.0232 * (p - 1 / 4 * p ^ 2 * (2 * x + 1)) := fun x h0 h1 => by
    have e : sArm R p (x + 1) - sArm R p x = ((-(R / 1.0232 * (p - 1 / 4 * p ^ 2 * (2 * x + 1))) : ℝ) : ℂ) * Complex.exp (((2 * π * x : ℝ) : ℂ) * I) := by
      have t : arm p (x + 1) = fr (H (2 * π * x) - tau p (x + 1)) (dH (2 * π * x)) (2 * π * x) := by
        have q : 2 * π * (x + 1) = 2 * π * x + (1 : ℤ) * (2 * π) := by push_cast; ring
        have q4 : 4 * (2 * π * x + (1 : ℤ) * (2 * π)) = 4 * (2 * π * x) + (4 : ℤ) * (2 * π) := by push_cast; ring
        rw [arm, q, fr_add_two_pi, H, dH, q4, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]; rfl
      rw [sArm, sArm, t]
      simp only [arm, fr, tau]; push_cast; ring
    have pos : 0 < p - 1 / 4 * p ^ 2 * (2 * x + 1) := by nlinarith [h.pos, h.width, mul_pos h.pos h.pos]
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
  refine ⟨h, (continuous_arm p).const_mul _, fun x hx y hy hxy => h.injOn hx hy (mul_left_cancel₀ hk' hxy), fun x hx => ?_, ?_, fun x => ?_,
    fun x hx => mul_nonneg hk.le (h.tau_mem hx).1, ⟨mem_image_of_mem _ top, ?_⟩, ?_, ?_, fun x h0 h1 => ?_⟩
  · rw [mem_ball_zero_iff, sArm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
    calc R / 1.0232 * ‖arm p x‖ < R / 1.0232 * 1.0232 := mul_lt_mul_of_pos_left (h.norm_arm hx).2 hk
      _ = R := by field_simp
  · have e : closedArea (sArm R p) 0 N = (R / 1.0232) ^ 2 * closedArea (arm p) 0 N := closedArea_smul _ _ _ _
    rw [e]
    calc a ≤ 2.82 * R ^ 2 * N := hNa
      _ ≤ (R / 1.0232) ^ 2 * (3.095 * N) := by
        have : 0 < R ^ 2 * N := by positivity
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; norm_num; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h.area.1 (by positivity)
  · rw [sArm, sGam, arm_eq_Gam_sub]; push_cast; ring
  · rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (h.tau_strictMono.monotoneOn hx top hx.2) hk.le
  · refine width.trans ?_; norm_num; linarith
  · refine width.trans ?_
    have : R / N ≤ 2.82 * R ^ 3 / a := by rw [div_le_div_iff₀ hNp ha]; nlinarith
    calc 1 / 1.0232 * (2 / 5 * (R / N)) ≤ 1 / 1.0232 * (2 / 5 * (2.82 * R ^ 3 / a)) := by gcongr
      _ = 1 / 1.0232 * (2 / 5 * 2.82) * (R ^ 3 / a) := by ring
      _ ≤ 1.13 * (R ^ 3 / a) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  · have g0 := gap 0 le_rfl (by linarith)
    rw [zero_add] at g0
    rw [gap x h0 h1, g0]
    have k1 : p * p * x ≤ p * (1 / 100) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.px ⟨h0, by linarith⟩).2 h.pos.le
    have k2 := h.pos; have k3 := h.p_le
    have k4 : 0 ≤ p * p * x := by positivity
    have k5 : p * p ≤ p * (1 / 100) := mul_le_mul_of_nonneg_left k3 k2.le
    refine ⟨mul_pos hk (by nlinarith), ?_, mul_le_mul_of_nonneg_left (by nlinarith) hk.le⟩
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num; nlinarith) hk.le

/-- **Proposition `prop:ringarea`, squares**: if the arm of Proposition `prop:nonroundfree` has no squares, the scaled arm has none. -/
theorem scaled_free (hF : NonRoundFree) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    SquareFree (sArm R (pitch (turns a R)) '' Icc 0 (turns a R : ℝ)) :=
  (squareFree_sArm hR _ _).2 (hF _ _ (scaling ha hR rfl rfl).1).2.2

/-- **Area at small scales**: for all `a, R > 0` there is an injective arm in `B(0, R)` with signed area at least `a` and without squares, if
Proposition `prop:nonroundfree` holds. -/
theorem area_at_small_scales (hF : NonRoundFree) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ∃ (c : ℝ → ℂ) (L : ℝ), 0 < L ∧ Differentiable ℝ c ∧ InjOn c (Icc 0 L) ∧ c '' Icc 0 L ⊆ Metric.ball 0 R ∧ SquareFree (c '' Icc 0 L) ∧
      a ≤ closedArea c 0 L := by
  obtain ⟨h1, -, h3, h4, h5, -⟩ := scaling ha hR rfl rfl
  exact ⟨_, _, by linarith [h1.one_le], fun x => ((hasDerivAt_arm _ x).const_mul _).differentiableAt, h3, by rintro _ ⟨x, hx, rfl⟩; exact h4 x hx,
    scaled_free hF ha hR, h5⟩

/-! ### Examples -/

/-- `N = 10` turns with the pitch `p = 1/1000`. -/
theorem adm_ten : Adm 10 (1 / 1000) := by constructor <;> norm_num

/-- There are admissible arms for every number `N ≥ 1` of turns. -/
example (N : ℝ) (hN : 1 ≤ N) : ∃ p, Adm N p := ⟨_, adm_pitch hN⟩

/-- `N = 10`: the arm is injective, and its signed area is between `30.95` and `31.33`. -/
example : InjOn (arm (1 / 1000)) (Icc 0 10) ∧ 30.95 ≤ closedArea (arm (1 / 1000)) 0 10 ∧ closedArea (arm (1 / 1000)) 0 10 ≤ 31.33 := by
  have h : Adm (10 : ℕ) (1 / 1000) := by exact_mod_cast adm_ten
  have k := h.area
  push_cast at k
  norm_num at k ⊢
  exact ⟨by simpa using adm_ten.injOn, k⟩

/-- `N = 10`: the arc `2 ≤ x ≤ 2.23` contains no square; this is the part of `NonRoundFree` that is proved. -/
example : SquareFree (arm (1 / 1000) '' Icc 2 (2 + 0.23)) := adm_ten.short_arc_free (by norm_num) (by norm_num)

/-- Area `a = 1` in the disc of radius `R = 1/10`: `36` turns. -/
theorem turns_example : turns 1 (1 / 10) = 36 := by
  rw [turns, Nat.ceil_eq_iff (by norm_num)]; norm_num

theorem pitch_example : pitch 36 = 1 / 3600 := by
  rw [pitch, min_eq_left] <;> norm_num

/-- `a = 1`, `R = 1/10`: an injective arm of `36` turns in the disc of radius `1/10` with signed area at least `1`, in a ring of width at most `0.00113`. -/
example : InjOn (sArm (1 / 10) (1 / 3600)) (Icc 0 36) ∧ (∀ x ∈ Icc (0:ℝ) 36, sArm (1 / 10) (1 / 3600) x ∈ Metric.ball (0:ℂ) (1 / 10)) ∧
    1 ≤ closedArea (sArm (1 / 10) (1 / 3600)) 0 36 ∧ 1 / 10 / 1.0232 * tau (1 / 3600) 36 ≤ 0.00113 := by
  have h := scaling (a := 1) (R := 1 / 10) (N := 36) (p := 1 / 3600) one_pos (by norm_num) turns_example.symm (by exact_mod_cast pitch_example.symm)
  push_cast at h
  obtain ⟨-, -, h1, h2, h3, -, -, -, -, h4, -⟩ := h
  exact ⟨h1, h2, h3, h4.trans (by norm_num)⟩

/-- The same arm has no squares if `NonRoundFree` holds. -/
example (hF : NonRoundFree) : SquareFree (sArm (1 / 10) (1 / 3600) '' Icc 0 36) := by
  have h := scaled_free hF (a := 1) (R := 1 / 10) one_pos (by norm_num)
  rw [turns_example] at h
  push_cast at h
  rwa [pitch_example] at h

/-- `Γ` itself has an inscribed square, with the centre `0`.  So `NonRoundFree` depends on the depth `τ`. -/
theorem gam_square : ¬ SquareFree (range Gam) := by
  have g : ∀ n : ℕ, Gam (n * (π / 2)) = 0.98 * Complex.exp (((n * (π / 2) : ℝ) : ℂ) * I) := fun n => by
    have e1 : 4 * ((n:ℝ) * (π / 2)) = (n : ℝ) * (2 * π) := by ring
    have e2 : 4 * ((n:ℝ) * (π / 2)) = ((2 * n : ℕ) : ℝ) * π := by push_cast; ring
    have c : Real.cos (4 * ((n:ℝ) * (π / 2))) = 1 := by rw [e1, Real.cos_nat_mul_two_pi]
    have d : Real.sin (4 * ((n:ℝ) * (π / 2))) = 0 := by rw [e2, Real.sin_nat_mul_pi]
    rw [Gam, fr, H, dH, c, d]; norm_num
  have e : Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I := by push_cast; exact Complex.exp_pi_div_two_mul_I
  have pw : ∀ n : ℕ, Gam (n * (π / 2)) = 0.98 * I ^ n := fun n => by
    have e3 := Complex.exp_natCast_mul n (((π / 2 : ℝ) : ℂ) * I)
    rw [e] at e3
    rw [g, ← e3]; push_cast; ring_nf
  intro h
  refine h _ ⟨_, pw 0⟩ _ ⟨_, pw 1⟩ _ ⟨_, pw 2⟩ _ ⟨_, pw 3⟩ ⟨?_, ?_, ?_⟩
  · intro h; have := congrArg Complex.im h; norm_num at this
  · ring
  · linear_combination (0.98 * I - 0.98) * Complex.I_sq

end RingArea

end InscribedSquare

#print axioms InscribedSquare.RingArea.hasDerivAt_arm
#print axioms InscribedSquare.RingArea.Adm.cross_pos
#print axioms InscribedSquare.RingArea.Adm.angle_strictMono
#print axioms InscribedSquare.RingArea.Adm.norm_arm
#print axioms InscribedSquare.RingArea.Adm.radial
#print axioms InscribedSquare.RingArea.Adm.injOn
#print axioms InscribedSquare.RingArea.Adm.winding
#print axioms InscribedSquare.RingArea.closedArea_arm
#print axioms InscribedSquare.RingArea.Adm.area_sharp
#print axioms InscribedSquare.RingArea.Adm.area
#print axioms InscribedSquare.RingArea.Adm.area_text
#print axioms InscribedSquare.RingArea.squareFree_similar
#print axioms InscribedSquare.RingArea.nonRoundFree_iff
#print axioms InscribedSquare.RingArea.Adm.short_arc_free
#print axioms InscribedSquare.RingArea.scaling
#print axioms InscribedSquare.RingArea.scaled_free
#print axioms InscribedSquare.RingArea.area_at_small_scales
#print axioms InscribedSquare.RingArea.turns_example
#print axioms InscribedSquare.RingArea.gam_square

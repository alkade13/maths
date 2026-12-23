module

public import InscribedSquare
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Coils without squares (Theorem 9.2)

For every amount of rotation `T > 0` the coil `coil T` is an embedded line that agrees with the `x`-axis
outside the disc of radius `√1.01`, turns by more than `2T` inside it, and contains no square
(`coil_square_free`) and no rectangle with side ratio in `[3/5, 5/3]` (`coil_rectangle_free`).

With `d t = (1/100)^(2^t)` it consists of
* the two rays `{(x,0) : x² ≥ 1.01}`,
* the arm `A = {√(1+d t) e^{it} : 0 ≤ t ≤ T}` and the arm `B = {-√(1+d t) e^{it} : 0 ≤ t ≤ T+π}`,
* the radial tip `J` that joins the ends of `A` and `B`.

The proof covers all corners (ray/arm, arm `A`/tip, tip/arm `B`) and the tip itself.

* `V`: polar coordinates and *time* of a point of the coil; `V.ord`: each arm is linearly ordered.
* `tri_free`: no right triangle with leg ratio in `[3/5,5/3]` close together on one arm.
* `adj_free`: no rectangle with one side on one strand and the opposite side on later strands.
* `line_case`: no rectangle with two opposite vertices on the tip.
* `geo`: a rectangle on the coil is small or nearly centred; `small_case`, `center_case`: neither exists.

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Real Set

namespace InscribedSquare.Coil

/-- The height function: `|z|² = 1 + d t` on the arms, `d t = 100^(-2^t)`. -/
noncomputable def d (t : ℝ) : ℝ := (1/100 : ℝ) ^ ((2:ℝ) ^ t)

theorem d_pos (t : ℝ) : 0 < d t := by unfold d; positivity

theorem two_rpow_ge_one {t : ℝ} (ht : 0 ≤ t) : (1:ℝ) ≤ 2 ^ t := one_le_rpow (by norm_num) ht

theorem d_anti {s t : ℝ} (h : s ≤ t) : d t ≤ d s :=
  rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (rpow_le_rpow_of_exponent_le (by norm_num) h)

theorem d_zero : d 0 = 1/100 := by simp [d]

theorem d_le {t : ℝ} (ht : 0 ≤ t) : d t ≤ 1/100 := d_zero ▸ d_anti ht

theorem d_add_one {t : ℝ} (ht : 0 ≤ t) : d (t + 1) ≤ d t / 100 := by
  have h1 := two_rpow_ge_one ht
  have : d t / 100 = (1/100 : ℝ) ^ ((2:ℝ) ^ t + 1) := by
    rw [rpow_add (by norm_num), rpow_one]; unfold d; ring
  rw [this]; unfold d
  apply rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
  rw [rpow_add (by norm_num), rpow_one]; linarith

theorem d_add_two {t : ℝ} (ht : 0 ≤ t) : d (t + 2) ≤ d t ^ 2 / 100 := by
  have h1 := two_rpow_ge_one ht
  have : d t ^ 2 / 100 = (1/100 : ℝ) ^ ((2:ℝ) ^ t + (2:ℝ)^t + 1) := by
    rw [rpow_add (by norm_num), rpow_add (by norm_num), rpow_one]; unfold d; ring
  rw [this]; unfold d
  apply rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
  rw [rpow_add (by norm_num)]; norm_num; linarith

theorem d_eq_exp (t : ℝ) : d t = exp (-(log 100 * 2 ^ t)) := by
  unfold d
  rw [rpow_def_of_pos (by norm_num), show (1/100:ℝ) = (100:ℝ)⁻¹ by norm_num, log_inv]; congr 1; ring

theorem log_100 : (4:ℝ) ≤ log 100 := by
  rw [le_log_iff_exp_le (by norm_num)]
  have h := exp_one_lt_d9
  have h0 := exp_pos 1
  have : exp 4 = exp 1 ^ 4 := by rw [← exp_natCast_mul]; norm_num
  rw [this]
  calc exp 1 ^ 4 ≤ (2.8:ℝ) ^ 4 := pow_le_pow_left₀ h0.le (by linarith) 4
    _ ≤ 100 := by norm_num

/-- `d` drops at least as fast as `exp (-t)`. -/
theorem d_drop {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : d t * (t - s) ≤ d s - d t := by
  have h1 := two_rpow_ge_one hs
  have h2 : (t - s) * log 2 + 1 ≤ 2 ^ (t - s) := by
    rw [rpow_def_of_pos (by norm_num)]; have := add_one_le_exp (log 2 * (t - s)); linarith
  have hl := log_two_gt_d9
  have h3 : (2:ℝ) ^ t = 2 ^ s * 2 ^ (t - s) := by rw [← rpow_add (by norm_num)]; congr 1; ring
  have h4 : (t - s) * log 2 ≤ 2 ^ t - 2 ^ s := by
    rw [h3]; nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ log 2)]
  have h5 : t - s ≤ log 100 * (2 ^ t - 2 ^ s) := by
    have := log_100
    nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ log 2), sub_nonneg.2 h]
  have h6 : d s = d t * exp (log 100 * (2 ^ t - 2 ^ s)) := by
    rw [d_eq_exp, d_eq_exp, ← exp_add]; congr 1; ring
  have h7 := add_one_le_exp (log 100 * (2 ^ t - 2 ^ s))
  rw [h6]; nlinarith [d_pos t]

/-- Far out the function `d` is almost constant. -/
theorem d_late {T s t : ℝ} (hT : 0 ≤ T) (hs : T + 3 ≤ s) (h : s ≤ t) (h1 : t ≤ s + 1) :
    d s - d t ≤ d T ^ 2 / 100 * (t - s) := by
  have hX := two_rpow_ge_one hT
  set L := log 100 with hL
  have hL4 : 4 ≤ L := log_100
  have hY : 8 * (2:ℝ) ^ T ≤ 2 ^ s := by
    have : (2:ℝ) ^ (T + 3) ≤ 2 ^ s := rpow_le_rpow_of_exponent_le (by norm_num) hs
    rw [rpow_add (by norm_num)] at this; norm_num at this; linarith
  have h2 : (2:ℝ) ^ (t - s) ≤ 1 + (t - s) := by
    have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) (sub_nonneg.2 h) (by linarith)
    norm_num at this; linarith
  have h3 : (2:ℝ) ^ t = 2 ^ s * 2 ^ (t - s) := by rw [← rpow_add (by norm_num)]; congr 1; ring
  have hsp : (0:ℝ) < 2 ^ s := by positivity
  have h4 : (2:ℝ) ^ t - 2 ^ s ≤ 2 ^ s * (t - s) := by rw [h3]; nlinarith
  have h6 : d t = d s * exp (-(L * (2 ^ t - 2 ^ s))) := by
    rw [d_eq_exp, d_eq_exp, ← exp_add]; congr 1; ring
  have h7 := add_one_le_exp (-(L * (2 ^ t - 2 ^ s)))
  have h8 : d s - d t ≤ d s * (L * 2 ^ s) * (t - s) := by
    rw [h6]
    have : L * (2 ^ t - 2 ^ s) ≤ L * (2 ^ s * (t - s)) := by nlinarith
    nlinarith [d_pos s]
  have h9 : d s * (L * 2 ^ s) ≤ d T ^ 2 / 100 := by
    have e1 : L * 2 ^ s ≤ exp (L * 2 ^ s / 2) * 2 := by
      have := add_one_le_exp (L * 2 ^ s / 2); linarith
    have e2 : d T ^ 2 / 100 = exp (-(L * (2 * 2 ^ T + 1))) := by
      have : (1/100:ℝ) = exp (-L) := by rw [exp_neg, hL, exp_log (by norm_num)]; norm_num
      rw [d_eq_exp, ← exp_natCast_mul, div_eq_mul_one_div, this, ← exp_add]; congr 1; push_cast; ring
    have e3 : (2:ℝ) ≤ exp 4 := by have := add_one_le_exp (4:ℝ); linarith
    rw [e2, d_eq_exp]
    calc exp (-(L * 2 ^ s)) * (L * 2 ^ s) ≤ exp (-(L * 2 ^ s)) * (exp (L * 2 ^ s / 2) * exp 4) := by
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
          exact e1.trans (mul_le_mul_of_nonneg_left e3 (exp_pos _).le)
      _ = exp (-(L * 2 ^ s) + (L * 2 ^ s / 2 + 4)) := by rw [exp_add, exp_add]
      _ ≤ exp (-(L * (2 * 2 ^ T + 1))) := by apply exp_le_exp.2; nlinarith
  calc d s - d t ≤ d s * (L * 2 ^ s) * (t - s) := h8
    _ ≤ _ := mul_le_mul_of_nonneg_right h9 (sub_nonneg.2 h)

/-! ### Trigonometric estimates -/

theorem cos_ge_half {x : ℝ} (h : |x| ≤ 1) : 1/2 ≤ cos x := by
  have := one_sub_sq_div_two_le_cos (x := x)
  have h2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  linarith

theorem sq_le_of_cos {x : ℝ} (h0 : |x| ≤ π) : x ^ 2 ≤ 5 * (1 - cos x) := by
  have h := cos_le_one_sub_mul_cos_sq h0
  have hp := pi_lt_d2
  have hp0 := pi_pos
  have h2 : 2 / π ^ 2 * x ^ 2 ≤ 1 - cos x := by linarith
  have h3 : π ^ 2 ≤ 10 := by nlinarith
  have h4 : x ^ 2 = π ^ 2 / 2 * (2 / π ^ 2 * x ^ 2) := by field_simp
  have h5 : 0 ≤ 2 / π ^ 2 * x ^ 2 := by positivity
  rw [h4]; nlinarith

theorem small_of_cos {x : ℝ} (h0 : |x| ≤ π) (hc : 1 - 15/10000 ≤ cos x) : |x| ≤ 1/10 := by
  have := sq_le_of_cos h0
  rw [← sq_abs] at this
  nlinarith [abs_nonneg x]

theorem zero_of_cos {x : ℝ} (h0 : |x| ≤ π) (hc : 1 ≤ cos x) : x = 0 := by
  have := sq_le_of_cos h0
  have : x ^ 2 ≤ 0 := by linarith
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg x))

theorem zero_of_cos_sin {a c : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1/5) (hc : 3/5 ≤ c) (h : cos a + c * sin a ≤ 1) :
    a = 0 := by
  by_contra hne
  have hp : 0 < a := lt_of_le_of_ne h0 (Ne.symm hne)
  have h2 := one_sub_sq_div_two_le_cos (x := a)
  have h3 := sin_gt_sub_cube hp
  have h4 : a ^ 3 ≤ a ^ 2 / 5 := by nlinarith [sq_nonneg a]
  have h5 : a ^ 2 ≤ a / 5 := by nlinarith
  have h6 : 3/5 * (a - a^3/6) ≤ c * sin a := by
    have : 0 ≤ a - a^3/6 := by nlinarith
    nlinarith
  nlinarith

/-! ### Points in polar form and right triangles on one arm -/

/-- The point with modulus `√(1+δ)` and argument `θ`. -/
noncomputable def pt (δ θ : ℝ) : Plane := (√(1 + δ) * cos θ, √(1 + δ) * sin θ)

/-- `Z - X` is `l` times `Y - X` rotated by a right angle. -/
def Rt (X Y Z : Plane) (l : ℝ) : Prop := Z.1 - X.1 = -l * (Y.2 - X.2) ∧ Z.2 - X.2 = l * (Y.1 - X.1)

theorem Rt.swap {X Y Z : Plane} {l : ℝ} (hl : l ≠ 0) (h : Rt X Y Z l) : Rt X Z Y (-1 / l) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [h2]; field_simp
  · rw [h1]; field_simp

theorem Rt.polar {δ₁ θ₁ δ₂ θ₂ δ₃ θ₃ l : ℝ} (h : Rt (pt δ₁ θ₁) (pt δ₂ θ₂) (pt δ₃ θ₃) l) :
    √(1 + δ₃) * cos (θ₃ - θ₁) - √(1 + δ₁) = -l * (√(1 + δ₂) * sin (θ₂ - θ₁)) ∧
    √(1 + δ₃) * sin (θ₃ - θ₁) = l * (√(1 + δ₂) * cos (θ₂ - θ₁) - √(1 + δ₁)) := by
  obtain ⟨h1, h2⟩ := h
  simp only [pt] at h1 h2
  have h3 := sin_sq_add_cos_sq θ₁
  constructor
  · rw [cos_sub, sin_sub]
    linear_combination cos θ₁ * h1 + sin θ₁ * h2 + √(1 + δ₁) * h3
  · rw [sin_sub, cos_sub]
    linear_combination cos θ₁ * h2 - sin θ₁ * h1 - l * √(1 + δ₁) * h3

theorem rho_facts {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/50) :
    1 ≤ √(1 + δ) ∧ √(1 + δ) ≤ 1 + δ / 2 ∧ √(1 + δ) ≤ 101/100 ∧ √(1 + δ) ^ 2 = 1 + δ := by
  have h2 : √(1 + δ) ^ 2 = 1 + δ := sq_sqrt (by linarith)
  have h3 : 1 ≤ √(1 + δ) := by rw [one_le_sqrt]; linarith
  have h4 : √(1 + δ) ≤ 1 + δ / 2 := by nlinarith [sq_nonneg (√(1 + δ) - 1)]
  exact ⟨h3, h4, by linarith, h2⟩

theorem eq_of_cos {r r' a : ℝ} (hr : 0 < r) (hrr : r ≤ r') (ha : |a| ≤ π) (h : r * cos a = r') :
    a = 0 ∧ r = r' := by
  have h1 := cos_le_one a
  have h2 : r * cos a ≤ r := by nlinarith
  have h3 : r = r' := le_antisymm hrr (h ▸ h2)
  have h4 : 1 ≤ cos a := by
    by_contra hc; push Not at hc; nlinarith
  exact ⟨zero_of_cos ha h4, h3⟩

/-- `P` comes before `P'` on an arm: smaller angle, larger radius, and the radius drops fast enough. -/
structure Ord (δ θ δ' θ' : ℝ) : Prop where
  ang : θ ≤ θ'
  rad : δ' ≤ δ
  drop : δ' * (θ' - θ) ≤ δ - δ'

section chain
variable {δ₁ θ₁ δ₂ θ₂ δ₃ θ₃ l : ℝ}

theorem apex_first (h1 : 0 < δ₁) (h1' : δ₁ ≤ 1/50) (h2 : 0 < δ₂) (h3 : 0 < δ₃) (o12 : Ord δ₁ θ₁ δ₂ θ₂)
    (o23 : Ord δ₂ θ₂ δ₃ θ₃) (hθ : θ₃ - θ₁ ≤ 1/5) (hl : 3/5 ≤ |l|)
    (h : Rt (pt δ₁ θ₁) (pt δ₂ θ₂) (pt δ₃ θ₃) l) : pt δ₁ θ₁ = pt δ₂ θ₂ := by
  obtain ⟨e1, e2⟩ := h.polar
  have hp3 := pi_gt_three
  have a0 : 0 ≤ θ₂ - θ₁ := sub_nonneg.2 o12.ang
  have b0 : 0 ≤ θ₃ - θ₁ := by linarith [o23.ang]
  have a1 : θ₂ - θ₁ ≤ 1/5 := by linarith [o23.ang]
  have r12 : √(1 + δ₂) ≤ √(1 + δ₁) := sqrt_le_sqrt (by linarith [o12.rad])
  have r13 : √(1 + δ₃) ≤ √(1 + δ₁) := sqrt_le_sqrt (by linarith [o12.rad, o23.rad])
  have p2 : 0 < √(1 + δ₂) := sqrt_pos.2 (by linarith)
  have p3 : 0 < √(1 + δ₃) := sqrt_pos.2 (by linarith)
  have sa : 0 ≤ sin (θ₂ - θ₁) := sin_nonneg_of_nonneg_of_le_pi a0 (by linarith)
  have sb : 0 ≤ sin (θ₃ - θ₁) := sin_nonneg_of_nonneg_of_le_pi b0 (by linarith)
  have ca := cos_le_one (θ₂ - θ₁)
  have cb := cos_le_one (θ₃ - θ₁)
  have ca' : √(1 + δ₂) * cos (θ₂ - θ₁) ≤ √(1 + δ₁) := by nlinarith
  have cb' : √(1 + δ₃) * cos (θ₃ - θ₁) ≤ √(1 + δ₁) := by nlinarith
  rcases le_or_gt 0 l with hl0 | hl0
  · rw [abs_of_nonneg hl0] at hl
    have hz : √(1 + δ₂) * cos (θ₂ - θ₁) = √(1 + δ₁) := by
      apply le_antisymm ca'
      have : 0 ≤ √(1 + δ₃) * sin (θ₃ - θ₁) := mul_nonneg p3.le sb
      by_contra hc; push Not at hc; nlinarith
    obtain ⟨q1, q2⟩ := eq_of_cos p2 r12 (by rw [abs_of_nonneg a0]; linarith) hz
    unfold pt; rw [q2, show θ₂ = θ₁ by linarith]
  · rw [abs_of_neg hl0] at hl
    have hz : √(1 + δ₃) * cos (θ₃ - θ₁) = √(1 + δ₁) := by
      apply le_antisymm cb'
      have : 0 ≤ √(1 + δ₂) * sin (θ₂ - θ₁) := mul_nonneg p2.le sa
      nlinarith
    obtain ⟨q1, q2⟩ := eq_of_cos p3 r13 (by rw [abs_of_nonneg b0]; linarith) hz
    have hsa : √(1 + δ₂) * cos (θ₂ - θ₁) = √(1 + δ₁) := by
      rw [q1, sin_zero, mul_zero] at e2
      have := (mul_eq_zero.1 e2.symm).resolve_left hl0.ne
      linarith
    obtain ⟨q3, q4⟩ := eq_of_cos p2 r12 (by rw [abs_of_nonneg a0]; linarith) hsa
    unfold pt; rw [q4, show θ₂ = θ₁ by linarith]

theorem apex_last (h1 : 0 < δ₁) (h1' : δ₁ ≤ 1/50) (h3 : 0 < δ₃) (o12 : Ord δ₁ θ₁ δ₂ θ₂)
    (o23 : Ord δ₂ θ₂ δ₃ θ₃) (hθ : θ₃ - θ₁ ≤ 1/5) (hl : 3/5 ≤ |l|)
    (h : Rt (pt δ₃ θ₃) (pt δ₁ θ₁) (pt δ₂ θ₂) l) : pt δ₃ θ₃ = pt δ₁ θ₁ := by
  obtain ⟨e1, e2⟩ := h.polar
  have hp3 := pi_gt_three
  rw [← neg_sub θ₃ θ₁, ← neg_sub θ₃ θ₂, cos_neg, sin_neg] at e1
  rw [← neg_sub θ₃ θ₁, ← neg_sub θ₃ θ₂, cos_neg, sin_neg] at e2
  have b0 : 0 ≤ θ₃ - θ₂ := sub_nonneg.2 o23.ang
  have ab : θ₃ - θ₂ ≤ θ₃ - θ₁ := by linarith [o12.ang]
  have r12 : √(1 + δ₂) ≤ √(1 + δ₁) := sqrt_le_sqrt (by linarith [o12.rad])
  have r23 : √(1 + δ₃) ≤ √(1 + δ₂) := sqrt_le_sqrt (by linarith [o23.rad])
  have p3 : 0 < √(1 + δ₃) := sqrt_pos.2 (by linarith)
  set a := θ₃ - θ₁ with ha
  set b := θ₃ - θ₂ with hb
  set r1 := √(1 + δ₁) with hr1
  set r2 := √(1 + δ₂) with hr2
  set r3 := √(1 + δ₃) with hr3
  have sb : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi b0 (by linarith)
  have sa : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sab : sin b ≤ sin a := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) ab
  have ca := cos_le_one a
  have cb := cos_le_one b
  have fin : a = 0 → r3 = r1 → pt δ₃ θ₃ = pt δ₁ θ₁ := by
    intro q1 q2; unfold pt; rw [← hr1, ← hr3, q2, show θ₁ = θ₃ by linarith]
  rcases le_or_gt 0 l with hl0 | hl0
  · rw [abs_of_nonneg hl0] at hl
    have k : r1 * (cos a + l * sin a) ≤ r1 * 1 := by
      have : l * (r1 * cos a - r3) ≤ 0 := by nlinarith
      have : r1 * cos a - r3 ≤ 0 := by by_contra hc; push Not at hc; nlinarith
      nlinarith
    have k2 := le_of_mul_le_mul_left k (by linarith)
    have a00 := zero_of_cos_sin (by linarith) hθ hl k2
    have b00 : b = 0 := by linarith
    rw [a00, b00] at e2
    simp only [sin_zero, neg_zero, mul_zero, cos_zero, mul_one] at e2
    have := (mul_eq_zero.1 e2.symm).resolve_left (by linarith)
    exact fin a00 (by linarith)
  · rw [abs_of_neg hl0] at hl
    have k : r2 * (cos b + (-l) * sin b) ≤ r2 * 1 := by
      have : (-l) * (r2 * sin b) ≤ (-l) * (r1 * sin a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul r12 sab sb (by linarith)) (by linarith)
      nlinarith
    have k2 := le_of_mul_le_mul_left k (by linarith)
    have b00 := zero_of_cos_sin b0 (by linarith) hl k2
    rw [b00] at e1 e2
    simp only [sin_zero, neg_zero, mul_zero, cos_zero, mul_one] at e1 e2
    have h5 : r1 * cos a = r3 := by
      have := (mul_eq_zero.1 e2.symm).resolve_left hl0.ne; linarith
    have h6 : r1 * sin a = 0 := by
      have : 0 ≤ r1 * sin a := mul_nonneg (by linarith) sa
      nlinarith
    have h7 : sin a = 0 := (mul_eq_zero.1 h6).resolve_left (by linarith)
    have h8 : a = 0 := by
      by_contra hne
      have : 0 < sin a := sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (by linarith) (Ne.symm hne)) (by linarith)
      linarith
    rw [h8, cos_zero, mul_one] at h5
    exact fin h8 h5.symm

/-- The arithmetic behind `apex_middle`: after a tangential step of angle `a` the radius cannot drop by
as much as a radial step of comparable length needs. -/
theorem middle_arith {a b r1 r2 r3 ca sa cb sb ν δ₂ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b ≤ 1/5)
    (h1 : 1 ≤ r1) (h1' : r1 ≤ 101/100) (h2 : r2 ≤ 1 + δ₂ / 2) (h3 : 1 ≤ r3) (h3' : r3 ≤ 101/100)
    (h23 : 1 ≤ r2) (h12 : r2 ≤ r1)
    (s1 : 1 - a ^ 2 / 2 ≤ ca) (s2 : a - a ^ 3 / 6 < sa) (k5 : 3/5 * b ≤ sb) (hsb : 0 ≤ sb)
    (s3 : 1 - b ^ 2 / 2 ≤ cb) (dr : δ₂ * a ≤ (r1 - r2) * (r1 + r2)) (hν : 3/5 ≤ ν) (hν' : ν ≤ 5/3)
    (e1 : r2 - r3 * cb = ν * (r1 * sa)) (e2 : r3 * sb = ν * (r2 - r1 * ca)) : False := by
  have a2 : a ^ 2 ≤ a / 5 := by nlinarith
  have a3 : a ^ 3 ≤ a / 25 := by nlinarith
  have a20 : 0 ≤ a ^ 2 := sq_nonneg a
  have k1 : 0 ≤ r2 - r1 * ca := by
    have h : 0 ≤ ν * (r2 - r1 * ca) := by rw [← e2]; positivity
    exact nonneg_of_mul_nonneg_right h (by linarith)
  have t0 : r1 * (1 - a ^ 2 / 2) ≤ r1 * ca := mul_le_mul_of_nonneg_left s1 (by linarith)
  have t2 : r1 * (a ^ 2 / 2) ≤ 101/100 * (a ^ 2 / 2) := mul_le_mul_of_nonneg_right h1' (by linarith)
  have k2 : r1 - r2 ≤ 101/200 * a ^ 2 := by linarith
  have k3 : δ₂ ≤ 104/100 * a := by
    have h : (r1 - r2) * (r1 + r2) ≤ 101/200 * a ^ 2 * (202/100) :=
      mul_le_mul k2 (by linarith) (by linarith) (by linarith)
    have : δ₂ * a ≤ 104/100 * a * a := by nlinarith
    exact le_of_mul_le_mul_right this ha
  have k4 : r3 * sb ≤ 85/100 * a ^ 2 := by
    have t1 : r2 - r1 * ca ≤ 101/200 * a ^ 2 := by linarith
    rw [e2]
    calc ν * (r2 - r1 * ca) ≤ 5/3 * (101/200 * a ^ 2) := mul_le_mul hν' t1 k1 (by norm_num)
      _ ≤ 85/100 * a ^ 2 := by linarith
  have k6 : b ≤ 3/2 * a ^ 2 := by
    have : 1 * sb ≤ r3 * sb := mul_le_mul_of_nonneg_right h3 hsb
    linarith
  have k7 : b ^ 2 ≤ a / 50 := by
    have h : b * b ≤ (3/2 * a ^ 2) * (3/10 * a) := mul_le_mul k6 (by linarith) hb (by linarith)
    have h' : b ^ 2 = b * b := sq b
    have h'' : (3/2 * a ^ 2) * (3/10 * a) = 45/100 * a ^ 3 := by ring
    linarith
  have k8 : r2 - r3 * cb ≤ 54/100 * a := by
    have h : r3 * (1 - b ^ 2 / 2) ≤ r3 * cb := mul_le_mul_of_nonneg_left s3 (by linarith)
    have h' : r3 * (b ^ 2 / 2) ≤ 101/100 * (b ^ 2 / 2) := mul_le_mul_of_nonneg_right h3' (by positivity)
    linarith
  have k9 : 59/100 * a ≤ ν * (r1 * sa) := by
    have h : 99/100 * a ≤ sa := by linarith
    have h' : 1 * (99/100 * a) ≤ r1 * sa := mul_le_mul h1 h (by linarith) (by linarith)
    have h'' : 3/5 * (99/100 * a) ≤ ν * (r1 * sa) := mul_le_mul hν (by linarith) (by linarith) (by linarith)
    linarith
  linarith

theorem apex_middle (h1 : 0 < δ₁) (h1' : δ₁ ≤ 1/50) (h2 : 0 < δ₂) (h3 : 0 < δ₃) (o12 : Ord δ₁ θ₁ δ₂ θ₂)
    (o23 : Ord δ₂ θ₂ δ₃ θ₃) (hθ : θ₃ - θ₁ ≤ 1/5) (hl : 3/5 ≤ |l|) (hl' : |l| ≤ 5/3)
    (h : Rt (pt δ₂ θ₂) (pt δ₁ θ₁) (pt δ₃ θ₃) l) : pt δ₂ θ₂ = pt δ₃ θ₃ := by
  obtain ⟨e1, e2⟩ := h.polar
  have hp3 := pi_gt_three
  rw [← neg_sub θ₂ θ₁, sin_neg] at e1
  rw [← neg_sub θ₂ θ₁, cos_neg] at e2
  have a0 : 0 ≤ θ₂ - θ₁ := sub_nonneg.2 o12.ang
  have b0 : 0 ≤ θ₃ - θ₂ := sub_nonneg.2 o23.ang
  obtain ⟨g1, g1', g1'', g1s⟩ := rho_facts h1.le h1'
  obtain ⟨g2, g2', g2'', g2s⟩ := rho_facts h2.le (o12.rad.trans h1')
  obtain ⟨g3, g3', g3'', g3s⟩ := rho_facts h3.le (o23.rad.trans (o12.rad.trans h1'))
  have r12 : √(1 + δ₂) ≤ √(1 + δ₁) := sqrt_le_sqrt (by linarith [o12.rad])
  have r23 : √(1 + δ₃) ≤ √(1 + δ₂) := sqrt_le_sqrt (by linarith [o23.rad])
  have dr := o12.drop
  have ab : (θ₂ - θ₁) + (θ₃ - θ₂) ≤ 1/5 := by linarith
  set a := θ₂ - θ₁ with ha
  set b := θ₃ - θ₂ with hb
  set r1 := √(1 + δ₁) with hr1
  set r2 := √(1 + δ₂) with hr2
  set r3 := √(1 + δ₃) with hr3
  have sb : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi b0 (by linarith)
  have sa : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi a0 (by linarith)
  have ca := cos_le_one a
  have cb := cos_le_one b
  have fin : r3 * cos b = r2 → pt δ₂ θ₂ = pt δ₃ θ₃ := by
    intro hz
    obtain ⟨q1, q2⟩ := eq_of_cos (by linarith) r23 (by rw [abs_of_nonneg b0]; linarith) hz
    unfold pt; rw [← hr2, ← hr3, q2, show θ₃ = θ₂ by linarith]
  rcases le_or_gt 0 l with hl0 | hl0
  · apply fin
    have : 0 ≤ l * (r1 * sin a) := mul_nonneg hl0 (mul_nonneg (by linarith) sa)
    nlinarith
  · rw [abs_of_neg hl0] at hl hl'
    rcases eq_or_lt_of_le a0 with ha0 | ha0
    · apply fin
      rw [← ha0, sin_zero] at e1; linarith
    exfalso
    have k5 : 3/5 * b ≤ sin b := by
      have := mul_le_sin b0 (by linarith)
      have h7 : (3/5 : ℝ) ≤ 2 / π := by
        rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d2]
      nlinarith
    exact middle_arith ha0 b0 (by linarith) g1 g1'' g2' g3 g3'' g2 r12
      (one_sub_sq_div_two_le_cos (x := a)) (sin_gt_sub_cube ha0) k5 sb (one_sub_sq_div_two_le_cos (x := b))
      (by nlinarith) hl hl' (by linarith) (by linarith)

end chain

/-- The coil: two rays of the `x`-axis, the arm `A` (angle `t ≤ T`), the opposite arm `B` (`t ≤ T+π`),
and the radial tip joining their ends. -/
def coil (T : ℝ) : Set Plane :=
  {v | (∃ x : ℝ, 101/100 ≤ x ^ 2 ∧ v = (x, 0)) ∨
    (∃ t, 0 ≤ t ∧ t ≤ T ∧ v = pt (d t) t) ∨
    (∃ t, 0 ≤ t ∧ t ≤ T + π ∧ v = (-(pt (d t) t).1, -(pt (d t) t).2)) ∨
    ∃ δ, d (T + π) ≤ δ ∧ δ ≤ d T ∧ v = pt δ T}

/-- Polar data of a point of the coil.  `t` is its time, `a` says that it lies on arm `A` (with its ray
and the tip), `j` that it is taken as a point of the tip. -/
structure V (T : ℝ) (v : Plane) (δ θ t : ℝ) (a j : Bool) : Prop where
  hv : v = pt δ θ
  t0 : 0 ≤ t
  δ0 : 0 < δ
  hA : a = true → θ = t ∧ t ≤ T
  hB : a = false → θ = t + π ∧ t ≤ T + π
  hle : 0 < t → δ ≤ d t
  hge : j = false → d t ≤ δ
  hj : j = true → a = true ∧ t = T

theorem pt_normSq {δ θ : ℝ} (h : 0 ≤ δ) : (pt δ θ).1 ^ 2 + (pt δ θ).2 ^ 2 = 1 + δ := by
  have h2 : √(1 + δ) ^ 2 = 1 + δ := sq_sqrt (by linarith)
  have h3 := sin_sq_add_cos_sq θ
  simp only [pt]; linear_combination √(1 + δ) ^ 2 * h3 + h2

theorem exists_V {T : ℝ} (hT : 0 < T) {v : Plane} (h : v ∈ coil T) : ∃ δ θ t a j, V T v δ θ t a j := by
  rcases h with ⟨x, hx, rfl⟩ | ⟨t, h0, h1, rfl⟩ | ⟨t, h0, h1, rfl⟩ | ⟨δ, h0, h1, rfl⟩
  · have e : √(1 + (x ^ 2 - 1)) = |x| := by rw [show 1 + (x ^ 2 - 1) = x ^ 2 by ring, sqrt_sq_eq_abs]
    have hd := d_zero
    rcases le_or_gt 0 x with hx0 | hx0
    · refine ⟨x ^ 2 - 1, 0, 0, true, false, ?_, le_rfl, by linarith, fun _ => ⟨rfl, hT.le⟩, by simp,
        fun h => absurd h (lt_irrefl _), fun _ => by linarith, by simp⟩
      simp only [pt]; rw [e, abs_of_nonneg hx0]; simp
    · refine ⟨x ^ 2 - 1, π, 0, false, false, ?_, le_rfl, by linarith, by simp,
        fun _ => ⟨by ring, by linarith [pi_pos]⟩, fun h => absurd h (lt_irrefl _), fun _ => by linarith, by simp⟩
      simp only [pt]; rw [e, abs_of_neg hx0]; simp
  · exact ⟨d t, t, t, true, false, rfl, h0, d_pos t, fun _ => ⟨rfl, h1⟩, by simp, fun _ => le_rfl,
      fun _ => le_rfl, by simp⟩
  · refine ⟨d t, t + π, t, false, false, ?_, h0, d_pos t, by simp, fun _ => ⟨rfl, h1⟩, fun _ => le_rfl,
      fun _ => le_rfl, by simp⟩
    simp [pt, cos_add_pi, sin_add_pi]
  · exact ⟨δ, T, T, true, true, rfl, hT.le, (d_pos _).trans_le h0, fun _ => ⟨rfl, le_rfl⟩, by simp,
      fun _ => h1, by simp, fun _ => ⟨rfl, rfl⟩⟩

section facts
variable {T : ℝ} {v v' : Plane} {δ θ t δ' θ' t' : ℝ} {a j a' j' : Bool}

theorem V.normSq (h : V T v δ θ t a j) : v.1 ^ 2 + v.2 ^ 2 = 1 + δ := by
  rw [h.hv]; exact pt_normSq h.δ0.le

/-- A point with `|v|² > 1.01` lies on the rays. -/
theorem V.on_axis (h : V T v δ θ t a j) (hδ : 1/100 < δ) : v.2 = 0 := by
  have ht : t = 0 := by
    by_contra hne
    have := h.hle (lt_of_le_of_ne h.t0 (Ne.symm hne))
    linarith [d_le h.t0]
  rw [h.hv]
  cases a with
  | true => simp [pt, (h.hA rfl).1, ht]
  | false => simp [pt, (h.hB rfl).1, ht]

/-- Along one arm the points are linearly ordered. -/
theorem V.ord_of_lt (h : V T v δ θ t a j) (h' : V T v' δ' θ' t' a' j') (ha : a = a') (ht : t < t') :
    Ord δ θ δ' θ' := by
  have hj : j = false := by
    by_contra hj
    obtain ⟨h1, h2⟩ := h.hj (by simpa using hj)
    have := (h'.hA (ha ▸ h1)).2
    linarith
  have e : θ' - θ = t' - t := by
    cases a with
    | true => rw [(h.hA rfl).1, (h'.hA ha.symm).1]
    | false => rw [(h.hB rfl).1, (h'.hB ha.symm).1]; ring
  have h1 := h.hge hj
  have h2 := h'.hle (h.t0.trans_lt ht)
  have h3 := d_drop h.t0 ht.le
  have h4 : δ' * (t' - t) ≤ δ - δ' := by nlinarith
  exact ⟨by linarith, by nlinarith [h'.δ0], by rw [e]; exact h4⟩

theorem V.ord (h : V T v δ θ t a j) (h' : V T v' δ' θ' t' a' j') (ha : a = a') :
    Ord δ θ δ' θ' ∨ Ord δ' θ' δ θ := by
  rcases lt_trichotomy t t' with ht | ht | ht
  · exact Or.inl (h.ord_of_lt h' ha ht)
  · have e : θ = θ' := by
      cases a with
      | true => rw [(h.hA rfl).1, (h'.hA ha.symm).1, ht]
      | false => rw [(h.hB rfl).1, (h'.hB ha.symm).1, ht]
    rcases le_total δ' δ with hd | hd
    · exact Or.inl ⟨e.le, hd, by rw [e]; simpa using hd⟩
    · exact Or.inr ⟨e.ge, hd, by rw [e]; simpa using hd⟩
  · exact Or.inr (h'.ord_of_lt h ha.symm ht)

theorem V.ang (h : V T v δ θ t a j) (h' : V T v' δ' θ' t' a' j') (ha : a = a') : θ' - θ = t' - t := by
  cases a with
  | true => rw [(h.hA rfl).1, (h'.hA ha.symm).1]
  | false => rw [(h.hB rfl).1, (h'.hB ha.symm).1]; ring

theorem V.cos_abs (h : V T v δ θ t a j) (h' : V T v' δ' θ' t' a' j') :
    |cos (t' - t)| = |cos (θ' - θ)| := by
  by_cases ha : a = a'
  · rw [h.ang h' ha]
  · cases a with
    | true =>
      have ha' : a' = false := by simpa using Ne.symm ha
      rw [(h.hA rfl).1, (h'.hB ha').1, show t' + π - t = t' - t + π by ring, cos_add_pi, abs_neg]
    | false =>
      have ha' : a' = true := by simpa using Ne.symm ha
      rw [(h.hB rfl).1, (h'.hA ha').1, show t' - (t + π) = t' - t - π by ring, cos_sub_pi, abs_neg]

theorem sqd_pt (δ θ δ' θ' : ℝ) : sqd (pt δ θ) (pt δ' θ') =
    (√(1 + δ) - √(1 + δ')) ^ 2 + 2 * √(1 + δ) * √(1 + δ') * (1 - cos (θ' - θ)) := by
  simp only [sqd, pt, cos_sub]
  linear_combination √(1 + δ) ^ 2 * sin_sq_add_cos_sq θ + √(1 + δ') ^ 2 * sin_sq_add_cos_sq θ'

theorem cos_of_close (h0 : 0 ≤ δ) (h0' : 0 ≤ δ') : 2 * (1 - cos (θ' - θ)) ≤ sqd (pt δ θ) (pt δ' θ') := by
  have h1 : 1 ≤ √(1 + δ) := by rw [one_le_sqrt]; linarith
  have h2 : 1 ≤ √(1 + δ') := by rw [one_le_sqrt]; linarith
  have h3 := cos_le_one (θ' - θ)
  have h4 : 1 ≤ √(1 + δ) * √(1 + δ') := by nlinarith
  rw [sqd_pt]; nlinarith [sq_nonneg (√(1 + δ) - √(1 + δ'))]

/-- Two points of the coil that are close to each other lie on the same arm at almost the same time, or
at times that differ by at least 3. -/
theorem V.dich (h : V T v δ θ t a j) (h' : V T v' δ' θ' t' a' j') (ht : t ≤ t') (hs : sqd v v' ≤ 3/1000) :
    (a = a' ∧ t' - t ≤ 1/10) ∨ t + 3 ≤ t' := by
  have hc : 1 - 15/10000 ≤ cos (θ' - θ) := by
    have := cos_of_close (θ := θ) (θ' := θ') h.δ0.le h'.δ0.le
    rw [← h.hv, ← h'.hv] at this; linarith
  by_cases h3 : t + 3 ≤ t'
  · exact Or.inr h3
  push Not at h3
  left
  have hp3 := pi_gt_d2
  have x0 : 0 ≤ t' - t := by linarith
  by_cases ha : a = a'
  · refine ⟨ha, ?_⟩
    rw [h.ang h' ha] at hc
    have := small_of_cos (by rw [abs_of_nonneg x0]; linarith) hc
    rwa [abs_of_nonneg x0] at this
  · exfalso
    have e : cos (θ' - θ) = cos (π - (t' - t)) := by
      rw [cos_pi_sub]
      cases a with
      | true =>
        have ha' : a' = false := by simpa using Ne.symm ha
        rw [(h.hA rfl).1, (h'.hB ha').1, show t' + π - t = t' - t + π by ring, cos_add_pi]
      | false =>
        have ha' : a' = true := by simpa using Ne.symm ha
        rw [(h.hB rfl).1, (h'.hA ha').1, show t' - (t + π) = t' - t - π by ring, cos_sub_pi]
    rw [e] at hc
    have := small_of_cos (by rw [abs_of_nonneg (by linarith)]; linarith) hc
    rw [abs_of_nonneg (by linarith)] at this
    linarith

theorem Rt.eq_of {X Y Z : Plane} {l : ℝ} (hl : l ≠ 0) (h : Rt X Y Z l) (e : X = Z) : X = Y := by
  obtain ⟨h1, h2⟩ := h
  rw [e] at h1 h2 ⊢
  simp only [sub_self] at h1 h2
  have h3 := (mul_eq_zero.1 h1.symm).resolve_left (neg_ne_zero.2 hl)
  have h4 := (mul_eq_zero.1 h2.symm).resolve_left hl
  exact Prod.ext (by linarith) (by linarith)


end facts

section facts
variable {T : ℝ} {v v' : Plane} {δ θ t δ' θ' t' : ℝ} {a j a' j' : Bool}

/-- **No right triangle on one arm**, corners and tip included. -/
theorem tri_free {X Y Z : Plane} {δx θx tx δy θy ty δz θz tz l : ℝ} {ax jx ay jy az jz : Bool}
    (hX : V T X δx θx tx ax jx) (hY : V T Y δy θy ty ay jy) (hZ : V T Z δz θz tz az jz)
    (hxy : ax = ay) (hxz : ax = az) (bx : δx ≤ 1/50) (bY : δy ≤ 1/50) (bz : δz ≤ 1/50)
    (dxy : |ty - tx| ≤ 1/5) (dxz : |tz - tx| ≤ 1/5) (dyz : |tz - ty| ≤ 1/5)
    (hl : 3/5 ≤ |l|) (hl' : |l| ≤ 5/3) (h : Rt X Y Z l) : X = Y := by
  have hl0 : l ≠ 0 := by rintro rfl; norm_num at hl
  have hs := h.swap hl0
  have hm : 3/5 ≤ |(-1 / l)| := by
    rw [abs_div, abs_neg, abs_one, le_div_iff₀ (abs_pos.2 hl0)]; linarith
  have hm' : |(-1 / l)| ≤ 5/3 := by
    rw [abs_div, abs_neg, abs_one, div_le_iff₀ (abs_pos.2 hl0)]; linarith
  rw [← hX.ang hY hxy, abs_le] at dxy
  rw [← hX.ang hZ hxz, abs_le] at dxz
  rw [← hY.ang hZ (hxy.symm.trans hxz), abs_le] at dyz
  have eX := hX.hv; have eY := hY.hv; have eZ := hZ.hv
  have pX := hX.δ0; have pY := hY.δ0; have pZ := hZ.δ0
  rcases hX.ord hY hxy with oxy | oxy <;> rcases hY.ord hZ (hxy.symm.trans hxz) with oyz | oyz
  · rw [eX, eY]; rw [eX, eY, eZ] at h
    exact apex_first pX bx pY pZ oxy oyz (by linarith [dxz.2]) hl h
  · rcases hX.ord hZ hxz with oxz | oxz
    · apply h.eq_of hl0
      rw [eX, eZ]; rw [eX, eY, eZ] at hs
      exact apex_first pX bx pZ pY oxz oyz (by linarith [dxy.2]) hm hs
    · rw [eX, eY]; rw [eX, eY, eZ] at hs
      exact apex_middle pZ bz pX pY oxz oxy (by linarith [dyz.1]) hm hm' hs
  · rcases hX.ord hZ hxz with oxz | oxz
    · apply h.eq_of hl0
      rw [eX, eZ]; rw [eX, eY, eZ] at h
      exact apex_middle pY bY pX pZ oxy oxz (by linarith [dyz.2]) hl hl' h
    · rw [eX, eY]; rw [eX, eY, eZ] at h
      exact apex_last pY bY pX oyz oxz (by linarith [dxy.1]) hl h
  · apply h.eq_of hl0
    rw [eX, eZ]; rw [eX, eY, eZ] at hs
    exact apex_last pZ bz pX oyz oxy (by linarith [dxz.1]) hm hs


end facts

section facts
variable {T : ℝ} {v v' : Plane} {δ θ t δ' θ' t' : ℝ} {a j a' j' : Bool}

theorem adj_arith1 {x r r' rq u w q q' S S2 : ℝ} (x0 : 0 ≤ x) (u0 : 0 < u) (u1 : u ≤ 1/50)
    (hr0 : 0 ≤ r - r') (hr : r - r' ≤ w / 2) (hw : u * x ≤ w) (hq : w = q - q') (q0 : 0 < q')
    (q1 : q ≤ u ^ 2 / 100) (hS : S ≤ (r - r') ^ 2 + 103/100 * x ^ 2)
    (h1 : r' ^ 2 = 1 + u) (h1' : r' ≤ 101/100) (h2 : rq ^ 2 = 1 + q') (h2' : rq ≤ 101/100)
    (s1 : 1 ≤ r') (s2 : 1 ≤ rq) (hS2 : (r' - rq) ^ 2 ≤ S2) (hSS : S2 ≤ 25/9 * S) : False := by
  have u2 : u ^ 2 ≤ u / 50 := by nlinarith
  have hw1 : w ≤ u ^ 2 / 100 := by linarith
  have x1 : x ≤ u / 100 := by
    have : u * x ≤ u * (u / 100) := by linarith [show u * (u / 100) = u ^ 2 / 100 by ring]
    exact le_of_mul_le_mul_left this u0
  have r1 : r - r' ≤ u / 10000 := by linarith
  have e1 : (r - r') ^ 2 ≤ (u / 10000) ^ 2 := pow_le_pow_left₀ hr0 r1 2
  have e2 : x ^ 2 ≤ (u / 100) ^ 2 := pow_le_pow_left₀ x0 x1 2
  have e3 : S ≤ 2/10000 * u ^ 2 := by linarith [sq_nonneg u, show (u / 10000) ^ 2 = u ^ 2 / 100000000 by ring,
    show (u / 100) ^ 2 = u ^ 2 / 10000 by ring]
  have f1 : (r' - rq) * (r' + rq) = u - q' := by linear_combination h1 - h2
  have f2 : 99/100 * u ≤ (r' - rq) * (r' + rq) := by rw [f1]; linarith
  have f3 : 4/10 * u ≤ r' - rq := by
    by_contra hc; push Not at hc
    have : (r' - rq) * (r' + rq) ≤ (4/10 * u) * (r' + rq) := mul_le_mul_of_nonneg_right hc.le (by linarith)
    have : (4/10 * u) * (r' + rq) ≤ (4/10 * u) * (202/100) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have f4 : (4/10 * u) ^ 2 ≤ (r' - rq) ^ 2 := pow_le_pow_left₀ (by linarith) f3 2
  have f5 : 0 < u ^ 2 := by positivity
  have f6 : (4/10 * u) ^ 2 = 16/100 * u ^ 2 := by ring
  linarith

theorem adj_arith2 {x y r r' w D S : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (D0 : 0 < D) (D1 : D ≤ 1/100)
    (hr0 : 0 ≤ r - r') (hr : r - r' ≤ w / 2) (z1 : w ≤ D ^ 2 / 100 * y) (z2 : D * x ≤ w)
    (z3 : y ^ 2 ≤ 5/2 * S) (hS : S ≤ (r - r') ^ 2 + 103/100 * x ^ 2) (hpos : 0 < S) : False := by
  have x1 : x ≤ y / 1000 := by
    have h : D * x ≤ D * (D / 100 * y) := by linarith [show D * (D / 100 * y) = D ^ 2 / 100 * y by ring]
    have h1 := le_of_mul_le_mul_left h D0
    have h2 : D / 100 * y ≤ (1/100) / 100 * y := mul_le_mul_of_nonneg_right (by linarith) y0
    linarith
  have r1 : r - r' ≤ y / 1000 := by
    have h1 : D ^ 2 ≤ (1/100) ^ 2 := pow_le_pow_left₀ D0.le D1 2
    have h2 : D ^ 2 / 100 * y ≤ (1/100) ^ 2 / 100 * y := mul_le_mul_of_nonneg_right (by linarith) y0
    linarith
  have e1 : (r - r') ^ 2 ≤ (y / 1000) ^ 2 := pow_le_pow_left₀ hr0 r1 2
  have e2 : x ^ 2 ≤ (y / 1000) ^ 2 := pow_le_pow_left₀ x0 x1 2
  have e3 : (y / 1000) ^ 2 = y ^ 2 / 1000000 := by ring
  linarith

/-- Two adjacent vertices on one strand, the other two on later strands: impossible. -/
theorem adj_free {P P' Q Q' : Plane} {δp θp tp δp' θp' tp' δq θq tq δq' θq' tq' : ℝ}
    {ap jp ap' jp' aq jq aq' jq' : Bool} (hT : 0 < T)
    (hP : V T P δp θp tp ap jp) (hP' : V T P' δp' θp' tp' ap' jp')
    (hQ : V T Q δq θq tq aq jq) (hQ' : V T Q' δq' θq' tq' aq' jq')
    (ha : ap = ap') (o : Ord δp θp δp' θp') (bp : δp ≤ 1/50)
    (lq : tp' + 3 ≤ tq) (lq' : tp' + 3 ≤ tq')
    (hδ : δp - δp' = δq - δq') (hs : sqd Q Q' = sqd P P') (hs' : sqd P' Q' ≤ 25/9 * sqd P P')
    (hne : P ≠ P') : False := by
  have hpos : 0 < sqd P P' := sqd_pos hne
  have bp' : δp' ≤ 1/50 := o.rad.trans bp
  have pP := hP.δ0; have pP' := hP'.δ0; have pQ := hQ.δ0; have pQ' := hQ'.δ0
  obtain ⟨g1, g1', g1'', g1s⟩ := rho_facts pP.le bp
  obtain ⟨g2, g2', g2'', g2s⟩ := rho_facts pP'.le bp'
  have x0 : 0 ≤ θp' - θp := sub_nonneg.2 o.ang
  have hS : sqd P P' ≤ (√(1 + δp) - √(1 + δp')) ^ 2 + 103/100 * (θp' - θp) ^ 2 := by
    rw [hP.hv, hP'.hv, sqd_pt]
    have h1 := one_sub_sq_div_two_le_cos (x := θp' - θp)
    have h2 : √(1 + δp) * √(1 + δp') ≤ 103/100 := by nlinarith
    have h3 : 0 ≤ √(1 + δp) * √(1 + δp') := by positivity
    have h4 : √(1 + δp) * √(1 + δp') * (2 * (1 - cos (θp' - θp))) ≤ √(1 + δp) * √(1 + δp') * (θp' - θp) ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) h3
    linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (θp' - θp)),
      show 2 * √(1 + δp) * √(1 + δp') * (1 - cos (θp' - θp)) =
        √(1 + δp) * √(1 + δp') * (2 * (1 - cos (θp' - θp))) by ring]
  have hr0 : 0 ≤ √(1 + δp) - √(1 + δp') := sub_nonneg.2 (sqrt_le_sqrt (by linarith [o.rad]))
  have hr : √(1 + δp) - √(1 + δp') ≤ (δp - δp') / 2 := by nlinarith
  cases hjp' : jp' with
  | false =>
    have h1 := hP'.hge hjp'
    have h2 := hQ.hle (by linarith [hP'.t0])
    have h2' := hQ'.hle (by linarith [hP'.t0])
    have h3 := d_add_two hP'.t0
    have h4 : d tq ≤ d (tp' + 2) := d_anti (by linarith)
    have h4' : d tq' ≤ d (tp' + 2) := d_anti (by linarith)
    have h5 : d tp' ^ 2 ≤ δp' ^ 2 := pow_le_pow_left₀ (d_pos _).le h1 2
    have q1 : δq ≤ δp' ^ 2 / 100 := by linarith
    have q2 : δq' ≤ δp' ^ 2 / 100 := by linarith
    have g3 : 1 ≤ √(1 + δq') := by rw [one_le_sqrt]; linarith
    have g3s : √(1 + δq') ^ 2 = 1 + δq' := sq_sqrt (by linarith)
    have g3' : √(1 + δq') ≤ 101/100 := by nlinarith
    have s2 : (√(1 + δp') - √(1 + δq')) ^ 2 ≤ sqd P' Q' := by
      rw [hP'.hv, hQ'.hv, sqd_pt]
      have h6 := cos_le_one (θq' - θp')
      have h7 : 0 ≤ √(1 + δp') * √(1 + δq') := by positivity
      have h8 : 0 ≤ 2 * √(1 + δp') * √(1 + δq') * (1 - cos (θq' - θp')) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    exact adj_arith1 x0 pP' bp' hr0 hr o.drop hδ pQ' q1 hS g2s g2'' g3s g3' g2 g3 s2 hs'
  | true =>
    obtain ⟨h1, h2⟩ := hP'.hj hjp'
    have hp := pi_lt_d2
    have aqf : aq = false := by
      by_contra hc; have := (hQ.hA (by simpa using hc)).2; linarith
    have aqf' : aq' = false := by
      by_contra hc; have := (hQ'.hA (by simpa using hc)).2; linarith
    have jqf : jq = false := by
      by_contra hc; have := (hQ.hj (by simpa using hc)).1; simp [aqf] at this
    have jqf' : jq' = false := by
      by_contra hc; have := (hQ'.hj (by simpa using hc)).1; simp [aqf'] at this
    have e1 : δq = d tq := le_antisymm (hQ.hle (by linarith [hP'.t0])) (hQ.hge jqf)
    have e2 : δq' = d tq' := le_antisymm (hQ'.hle (by linarith [hP'.t0])) (hQ'.hge jqf')
    have u1 := (hQ.hB aqf).2
    have u2 := (hQ'.hB aqf').2
    have dT := d_pos T
    have dT' := d_le hT.le
    set y := |tq' - tq| with hy
    have y0 : 0 ≤ y := abs_nonneg _
    have z1 : δp - δp' ≤ d T ^ 2 / 100 * y := by
      rw [hδ, e1, e2]
      rcases le_total tq tq' with hle | hle
      · rw [hy, abs_of_nonneg (by linarith)]
        exact d_late hT.le (by linarith) hle (by linarith)
      · have := d_anti hle
        have : 0 ≤ d T ^ 2 / 100 * y := by positivity
        linarith
    have z2 : d T * (θp' - θp) ≤ δp - δp' := by
      rw [hP.ang hP' ha]
      rcases eq_or_lt_of_le (show tp ≤ tp' by have := hP.ang hP' ha; linarith) with h3 | h3
      · rw [h3, sub_self, mul_zero]; linarith [o.rad]
      · have jpf : jp = false := by
          by_contra hc; have := (hP.hj (by simpa using hc)).2; linarith
        have h4 := hP.hge jpf
        have h5 := hP'.hle (by linarith)
        have h6 := d_drop hP.t0 h3.le
        rw [h2] at h5 h6 ⊢
        linarith
    have z3 : y ^ 2 ≤ 5/2 * sqd P P' := by
      have h3 := cos_of_close (θ := θq) (θ' := θq') pQ.le pQ'.le
      rw [← hQ.hv, ← hQ'.hv, hs, hQ.ang hQ' (aqf.trans aqf'.symm)] at h3
      have h4 := sq_le_of_cos (x := tq' - tq) (by rw [abs_le]; constructor <;> linarith [pi_gt_three])
      rw [hy, sq_abs]; linarith
    exact adj_arith2 x0 y0 dT dT' hr0 hr z1 z2 z3 hS hpos

end facts

/-- `A B C D` is a rectangle with `D - A` equal to `l` times `B - A` rotated by a right angle. -/
structure Rect4 (A B C D : Plane) (l : ℝ) : Prop where
  h : Rt A B D l
  c1 : C.1 = B.1 + D.1 - A.1
  c2 : C.2 = B.2 + D.2 - A.2

theorem Rect4.rot {A B C D : Plane} {l : ℝ} (hl : l ≠ 0) (h : Rect4 A B C D l) : Rect4 B C D A (1 / l) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨?_, ?_⟩, by linarith, by linarith⟩
  · rw [show C.2 - B.2 = l * (B.1 - A.1) by linarith]; field_simp; ring
  · rw [show C.1 - B.1 = -l * (B.2 - A.2) by linarith]; field_simp; ring

section main
variable {T l : ℝ} {A B C D : Plane} {δa θa ta δb θb tb δc θc tc δe θe te : ℝ} {aa ja ab jb ac jc ae je : Bool}

theorem par (h : Rect4 A B C D l) (hA : V T A δa θa ta aa ja) (hB : V T B δb θb tb ab jb)
    (hC : V T C δc θc tc ac jc) (hD : V T D δe θe te ae je) : δa + δc = δb + δe := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have a := hA.normSq; have b := hB.normSq; have c := hC.normSq; have e := hD.normSq
  rw [h3, h4] at c
  have k : (B.1 - A.1) * (D.1 - A.1) + (B.2 - A.2) * (D.2 - A.2) = 0 := by rw [h1, h2]; ring
  linear_combination -a + b - c + e + 2 * k

/-- All vertices lie in a thin annulus. -/
theorem le50 (hl : 0 < l) (hAB : A ≠ B) (h : Rect4 A B C D l) (hA : V T A δa θa ta aa ja)
    (hB : V T B δb θb tb ab jb) (hC : V T C δc θc tc ac jc) (hD : V T D δe θe te ae je) : δa ≤ 1/50 := by
  by_contra hc; push Not at hc
  have hp := par h hA hB hC hD
  have a := hA.normSq; have b := hB.normSq; have c := hC.normSq; have e := hD.normSq
  have a0 := hA.on_axis (by linarith)
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have pC := hC.δ0
  rcases lt_or_ge (1/100) δb with hb | hb
  · have b0 := hB.on_axis hb
    rw [a0, b0] at h1 h4
    rw [a0] at h2
    have hne : B.1 - A.1 ≠ 0 := fun h0 => hAB (Prod.ext (by linarith) (by linarith))
    have h5 : C.2 = l * (B.1 - A.1) := by linarith
    have h6 : C.1 = B.1 := by linarith
    have h7 : 0 < C.2 ^ 2 := by rw [h5]; positivity
    have h8 := hC.on_axis (by rw [b0] at b; rw [h6] at c; nlinarith)
    rw [h8] at h7; norm_num at h7
  · have he : 1/100 < δe := by linarith
    have e0 := hD.on_axis he
    rw [a0, e0] at h2
    have h5 : B.1 - A.1 = 0 := (mul_eq_zero.1 (by linarith : l * (B.1 - A.1) = 0)).resolve_left hl.ne'
    have hne : B.2 ≠ 0 := fun h0 => hAB (Prod.ext (by linarith) (by linarith))
    have h6 : C.1 = D.1 := by linarith
    have h7 : C.2 = B.2 := by linarith
    have h8 : 0 < C.2 ^ 2 := by rw [h7]; positivity
    have h9 := hC.on_axis (by rw [e0] at e; rw [h6] at c; nlinarith)
    rw [h9] at h8; norm_num at h8

theorem abs_cos_lt {v w : Plane} {δ θ t δ' θ' t' : ℝ} {a j a' j' : Bool} (h : V T v δ θ t a j)
    (h' : V T w δ' θ' t' a' j') (hd : |v.1 * w.1 + v.2 * w.2| < 1/2) : |cos (θ' - θ)| < 1/2 := by
  have h1 : 1 ≤ √(1 + δ) := by rw [one_le_sqrt]; linarith [h.δ0]
  have h2 : 1 ≤ √(1 + δ') := by rw [one_le_sqrt]; linarith [h'.δ0]
  have e : v.1 * w.1 + v.2 * w.2 = √(1 + δ) * √(1 + δ') * cos (θ' - θ) := by
    rw [h.hv, h'.hv]; simp only [pt, cos_sub]; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)] at hd
  have : 1 ≤ √(1 + δ) * √(1 + δ') := by nlinarith
  nlinarith [abs_nonneg (cos (θ' - θ))]


end main

section main
variable {T l : ℝ} {A B C D : Plane} {δa θa ta δb θb tb δc θc tc δe θe te : ℝ} {aa ja ab jb ac jc ae je : Bool}

theorem line_case (hl : l ≠ 0) (tb1 : tb ≤ T + π) (tb0 : T ≤ tb) (te1 : te ≤ T + π) (te0 : T ≤ te)
    (eA : A = pt δa T) (eB : B = pt δb (tb + π)) (eC : C = pt δc T) (eD : D = pt δe (te + π))
    (h1 : D.1 - A.1 = -l * (B.2 - A.2)) (h2 : D.2 - A.2 = l * (B.1 - A.1))
    (h3 : C.1 = B.1 + D.1 - A.1) (h4 : C.2 = B.2 + D.2 - A.2) : A = B := by
  have kA : A.1 * sin T - A.2 * cos T = 0 := by rw [eA]; simp only [pt]; ring
  have kC : C.1 * sin T - C.2 * cos T = 0 := by rw [eC]; simp only [pt]; ring
  have k (δ t : ℝ) : (pt δ (t + π)).1 * sin T - (pt δ (t + π)).2 * cos T = √(1 + δ) * sin (t - T) := by
    simp only [pt, cos_add_pi, sin_add_pi, sin_sub]; ring
  have kB := k δb tb; have kD := k δe te
  rw [← eB] at kB; rw [← eD] at kD
  have nB : 0 ≤ √(1 + δb) * sin (tb - T) :=
    mul_nonneg (sqrt_nonneg _) (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have nD : 0 ≤ √(1 + δe) * sin (te - T) :=
    mul_nonneg (sqrt_nonneg _) (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  rw [h3, h4] at kC
  have zB : B.1 * sin T - B.2 * cos T = 0 := by linarith
  have zD : D.1 * sin T - D.2 * cos T = 0 := by linarith
  have w1 : (B.1 - A.1) * sin T - (B.2 - A.2) * cos T = 0 := by linarith
  have w2 : l * ((B.1 - A.1) * cos T + (B.2 - A.2) * sin T) = 0 := by
    linear_combination kA - zD + sin T * h1 - cos T * h2
  have w3 := (mul_eq_zero.1 w2).resolve_left hl
  have h5 := sin_sq_add_cos_sq T
  refine Prod.ext ?_ ?_
  · linear_combination -(sin T) * w1 - cos T * w3 + (B.1 - A.1) * h5
  · linear_combination cos T * w1 - sin T * w3 + (B.2 - A.2) * h5

/-- Either the rectangle is small, or its centre is near the origin. -/
theorem geo {z1 z2 p q l δa δb δc δe : ℝ} (hl : 3/5 ≤ l) (hl' : l ≤ 5/3) (hpq : ¬(p = 0 ∧ q = 0))
    (pa : 0 < δa) (pb : 0 < δb) (pc : 0 < δc) (pe : 0 < δe)
    (ba : δa ≤ 1/50) (bb : δb ≤ 1/50) (bc : δc ≤ 1/50) (be : δe ≤ 1/50)
    (eP : δb - δa = 2 * (z1 * p + z2 * q)) (eQ : δe - δa = 2 * (l * (z2 * p - z1 * q)))
    (eW : z1 ^ 2 + z2 ^ 2 + (p ^ 2 + q ^ 2) * (1 + l ^ 2) / 4 = 1 + (δa + δc) / 2) :
    0 < p ^ 2 + q ^ 2 ∧ |z1 * p + z2 * q| ≤ 1/100 ∧ |l * (z2 * p - z1 * q)| ≤ 1/100 ∧
    ((1 + l ^ 2) * (p ^ 2 + q ^ 2) ≤ 3/1000 ∨ (z1 ^ 2 + z2 ^ 2 ≤ 1/1000 ∧ 499/1000 ≤ (p ^ 2 + q ^ 2) * (1 + l ^ 2) / 4 ∧
      (p ^ 2 + q ^ 2) * (1 + l ^ 2) / 4 ≤ 102/100 ∧
      |(p ^ 2 + q ^ 2) * (l ^ 2 - 1) / 4| ≤ 8/17 * ((p ^ 2 + q ^ 2) * (1 + l ^ 2) / 4))) := by
  have eZU : (z1 * p + z2 * q) ^ 2 + (z2 * p - z1 * q) ^ 2 = (z1 ^ 2 + z2 ^ 2) * (p ^ 2 + q ^ 2) := by ring
  have bP : |z1 * p + z2 * q| ≤ 1/100 := by rw [abs_le]; constructor <;> linarith
  have bQ : |l * (z2 * p - z1 * q)| ≤ 1/100 := by rw [abs_le]; constructor <;> linarith
  have bQ' : |z2 * p - z1 * q| ≤ 1/60 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < l)] at bQ
    have := mul_le_mul_of_nonneg_right hl (abs_nonneg (z2 * p - z1 * q))
    linarith
  have U0 : 0 < p ^ 2 + q ^ 2 := by
    rcases eq_or_ne p 0 with h0 | h0
    · have : q ≠ 0 := fun h => hpq ⟨h0, h⟩
      positivity
    · positivity
  have Z0 : 0 ≤ z1 ^ 2 + z2 ^ 2 := by positivity
  refine ⟨U0, bP, bQ, ?_⟩
  have h5 := pow_le_pow_left₀ (abs_nonneg (z1 * p + z2 * q)) bP 2
  have h6 := pow_le_pow_left₀ (abs_nonneg (z2 * p - z1 * q)) bQ' 2
  rw [sq_abs] at h5 h6
  generalize z1 * p + z2 * q = P at *
  generalize z2 * p - z1 * q = Q at *
  generalize z1 ^ 2 + z2 ^ 2 = Z at *
  generalize p ^ 2 + q ^ 2 = U at *
  have bZU : Z * U ≤ 378/1000000 := by rw [← eZU]; norm_num at h5 h6 ⊢; linarith
  have l2 : l ^ 2 ≤ 25/9 := by nlinarith
  have l2' : 9/25 ≤ l ^ 2 := by nlinarith
  generalize l ^ 2 = m at *
  have k1 : U * m ≤ U * (25/9) := mul_le_mul_of_nonneg_left l2 U0.le
  have k2 : U * (9/25) ≤ U * m := mul_le_mul_of_nonneg_left l2' U0.le
  have k3 : U * (1 + m) / 4 = (U + U * m) / 4 := by ring
  have k4 : U * (m - 1) / 4 = (U * m - U) / 4 := by ring
  have k5 : (1 + m) * U = U + U * m := by ring
  rw [k3, k4, k5]
  rw [k3] at eW
  rcases le_or_gt (1/2) Z with hZ | hZ
  · left
    have : 1/2 * U ≤ Z * U := mul_le_mul_of_nonneg_right hZ U0.le
    linarith
  · right
    have h7 : 1/2 < U := by linarith
    have h8 : Z * (1/2) ≤ Z * U := mul_le_mul_of_nonneg_left h7.le Z0
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [abs_le]; constructor <;> linarith


end main

section main
variable {T l : ℝ} {A B C D : Plane} {δa θa ta δb θb tb δc θc tc δe θe te : ℝ} {aa ja ab jb ac jc ae je : Bool}

/-- `A` has one near neighbour `N`; the opposite side `S R` is far away in time: impossible. -/
theorem pair_near {A N R S : Plane} {δa θa ta δn θn tn δr θr tr δs θs ts v w : ℝ} {aa ja an jn ar jr as js : Bool}
    (hT : 0 < T) (hA : V T A δa θa ta aa ja) (hN : V T N δn θn tn an jn) (hR : V T R δr θr tr ar jr)
    (hS : V T S δs θs ts as js) (ba : δa ≤ 1/50) (bn : δn ≤ 1/50) (en : aa = an) (nn : tn - ta ≤ 1/10)
    (fr : ta + 3 ≤ tr) (fs : ta + 3 ≤ ts) (hp : δa - δn = δs - δr) (sAN : sqd A N = v) (sSR : sqd S R = v)
    (sNR : sqd N R = w) (sAS : sqd A S = w) (sNS : sqd N S ≤ 3/1000) (hw : w ≤ 25/9 * v) (hw' : w ≤ 3/1000)
    (hne : A ≠ N) : False := by
  rcases hA.ord hN en with o | o
  · have gs : tn + 3 ≤ ts := by
      rcases hN.dich hS (by linarith) sNS with ⟨-, h5⟩ | h5
      · linarith
      · exact h5
    have gr : tn + 3 ≤ tr := by
      rcases hN.dich hR (by linarith) (by linarith) with ⟨-, h5⟩ | h5
      · linarith
      · exact h5
    exact adj_free hT hA hN hS hR en o ba gs gr hp (by linarith) (by linarith) hne
  · have h1 := sqd_comm A N
    have h2 := sqd_comm S R
    exact adj_free hT hN hA hR hS en.symm o bn fr fs (by linarith) (by linarith) (by linarith) hne.symm

/-- Three vertices of a rectangle that are close in time on one arm: impossible. -/
theorem tri_near {X Y Z : Plane} {δx θx tx δy θy ty δz θz tz s : ℝ} {ax jx ay jy az jz : Bool}
    (hX : V T X δx θx tx ax jx) (hY : V T Y δy θy ty ay jy) (hZ : V T Z δz θz tz az jz)
    (hxy : ax = ay) (hxz : ax = az) (bx : δx ≤ 1/50) (bY : δy ≤ 1/50) (bz : δz ≤ 1/50)
    (x0 : s ≤ tx) (x1 : tx ≤ s + 1/5) (y0 : s ≤ ty) (y1 : ty ≤ s + 1/5) (z0 : s ≤ tz) (z1 : tz ≤ s + 1/5)
    {l : ℝ} (hl : 3/5 ≤ |l|) (hl' : |l| ≤ 5/3) (h : Rt X Y Z l) : X = Y :=
  tri_free hX hY hZ hxy hxz bx bY bz (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) hl hl' h

/-- If the two neighbours of the first vertex are far away in time, the first vertex is on the tip. -/
theorem tip_of_far {A B D : Plane} (hA : V T A δa θa ta aa ja) (hB : V T B δb θb tb ab jb)
    (hD : V T D δe θe te ae je) (pc : 0 < δc) (hp : δa + δc = δb + δe) (ba : δa ≤ 1/50)
    (hb : ta + 3 ≤ tb) (he : ta + 3 ≤ te) : ja = true := by
  by_contra hj
  have h5 := hA.hge (by simpa using hj)
  have h6 := hB.hle (by linarith [hA.t0])
  have h7 := hD.hle (by linarith [hA.t0])
  have h8 : d ta ^ 2 ≤ δa ^ 2 := pow_le_pow_left₀ (d_pos _).le h5 2
  have h9 := d_add_two hA.t0
  have h10 : d tb ≤ d (ta + 2) := d_anti (by linarith)
  have h11 : d te ≤ d (ta + 2) := d_anti (by linarith)
  have h12 : δa ^ 2 ≤ 1/50 * δa := by nlinarith [hA.δ0]
  linarith [hA.δ0]

theorem armB {v : Plane} {δ θ t : ℝ} {a j : Bool} (hv : V T v δ θ t a j) (ht : T + 3 ≤ t) :
    a = false ∧ θ = t + π ∧ t ≤ T + π := by
  have h : a = false := by
    by_contra hc; have := (hv.hA (by simpa using hc)).2; linarith
  exact ⟨h, hv.hB h⟩

theorem small_case (hT : 0 < T) (hl : 3/5 ≤ l) (hl' : l ≤ 5/3) (h : Rect4 A B C D l)
    (hA : V T A δa θa ta aa ja) (hB : V T B δb θb tb ab jb) (hC : V T C δc θc tc ac jc)
    (hD : V T D δe θe te ae je) (mb : ta ≤ tb) (mc : ta ≤ tc) (me : ta ≤ te)
    (ba : δa ≤ 1/50) (bb : δb ≤ 1/50) (bc : δc ≤ 1/50) (be : δe ≤ 1/50)
    (hAB : A ≠ B) {U : ℝ} (U0 : 0 < U) (sum3 : (1 + l ^ 2) * U ≤ 3/1000) (sAB : sqd A B = U)
    (sAD : sqd A D = l ^ 2 * U) (sAC : sqd A C = (1 + l ^ 2) * U) (sBC : sqd B C = l ^ 2 * U)
    (sBD : sqd B D = (1 + l ^ 2) * U) (sCD : sqd C D = U) : False := by
  have hp := par h hA hB hC hD
  have pa := hA.δ0; have pb := hB.δ0; have pc := hC.δ0; have pe := hD.δ0
  have hrot := h.rot (by linarith)
  have hrot2 := hrot.rot (by positivity)
  have hrot3 := hrot2.rot (by positivity)
  have labs : |l| = l := abs_of_pos (by linarith)
  have hm : 3/5 ≤ |1 / l| := by
    rw [abs_of_pos (by positivity), le_div_iff₀ (by linarith)]; linarith
  have hm' : |1 / l| ≤ 5/3 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ (by linarith)]; linarith
  have ll : 1 / (1 / l) = l := by field_simp
  rw [ll] at hrot2 hrot3
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have l2 : l ^ 2 ≤ 25/9 := by nlinarith
  have l2' : 9/25 ≤ l ^ 2 := by nlinarith
  have kl : l ^ 2 * U ≤ 25/9 * U := mul_le_mul_of_nonneg_right l2 U0.le
  have kl' : 9/25 * U ≤ l ^ 2 * U := mul_le_mul_of_nonneg_right l2' U0.le
  have ks : (1 + l ^ 2) * U = U + l ^ 2 * U := by ring
  rw [ks] at sum3 sAC sBD
  have hlU : 0 < l ^ 2 * U := by positivity
  have nAD : A ≠ D := fun h0 => by
    rw [h0] at sAD; simp only [sqd, sub_self] at sAD; linarith
  have nBC : B ≠ C := fun h0 => by
    rw [h0] at sBC; simp only [sqd, sub_self] at sBC; linarith
  have nCD : C ≠ D := fun h0 => by
    rw [h0] at sCD; simp only [sqd, sub_self] at sCD; linarith
  have hp4 := pi_lt_d2
  have hl1 : 3/5 ≤ |l| := by rwa [labs]
  have hl2 : |l| ≤ 5/3 := by rwa [labs]
  have a1 : ta ≤ ta + 1/5 := by linarith
  rcases hA.dich hB mb (by linarith) with ⟨eb, nb⟩ | fb <;>
  rcases hA.dich hC mc (by linarith) with ⟨ec, nc⟩ | fc <;>
  rcases hA.dich hD me (by linarith) with ⟨ee, ne⟩ | fe
  · exact hAB (tri_near hA hB hD eb ee ba bb be le_rfl a1 mb (by linarith) me (by linarith) hl1 hl2 ⟨h1, h2⟩)
  · exact nBC (tri_near hB hC hA (eb.symm.trans ec) eb.symm bb bc ba mb (by linarith) mc (by linarith) le_rfl a1
      hm hm' hrot.h)
  · exact hAB (tri_near hA hB hD eb ee ba bb be le_rfl a1 mb (by linarith) me (by linarith) hl1 hl2 ⟨h1, h2⟩)
  · exact pair_near hT hA hB hC hD ba bb eb nb fc fe (by linarith) sAB ((sqd_comm _ _).trans sCD) sBC sAD
      (by linarith) kl (by linarith) hAB
  · exact nAD (tri_near hD hA hC ee.symm (ee.symm.trans ec) be ba bc me (by linarith) le_rfl a1 mc (by linarith)
      hm hm' hrot3.h).symm
  · -- only `C` is near: `A`, `C` on the tip, `B`, `D` at the end of the other arm
    obtain ⟨ha1, ha2⟩ := hA.hj (tip_of_far hA hB hD pc hp ba fb fe)
    have hC1 := hC.hA (ec ▸ ha1)
    have tC : tc = T := le_antisymm hC1.2 (by linarith)
    have eA := hA.hv; have eC := hC.hv; have eB := hB.hv; have eD := hD.hv
    obtain ⟨-, qB1, qB2⟩ := armB hB (by linarith)
    obtain ⟨-, qD1, qD2⟩ := armB hD (by linarith)
    rw [(hA.hA ha1).1, ha2] at eA
    rw [hC1.1, tC] at eC
    rw [qB1] at eB; rw [qD1] at eD
    exact hAB (line_case (by linarith) qB2 (by linarith) qD2 (by linarith) eA eB eC eD h1 h2 h3 h4)
  · exact pair_near hT hA hD hC hB ba be ee ne fc fb (by linarith) sAD sBC ((sqd_comm _ _).trans sCD) sAB
      (by rw [sqd_comm]; linarith) (by linarith) (by linarith) nAD
  · -- `B`, `C`, `D` are all at the end of the other arm
    obtain ⟨ha1, ha2⟩ := hA.hj (tip_of_far hA hB hD pc hp ba fb fe)
    obtain ⟨aB, -, qB⟩ := armB hB (by linarith)
    obtain ⟨aC, -, qC⟩ := armB hC (by linarith)
    obtain ⟨aD, -, qD⟩ := armB hD (by linarith)
    exact nCD (tri_near (s := T + 3) hC hD hB (aC.trans aD.symm) (aC.trans aB.symm) bc be bb
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hl1 hl2 hrot2.h)

end main

section main
variable {T l : ℝ} {A B C D : Plane} {δa θa ta δb θb tb δc θc tc δe θe te : ℝ} {aa ja ab jb ac jc ae je : Bool}

theorem center_case (h : Rect4 A B C D l)
    (hA : V T A δa θa ta aa ja) (hB : V T B δb θb tb ab jb) (hC : V T C δc θc tc ac jc)
    (hD : V T D δe θe te ae je) (mb : ta ≤ tb) (me : ta ≤ te) (bb : δb ≤ 1/50) (be : δe ≤ 1/50)
    (dAB : |A.1 * B.1 + A.2 * B.2| < 1/2) (dAD : |A.1 * D.1 + A.2 * D.2| < 1/2)
    (dBD : B.1 * D.1 + B.2 * D.2 ≤ -(498/1000)) : False := by
  have hp := par h hA hB hC hD
  have pa := hA.δ0; have pb := hB.δ0; have pc := hC.δ0; have pe := hD.δ0
  have cB := abs_cos_lt hA hB dAB
  have cD := abs_cos_lt hA hD dAD
  have tB : ta + 1 < tb := by
    rw [← hA.cos_abs hB] at cB
    by_contra hc; push Not at hc
    have := cos_ge_half (x := tb - ta) (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [abs_of_nonneg (by linarith)] at cB; linarith
  have tD : ta + 1 < te := by
    rw [← hA.cos_abs hD] at cD
    by_contra hc; push Not at hc
    have := cos_ge_half (x := te - ta) (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [abs_of_nonneg (by linarith)] at cD; linarith
  have hb1 := hB.hle (by linarith [hA.t0])
  have he1 := hD.hle (by linarith [hA.t0])
  have hd1 := d_add_one hA.t0
  have hb2 : d tb ≤ d (ta + 1) := d_anti tB.le
  have he2 : d te ≤ d (ta + 1) := d_anti tD.le
  cases hj : ja with
  | false => have := hA.hge hj; linarith
  | true =>
    obtain ⟨ha1, ha2⟩ := hA.hj hj
    have abf : ab = false := by
      by_contra hc; have := (hB.hA (by simpa using hc)).2; linarith
    have aef : ae = false := by
      by_contra hc; have := (hD.hA (by simpa using hc)).2; linarith
    obtain ⟨eB, uB⟩ := hB.hB abf
    obtain ⟨eD, uD⟩ := hD.hB aef
    rw [← hA.cos_abs hB] at cB
    rw [← hA.cos_abs hD] at cD
    have sB : 0 ≤ sin (tb - ta) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have sD : 0 ≤ sin (te - ta) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hBD : B.1 * D.1 + B.2 * D.2 = √(1 + δb) * √(1 + δe) *
        (cos (tb - ta) * cos (te - ta) + sin (tb - ta) * sin (te - ta)) := by
      rw [← cos_sub, show tb - ta - (te - ta) = θb - θe by rw [eB, eD]; ring, hB.hv, hD.hv]
      simp only [pt, cos_sub]; ring
    have hcc : -(1/4) ≤ cos (tb - ta) * cos (te - ta) := by
      have : |cos (tb - ta) * cos (te - ta)| ≤ 1/4 := by
        rw [abs_mul]; nlinarith [abs_nonneg (cos (tb - ta)), abs_nonneg (cos (te - ta))]
      exact (abs_le.1 this).1
    have hss := mul_nonneg sB sD
    obtain ⟨r1, -, r1', -⟩ := rho_facts pb.le bb
    obtain ⟨r2, -, r2', -⟩ := rho_facts pe.le be
    have hrr : √(1 + δb) * √(1 + δe) ≤ 103/100 := by nlinarith
    have hrr0 : 0 ≤ √(1 + δb) * √(1 + δe) := by positivity
    nlinarith

end main

section main
variable {T l : ℝ} {A B C D : Plane} {δa θa ta δb θb tb δc θc tc δe θe te : ℝ} {aa ja ab jb ac jc ae je : Bool}

theorem core (hT : 0 < T) (hl : 3/5 ≤ l) (hl' : l ≤ 5/3) (h : Rect4 A B C D l)
    (hA : V T A δa θa ta aa ja) (hB : V T B δb θb tb ab jb) (hC : V T C δc θc tc ac jc)
    (hD : V T D δe θe te ae je) (mb : ta ≤ tb) (mc : ta ≤ tc) (me : ta ≤ te)
    (ba : δa ≤ 1/50) (bb : δb ≤ 1/50) (bc : δc ≤ 1/50) (be : δe ≤ 1/50)
    (hAB : A ≠ B) : False := by
  have hp := par h hA hB hC hD
  have a := hA.normSq; have b := hB.normSq; have c := hC.normSq; have e := hD.normSq
  have h' := h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h'
  -- coordinates: side vector (p,q), centre (z1,z2)
  obtain ⟨p, hpe⟩ : ∃ p, B.1 = A.1 + p := ⟨B.1 - A.1, by ring⟩
  obtain ⟨q, hqe⟩ : ∃ q, B.2 = A.2 + q := ⟨B.2 - A.2, by ring⟩
  obtain ⟨z1, hz1⟩ : ∃ z, A.1 = z - (p - l * q) / 2 := ⟨A.1 + (p - l * q) / 2, by ring⟩
  obtain ⟨z2, hz2⟩ : ∃ z, A.2 = z - (q + l * p) / 2 := ⟨A.2 + (q + l * p) / 2, by ring⟩
  have d1 : D.1 = A.1 - l * q := by rw [hqe] at h1; linarith
  have d2 : D.2 = A.2 + l * p := by rw [hpe] at h2; linarith
  have c1 : C.1 = A.1 + p - l * q := by linarith
  have c2 : C.2 = A.2 + q + l * p := by linarith
  have hpq : ¬(p = 0 ∧ q = 0) := by
    rintro ⟨rfl, rfl⟩; exact hAB (Prod.ext (by rw [hpe, add_zero]) (by rw [hqe, add_zero]))
  have eP : δb - δa = 2 * (z1 * p + z2 * q) := by
    have : δb - δa = (B.1 ^ 2 + B.2 ^ 2) - (A.1 ^ 2 + A.2 ^ 2) := by linarith
    rw [this, hpe, hqe, hz1, hz2]; ring
  have eQ : δe - δa = 2 * (l * (z2 * p - z1 * q)) := by
    have : δe - δa = (D.1 ^ 2 + D.2 ^ 2) - (A.1 ^ 2 + A.2 ^ 2) := by linarith
    rw [this, d1, d2, hz1, hz2]; ring
  have eW : z1 ^ 2 + z2 ^ 2 + (p ^ 2 + q ^ 2) * (1 + l ^ 2) / 4 = 1 + (δa + δc) / 2 := by
    have : 1 + (δa + δc) / 2 = ((A.1 ^ 2 + A.2 ^ 2) + (C.1 ^ 2 + C.2 ^ 2)) / 2 := by linarith
    rw [this, c1, c2, hz1, hz2]; ring
  obtain ⟨U0, bP, bQ, hs | ⟨hZ, hW, hW', hW''⟩⟩ :=
    geo hl hl' hpq hA.δ0 hB.δ0 hC.δ0 hD.δ0 ba bb bc be eP eQ eW
  · exact small_case hT hl hl' h hA hB hC hD mb mc me ba bb bc be hAB U0 hs
      (by simp only [sqd, hpe, hqe]; ring) (by simp only [sqd, d1, d2]; ring)
      (by simp only [sqd, c1, c2]; ring) (by simp only [sqd, c1, c2, hpe, hqe]; ring)
      (by simp only [sqd, d1, d2, hpe, hqe]; ring) (by simp only [sqd, c1, c2, d1, d2]; ring)
  · have Z0 : 0 ≤ z1 ^ 2 + z2 ^ 2 := by positivity
    rw [abs_le] at bP bQ hW''
    refine center_case h hA hB hC hD mb me bb be ?_ ?_ ?_
    · have : A.1 * B.1 + A.2 * B.2 =
          z1 ^ 2 + z2 ^ 2 + (p ^ 2 + q ^ 2) * (l ^ 2 - 1) / 4 - l * (z2 * p - z1 * q) := by
        rw [hpe, hqe, hz1, hz2]; ring
      rw [this, abs_lt]
      constructor <;> linarith [hW''.1, hW''.2, bQ.1, bQ.2]
    · have : A.1 * D.1 + A.2 * D.2 =
          z1 ^ 2 + z2 ^ 2 - (p ^ 2 + q ^ 2) * (l ^ 2 - 1) / 4 - (z1 * p + z2 * q) := by
        rw [d1, d2, hz1, hz2]; ring
      rw [this, abs_lt]
      constructor <;> linarith [hW''.1, hW''.2, bP.1, bP.2]
    · have : B.1 * D.1 + B.2 * D.2 = z1 ^ 2 + z2 ^ 2 - (p ^ 2 + q ^ 2) * (1 + l ^ 2) / 4 := by
        rw [d1, d2, hpe, hqe, hz1, hz2]; ring
      linarith


/-- **Theorem 9.2, rectangle form.**  The coil contains no rectangle with side ratio in `[3/5, 5/3]`,
for any amount of rotation `T`. -/
theorem coil_rectangle_free (hT : 0 < T) (hl : 3/5 ≤ l) (hl' : l ≤ 5/3) (h : Rect4 A B C D l)
    (mA : A ∈ coil T) (mB : B ∈ coil T) (mC : C ∈ coil T) (mD : D ∈ coil T) : A = B := by
  by_contra hAB
  obtain ⟨δa, θa, ta, aa, ja, hA⟩ := exists_V hT mA
  obtain ⟨δb, θb, tb, ab, jb, hB⟩ := exists_V hT mB
  obtain ⟨δc, θc, tc, ac, jc, hC⟩ := exists_V hT mC
  obtain ⟨δe, θe, te, ae, je, hD⟩ := exists_V hT mD
  have l0 : 0 < l := by linarith
  have hr1 := h.rot l0.ne'
  have hr2 := hr1.rot (by positivity)
  have hr3 := hr2.rot (by positivity)
  have ll : 1 / (1 / l) = l := by field_simp
  rw [ll] at hr2 hr3
  have m0 : 0 < 1 / l := by positivity
  have m1 : 3/5 ≤ 1 / l := by rw [le_div_iff₀ l0]; linarith
  have m2 : 1 / l ≤ 5/3 := by rw [div_le_iff₀ l0]; linarith
  have nBC : B ≠ C := by
    intro e
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    have z1 : l * (B.2 - A.2) = 0 := by linarith
    have z2 : l * (B.1 - A.1) = 0 := by linarith
    have z1 := (mul_eq_zero.1 z1).resolve_left l0.ne'
    have z2 := (mul_eq_zero.1 z2).resolve_left l0.ne'
    exact hAB (Prod.ext (by linarith) (by linarith))
  have nCD : C ≠ D := by
    intro e
    have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    have h3 := h.c1; have h4 := h.c2
    exact hAB (Prod.ext (by linarith) (by linarith))
  have nDA : D ≠ A := by
    intro e
    have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    have h3 := h.c1; have h4 := h.c2
    exact nBC (Prod.ext (by linarith) (by linarith))
  have ba := le50 l0 hAB h hA hB hC hD
  have bb := le50 m0 nBC hr1 hB hC hD hA
  have bc := le50 l0 nCD hr2 hC hD hA hB
  have be := le50 m0 nDA hr3 hD hA hB hC
  rcases le_total ta tb with x1 | x1 <;> rcases le_total tc te with x2 | x2
  · rcases le_total ta tc with x3 | x3
    · exact core hT hl hl' h hA hB hC hD x1 x3 (x3.trans x2) ba bb bc be hAB
    · exact core hT hl hl' hr2 hC hD hA hB x2 x3 (x3.trans x1) bc be ba bb nCD
  · rcases le_total ta te with x3 | x3
    · exact core hT hl hl' h hA hB hC hD x1 (x3.trans x2) x3 ba bb bc be hAB
    · exact core hT m1 m2 hr3 hD hA hB hC x3 (x3.trans x1) x2 be ba bb bc nDA
  · rcases le_total tb tc with x3 | x3
    · exact core hT m1 m2 hr1 hB hC hD hA x3 (x3.trans x2) x1 bb bc be ba nBC
    · exact core hT hl hl' hr2 hC hD hA hB x2 (x3.trans x1) x3 bc be ba bb nCD
  · rcases le_total tb te with x3 | x3
    · exact core hT m1 m2 hr1 hB hC hD hA (x3.trans x2) x3 x1 bb bc be ba nBC
    · exact core hT m1 m2 hr3 hD hA hB hC (x3.trans x1) x3 x2 be ba bb bc nDA

/-- **Theorem 9.2.**  The coil contains no square, for any amount of rotation `T`. -/
theorem coil_square_free (hT : 0 < T) (mA : A ∈ coil T) (mB : B ∈ coil T) (mC : C ∈ coil T)
    (mD : D ∈ coil T) : ¬ IsSquare4 A B C D := by
  rintro ⟨u, v, huv, rfl, rfl, rfl⟩
  have h : Rect4 A (A.1 + u, A.2 + v) (A.1 + u - v, A.2 + v + u) (A.1 - v, A.2 + u) 1 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> ring
  have e := coil_rectangle_free hT (by norm_num) (by norm_num) h mA mB mC mD
  apply huv
  have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
  dsimp only at e1 e2
  exact Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)

end main

end InscribedSquare.Coil

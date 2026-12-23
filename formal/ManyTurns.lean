module

public import StripGap
public import NonLiouville

/-!
# Many-turn squares on round arms

An *arm* is a path `t ↦ ρ(t) e^{2πit}`; time `t` is counted in turns, and `F = ρ²`.  This file treats squares on an arm
whose vertices lie on turns that are far apart.

* `many_turn_square` (Lemma `lem:multiturn`): if the alternating sum of `F` at the times `j + e_k`, `e_k = k/4 + n_k`,
  changes sign between `j = j₀` and `j = j₁`, robustly under small changes of the times, then the arm contains the
  vertices of a square at times close to `j + e_k` for some `j` in between.  The signs at the ends may be weak
  inequalities, and `ρ` need not be monotone.
* `constant_speed_square`: the case `ρ(t) = R - p t`, `0 ≤ t ≤ N`, with an arithmetic condition on `R/p`.
* `phase_square`, `phase_square'` (Theorem `thm:phase` (1)): with `w = p N`, the arm contains the vertices of a square if
  `w N ≥ (2 + ε) R` and `w ≤ η(ε) R`; `η = ε²/72000` works for `ε ≤ 1`.
* `defect` (equation `eq:defect`), `centred_obstruction`: for a square with vertices at the times `t₀, …, t₃`, the excess
  `s = t₁ + t₃ - t₀ - t₂` is bounded by the deviation of `F` from its tangent at the end, `|F'(T)| |s| ≤ g(0)`.
* `excess_square`: `s` is within `5η²/4` of a half-integer for centred squares, and of an integer for the others.
* `no_centred_square_convex` (Theorem `thm:free`), `no_centred_square` (Theorem `thm:phase` (2)): below the threshold no
  square is centred, and `s` is nearly `0` for every square.

Not proved here: that there are no squares with `s` nearly `0` (the small squares in Theorems `thm:phase` (2) and
`thm:free`).

The existence results assume Brouwer's fixed point theorem for boxes in `ℝ⁵` (`BrouwerBox 5`, a typed hypothesis; it is
used through the Poincaré--Miranda theorem of `StripGap.lean`).  The non-existence results assume nothing.  No `sorry`;
only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Set Topology Filter

namespace InscribedSquare.Turns

open Spiral
open Complex (I)

/-! ### Four points on a square around the origin -/

/-- The alternating sum `x₀ - x₁ + x₂ - x₃`. -/
def alt4 (x : Fin 4 → ℝ) : ℝ := x 0 - x 1 + x 2 - x 3

/-- `i^{-k}`. -/
noncomputable def rv : Fin 4 → ℂ := ![1, -I, -1, I]

theorem norm_rv (k : Fin 4) : ‖rv k‖ = 1 := by fin_cases k <;> simp [rv]

/-- The angle, in turns, between the ray to the `k`-th vertex and its direction for a centred square; `w` is the
centre in units of the half-diagonal `d`. -/
noncomputable def ang (w : ℂ) (k : Fin 4) : ℝ := (1 + rv k * w).arg / (2 * Real.pi)

theorem abs_arg_le {z : ℂ} (hz : 0 < z.re) : |z.arg| ≤ |z.im| / z.re := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  rw [abs_lt] at h
  have e : z.arg = Real.arctan (z.im / z.re) := by
    rw [← Complex.tan_arg, Real.arctan_tan h.1 h.2]
  calc |z.arg| = |Real.arctan (z.im / z.re)| := by rw [← e]
    _ ≤ |z.im / z.re| := Real.abs_arctan_le_abs
    _ = |z.im| / z.re := by rw [abs_div, abs_of_pos hz]

theorem re_pos {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) : 1 - r ≤ (1 + z).re ∧ 0 < (1 + z).re := by
  have := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  rw [Complex.add_re, Complex.one_re]
  constructor <;> linarith

theorem abs_arg_near {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) : |(1 + z).arg| ≤ r / (1 - r) := by
  obtain ⟨h1, h2⟩ := re_pos hz hr
  refine (abs_arg_le h2).trans ?_
  have h3 : |(1 + z).im| ≤ r := by
    rw [Complex.add_im, Complex.one_im, zero_add]; exact (Complex.abs_im_le_norm z).trans hz
  exact div_le_div₀ ((norm_nonneg z).trans hz) h3 (by linarith) h1

/-- The angles of a square around the origin nearly satisfy one linear relation:
`∑ (-1)^k arg (1 + i^{-k} w) = arg (1 - w²) - arg (1 + w²)`. -/
theorem abs_alt_ang {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) : |alt4 (ang w)| ≤ ‖w‖ ^ 2 / 2 := by
  have hπ := Real.pi_gt_three
  have hw0 := norm_nonneg w
  have hz : ∀ k, ‖rv k * w‖ ≤ 1 / 4 := fun k => by rw [norm_mul, norm_rv, one_mul]; exact hw
  have hsmall : ∀ k, |(1 + rv k * w).arg| ≤ 1 / 3 := fun k =>
    (abs_arg_near (hz k) (by norm_num)).trans (by norm_num)
  have hne : ∀ k, 1 + rv k * w ≠ 0 := fun k h => by
    have := (re_pos (hz k) (by norm_num)).2
    rw [h] at this; simp at this
  have hmul : ∀ k l, (1 + rv k * w).arg + (1 + rv l * w).arg = ((1 + rv k * w) * (1 + rv l * w)).arg := fun k l => by
    have h1 := abs_le.1 (hsmall k)
    have h2 := abs_le.1 (hsmall l)
    exact ((Complex.arg_mul_eq_add_arg_iff (hne k) (hne l)).2 ⟨by linarith, by linarith⟩).symm
  have e1 : (1 + rv 0 * w) * (1 + rv 2 * w) = 1 + -(w ^ 2) := by simp [rv]; ring
  have e2 : (1 + rv 1 * w) * (1 + rv 3 * w) = 1 + w ^ 2 := by
    simp [rv]; linear_combination (-w ^ 2) * Complex.I_sq
  have hq : ‖w‖ ^ 2 ≤ 1 / 16 := by nlinarith
  have b1 := abs_arg_near (z := -(w ^ 2)) (r := ‖w‖ ^ 2) (by rw [norm_neg, norm_pow]) (by linarith)
  have b2 := abs_arg_near (z := w ^ 2) (r := ‖w‖ ^ 2) (by rw [norm_pow]) (by linarith)
  have b3 : ‖w‖ ^ 2 / (1 - ‖w‖ ^ 2) ≤ 16 / 15 * ‖w‖ ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg ‖w‖]
  have e : alt4 (ang w) = ((1 + -(w ^ 2)).arg - (1 + w ^ 2).arg) / (2 * Real.pi) := by
    rw [← e1, ← e2, ← hmul, ← hmul]; unfold alt4 ang; ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_le_iff₀ (by positivity)]
  have := abs_sub (1 + -(w ^ 2)).arg (1 + w ^ 2).arg
  nlinarith [sq_nonneg ‖w‖]

/-! The square with given squared radii. -/

/-- Mean of the four squared radii. -/
noncomputable def mS (x : Fin 4 → ℝ) : ℝ := (x 0 + x 1 + x 2 + x 3) / 4
/-- `D w`, first coordinate. -/
noncomputable def mP (x : Fin 4 → ℝ) : ℝ := (x 0 - x 2) / 4
/-- `D w`, second coordinate. -/
noncomputable def mQ (x : Fin 4 → ℝ) : ℝ := (x 1 - x 3) / 4
/-- Squared half-diagonal of the square with squared radii `x`: the larger root of `D² - S D + |W|² = 0`. -/
noncomputable def mD (x : Fin 4 → ℝ) : ℝ := (mS x + √(mS x ^ 2 - 4 * (mP x ^ 2 + mQ x ^ 2))) / 2
/-- Centre divided by half-diagonal. -/
noncomputable def mw (x : Fin 4 → ℝ) : ℂ := ⟨mP x / mD x, mQ x / mD x⟩

/-- All `x k` are within the factor `1 ± η` of one positive number. -/
def Near (η : ℝ) (x : Fin 4 → ℝ) : Prop := ∃ X > 0, ∀ k, |x k - X| ≤ η * X

theorem near_facts {η : ℝ} (hη : η ≤ 1 / 10) {x : Fin 4 → ℝ} (h : Near η x) :
    0 < mD x ∧ 0 < mS x ^ 2 - 4 * (mP x ^ 2 + mQ x ^ 2) ∧ mD x ^ 2 - mS x * mD x + (mP x ^ 2 + mQ x ^ 2) = 0 ∧
      ‖mw x‖ ≤ 4 / 5 * η := by
  obtain ⟨X, hX, h⟩ := h
  have h0 := abs_le.1 (h 0); have h1 := abs_le.1 (h 1); have h2 := abs_le.1 (h 2); have h3 := abs_le.1 (h 3)
  have hη0 : 0 ≤ η := by
    by_contra hc
    nlinarith [abs_nonneg (x 0 - X), h 0, not_le.1 hc]
  have hηX : η * X ≤ X / 10 := by nlinarith
  have hS : 9 / 10 * X ≤ mS x := by unfold mS; linarith
  have hP : mP x ^ 2 ≤ (η * X / 2) ^ 2 := sq_le_sq' (by unfold mP; linarith) (by unfold mP; linarith)
  have hQ : mQ x ^ 2 ≤ (η * X / 2) ^ 2 := sq_le_sq' (by unfold mQ; linarith) (by unfold mQ; linarith)
  have hηX0 : 0 ≤ η * X := by positivity
  have hd : (22 / 25 * X) ^ 2 ≤ mS x ^ 2 - 4 * (mP x ^ 2 + mQ x ^ 2) := by nlinarith
  have hdpos : 0 < mS x ^ 2 - 4 * (mP x ^ 2 + mQ x ^ 2) := lt_of_lt_of_le (by positivity) hd
  have hr : 22 / 25 * X ≤ √(mS x ^ 2 - 4 * (mP x ^ 2 + mQ x ^ 2)) := Real.le_sqrt_of_sq_le hd
  have hD : 89 / 100 * X ≤ mD x := by unfold mD; linarith
  have hD0 : 0 < mD x := lt_of_lt_of_le (by positivity) hD
  refine ⟨hD0, hdpos, ?_, ?_⟩
  · have := Real.sq_sqrt hdpos.le
    unfold mD; linear_combination this / 4
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [mw]
    have e : mP x / mD x * (mP x / mD x) + mQ x / mD x * (mQ x / mD x) = (mP x ^ 2 + mQ x ^ 2) / mD x ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : (89 / 100 * X) ^ 2 ≤ mD x ^ 2 := pow_le_pow_left₀ (by positivity) hD 2
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg η)]

/-- If the alternating sum vanishes, the square with centre `w d` and half-diagonal `d`, `|d|² = D`, has the given
squared radii. -/
theorem radii {η : ℝ} (hη : η ≤ 1 / 10) {x : Fin 4 → ℝ} (h : Near η x) (h0 : alt4 x = 0) (k : Fin 4) :
    x k = mD x * ‖1 + rv k * mw x‖ ^ 2 := by
  obtain ⟨hD, -, he, -⟩ := near_facts hη h
  have hP : mD x * (mP x / mD x) = mP x := by field_simp
  have hQ : mD x * (mQ x / mD x) = mQ x := by field_simp
  have hS : mD x * (1 + ((mP x / mD x) ^ 2 + (mQ x / mD x) ^ 2)) = mS x := by
    field_simp; linarith
  have e : mD x * ‖1 + rv k * mw x‖ ^ 2 =
      mD x * (1 + ((mP x / mD x) ^ 2 + (mQ x / mD x) ^ 2)) +
        2 * (![mD x * (mP x / mD x), mD x * (mQ x / mD x), -(mD x * (mP x / mD x)), -(mD x * (mQ x / mD x))] k) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases k <;> simp [rv, mw] <;> ring
  rw [e, hS, hP, hQ]
  unfold alt4 at h0
  fin_cases k <;> simp [mS, mP, mQ] <;> linarith

theorem continuousOn_ang {η : ℝ} (hη : η ≤ 1 / 10) (k : Fin 4) :
    ContinuousOn (fun x : Fin 4 → ℝ => ang (mw x) k) {x | Near η x} := by
  have hS : Continuous mS := by unfold mS; fun_prop
  have hP : Continuous mP := by unfold mP; fun_prop
  have hQ : Continuous mQ := by unfold mQ; fun_prop
  have hD : Continuous mD := by unfold mD; fun_prop
  intro x hx
  obtain ⟨hD0, -, -, hw⟩ := near_facts hη hx
  have hη0 : ‖rv k * mw x‖ ≤ 1 / 4 := by rw [norm_mul, norm_rv, one_mul]; linarith
  have h1 : ContinuousAt mw x := by
    have : ContinuousAt (fun x => (mP x / mD x, mQ x / mD x)) x :=
      (hP.continuousAt.div hD.continuousAt hD0.ne').prodMk (hQ.continuousAt.div hD.continuousAt hD0.ne')
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp this
  have h2 : ContinuousAt (fun x => 1 + rv k * mw x) x := continuousAt_const.add (continuousAt_const.mul h1)
  have h3 : ContinuousAt Complex.arg (1 + rv k * mw x) :=
    Complex.continuousAt_arg (Or.inl (re_pos hη0 (by norm_num)).2)
  exact ((ContinuousAt.comp (f := fun x => 1 + rv k * mw x) h3 h2).div_const _).continuousWithinAt

/-! ### Many-turn squares -/

/-- The point at time `t` of the arm `t ↦ ρ(t) e^{2πit}`; time is counted in turns. -/
noncomputable def arm (ρ : ℝ → ℝ) (t : ℝ) : Plane := polar (ρ t) (2 * Real.pi * t)

/-- The exponents `e_k = k/4 + n_k`. -/
noncomputable def turn (n : Fin 4 → ℤ) (k : Fin 4) : ℝ := ((k : ℕ) : ℝ) / 4 + n k

theorem exp_turn (n : Fin 4 → ℤ) (k : Fin 4) : Complex.exp ((2 * Real.pi * turn n k : ℝ) * I) = I ^ (k : ℕ) := by
  have : ((2 * Real.pi * turn n k : ℝ) : ℂ) * I = ((k : ℕ) : ℂ) * (Real.pi / 2 * I) + (n k : ℂ) * (2 * Real.pi * I) := by
    unfold turn; push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_natCast_mul,
    Complex.exp_pi_div_two_mul_I]

theorem arm_eq {ρ : ℝ → ℝ} {n : Fin 4 → ℤ} {j D : ℝ} {w : ℂ} (hD : 0 ≤ D) (k : Fin 4)
    (hr : 0 ≤ ρ (j + turn n k + ang w k)) (h : ρ (j + turn n k + ang w k) ^ 2 = D * ‖1 + rv k * w‖ ^ 2) :
    arm ρ (j + turn n k + ang w k) = (((√D : ℂ) * Complex.exp ((2 * Real.pi * j : ℝ) * I) * (I ^ (k : ℕ) + w)).re,
      ((√D : ℂ) * Complex.exp ((2 * Real.pi * j : ℝ) * I) * (I ^ (k : ℕ) + w)).im) := by
  have hr' : ρ (j + turn n k + ang w k) = √D * ‖1 + rv k * w‖ := by
    have : ρ (j + turn n k + ang w k) ^ 2 = (√D * ‖1 + rv k * w‖) ^ 2 := by
      rw [h, mul_pow, Real.sq_sqrt hD]
    exact (pow_left_inj₀ hr (by positivity) two_ne_zero).1 this
  have hI : I ^ (k : ℕ) * (1 + rv k * w) = I ^ (k : ℕ) + w := by
    fin_cases k <;> simp [rv, mul_add, ← mul_assoc]
  have hexp : ((2 * Real.pi * (j + turn n k + ang w k) : ℝ) : ℂ) * I =
      (2 * Real.pi * j : ℝ) * I + (2 * Real.pi * turn n k : ℝ) * I + ((1 + rv k * w).arg : ℝ) * I := by
    have : 2 * Real.pi * ang w k = (1 + rv k * w).arg := by
      unfold ang; field_simp
    rw [← this]; push_cast; ring
  have key : ((ρ (j + turn n k + ang w k) : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * (j + turn n k + ang w k) : ℝ) * I) =
      (√D : ℂ) * Complex.exp ((2 * Real.pi * j : ℝ) * I) * (I ^ (k : ℕ) + w) := by
    rw [hexp, Complex.exp_add, Complex.exp_add, exp_turn, hr', ← hI]
    have := Complex.norm_mul_exp_arg_mul_I (1 + rv k * w)
    push_cast at this ⊢
    linear_combination ((√D : ℂ) * Complex.exp (2 * Real.pi * j * I) * I ^ (k : ℕ)) * this
  unfold arm
  rw [polar_eq, key]

/-- Four points of an arm whose squared radii have alternating sum `0` and whose angles are those of the square with
these radii are the vertices of a square. -/
theorem square_of_angles {ρ : ℝ → ℝ} {n : Fin 4 → ℤ} {j η : ℝ} (hη : η ≤ 1 / 10) {β x : Fin 4 → ℝ} (hx : Near η x)
    (h0 : alt4 x = 0) (hβ : ∀ k, β k = ang (mw x) k) (hpos : ∀ k, 0 ≤ ρ (j + turn n k + β k))
    (hρ : ∀ k, x k = ρ (j + turn n k + β k) ^ 2) :
    IsSquare4 (arm ρ (j + turn n 0 + β 0)) (arm ρ (j + turn n 1 + β 1)) (arm ρ (j + turn n 2 + β 2))
      (arm ρ (j + turn n 3 + β 3)) := by
  have hD := (near_facts hη hx).1
  have key : ∀ k, arm ρ (j + turn n k + β k) =
      (((√(mD x) : ℂ) * Complex.exp ((2 * Real.pi * j : ℝ) * I) * (I ^ (k : ℕ) + mw x)).re,
        ((√(mD x) : ℂ) * Complex.exp ((2 * Real.pi * j : ℝ) * I) * (I ^ (k : ℕ) + mw x)).im) := fun k => by
    rw [hβ k]
    refine arm_eq hD.le k (by rw [← hβ k]; exact hpos k) ?_
    rw [← hβ k, ← hρ k]; exact radii hη hx h0 k
  rw [key 0, key 1, key 2, key 3]
  have hI := Complex.I_sq
  refine square_of_complex (w := (√(mD x) : ℂ) * Complex.exp ((2 * Real.pi * j : ℝ) * I) * (I - 1)) ?_ ?_ ?_ ?_
  · refine mul_ne_zero (mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 hD).ne') (Complex.exp_ne_zero _)) fun h => ?_
    have := congrArg Complex.re h
    simp at this
  · simp; ring
  · simp only [Fin.val_zero, Fin.val_two, pow_zero]; ring
  · have : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.val_zero, this, pow_zero]
    linear_combination ((√(mD x) : ℂ) * Complex.exp ((2 * Real.pi * j : ℝ) * I) * (I - 1)) * hI

/-- The core of the many-turn lemma, with a sign `ε`. -/
theorem many_turn_core (hB : BrouwerBox 5) {ρ : ℝ → ℝ} {n : Fin 4 → ℤ} {j₀ j₁ η L ε : ℝ} (hj : j₀ ≤ j₁)
    (hη0 : 0 < η) (hη : η ≤ 1 / 10) (hL : 0 ≤ L) (hε : |ε| = 1)
    (hc : ∀ k, ContinuousOn ρ (Icc (j₀ + turn n k - η / 6) (j₁ + turn n k + η / 6)))
    (hpos : ∀ k, ∀ t ∈ Icc (j₀ + turn n k - η / 6) (j₁ + turn n k + η / 6), 0 < ρ t)
    (hF : ∀ j ∈ Icc j₀ j₁, ∃ X, ∀ k, ∀ t ∈ Icc (j + turn n k - η / 6) (j + turn n k + η / 6),
      |ρ t ^ 2 - X| ≤ η * X)
    (h0 : ∀ β : Fin 4 → ℝ, (∀ k, |β k| ≤ η / 6) →
      ε * alt4 (fun k => ρ (j₀ + turn n k + β k) ^ 2 + L * β k) ≤ -(L * η ^ 2 / 2))
    (h1 : ∀ β : Fin 4 → ℝ, (∀ k, |β k| ≤ η / 6) →
      L * η ^ 2 / 2 ≤ ε * alt4 (fun k => ρ (j₁ + turn n k + β k) ^ 2 + L * β k)) :
    ∃ j ∈ Icc j₀ j₁, ∃ β : Fin 4 → ℝ, (∀ k, |β k| ≤ η / 6) ∧ |alt4 β| ≤ η ^ 2 / 2 ∧
      IsSquare4 (arm ρ (j + turn n 0 + β 0)) (arm ρ (j + turn n 1 + β 1)) (arm ρ (j + turn n 2 + β 2))
        (arm ρ (j + turn n 3 + β 3)) := by
  have hπ := Real.pi_gt_d2
  let bb : (Fin 5 → ℝ) → Fin 4 → ℝ := fun s k => -(η / 6) + η / 3 * s k.castSucc
  let jj : (Fin 5 → ℝ) → ℝ := fun s => j₀ + (j₁ - j₀) * s (Fin.last 4)
  let xx : (Fin 5 → ℝ) → Fin 4 → ℝ := fun s k => ρ (jj s + turn n k + bb s k) ^ 2
  have hbb : ∀ s ∈ Icc (0 : Fin 5 → ℝ) 1, ∀ k, |bb s k| ≤ η / 6 := fun s hs k => by
    have a0 : 0 ≤ s k.castSucc := hs.1 _
    have a1 : s k.castSucc ≤ 1 := hs.2 _
    exact abs_le.2 ⟨by simp only [bb]; nlinarith, by simp only [bb]; nlinarith⟩
  have hjj : ∀ s ∈ Icc (0 : Fin 5 → ℝ) 1, jj s ∈ Icc j₀ j₁ := fun s hs => by
    have a0 : 0 ≤ s (Fin.last 4) := hs.1 _
    have a1 : s (Fin.last 4) ≤ 1 := hs.2 _
    exact ⟨by simp only [jj]; nlinarith, by simp only [jj]; nlinarith⟩
  have hmem : ∀ s ∈ Icc (0 : Fin 5 → ℝ) 1, ∀ k, jj s + turn n k + bb s k ∈
      Icc (j₀ + turn n k - η / 6) (j₁ + turn n k + η / 6) := fun s hs k => by
    have a := abs_le.1 (hbb s hs k); have b := hjj s hs
    exact ⟨by linarith [b.1], by linarith [b.2]⟩
  have hnear : ∀ s ∈ Icc (0 : Fin 5 → ℝ) 1, Near η (xx s) := fun s hs => by
    obtain ⟨X, hX⟩ := hF _ (hjj s hs)
    have hX' : ∀ k, |xx s k - X| ≤ η * X := fun k => by
      have a := abs_le.1 (hbb s hs k)
      exact hX k _ ⟨by linarith, by linarith⟩
    refine ⟨X, ?_, hX'⟩
    have := abs_le.1 (hX' 0)
    have p : 0 < xx s 0 := pow_pos (hpos 0 _ (hmem s hs 0)) 2
    nlinarith
  have hang : ∀ s ∈ Icc (0 : Fin 5 → ℝ) 1, (∀ k, |ang (mw (xx s)) k| ≤ η / 6) ∧
      |alt4 (ang (mw (xx s)))| ≤ η ^ 2 / 2 := fun s hs => by
    obtain ⟨-, -, -, hw⟩ := near_facts hη (hnear s hs)
    constructor
    · intro k
      have b := abs_arg_near (z := rv k * mw (xx s)) (r := 4 / 5 * η) (by rw [norm_mul, norm_rv, one_mul]; exact hw) (by linarith)
      have b' : 4 / 5 * η / (1 - 4 / 5 * η) ≤ 22 / 25 * η := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      unfold ang
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_le_iff₀ (by positivity)]
      nlinarith
    · refine (abs_alt_ang (by linarith)).trans ?_
      nlinarith [norm_nonneg (mw (xx s))]
  let G : (Fin 5 → ℝ) → ℝ := fun s =>
    ε * (alt4 (fun k => xx s k + L * bb s k) - L * alt4 (ang (mw (xx s))))
  let F : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun s =>
    Fin.lastCases (motive := fun _ => ℝ) (G s) (fun k => bb s k - ang (mw (xx s)) k)
  have cbb : ∀ k, Continuous fun s => bb s k := fun k => by simp only [bb]; fun_prop
  have cxx : ∀ k, ContinuousOn (fun s => xx s k) (Icc 0 1) := fun k => by
    refine ((hc k).comp (f := fun s => jj s + turn n k + bb s k) ?_ fun s hs => hmem s hs k).pow 2
    simp only [bb, jj]; fun_prop
  have cang : ∀ k, ContinuousOn (fun s => ang (mw (xx s)) k) (Icc 0 1) := fun k =>
    (continuousOn_ang hη k).comp (f := xx) (continuousOn_pi.2 cxx) hnear
  have cG : ContinuousOn G (Icc 0 1) := by
    have d : ∀ k, ContinuousOn (fun s => xx s k + L * bb s k) (Icc 0 1) := fun k =>
      (cxx k).add (continuous_const.mul (cbb k)).continuousOn
    exact continuousOn_const.mul (((((d 0).sub (d 1)).add (d 2)).sub (d 3)).sub
      (continuousOn_const.mul ((((cang 0).sub (cang 1)).add (cang 2)).sub (cang 3))))
  have hLa : ∀ s ∈ Icc (0 : Fin 5 → ℝ) 1, |ε * (L * alt4 (ang (mw (xx s))))| ≤ L * η ^ 2 / 2 := fun s hs => by
    rw [abs_mul, hε, one_mul, abs_mul, abs_of_nonneg hL]
    have := mul_le_mul_of_nonneg_left (hang s hs).2 hL
    linarith
  obtain ⟨s, hs, hz⟩ := Strip.poincare_miranda hB (F := F) (continuousOn_pi.2 fun i => by
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa only [F, Fin.lastCases_last] using cG
      · simp only [F, Fin.lastCases_castSucc]
        exact (cbb k).continuousOn.sub (cang k))
    (fun s hs i => by
      refine Fin.lastCases (fun hi => ?_) (fun k hi => ?_) i
      · simp only [F, Fin.lastCases_last, G]
        have e : jj s = j₀ := by simp only [jj, hi]; ring
        have a := h0 (bb s) (hbb s hs)
        have b := abs_le.1 (hLa s hs)
        simp only [xx, e] at b ⊢
        linarith
      · simp only [F, Fin.lastCases_castSucc]
        have a := abs_le.1 ((hang s hs).1 k)
        have e : bb s k = -(η / 6) := by simp only [bb, hi]; ring
        linarith)
    (fun s hs i => by
      refine Fin.lastCases (fun hi => ?_) (fun k hi => ?_) i
      · simp only [F, Fin.lastCases_last, G]
        have e : jj s = j₁ := by simp only [jj, hi]; ring
        have a := h1 (bb s) (hbb s hs)
        have b := abs_le.1 (hLa s hs)
        simp only [xx, e] at b ⊢
        linarith
      · simp only [F, Fin.lastCases_castSucc]
        have a := abs_le.1 ((hang s hs).1 k)
        have e : bb s k = η / 6 := by simp only [bb, hi]; ring
        linarith)
  have z1 : ∀ k, bb s k = ang (mw (xx s)) k := fun k => by
    have := congrFun hz k.castSucc
    simp only [F, Fin.lastCases_castSucc, Pi.zero_apply] at this
    linarith
  have z2 : alt4 (xx s) = 0 := by
    have := congrFun hz (Fin.last 4)
    simp only [F, Fin.lastCases_last, Pi.zero_apply, G] at this
    have hε' : ε ≠ 0 := fun h => by rw [h] at hε; simp at hε
    have := (mul_eq_zero.1 this).resolve_left hε'
    unfold alt4 at this ⊢
    rw [← z1, ← z1, ← z1, ← z1] at this
    linarith
  have z3 : bb s = ang (mw (xx s)) := funext z1
  refine ⟨jj s, hjj s hs, bb s, hbb s hs, by rw [z3]; exact (hang s hs).2, ?_⟩
  exact square_of_angles hη (hnear s hs) z2 z1 (fun k => (hpos k _ (hmem s hs k)).le) fun k => rfl

/-- **Many-turn squares** (Lemma `lem:multiturn`).  Let `ρ` be continuous and positive on the intervals
`[j₀ - b, j₁ + b] + e_k`, `e_k = k/4 + n_k`, `b = η/6`, `η ≤ 1/10`, and suppose that for each `j ∈ [j₀, j₁]` the values
of `F = ρ²` on the four intervals `[j - b, j + b] + e_k` are within the factor `1 ± η` of one number.  If the
alternating sum of `F(j + e_k + β_k) + L β_k` is at most `-L η²/2` for `j = j₀` and at least `L η²/2` for `j = j₁`, for all
`|β_k| ≤ b`, or conversely, then the arm `ρ(t) e^{2πit}` contains the vertices of a square, at times `j + e_k + β_k`. -/
theorem many_turn_square (hB : BrouwerBox 5) {ρ : ℝ → ℝ} {n : Fin 4 → ℤ} {j₀ j₁ η L : ℝ} (hj : j₀ ≤ j₁)
    (hη0 : 0 < η) (hη : η ≤ 1 / 10) (hL : 0 ≤ L)
    (hc : ∀ k, ContinuousOn ρ (Icc (j₀ + turn n k - η / 6) (j₁ + turn n k + η / 6)))
    (hpos : ∀ k, ∀ t ∈ Icc (j₀ + turn n k - η / 6) (j₁ + turn n k + η / 6), 0 < ρ t)
    (hF : ∀ j ∈ Icc j₀ j₁, ∃ X, ∀ k, ∀ t ∈ Icc (j + turn n k - η / 6) (j + turn n k + η / 6),
      |ρ t ^ 2 - X| ≤ η * X)
    (hτ : ((∀ β : Fin 4 → ℝ, (∀ k, |β k| ≤ η / 6) →
          alt4 (fun k => ρ (j₀ + turn n k + β k) ^ 2 + L * β k) ≤ -(L * η ^ 2 / 2)) ∧
        ∀ β : Fin 4 → ℝ, (∀ k, |β k| ≤ η / 6) →
          L * η ^ 2 / 2 ≤ alt4 (fun k => ρ (j₁ + turn n k + β k) ^ 2 + L * β k)) ∨
      ((∀ β : Fin 4 → ℝ, (∀ k, |β k| ≤ η / 6) →
          L * η ^ 2 / 2 ≤ alt4 (fun k => ρ (j₀ + turn n k + β k) ^ 2 + L * β k)) ∧
        ∀ β : Fin 4 → ℝ, (∀ k, |β k| ≤ η / 6) →
          alt4 (fun k => ρ (j₁ + turn n k + β k) ^ 2 + L * β k) ≤ -(L * η ^ 2 / 2))) :
    ∃ j ∈ Icc j₀ j₁, ∃ β : Fin 4 → ℝ, (∀ k, |β k| ≤ η / 6) ∧ |alt4 β| ≤ η ^ 2 / 2 ∧
      IsSquare4 (arm ρ (j + turn n 0 + β 0)) (arm ρ (j + turn n 1 + β 1)) (arm ρ (j + turn n 2 + β 2))
        (arm ρ (j + turn n 3 + β 3)) := by
  rcases hτ with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact many_turn_core hB hj hη0 hη hL (ε := 1) (by simp) hc hpos hF (fun β hβ => by linarith [h0 β hβ])
      fun β hβ => by linarith [h1 β hβ]
  · exact many_turn_core hB hj hη0 hη hL (ε := -1) (by simp) hc hpos hF (fun β hβ => by linarith [h0 β hβ])
      fun β hβ => by linarith [h1 β hβ]

/-! ### Constant speed: existence -/

/-- `q(M₁, M₂) = 2 M₁ M₂ + (M₁ + M₂)/2 + 3/8`. -/
noncomputable def qq (M₁ M₂ : ℕ) : ℝ := 2 * M₁ * M₂ + (M₁ + M₂) / 2 + 3 / 8

/-- **Squares on a constant-speed arm.**  Let `ρ(t) = R - p t` on `[0, N]`, `w = p N ≤ R/20`, and let `M₁, M₂ ≥ 1` be
integers such that `j* = R/p - q(M₁, M₂)` lies in `[M₁, N - M₂ - 1]`, at distance at least `7 N w / R` from both ends.
Then the arm contains the vertices of a square. -/
theorem constant_speed_square (hB : BrouwerBox 5) {R p N : ℝ} {M₁ M₂ : ℕ} (hp : 0 < p) (hN : 0 < N)
    (hw : p * N ≤ R / 20) (h1 : 1 ≤ M₁) (h2 : 1 ≤ M₂) (hl : M₁ + 7 * (N * (p * N) / R) ≤ R / p - qq M₁ M₂)
    (hr : R / p - qq M₁ M₂ ≤ N - M₂ - 1 - 7 * (N * (p * N) / R)) :
    ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc 0 N) ∧
      IsSquare4 (arm (fun t => R - p * t) (t 0)) (arm (fun t => R - p * t) (t 1)) (arm (fun t => R - p * t) (t 2))
        (arm (fun t => R - p * t) (t 3)) := by
  have hw0 : 0 < p * N := mul_pos hp hN
  have hR : 0 < R := by linarith
  have h1' : (1:ℝ) ≤ M₁ := by exact_mod_cast h1
  have h2' : (1:ℝ) ≤ M₂ := by exact_mod_cast h2
  obtain ⟨η, hη⟩ : ∃ η, η = 2 * (p * N) / R := ⟨_, rfl⟩
  have eη : η * R = 2 * (p * N) := by rw [hη]; field_simp
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 / 10 := by rw [hη, div_le_iff₀ hR]; linarith
  obtain ⟨c, hc⟩ : ∃ c, c = N * (p * N) / R := ⟨_, rfl⟩
  have ec : c = N * η / 2 := by rw [hc, hη]; ring
  have hc0 : 0 < c := by rw [ec]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = R / p := ⟨_, rfl⟩
  have eA : p * A = R := by rw [hA]; field_simp
  rw [← hc, ← hA] at hl hr
  let n : Fin 4 → ℤ := ![0, -M₁, M₂ - M₁, M₂]
  have n0 : turn n 0 = 0 := by simp [turn, n]
  have n1 : turn n 1 = 1 / 4 - M₁ := by simp [turn, n]; ring
  have n2 : turn n 2 = 1 / 2 + M₂ - M₁ := by simp [turn, n]; ring
  have n3 : turn n 3 = 3 / 4 + M₂ := by
    simp [turn, n]
  have hturn : ∀ k, 1 / 4 - M₁ ≤ turn n k ∧ turn n k ≤ 3 / 4 + M₂ := fun k => by
    fin_cases k
    · exact ⟨by change _ ≤ turn n 0; linarith, by change turn n 0 ≤ _; linarith⟩
    · exact ⟨by change _ ≤ turn n 1; linarith, by change turn n 1 ≤ _; linarith⟩
    · exact ⟨by change _ ≤ turn n 2; linarith, by change turn n 2 ≤ _; linarith⟩
    · exact ⟨by change _ ≤ turn n 3; linarith, by change turn n 3 ≤ _; linarith⟩
  have hrange : ∀ k, ∀ t ∈ Icc ((M₁:ℝ) + turn n k - η / 6) (N - M₂ - 1 + turn n k + η / 6), t ∈ Icc 0 N :=
    fun k t ht => by
      have := hturn k
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hrad : ∀ t ∈ Icc 0 N, R - p * N ≤ R - p * t ∧ R - p * t ≤ R := fun t ht =>
    ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  -- the alternating sum
  have halt : ∀ j ∈ Icc (M₁:ℝ) (N - M₂ - 1), ∀ β : Fin 4 → ℝ, (∀ k, |β k| ≤ η / 6) →
      |alt4 (fun k => (R - p * (j + turn n k + β k)) ^ 2 + 2 * p * R * β k) - p ^ 2 * (A - qq M₁ M₂ - j)| ≤
        p ^ 2 * (8 / 3 * c) := fun j hj β hβ => by
    let D : Fin 4 → ℝ := fun k => (j + turn n k + β k) ^ 2 - (j + turn n k) ^ 2
    have hD : ∀ k, |D k| ≤ 2 / 3 * c := fun k => by
      have b := abs_le.1 (hβ k)
      have a1 := hrange k (j + turn n k + β k) ⟨by linarith [hj.1], by linarith [hj.2]⟩
      have a2 := hrange k (j + turn n k) ⟨by linarith [hj.1], by linarith [hj.2]⟩
      have e : D k = β k * ((j + turn n k + β k) + (j + turn n k)) := by simp only [D]; ring
      rw [e, abs_mul, ec, abs_of_nonneg (add_nonneg a1.1 a2.1)]
      have := mul_le_mul (hβ k) (add_le_add a1.2 a2.2) (add_nonneg a1.1 a2.1) (by positivity)
      linarith
    have e : alt4 (fun k => (R - p * (j + turn n k + β k)) ^ 2 + 2 * p * R * β k) - p ^ 2 * (A - qq M₁ M₂ - j) =
        p ^ 2 * alt4 D := by
      unfold alt4 qq
      simp only [D, n0, n1, n2, n3, ← eA]
      ring
    have d0 := abs_le.1 (hD 0); have d1 := abs_le.1 (hD 1); have d2 := abs_le.1 (hD 2); have d3 := abs_le.1 (hD 3)
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < p ^ 2)]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by positivity) <;> unfold alt4 <;> linarith
  have eL : 2 * p * R * η ^ 2 / 2 = p ^ 2 * (4 * c) := by
    rw [ec]; linear_combination p * η * eη
  have hj : (M₁:ℝ) ≤ N - M₂ - 1 := by linarith
  have hp2 : 0 < p ^ 2 := by positivity
  obtain ⟨j, hj', β, hβ, -, hsq⟩ := many_turn_square hB (ρ := fun t => R - p * t) (n := n) (L := 2 * p * R) hj hη0 hη1
    (by positivity) (fun k => by fun_prop)
    (fun k t ht => by have := (hrad t (hrange k t ht)).1; linarith)
    (fun j hj => ⟨R ^ 2, fun k t ht => by
      have := hrad t (hrange k t ⟨by linarith [ht.1, hj.1], by linarith [ht.2, hj.2]⟩)
      rw [abs_le]
      constructor <;> nlinarith⟩)
    (Or.inr ⟨fun β hβ => by
      have a := abs_le.1 (halt _ ⟨le_rfl, hj⟩ β hβ)
      have b := mul_le_mul_of_nonneg_left (show 20 / 3 * c ≤ A - qq M₁ M₂ - M₁ by linarith) hp2.le
      rw [eL]
      linarith [a.1], fun β hβ => by
      have a := abs_le.1 (halt _ ⟨hj, le_rfl⟩ β hβ)
      have b := mul_le_mul_of_nonneg_left (show 20 / 3 * c ≤ -(A - qq M₁ M₂ - (N - M₂ - 1)) by linarith) hp2.le
      rw [eL]
      linarith [a.2]⟩)
  exact ⟨fun k => j + turn n k + β k, fun k => by
    have b := abs_le.1 (hβ k)
    exact hrange k _ ⟨by linarith [hj'.1], by linarith [hj'.2]⟩, hsq⟩

/-- The arithmetic behind the threshold: the numbers `q(M₁, M₂)` with `M₁ + M₂ = u` fixed are spaced by `O(√u)` near
`u²/2`. -/
theorem exists_turns {A N c δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ δ / 8 * N)
    (hN : 4000 / δ ^ 2 ≤ N) (hAN : 1000 * N ≤ A) (hA : 2 * A ≤ ((1 - δ) * N) ^ 2) :
    ∃ M₁ M₂ : ℕ, 1 ≤ M₁ ∧ 1 ≤ M₂ ∧ M₁ + c ≤ A - qq M₁ M₂ ∧ A - qq M₁ M₂ ≤ N - M₂ - 1 - c := by
  have hN1 : 4000 ≤ δ ^ 2 * N := by rwa [div_le_iff₀ (by positivity), mul_comm] at hN
  have hN0 : 4000 ≤ N := by nlinarith [mul_nonneg hδ.le hδ.le]
  have hN2 : 4000 ≤ δ * N := by nlinarith [mul_nonneg hδ.le (show 0 ≤ N by linarith)]
  -- the sum u
  obtain ⟨u, hu⟩ : ∃ u, u = ⌈√(2 * A)⌉₊ := ⟨_, rfl⟩
  have s0 := Real.sqrt_nonneg (2 * A)
  have s1 : √(2 * A) ^ 2 = 2 * A := Real.sq_sqrt (by linarith)
  have u1 : √(2 * A) ≤ u := hu ▸ Nat.le_ceil _
  have u2 : (u:ℝ) < √(2 * A) + 1 := hu ▸ Nat.ceil_lt_add_one s0
  have u3 : √(2 * A) ≤ (1 - δ) * N := Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) (by linarith), hA⟩
  have u4 : 2 * A ≤ (u:ℝ) ^ 2 := by nlinarith
  have u5 : (u:ℝ) ^ 2 ≤ 2 * A + 2 * u + 1 := by nlinarith
  have u6 : (100:ℝ) ≤ u := by nlinarith
  obtain ⟨h, r, hr, hhr⟩ : ∃ h r : ℕ, r ≤ 1 ∧ u = 2 * h + r := ⟨u / 2, u % 2, by omega, by omega⟩
  have hhr' : (u:ℝ) = 2 * h + r := by exact_mod_cast hhr
  have hr' : (r:ℝ) ≤ 1 := by exact_mod_cast hr
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  -- the difference v = 2 i + r
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (u:ℝ) ^ 2 / 2 + u + 3 / 8 + c - A := ⟨_, rfl⟩
  let P : ℕ → Prop := fun i => Δ ≤ (2 * (i:ℝ) + r) ^ 2 / 2 + (2 * (i:ℝ) + r) / 2
  have hP : ∃ i, P i := by
    obtain ⟨i, hi⟩ := exists_nat_ge (|Δ|)
    refine ⟨i, ?_⟩
    have : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have := le_abs_self Δ
    change Δ ≤ _
    nlinarith
  classical
  obtain ⟨i, hi, hmin⟩ : ∃ i, P (i + 1) ∧ ¬ P i := by
    have h0 : Nat.find hP ≠ 0 := fun h0 => by
      have := Nat.find_spec hP
      rw [h0] at this
      change Δ ≤ _ at this
      push_cast at this
      nlinarith
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact ⟨i, by have := Nat.find_spec hP; rwa [hi] at this, Nat.find_min hP (by omega)⟩
  change Δ ≤ _ at hi
  replace hmin := not_le.1 hmin
  push_cast at hi
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 2 * i + r := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by linarith
  rw [← hv] at hmin
  have hi' : Δ ≤ (v + 2) ^ 2 / 2 + (v + 2) / 2 := by rw [hv]; linarith
  have huN : (u:ℝ) ≤ N - δ * N + 1 := by linarith
  have hcN : c ≤ N / 8 := by nlinarith
  have hΔ2 : Δ ≤ 2 * u + 7 / 8 + c := by linarith
  have v1 : v ^ 2 < 6 * N := by linarith
  have v2 : v ≤ δ / 16 * N := by
    by_contra hcon
    have h1 : (δ / 16 * N) ^ 2 < v ^ 2 := pow_lt_pow_left₀ (not_le.1 hcon) (by positivity) two_ne_zero
    have h2 := mul_le_mul_of_nonneg_right hN1 (show 0 ≤ N by linarith)
    have h3 : (δ / 16 * N) ^ 2 = δ ^ 2 * N * N / 256 := by ring
    linarith
  have v3 : v + 4 ≤ u := by
    by_contra hcon
    have h1 : (u:ℝ) / 2 ≤ v := by linarith [not_le.1 hcon]
    have h2 : ((u:ℝ) / 2) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : ((u:ℝ) / 2) ^ 2 = (u:ℝ) ^ 2 / 4 := by ring
    linarith
  have hih : i + 2 ≤ h := by
    have : (i:ℝ) + 2 ≤ h := by linarith
    exact_mod_cast this
  have eM : ((h - (i + 1) : ℕ) : ℝ) = (u - (v + 2)) / 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [hhr', hv]; ring
  have eM' : ((h + r + (i + 1) : ℕ) : ℝ) = (u + (v + 2)) / 2 := by
    push_cast; rw [hhr', hv]; ring
  refine ⟨h - (i + 1), h + r + (i + 1), by omega, by omega, ?_, ?_⟩
  · unfold qq; rw [eM, eM']; linarith
  · unfold qq; rw [eM, eM']; linarith

/-- **Constant speed, part (1)** of Theorem `thm:phase`, with an explicit constant: if `0 < ε ≤ 1`, `w = p N ≤ ε² R/72000`
and `w N ≥ (2 + ε) R`, then the arm `ρ(t) = R - p t`, `0 ≤ t ≤ N`, contains the vertices of a square. -/
theorem phase_square (hB : BrouwerBox 5) {ε R p N : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hp : 0 < p) (hN : 0 < N)
    (hw : p * N ≤ ε ^ 2 / 72000 * R) (hK : (2 + ε) * R ≤ p * N * N) :
    ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc 0 N) ∧
      IsSquare4 (arm (fun t => R - p * t) (t 0)) (arm (fun t => R - p * t) (t 1)) (arm (fun t => R - p * t) (t 2))
        (arm (fun t => R - p * t) (t 3)) := by
  have hw0 : 0 < p * N := mul_pos hp hN
  have hR : 0 < R := by
    by_contra hc
    nlinarith [mul_nonneg (sq_nonneg ε) (neg_nonneg.2 (not_lt.1 hc))]
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have h1 : p * N ≤ R / 72000 := by nlinarith
  obtain ⟨A, hA⟩ : ∃ A, A = R / p := ⟨_, rfl⟩
  have eA : R = p * A := by rw [hA]; field_simp
  have hA0 : 0 < A := by rw [hA]; positivity
  have a1 : N ≤ ε ^ 2 / 72000 * A := by
    refine le_of_mul_le_mul_left ?_ hp
    rw [eA] at hw; linarith
  have a2 : (2 + ε) * A ≤ N ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hp
    rw [eA] at hK; linarith
  obtain ⟨c, hc⟩ : ∃ c, c = 7 * (N * (p * N) / R) := ⟨_, rfl⟩
  have ec : c * A = 7 * N ^ 2 := by
    rw [hc, eA]; field_simp
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have c1 : c ≤ ε / 6 / 8 * N := by
    refine le_of_mul_le_mul_right ?_ hA0
    rw [ec]
    nlinarith [mul_le_mul_of_nonneg_left a1 hN.le, mul_pos hN hA0, mul_pos (mul_pos hN hA0) hε]
  have hN1 : 144000 ≤ ε ^ 2 * N := by
    have h2 : N * (72000 * (2 + ε)) ≤ N * (ε ^ 2 * N) := by nlinarith
    have := le_of_mul_le_mul_left h2 hN
    linarith
  obtain ⟨M₁, M₂, m1, m2, hl, hr⟩ := exists_turns (A := A) (N := N) (c := c) (δ := ε / 6) (by positivity) (by linarith)
    hc0 c1 (by rw [div_le_iff₀ (by positivity)]; nlinarith) (by nlinarith) (by nlinarith [mul_pos hε (pow_pos hN 2)])
  exact constant_speed_square hB hp hN (by linarith) m1 m2 (by rw [← hc, ← hA]; exact hl) (by rw [← hc, ← hA]; exact hr)

/-- **Constant speed, part (1)**, in the form of Theorem `thm:phase`. -/
theorem phase_square' (hB : BrouwerBox 5) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ R p N : ℝ, 0 < p → 0 < N → p * N ≤ η * R →
    (2 + ε) * R ≤ p * N * N → ∃ t : Fin 4 → ℝ, (∀ k, t k ∈ Icc 0 N) ∧
      IsSquare4 (arm (fun t => R - p * t) (t 0)) (arm (fun t => R - p * t) (t 1)) (arm (fun t => R - p * t) (t 2))
        (arm (fun t => R - p * t) (t 3)) := by
  have h0 : 0 < min ε 1 := lt_min hε one_pos
  refine ⟨min ε 1 ^ 2 / 72000, by positivity, fun R p N hp hN hw hK => ?_⟩
  have hR : 0 < R := by
    by_contra hc
    nlinarith [mul_nonneg (sq_nonneg (min ε 1)) (neg_nonneg.2 (not_lt.1 hc)), mul_pos hp hN]
  exact phase_square hB h0 (min_le_right _ _) hp hN hw (by nlinarith [min_le_left ε 1])

/-! ### The turns of a square on an arm -/

/-- `s = t₁ + t₃ - t₀ - t₂`. -/
def excess (t : Fin 4 → ℝ) : ℝ := t 1 + t 3 - t 0 - t 2

/-- The square with opposite vertices `A`, `C` is centred: its centre is nearer to the origin than to its vertices. -/
def Centred (A C : Plane) : Prop :=
  sqd ((A.1 + C.1) / 2, (A.2 + C.2) / 2) (0, 0) < sqd ((A.1 + C.1) / 2, (A.2 + C.2) / 2) A

theorem square_param {A B C D : Plane} (h : IsSquare4 A B C D) : ∃ m d : ℂ, d ≠ 0 ∧ A = ((m + d).re, (m + d).im) ∧
    B = ((m + I * d).re, (m + I * d).im) ∧ C = ((m - d).re, (m - d).im) ∧ D = ((m - I * d).re, (m - I * d).im) ∧
    (Centred A C ↔ ‖m‖ < ‖d‖) := by
  obtain ⟨u, v, huv, rfl, rfl, rfl⟩ := h
  refine ⟨⟨A.1 + (u - v) / 2, A.2 + (u + v) / 2⟩, ⟨(v - u) / 2, -(u + v) / 2⟩, fun h => huv ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    exact Prod.ext (by change u = 0; linarith) (by change v = 0; linarith)
  · ext <;> simp <;> ring
  · ext <;> simp <;> ring
  · ext <;> simp <;> ring
  · ext <;> simp <;> ring
  · rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    unfold Centred sqd
    constructor <;> intro h <;> ring_nf at h ⊢ <;> linarith

theorem arm_turn {ρ : ℝ → ℝ} {t : ℝ} (hρ : 0 < ρ t) {c z : ℂ} (k : ℕ)
    (h : arm ρ t = ((I ^ k * (c * z)).re, (I ^ k * (c * z)).im)) :
    ∃ n : ℤ, t = k / 4 + c.arg / (2 * Real.pi) + z.arg / (2 * Real.pi) + n := by
  have hπ := Real.pi_pos
  unfold arm at h
  rw [polar_eq] at h
  have h1 : ((ρ t : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * I) = I ^ k * (c * z) :=
    Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hn : ρ t = ‖c‖ * ‖z‖ := by
    have := congrArg norm h1
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hρ.le, norm_mul] at this
    exact this
  have h2 : Complex.exp ((2 * Real.pi * t : ℝ) * I) =
      Complex.exp ((k : ℂ) * (Real.pi / 2 * I) + (c.arg * I + z.arg * I)) := by
    have hne : ((ρ t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    refine mul_left_cancel₀ hne ?_
    rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_pi_div_two_mul_I, hn]
    have e1 := Complex.norm_mul_exp_arg_mul_I c
    have e2 := Complex.norm_mul_exp_arg_mul_I z
    push_cast
    calc I ^ k * (c * z) = I ^ k * ((‖c‖ * Complex.exp (c.arg * I)) * (‖z‖ * Complex.exp (z.arg * I))) := by rw [e1, e2]
      _ = _ := by ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  refine ⟨n, ?_⟩
  have h3 := congrArg Complex.im hn
  simp at h3
  field_simp
  linarith

theorem ratio_bound {η M : ℝ} (hη : η ≤ 1 / 10) {w : ℂ} (hw : ‖w‖ ≤ 1) {x : Fin 4 → ℝ} (hx : Near η x)
    (h : ∀ k, x k = M * ‖1 + rv k * w‖ ^ 2) : ‖w‖ ^ 2 ≤ 5 / 2 * η ^ 2 := by
  obtain ⟨X, hX, hx⟩ := hx
  have h0 := abs_le.1 (hx 0); have h1 := abs_le.1 (hx 1); have h2 := abs_le.1 (hx 2); have h3 := abs_le.1 (hx 3)
  have hη0 : 0 ≤ η := by
    by_contra hc
    nlinarith [abs_nonneg (x 0 - X), hx 0, not_le.1 hc]
  have hηX : η * X ≤ X / 10 := by nlinarith
  have hηX0 : 0 ≤ η * X := by positivity
  have e : ∀ k, ‖1 + rv k * w‖ ^ 2 = 1 + (w.re ^ 2 + w.im ^ 2) + 2 * (![w.re, w.im, -w.re, -w.im] k) := fun k => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases k <;> simp [rv] <;> ring
  have x0 := h 0; have x1 := h 1; have x2 := h 2; have x3 := h 3
  rw [e] at x0 x1 x2 x3
  simp only [Matrix.cons_val] at x0 x1 x2 x3
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hw2 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by rw [← hn]; nlinarith [norm_nonneg w]
  have hw3 : 0 ≤ w.re ^ 2 + w.im ^ 2 := by positivity
  rw [hn]
  generalize hW : w.re ^ 2 + w.im ^ 2 = W at x0 x1 x2 x3 hw2 hw3 ⊢
  have hS : 9 / 10 * X ≤ M * (1 + W) := by linarith
  have hM0 : 0 < M := by
    by_contra hc
    nlinarith
  have hM : 9 / 20 * X ≤ M := by nlinarith
  have hP : (M * w.re) ^ 2 ≤ (η * X / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hQ : (M * w.im) ^ 2 ≤ (η * X / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hMW : M ^ 2 * W ≤ η ^ 2 * X ^ 2 / 2 := by rw [← hW]; linarith
  have hM2 : 81 / 400 * X ^ 2 ≤ M ^ 2 := by nlinarith
  have : X ^ 2 * (81 / 400 * W) ≤ X ^ 2 * (η ^ 2 / 2) := by nlinarith
  have := le_of_mul_le_mul_left this (by positivity)
  nlinarith

/-- For a square on an arm in a thin ring, the excess `s = t₁ + t₃ - t₀ - t₂` is nearly a half-integer if the square
is centred, and nearly an integer if it is not. -/
theorem excess_square {ρ : ℝ → ℝ} {t : Fin 4 → ℝ} {η : ℝ} (hη : η ≤ 1 / 10) (hpos : ∀ k, 0 < ρ (t k))
    (hx : Near η fun k => ρ (t k) ^ 2)
    (hsq : IsSquare4 (arm ρ (t 0)) (arm ρ (t 1)) (arm ρ (t 2)) (arm ρ (t 3))) :
    (Centred (arm ρ (t 0)) (arm ρ (t 2)) → ∃ z : ℤ, |excess t - (z + 1 / 2)| ≤ 5 / 4 * η ^ 2) ∧
      (¬ Centred (arm ρ (t 0)) (arm ρ (t 2)) → ∃ z : ℤ, |excess t - z| ≤ 5 / 4 * η ^ 2) := by
  obtain ⟨m, d, hd, e0, e1, e2, e3, hC⟩ := square_param hsq
  have hη2 : 5 / 2 * η ^ 2 ≤ 1 / 16 := by
    obtain ⟨X, hX, hx⟩ := hx
    have hη0 : 0 ≤ η := by
      by_contra hc
      nlinarith [abs_nonneg (ρ (t 0) ^ 2 - X), hx 0, not_le.1 hc]
    nlinarith
  have hnorm : ∀ (r : ℝ) (u : ℝ) (z : ℂ), arm (fun _ => r) u = (z.re, z.im) → r ^ 2 = ‖z‖ ^ 2 := fun r u z h => by
    have h1 : r * Real.cos (2 * Real.pi * u) = z.re := congrArg Prod.fst h
    have h2 : r * Real.sin (2 * Real.pi * u) = z.im := congrArg Prod.snd h
    rw [Complex.sq_norm, Complex.normSq_apply, ← h1, ← h2]
    linear_combination (-(r ^ 2)) * Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  have hquarter : ∀ w : ℂ, ‖w‖ ^ 2 ≤ 5 / 2 * η ^ 2 → ‖w‖ ≤ 1 / 4 := fun w hw =>
    abs_le_of_sq_le_sq' (by linarith) (by norm_num) |>.2
  constructor
  · intro hcen
    have hmd := hC.1 hcen
    have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd
    obtain ⟨w, hw⟩ : ∃ w, w = m / d := ⟨_, rfl⟩
    have ew : m = d * w := by rw [hw]; field_simp
    have hw1 : ‖w‖ ≤ 1 := by rw [hw, norm_div, div_le_one hdn]; exact hmd.le
    have v : ∀ k : Fin 4, arm ρ (t k) = ((I ^ (k : ℕ) * (d * (1 + rv k * w))).re, (I ^ (k : ℕ) * (d * (1 + rv k * w))).im) := by
      have hI := Complex.I_sq
      intro k
      fin_cases k
      · change arm ρ (t 0) = _
        rw [e0, ew]; have : d * w + d = I ^ 0 * (d * (1 + rv 0 * w)) := by simp [rv]; ring
        rw [this]; rfl
      · change arm ρ (t 1) = _
        rw [e1, ew]; have : d * w + I * d = I ^ 1 * (d * (1 + rv 1 * w)) := by
          simp [rv]; linear_combination (d * w) * hI
        rw [this]; rfl
      · change arm ρ (t 2) = _
        rw [e2, ew]; have : d * w - d = I ^ 2 * (d * (1 + rv 2 * w)) := by
          simp [rv]; ring
        rw [this]; rfl
      · change arm ρ (t 3) = _
        rw [e3, ew]; have : d * w - I * d = I ^ 3 * (d * (1 + rv 3 * w)) := by
          simp [rv]; linear_combination (d * w) * hI
        rw [this]; rfl
    have hb := ratio_bound (M := ‖d‖ ^ 2) hη hw1 hx fun k => by
      have := hnorm (ρ (t k)) (t k) _ (v k)
      rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_mul, mul_pow] at this
      exact this
    have hq := hquarter w hb
    have hang := abs_alt_ang hq
    choose n hn using fun k => arm_turn (hpos k) k (v k)
    have n0 := hn 0; have n1 := hn 1; have n2 := hn 2; have n3 := hn 3
    have c3 : (((3 : Fin 4) : ℕ) : ℝ) = 3 := by norm_num [show ((3 : Fin 4) : ℕ) = 3 from rfl]
    have c2 : (((2 : Fin 4) : ℕ) : ℝ) = 2 := by norm_num [show ((2 : Fin 4) : ℕ) = 2 from rfl]
    simp only [c2, c3, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at n0 n1 n2 n3
    refine ⟨n 1 + n 3 - n 0 - n 2, ?_⟩
    have e : excess t - (((n 1 + n 3 - n 0 - n 2 : ℤ) : ℝ) + 1 / 2) = -alt4 (ang w) := by
      unfold excess alt4 ang; rw [n0, n1, n2, n3]; push_cast; ring
    rw [e, abs_neg]; linarith
  · intro hcen
    have hmd := not_lt.1 (fun h => hcen (hC.2 h))
    have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd
    have hm : m ≠ 0 := norm_pos_iff.1 (hdn.trans_le hmd)
    obtain ⟨w, hw⟩ : ∃ w, w = d / m := ⟨_, rfl⟩
    have ew : d = m * w := by rw [hw]; field_simp
    have hw1 : ‖w‖ ≤ 1 := by rw [hw, norm_div, div_le_one (hdn.trans_le hmd)]; exact hmd
    have v : ∀ k : Fin 4, arm ρ (t k) = ((I ^ 0 * (m * (1 + rv (-k) * w))).re, (I ^ 0 * (m * (1 + rv (-k) * w))).im) := by
      intro k
      fin_cases k
      · change arm ρ (t 0) = _
        rw [e0, ew]; have : m + m * w = I ^ 0 * (m * (1 + rv (-0) * w)) := by simp [rv]; ring
        rw [this]; rfl
      · change arm ρ (t 1) = _
        rw [e1, ew]; have : m + I * (m * w) = I ^ 0 * (m * (1 + rv 3 * w)) := by simp [rv]; ring
        rw [this]; rfl
      · change arm ρ (t 2) = _
        rw [e2, ew]; have : m - m * w = I ^ 0 * (m * (1 + rv 2 * w)) := by simp [rv]; ring
        rw [this]; rfl
      · change arm ρ (t 3) = _
        rw [e3, ew]; have : m - I * (m * w) = I ^ 0 * (m * (1 + rv 1 * w)) := by simp [rv]; ring
        rw [this]; rfl
    have hx' : Near η fun k => ρ (t (-k)) ^ 2 := by
      obtain ⟨X, hX, hx⟩ := hx
      exact ⟨X, hX, fun k => hx (-k)⟩
    have hb := ratio_bound (M := ‖m‖ ^ 2) hη hw1 hx' fun k => by
      have := hnorm (ρ (t (-k))) (t (-k)) _ (v (-k))
      rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_mul, mul_pow, neg_neg] at this
      exact this
    have hq := hquarter w hb
    have hang := abs_alt_ang hq
    choose n hn using fun k => arm_turn (hpos k) 0 (v k)
    have n0 := hn 0; have n1 := hn 1; have n2 := hn 2; have n3 := hn 3
    rw [show (-0 : Fin 4) = 0 from rfl] at n0
    rw [show (-1 : Fin 4) = 3 from rfl] at n1
    rw [show (-2 : Fin 4) = 2 from rfl] at n2
    rw [show (-3 : Fin 4) = 1 from rfl] at n3
    refine ⟨n 1 + n 3 - n 0 - n 2, ?_⟩
    have e : excess t - ((n 1 + n 3 - n 0 - n 2 : ℤ) : ℝ) = -alt4 (ang w) := by
      unfold excess alt4 ang; rw [n0, n1, n2, n3]; push_cast; ring
    rw [e, abs_neg]; linarith

/-! ### The obstruction -/

/-- The squared radii of the vertices of a square have alternating sum `0`. -/
theorem square_alt {ρ : ℝ → ℝ} {t : Fin 4 → ℝ}
    (hsq : IsSquare4 (arm ρ (t 0)) (arm ρ (t 1)) (arm ρ (t 2)) (arm ρ (t 3))) : alt4 (fun k => ρ (t k) ^ 2) = 0 := by
  have h : ∀ u, ρ u ^ 2 = (arm ρ u).1 ^ 2 + (arm ρ u).2 ^ 2 := fun u => by
    simp only [arm, polar]
    linear_combination (-(ρ u ^ 2)) * Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  obtain ⟨u, v, -, h1, h2, h3⟩ := hsq
  simp only [alt4]
  rw [h, h, h, h, h1, h2, h3]
  ring

/-- **The defect identity** (`eq:defect`).  If `F(t) = F(T) + a (t - T) + g(t)` at four times and the alternating sum of
`F` vanishes, then `-a s = g(t₁) + g(t₃) - g(t₀) - g(t₂)`. -/
theorem defect {F g : ℝ → ℝ} {a T : ℝ} {t : Fin 4 → ℝ} (hF : ∀ k, F (t k) = F T + a * (t k - T) + g (t k))
    (h0 : alt4 (fun k => F (t k)) = 0) : -a * excess t = g (t 1) + g (t 3) - g (t 0) - g (t 2) := by
  simp only [alt4] at h0
  rw [hF, hF, hF, hF] at h0
  unfold excess
  linarith

/-- The right side of the defect identity is at most `g(0)`.  Only monotonicity of `g` is used. -/
theorem defect_le {g : ℝ → ℝ} {T : ℝ} (hg : AntitoneOn g (Icc 0 T)) (hgT : g T = 0) {a b c d : ℝ} (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) (hc : c ∈ Icc 0 T) (hd : d ∈ Icc 0 T) (h : c + d ≤ a + b) : g a + g b - g c - g d ≤ g 0 := by
  have hT : 0 ≤ T := ha.1.trans ha.2
  have h0 : ∀ x ∈ Icc 0 T, 0 ≤ g x ∧ g x ≤ g 0 := fun x hx =>
    ⟨by rw [← hgT]; exact hg hx ⟨hT, le_rfl⟩ hx.2, hg ⟨le_rfl, hT⟩ hx hx.1⟩
  rcases le_total c a with h1 | h1
  · linarith [hg hc ha h1, (h0 b hb).2, (h0 d hd).1]
  · linarith [hg hd hb (by linarith), (h0 a ha).2, (h0 c hc).1]

/-- **The obstruction** (first half of the proof of Theorem `thm:free`).  Let `F = ρ²` be of the form
`F(t) = F(T) + a (t - T) + g(t)` on `[0, T]` with `a ≤ 0`, `g` nonincreasing and `g(T) = 0` (for convex `F` and
`a = F'(T)` see `antitone_of_convex`).  If four points of the arm are the vertices of a square, then `|a| |s| ≤ g(0)`. -/
theorem centred_obstruction {ρ g : ℝ → ℝ} {a T : ℝ} (ha : a ≤ 0) (hg : AntitoneOn g (Icc 0 T)) (hgT : g T = 0)
    (hF : ∀ t ∈ Icc 0 T, ρ t ^ 2 = ρ T ^ 2 + a * (t - T) + g t) {t : Fin 4 → ℝ} (ht : ∀ k, t k ∈ Icc 0 T)
    (hsq : IsSquare4 (arm ρ (t 0)) (arm ρ (t 1)) (arm ρ (t 2)) (arm ρ (t 3))) : |a| * |excess t| ≤ g 0 := by
  have h := defect (F := fun t => ρ t ^ 2) (g := g) (a := a) (T := T) (fun k => hF _ (ht k)) (square_alt hsq)
  rw [abs_of_nonpos ha]
  rcases le_total 0 (excess t) with h1 | h1
  · rw [abs_of_nonneg h1, h]
    exact defect_le hg hgT (ht 1) (ht 3) (ht 0) (ht 2) (by unfold excess at h1; linarith)
  · rw [abs_of_nonpos h1]
    have := defect_le hg hgT (ht 0) (ht 2) (ht 1) (ht 3) (by unfold excess at h1; linarith)
    linarith

/-- A convex function minus its supporting line at the right end is nonincreasing. -/
theorem antitone_of_convex {F : ℝ → ℝ} {a T : ℝ} (hF : ConvexOn ℝ (Icc 0 T) F)
    (hs : ∀ t ∈ Icc 0 T, F T + a * (t - T) ≤ F t) : AntitoneOn (fun t => F t - F T - a * (t - T)) (Icc 0 T) := by
  intro x hx y hy hxy
  change F y - F T - a * (y - T) ≤ F x - F T - a * (x - T)
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  have hT : 0 < T - x := by linarith [hy.2]
  have h1 : 0 ≤ (T - y) / (T - x) := div_nonneg (by linarith [hy.2]) hT.le
  have h2 : 0 ≤ (y - x) / (T - x) := div_nonneg (by linarith) hT.le
  have h3 : (T - y) / (T - x) + (y - x) / (T - x) = 1 := by field_simp; ring
  have h4 := hF.2 hx ⟨hx.1.trans hx.2, le_rfl⟩ h1 h2 h3
  simp only [smul_eq_mul] at h4
  have h5 : (T - y) / (T - x) * x + (y - x) / (T - x) * T = y := by field_simp; ring
  rw [h5] at h4
  have h6 := mul_nonneg h2 (sub_nonneg.2 (hs x hx))
  have e1 : (T - y) / (T - x) = 1 - (y - x) / (T - x) := by linarith
  have e2 : (y - x) / (T - x) * (x - T) = x - y := by field_simp; ring
  rw [e1] at h4
  linear_combination h4 + h6 - a * e2

/-- **No centred squares on convex arms** (Theorem `thm:free`, centred squares).  Let `F = ρ²` be convex on `[0, T]`
with supporting line of slope `a < 0` at `T` (so `a = F'(T)`), let `F(0) - F(T) + T a ≤ (1/2 - ε)|a|` (condition (b)), and
let `F` stay within the factor `1 ± η` of one number, `η ≤ 1/10`, `5η²/4 < ε`.  Then no square on the arm is centred, and
`|s| ≤ 5η²/4` for every square on it. -/
theorem no_centred_square_convex {ρ : ℝ → ℝ} {a T X η ε : ℝ} (ha : a < 0) (hF : ConvexOn ℝ (Icc 0 T) fun t => ρ t ^ 2)
    (hs : ∀ t ∈ Icc 0 T, ρ T ^ 2 + a * (t - T) ≤ ρ t ^ 2) (hpos : ∀ t ∈ Icc 0 T, 0 < ρ t) (hX : 0 < X)
    (hη : η ≤ 1 / 10) (hring : ∀ t ∈ Icc 0 T, |ρ t ^ 2 - X| ≤ η * X) (hε : 5 / 4 * η ^ 2 < ε)
    (hb : ρ 0 ^ 2 - ρ T ^ 2 + T * a ≤ (1 / 2 - ε) * |a|) {t : Fin 4 → ℝ} (ht : ∀ k, t k ∈ Icc 0 T)
    (hsq : IsSquare4 (arm ρ (t 0)) (arm ρ (t 1)) (arm ρ (t 2)) (arm ρ (t 3))) :
    ¬ Centred (arm ρ (t 0)) (arm ρ (t 2)) ∧ |excess t| ≤ 5 / 4 * η ^ 2 := by
  have h1 := (centred_obstruction ha.le (antitone_of_convex hF hs) (by ring) (fun t _ => by ring) ht hsq).trans
    (show ρ 0 ^ 2 - ρ T ^ 2 - a * (0 - T) ≤ (1 / 2 - ε) * |a| by linarith)
  have h2 : |excess t| ≤ 1 / 2 - ε := by
    rw [mul_comm] at h1; exact le_of_mul_le_mul_right h1 (abs_pos.2 ha.ne)
  have h3 := abs_le.1 h2
  obtain ⟨c1, c2⟩ := excess_square hη (fun k => hpos _ (ht k)) ⟨X, hX, fun k => hring _ (ht k)⟩ hsq
  have key : ¬ Centred (arm ρ (t 0)) (arm ρ (t 2)) := fun hc => by
    obtain ⟨z, hz⟩ := c1 hc
    have hz := abs_le.1 hz
    have a1 : (-1 : ℝ) < z := by linarith
    have a2 : (z : ℝ) < 0 := by linarith
    have a1 : (-1 : ℤ) < z := by exact_mod_cast a1
    have a2 : z < 0 := by exact_mod_cast a2
    omega
  refine ⟨key, ?_⟩
  obtain ⟨z, hz⟩ := c2 key
  have hz' := abs_le.1 hz
  have a1 : (-1 : ℝ) < z := by linarith
  have a2 : (z : ℝ) < 1 := by linarith
  have a1 : (-1 : ℤ) < z := by exact_mod_cast a1
  have a2 : z < 1 := by exact_mod_cast a2
  have : z = 0 := by omega
  rw [this] at hz
  simpa using hz

/-! ### Constant speed: non-existence of centred squares -/

theorem quad_bound {N a b c d : ℝ} (ha : a ∈ Icc 0 N) (hb : b ∈ Icc 0 N) (h : c + d ≤ a + b) :
    a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 ≤ N ^ 2 / 2 + N * (a + b - c - d) := by
  have hcd : (c + d) ^ 2 / 2 ≤ c ^ 2 + d ^ 2 := by linarith [sq_nonneg (c - d)]
  obtain ⟨s, hs⟩ : ∃ s, s = a + b - (c + d) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by linarith
  have e : c + d = a + b - s := by linarith
  have e' : a + b - c - d = s := by linarith
  rw [e] at hcd
  rw [e']
  rcases le_total (a + b) N with h1 | h1
  · have a1 := mul_nonneg ha.1 hb.1
    have a2 := mul_nonneg hs0 (sub_nonneg.2 h1)
    have a3 := mul_nonneg (sub_nonneg.2 h1) (add_nonneg (ha.1.trans ha.2) (add_nonneg ha.1 hb.1))
    nlinarith [sq_nonneg s]
  · have a1 := mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 hb.2)
    have a2 := mul_nonneg (sub_nonneg.2 h1) (add_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 hb.2))
    nlinarith [sq_nonneg (a + b - N - s)]

/-- **Defect of a constant-speed arm** (proof of Theorem `thm:phase` (2)): for a square on `ρ(t) = R - p t`,
`0 ≤ t ≤ N`, we have `2 R |s| ≤ p (N²/2 + N |s|)`. -/
theorem constant_speed_defect {R p N : ℝ} (hp : 0 < p) {t : Fin 4 → ℝ} (ht : ∀ k, t k ∈ Icc 0 N)
    (hsq : IsSquare4 (arm (fun t => R - p * t) (t 0)) (arm (fun t => R - p * t) (t 1))
      (arm (fun t => R - p * t) (t 2)) (arm (fun t => R - p * t) (t 3))) :
    2 * R * |excess t| ≤ p * (N ^ 2 / 2 + N * |excess t|) := by
  have h := square_alt hsq
  unfold alt4 at h
  have h' : p * (2 * R * excess t) = p * (p * (t 1 ^ 2 + t 3 ^ 2 - t 0 ^ 2 - t 2 ^ 2)) := by
    unfold excess; linear_combination h
  have h' := mul_left_cancel₀ hp.ne' h'
  rcases le_total 0 (excess t) with h1 | h1
  · rw [abs_of_nonneg h1, h']
    have := quad_bound (c := t 0) (d := t 2) (ht 1) (ht 3) (by unfold excess at h1; linarith)
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    unfold excess; linarith
  · rw [abs_of_nonpos h1]
    have := quad_bound (c := t 1) (d := t 3) (ht 0) (ht 2) (by unfold excess at h1; linarith)
    have h2 := mul_le_mul_of_nonneg_left this hp.le
    unfold excess at h' ⊢; linarith

/-- **Constant speed, part (2), centred squares** (Theorem `thm:phase`).  Let `ρ(t) = R - p t`, `0 ≤ t ≤ N`, `w = p N`.  If `w N ≤ (2 - ε) R`, `w ≤ R/20` and `w ≤ ε R/4`, then no square on the arm is centred, and every square on
it has `|s| ≤ 5 (w/R)²`. -/
theorem no_centred_square {ε R p N : ℝ} (hp : 0 < p) (hN : 0 < N) (hw : p * N ≤ R / 20) (hw' : p * N ≤ ε / 4 * R)
    (hK : p * N * N ≤ (2 - ε) * R) {t : Fin 4 → ℝ} (ht : ∀ k, t k ∈ Icc 0 N)
    (hsq : IsSquare4 (arm (fun t => R - p * t) (t 0)) (arm (fun t => R - p * t) (t 1))
      (arm (fun t => R - p * t) (t 2)) (arm (fun t => R - p * t) (t 3))) :
    ¬ Centred (arm (fun t => R - p * t) (t 0)) (arm (fun t => R - p * t) (t 2)) ∧
      |excess t| ≤ 5 * (p * N / R) ^ 2 := by
  have hw0 : 0 < p * N := mul_pos hp hN
  have hR : 0 < R := by linarith
  obtain ⟨ω, hω⟩ : ∃ ω, ω = p * N / R := ⟨_, rfl⟩
  have eω : ω * R = p * N := by rw [hω]; field_simp
  have hω0 : 0 < ω := by rw [hω]; positivity
  have hω1 : ω ≤ 1 / 20 := by rw [hω, div_le_iff₀ hR]; linarith
  have hω2 : ω ≤ ε / 4 := by rw [hω, div_le_iff₀ hR]; linarith
  have h1 := constant_speed_defect hp ht hsq
  have h2 : |excess t| * (2 - ω) ≤ 1 - ε / 2 := by
    refine le_of_mul_le_mul_right ?_ hR
    have : |excess t| * (ω * R) = |excess t| * (p * N) := by rw [eω]
    linarith
  have s0 := abs_nonneg (excess t)
  obtain ⟨c1, c2⟩ := excess_square (ρ := fun t => R - p * t) (t := t) (η := 2 * ω) (by linarith)
    (fun k => by nlinarith [(ht k).2]) ⟨R ^ 2, by positivity, fun k => by
      have a1 := mul_nonneg hp.le (ht k).1
      have a2 := mul_le_mul_of_nonneg_left (ht k).2 hp.le
      have e : 2 * ω * R ^ 2 = 2 * (p * N) * R := by rw [← eω]; ring
      rw [e, abs_le]
      constructor <;> nlinarith⟩ hsq
  have hω3 : ω ^ 2 ≤ ω / 20 := by nlinarith
  have key : ¬ Centred (arm (fun t => R - p * t) (t 0)) (arm (fun t => R - p * t) (t 2)) := fun hc => by
    obtain ⟨z, hz⟩ := c1 hc
    have hz := abs_le.1 hz
    have hlow : 1 / 2 - 5 * ω ^ 2 ≤ |excess t| := by
      rcases le_or_gt 0 z with hz0 | hz0
      · have : (0:ℝ) ≤ z := by exact_mod_cast hz0
        linarith [le_abs_self (excess t)]
      · have : (z:ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
        linarith [neg_abs_le (excess t)]
    nlinarith
  refine ⟨key, ?_⟩
  obtain ⟨z, hz⟩ := c2 key
  have hz' := abs_le.1 hz
  have hs : |excess t| ≤ 9 / 10 := by nlinarith
  have hs := abs_le.1 hs
  have a1 : (-1 : ℝ) < z := by linarith
  have a2 : (z : ℝ) < 1 := by linarith
  have a1 : (-1 : ℤ) < z := by exact_mod_cast a1
  have a2 : z < 1 := by exact_mod_cast a2
  have : z = 0 := by omega
  rw [this] at hz
  rw [← hω]
  simp only [Int.cast_zero, sub_zero] at hz
  linarith

end InscribedSquare.Turns

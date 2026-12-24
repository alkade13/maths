module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Parallel turns, part 1: the area functional and its expansion

Auxiliary file for `ParallelRing.lean`, which contains `thm:parallel`(1) of the manuscript for constant gap.

Write four points of the plane as `v_k = m + i^k d + (-1)^k e + (-i)^k f`.  They are the vertices of a square if and only if
`e = f = 0`.  For four strands `γ_k` with primitives `L_k` of the area form `λ = (a db - b da) / 2` let

  `En c (s₀, s₁, s₂, s₃) = -L₀(s₀) + L₁(s₁) - L₂(s₂) + L₃(s₃) + 2 (m × e + d × f) - 4 c (|e|² + |f|²)`,  `v_k = γ_k(s_k)`.

* `crit_square`: if the tangents at the four points are nearly parallel, `c = 1` or `c = -1`, and `En c` has a local extremum in
  each of the four variables, then `e = f = 0`.  This is a form of the identity `∑ (-1)^k v_k × dv_k = 0` for families of
  squares (`lem:corrgap`(2)); no implicit functions and no derivative of the defect are needed.
* `extremum`: the maximum (`c = 1`) or minimum (`c = -1`) of `En c` over the set of near-squares gives a square, unless the
  function `G(s₀)` which approximates the functional has no interior maximum (minimum), up to an error.
* `Loc`: the arm in the frame of the tangent of `Γ` at the first vertex.  `Loc.expand2`, `Loc.center`: the expansion of the
  functional, `lem:corrgap`(3), for two points on the arm and two on the strand at distance `h`:
  `h²/2 + h ∫ (θ²/2 + τ'θ) - (∫ (θ + τ'))² / 2 + O((ω + h) h⁴)`, integrals over `[u, u + h]`, `θ = φ - φ(u)`, `ω ≥ |τ κ|`.
  The constants depend only on the bounds of `κ` and of `τ'/h`.

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Filter Topology Set

namespace InscribedSquare

namespace Parallel

/-! ### The quadratic form -/

/-- With `v_k = (a_k, b_k) = m + i^k d + (-1)^k e + (-i)^k f`, this is `16 (|e|² + |f|²)`; it vanishes for squares only. -/
def nsq (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : ℝ :=
  (a₀ - a₁ + a₂ - a₃) ^ 2 + (b₀ - b₁ + b₂ - b₃) ^ 2 + (a₀ - b₁ - a₂ + b₃) ^ 2 + (b₀ + a₁ - b₂ - a₃) ^ 2

/-- `2 (m × e + d × f)`. -/
noncomputable def qf (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : ℝ :=
  ((a₀ + a₁ + a₂ + a₃) * (b₀ - b₁ + b₂ - b₃) - (b₀ + b₁ + b₂ + b₃) * (a₀ - a₁ + a₂ - a₃)
    + (a₀ + b₁ - a₂ - b₃) * (b₀ + a₁ - b₂ - a₃) - (b₀ - a₁ - b₂ + a₃) * (a₀ - b₁ - a₂ + b₃)) / 8

/-- `2 (m × e + d × f) - 4 c (|e|² + |f|²)`. -/
noncomputable def Qf (c a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : ℝ := qf a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ - c / 4 * nsq a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃

theorem nsq_nonneg (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : 0 ≤ nsq a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ := by unfold nsq; positivity

/-- `nsq = 0` characterises squares. -/
theorem square_of_nsq {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h : nsq a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ = 0) :
    a₃ - a₀ = -(b₁ - b₀) ∧ b₃ - b₀ = a₁ - a₀ ∧ a₂ - a₁ = -(b₁ - b₀) ∧ b₂ - b₁ = a₁ - a₀ := by
  unfold nsq at h
  have h1 := sq_nonneg (a₀ - a₁ + a₂ - a₃)
  have h2 := sq_nonneg (b₀ - b₁ + b₂ - b₃)
  have h3 := sq_nonneg (a₀ - b₁ - a₂ + b₃)
  have h4 := sq_nonneg (b₀ + a₁ - b₂ - a₃)
  have e1 := pow_eq_zero_iff (two_ne_zero) |>.1 (show (a₀ - a₁ + a₂ - a₃) ^ 2 = 0 by linarith)
  have e2 := pow_eq_zero_iff (two_ne_zero) |>.1 (show (b₀ - b₁ + b₂ - b₃) ^ 2 = 0 by linarith)
  have e3 := pow_eq_zero_iff (two_ne_zero) |>.1 (show (a₀ - b₁ - a₂ + b₃) ^ 2 = 0 by linarith)
  have e4 := pow_eq_zero_iff (two_ne_zero) |>.1 (show (b₀ + a₁ - b₂ - a₃) ^ 2 = 0 by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The derivative of `Qf` along a path of the four points. -/
theorem Qf_deriv {c : ℝ} {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ → ℝ} {a₀' b₀' a₁' b₁' a₂' b₂' a₃' b₃' s : ℝ}
    (h0 : HasDerivAt a₀ a₀' s) (k0 : HasDerivAt b₀ b₀' s) (h1 : HasDerivAt a₁ a₁' s) (k1 : HasDerivAt b₁ b₁' s)
    (h2 : HasDerivAt a₂ a₂' s) (k2 : HasDerivAt b₂ b₂' s) (h3 : HasDerivAt a₃ a₃' s) (k3 : HasDerivAt b₃ b₃' s) :
    HasDerivAt (fun s => Qf c (a₀ s) (b₀ s) (a₁ s) (b₁ s) (a₂ s) (b₂ s) (a₃ s) (b₃ s))
      (((a₀' + a₁' + a₂' + a₃') * (b₀ s - b₁ s + b₂ s - b₃ s) + (a₀ s + a₁ s + a₂ s + a₃ s) * (b₀' - b₁' + b₂' - b₃')
        - ((b₀' + b₁' + b₂' + b₃') * (a₀ s - a₁ s + a₂ s - a₃ s) + (b₀ s + b₁ s + b₂ s + b₃ s) * (a₀' - a₁' + a₂' - a₃'))
        + ((a₀' + b₁' - a₂' - b₃') * (b₀ s + a₁ s - b₂ s - a₃ s) + (a₀ s + b₁ s - a₂ s - b₃ s) * (b₀' + a₁' - b₂' - a₃'))
        - ((b₀' - a₁' - b₂' + a₃') * (a₀ s - b₁ s - a₂ s + b₃ s)
          + (b₀ s - a₁ s - b₂ s + a₃ s) * (a₀' - b₁' - a₂' + b₃'))) / 8
        - c / 4 * (2 * (a₀ s - a₁ s + a₂ s - a₃ s) * (a₀' - a₁' + a₂' - a₃')
          + 2 * (b₀ s - b₁ s + b₂ s - b₃ s) * (b₀' - b₁' + b₂' - b₃')
          + 2 * (a₀ s - b₁ s - a₂ s + b₃ s) * (a₀' - b₁' - a₂' + b₃')
          + 2 * (b₀ s + a₁ s - b₂ s - a₃ s) * (b₀' + a₁' - b₂' - a₃'))) s := by
  have m1 := ((h0.add h1).add h2).add h3
  have m2 := ((k0.add k1).add k2).add k3
  have e1 := ((h0.sub h1).add h2).sub h3
  have e2 := ((k0.sub k1).add k2).sub k3
  have f1 := ((h0.sub k1).sub h2).add k3
  have f2 := ((k0.add h1).sub k2).sub h3
  have d1 := ((h0.add k1).sub h2).sub k3
  have d2 := ((k0.sub h1).sub k2).add h3
  have q := (((((m1.mul e2).sub (m2.mul e1)).add (d1.mul f2)).sub (d2.mul f1)).div_const 8).sub
    ((((((e1.pow 2).add (e2.pow 2)).add (f1.pow 2)).add (f2.pow 2))).const_mul (c / 4))
  refine q.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]

/-- **Critical points are squares.**  `(P_k, R_k)` are the tangent vectors at the four points in a rotated frame. They are nearly
parallel to the first axis. If the four partial derivatives vanish, then `e = f = 0`. -/
theorem crit_lin {c a b f g P₀ R₀ P₁ R₁ P₂ R₂ P₃ R₃ : ℝ} (hc : c = 1 ∨ c = -1)
    (p0 : 0 < P₀) (r0 : |R₀| ≤ P₀ / 20) (p1 : 0 < P₁) (r1 : |R₁| ≤ P₁ / 20)
    (p2 : 0 < P₂) (r2 : |R₂| ≤ P₂ / 20) (p3 : 0 < P₃) (r3 : |R₃| ≤ P₃ / 20)
    (h0 : (a + f) * R₀ - (b + g) * P₀ + 2 * c * ((a + f) * P₀ + (b + g) * R₀) = 0)
    (h1 : (a - g) * R₁ - (b + f) * P₁ - 2 * c * ((a - g) * P₁ + (b + f) * R₁) = 0)
    (h2 : (a - f) * R₂ - (b - g) * P₂ + 2 * c * ((a - f) * P₂ + (b - g) * R₂) = 0)
    (h3 : (a + g) * R₃ - (b - f) * P₃ - 2 * c * ((a + g) * P₃ + (b - f) * R₃) = 0) :
    a = 0 ∧ b = 0 ∧ f = 0 ∧ g = 0 := by
  have key : ∀ {x y P R : ℝ} {σ : ℝ}, σ = 2 ∨ σ = -2 → 0 < P → |R| ≤ P / 20 →
      x * R - y * P + σ * (x * P + y * R) = 0 → |σ * x - y| ≤ (|x| + 2 * |y|) / 20 := by
    intro x y P R σ hσ hP hR h
    have e : (σ * x - y) * P = -(R * (x + σ * y)) := by linear_combination h
    have e2 : |σ * x - y| * P ≤ P / 20 * (|x| + 2 * |y|) := by
      rw [← abs_of_pos hP, ← abs_mul, e, abs_neg, abs_mul, abs_of_pos hP]
      refine mul_le_mul hR ?_ (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      rcases hσ with rfl | rfl <;> simp
    have : |σ * x - y| * P ≤ ((|x| + 2 * |y|) / 20) * P := by linarith
    exact le_of_mul_le_mul_right this hP
  have σ1 : 2 * c = 2 ∨ 2 * c = -2 := by rcases hc with rfl | rfl <;> norm_num
  have σ2 : -(2 * c) = 2 ∨ -(2 * c) = -2 := by rcases hc with rfl | rfl <;> norm_num
  have q0 := key σ1 p0 r0 h0
  have q1 := key σ2 p1 r1 (x := a - g) (y := b + f) (by linear_combination h1)
  have q2 := key σ1 p2 r2 h2
  have q3 := key σ2 p3 r3 (x := a + g) (y := b - f) (by linear_combination h3)
  have ta := abs_nonneg a
  have tb := abs_nonneg b
  have tf := abs_nonneg f
  have tg := abs_nonneg g
  have a1 := abs_add_le a f
  have a2 := abs_add_le b g
  have a3 := abs_sub a g
  have a4 := abs_add_le b f
  have a5 := abs_sub a f
  have a6 := abs_sub b g
  have a7 := abs_add_le a g
  have a8 := abs_sub b f
  set M := |a| + |b| + |f| + |g| with hM
  have z0 := abs_le.1 (q0.trans (show _ ≤ M / 10 by linarith))
  have z1 := abs_le.1 (q1.trans (show _ ≤ M / 10 by linarith))
  have z2 := abs_le.1 (q2.trans (show _ ≤ M / 10 by linarith))
  have z3 := abs_le.1 (q3.trans (show _ ≤ M / 10 by linarith))
  have ba : |a| ≤ M / 20 := by rcases hc with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  have bb : |b| ≤ M / 10 := by rcases hc with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  have bf : |f| ≤ M / 10 := by rcases hc with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  have bg : |g| ≤ M / 10 := by rcases hc with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  have M0 : M ≤ 0 := by linarith
  refine ⟨abs_eq_zero.1 ?_, abs_eq_zero.1 ?_, abs_eq_zero.1 ?_, abs_eq_zero.1 ?_⟩ <;> linarith

/-! ### Strands and the functional -/

/-- A `C¹` curve `(a, b)` together with a primitive `L` of the area form `(a db - b da) / 2`. -/
structure Strand where
  /-- first coordinate -/
  a : ℝ → ℝ
  /-- second coordinate -/
  b : ℝ → ℝ
  /-- primitive of the area form -/
  L : ℝ → ℝ
  /-- derivative of `a` -/
  a' : ℝ → ℝ
  /-- derivative of `b` -/
  b' : ℝ → ℝ
  ha : ∀ s, HasDerivAt a (a' s) s
  hb : ∀ s, HasDerivAt b (b' s) s
  hL : ∀ s, HasDerivAt L ((a s * b' s - b s * a' s) / 2) s

/-- The tangent of the strand at `s` is nearly parallel to `(cos θ, sin θ)`. -/
def Strand.Along (S : Strand) (θ s : ℝ) : Prop :=
  0 < Real.cos θ * S.a' s + Real.sin θ * S.b' s ∧
    |-Real.sin θ * S.a' s + Real.cos θ * S.b' s| ≤ (Real.cos θ * S.a' s + Real.sin θ * S.b' s) / 20

/-- The area functional of four points on four strands. -/
noncomputable def En (c : ℝ) (S₀ S₁ S₂ S₃ : Strand) (s₀ s₁ s₂ s₃ : ℝ) : ℝ :=
  -S₀.L s₀ + S₁.L s₁ - S₂.L s₂ + S₃.L s₃
    + Qf c (S₀.a s₀) (S₀.b s₀) (S₁.a s₁) (S₁.b s₁) (S₂.a s₂) (S₂.b s₂) (S₃.a s₃) (S₃.b s₃)

/-- `16 (|e|² + |f|²)` for four points on four strands. -/
def Ns (S₀ S₁ S₂ S₃ : Strand) (s₀ s₁ s₂ s₃ : ℝ) : ℝ :=
  nsq (S₀.a s₀) (S₀.b s₀) (S₁.a s₁) (S₁.b s₁) (S₂.a s₂) (S₂.b s₂) (S₃.a s₃) (S₃.b s₃)

theorem En_eq (c : ℝ) (S₀ S₁ S₂ S₃ : Strand) (s₀ s₁ s₂ s₃ : ℝ) :
    En c S₀ S₁ S₂ S₃ s₀ s₁ s₂ s₃ = En 0 S₀ S₁ S₂ S₃ s₀ s₁ s₂ s₃ - c / 4 * Ns S₀ S₁ S₂ S₃ s₀ s₁ s₂ s₃ := by
  unfold En Ns Qf; ring

/-- **Critical points of the functional are squares.** -/
theorem crit_square {c θ : ℝ} (hc : c = 1 ∨ c = -1) {S₀ S₁ S₂ S₃ : Strand} {s₀ s₁ s₂ s₃ : ℝ}
    (t0 : S₀.Along θ s₀) (t1 : S₁.Along θ s₁) (t2 : S₂.Along θ s₂) (t3 : S₃.Along θ s₃)
    (e0 : IsLocalExtr (fun s => En c S₀ S₁ S₂ S₃ s s₁ s₂ s₃) s₀)
    (e1 : IsLocalExtr (fun s => En c S₀ S₁ S₂ S₃ s₀ s s₂ s₃) s₁)
    (e2 : IsLocalExtr (fun s => En c S₀ S₁ S₂ S₃ s₀ s₁ s s₃) s₂)
    (e3 : IsLocalExtr (fun s => En c S₀ S₁ S₂ S₃ s₀ s₁ s₂ s) s₃) :
    Ns S₀ S₁ S₂ S₃ s₀ s₁ s₂ s₃ = 0 := by
  have k : ∀ (r : ℝ) (s : ℝ), HasDerivAt (fun _ : ℝ => r) 0 s := fun r s => hasDerivAt_const s r
  have d0 := e0.hasDerivAt_eq_zero ((((((S₀.hL s₀).neg.add_const (S₁.L s₁)).sub_const (S₂.L s₂)).add_const (S₃.L s₃)).add
    (Qf_deriv (c := c) (S₀.ha s₀) (S₀.hb s₀) (k (S₁.a s₁) _) (k (S₁.b s₁) _) (k (S₂.a s₂) _) (k (S₂.b s₂) _)
      (k (S₃.a s₃) _) (k (S₃.b s₃) _))))
  have d1 := e1.hasDerivAt_eq_zero (((((S₁.hL s₁).const_add (-S₀.L s₀)).sub_const (S₂.L s₂)).add_const (S₃.L s₃)).add
    (Qf_deriv (c := c) (k (S₀.a s₀) _) (k (S₀.b s₀) _) (S₁.ha s₁) (S₁.hb s₁) (k (S₂.a s₂) _) (k (S₂.b s₂) _)
      (k (S₃.a s₃) _) (k (S₃.b s₃) _)))
  have d2 := e2.hasDerivAt_eq_zero ((((S₂.hL s₂).const_sub (-S₀.L s₀ + S₁.L s₁)).add_const (S₃.L s₃)).add
    (Qf_deriv (c := c) (k (S₀.a s₀) _) (k (S₀.b s₀) _) (k (S₁.a s₁) _) (k (S₁.b s₁) _) (S₂.ha s₂) (S₂.hb s₂)
      (k (S₃.a s₃) _) (k (S₃.b s₃) _)))
  have d3 := e3.hasDerivAt_eq_zero (((S₃.hL s₃).const_add (-S₀.L s₀ + S₁.L s₁ - S₂.L s₂)).add
    (Qf_deriv (c := c) (k (S₀.a s₀) _) (k (S₀.b s₀) _) (k (S₁.a s₁) _) (k (S₁.b s₁) _)
      (k (S₂.a s₂) _) (k (S₂.b s₂) _) (S₃.ha s₃) (S₃.hb s₃)))
  unfold Strand.Along at t0 t1 t2 t3
  unfold Ns
  generalize S₀.a s₀ = a₀ at *
  generalize S₀.b s₀ = b₀ at *
  generalize S₁.a s₁ = a₁ at *
  generalize S₁.b s₁ = b₁ at *
  generalize S₂.a s₂ = a₂ at *
  generalize S₂.b s₂ = b₂ at *
  generalize S₃.a s₃ = a₃ at *
  generalize S₃.b s₃ = b₃ at *
  generalize S₀.a' s₀ = p₀ at *
  generalize S₀.b' s₀ = q₀ at *
  generalize S₁.a' s₁ = p₁ at *
  generalize S₁.b' s₁ = q₁ at *
  generalize S₂.a' s₂ = p₂ at *
  generalize S₂.b' s₂ = q₂ at *
  generalize S₃.a' s₃ = p₃ at *
  generalize S₃.b' s₃ = q₃ at *
  have hθ := Real.sin_sq_add_cos_sq θ
  generalize Real.sin θ = σ at *
  generalize Real.cos θ = γ at *
  obtain ⟨z1, z2, z3, z4⟩ := crit_lin (c := c)
    (a := γ * (a₀ - a₁ + a₂ - a₃) + σ * (b₀ - b₁ + b₂ - b₃)) (b := -σ * (a₀ - a₁ + a₂ - a₃) + γ * (b₀ - b₁ + b₂ - b₃))
    (f := γ * (a₀ - b₁ - a₂ + b₃) + σ * (b₀ + a₁ - b₂ - a₃)) (g := -σ * (a₀ - b₁ - a₂ + b₃) + γ * (b₀ + a₁ - b₂ - a₃))
    hc t0.1 t0.2 t1.1 t1.2 t2.1 t2.2 t3.1 t3.2
    (by linear_combination (-4) * d0 +
      ((a₀ - a₁ + a₂ - a₃ + (a₀ - b₁ - a₂ + b₃)) * q₀ - (b₀ - b₁ + b₂ - b₃ + (b₀ + a₁ - b₂ - a₃)) * p₀
        + 2 * c * ((a₀ - a₁ + a₂ - a₃ + (a₀ - b₁ - a₂ + b₃)) * p₀ + (b₀ - b₁ + b₂ - b₃ + (b₀ + a₁ - b₂ - a₃)) * q₀)) * hθ)
    (by linear_combination (-4) * d1 +
      ((a₀ - a₁ + a₂ - a₃ - (b₀ + a₁ - b₂ - a₃)) * q₁ - (b₀ - b₁ + b₂ - b₃ + (a₀ - b₁ - a₂ + b₃)) * p₁
        - 2 * c * ((a₀ - a₁ + a₂ - a₃ - (b₀ + a₁ - b₂ - a₃)) * p₁ + (b₀ - b₁ + b₂ - b₃ + (a₀ - b₁ - a₂ + b₃)) * q₁)) * hθ)
    (by linear_combination (-4) * d2 +
      ((a₀ - a₁ + a₂ - a₃ - (a₀ - b₁ - a₂ + b₃)) * q₂ - (b₀ - b₁ + b₂ - b₃ - (b₀ + a₁ - b₂ - a₃)) * p₂
        + 2 * c * ((a₀ - a₁ + a₂ - a₃ - (a₀ - b₁ - a₂ + b₃)) * p₂ + (b₀ - b₁ + b₂ - b₃ - (b₀ + a₁ - b₂ - a₃)) * q₂)) * hθ)
    (by linear_combination (-4) * d3 +
      ((a₀ - a₁ + a₂ - a₃ + (b₀ + a₁ - b₂ - a₃)) * q₃ - (b₀ - b₁ + b₂ - b₃ - (a₀ - b₁ - a₂ + b₃)) * p₃
        - 2 * c * ((a₀ - a₁ + a₂ - a₃ + (b₀ + a₁ - b₂ - a₃)) * p₃ + (b₀ - b₁ + b₂ - b₃ - (a₀ - b₁ - a₂ + b₃)) * q₃)) * hθ)
  have y1 : a₀ - a₁ + a₂ - a₃ = 0 := by linear_combination γ * z1 - σ * z2 - (a₀ - a₁ + a₂ - a₃) * hθ
  have y2 : b₀ - b₁ + b₂ - b₃ = 0 := by linear_combination σ * z1 + γ * z2 - (b₀ - b₁ + b₂ - b₃) * hθ
  have y3 : a₀ - b₁ - a₂ + b₃ = 0 := by linear_combination γ * z3 - σ * z4 - (a₀ - b₁ - a₂ + b₃) * hθ
  have y4 : b₀ + a₁ - b₂ - a₃ = 0 := by linear_combination σ * z3 + γ * z4 - (b₀ + a₁ - b₂ - a₃) * hθ
  unfold nsq
  rw [y1, y2, y3, y4]; norm_num

/-! ### The extreme value argument -/

theorem Strand.cont_a (S : Strand) : Continuous S.a := continuous_iff_continuousAt.2 fun s => (S.ha s).continuousAt
theorem Strand.cont_b (S : Strand) : Continuous S.b := continuous_iff_continuousAt.2 fun s => (S.hb s).continuousAt
theorem Strand.cont_L (S : Strand) : Continuous S.L := continuous_iff_continuousAt.2 fun s => (S.hL s).continuousAt

theorem Ns_cont (S₀ S₁ S₂ S₃ : Strand) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ => Ns S₀ S₁ S₂ S₃ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have h1 := S₀.cont_a; have h2 := S₀.cont_b
  have h4 := S₁.cont_a; have h5 := S₁.cont_b
  have h7 := S₂.cont_a; have h8 := S₂.cont_b
  have h10 := S₃.cont_a; have h11 := S₃.cont_b
  unfold Ns nsq
  fun_prop

theorem En_cont (c : ℝ) (S₀ S₁ S₂ S₃ : Strand) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ => En c S₀ S₁ S₂ S₃ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have h1 := S₀.cont_a; have h2 := S₀.cont_b; have h3 := S₀.cont_L
  have h4 := S₁.cont_a; have h5 := S₁.cont_b; have h6 := S₁.cont_L
  have h7 := S₂.cont_a; have h8 := S₂.cont_b; have h9 := S₂.cont_L
  have h10 := S₃.cont_a; have h11 := S₃.cont_b; have h12 := S₃.cont_L
  unfold En Qf qf nsq
  fun_prop

/-- **The extreme value argument.**  If the functional without the quadratic term is `G(s₀)` up to `δ` and up to an eighth
of `Ns`, and if no point of the region is a square, then `c G` has no interior maximum that is larger than the values at the
ends of the interval by more than `4 δ`. -/
theorem extremum {c : ℝ} (hc : c = 1 ∨ c = -1) {S₀ S₁ S₂ S₃ : Strand} {x z l₁ r₁ l₂ r₂ l₃ r₃ m δ : ℝ} {G : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hm : 24 * δ < m)
    (hs : ∀ s₀ ∈ Icc x z, ∀ s₁ ∈ Icc (s₀ + l₁) (s₀ + r₁), ∀ s₂ ∈ Icc (s₀ + l₂) (s₀ + r₂), ∀ s₃ ∈ Icc (s₀ + l₃) (s₀ + r₃),
      Ns S₀ S₁ S₂ S₃ s₀ s₁ s₂ s₃ ≤ m → s₁ ∈ Ioo (s₀ + l₁) (s₀ + r₁) ∧ s₂ ∈ Ioo (s₀ + l₂) (s₀ + r₂) ∧
        s₃ ∈ Ioo (s₀ + l₃) (s₀ + r₃) ∧ (∃ θ, S₀.Along θ s₀ ∧ S₁.Along θ s₁ ∧ S₂.Along θ s₂ ∧ S₃.Along θ s₃) ∧
        |En 0 S₀ S₁ S₂ S₃ s₀ s₁ s₂ s₃ - G s₀| ≤ δ + Ns S₀ S₁ S₂ S₃ s₀ s₁ s₂ s₃ / 8)
    (hcen : ∀ s₀ ∈ Icc x z, ∃ s₁ ∈ Icc (s₀ + l₁) (s₀ + r₁), ∃ s₂ ∈ Icc (s₀ + l₂) (s₀ + r₂), ∃ s₃ ∈ Icc (s₀ + l₃) (s₀ + r₃),
      Ns S₀ S₁ S₂ S₃ s₀ s₁ s₂ s₃ ≤ δ)
    (hno : ∀ s₀ ∈ Icc x z, ∀ s₁ ∈ Icc (s₀ + l₁) (s₀ + r₁), ∀ s₂ ∈ Icc (s₀ + l₂) (s₀ + r₂),
      ∀ s₃ ∈ Icc (s₀ + l₃) (s₀ + r₃), Ns S₀ S₁ S₂ S₃ s₀ s₁ s₂ s₃ ≠ 0) {y : ℝ} (hy : y ∈ Icc x z) :
    c * G y ≤ max (c * G x) (c * G z) + 4 * δ := by
  by_contra hcon
  push Not at hcon
  have gx := lt_of_le_of_lt (add_le_add_left (le_max_left (c * G x) (c * G z)) _) hcon
  have gz := lt_of_le_of_lt (add_le_add_left (le_max_right (c * G x) (c * G z)) _) hcon
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hca : |c| = 1 := by rcases hc with rfl | rfl <;> norm_num
  set f : ℝ × ℝ × ℝ × ℝ → ℝ := fun p => c * En c S₀ S₁ S₂ S₃ p.1 p.2.1 p.2.2.1 p.2.2.2 with hf
  set N : ℝ × ℝ × ℝ × ℝ → ℝ := fun p => Ns S₀ S₁ S₂ S₃ p.1 p.2.1 p.2.2.1 p.2.2.2 with hN
  have hNc : Continuous N := Ns_cont S₀ S₁ S₂ S₃
  have hfc : Continuous f := (En_cont c S₀ S₁ S₂ S₃).const_mul c
  have N0 : ∀ p, 0 ≤ N p := fun p => nsq_nonneg _ _ _ _ _ _ _ _
  set K : Set (ℝ × ℝ × ℝ × ℝ) := {p | (x ≤ p.1 ∧ p.1 ≤ z) ∧ (p.1 + l₁ ≤ p.2.1 ∧ p.2.1 ≤ p.1 + r₁) ∧
    (p.1 + l₂ ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.1 + r₂) ∧ (p.1 + l₃ ≤ p.2.2.2 ∧ p.2.2.2 ≤ p.1 + r₃) ∧ N p ≤ m} with hK
  have Kc : IsCompact K := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) :
      IsCompact (Icc x z ×ˢ Icc (x + l₁) (z + r₁) ×ˢ Icc (x + l₂) (z + r₂) ×ˢ Icc (x + l₃) (z + r₃))).of_isClosed_subset ?_ ?_
    · simp only [hK, ofPred_and]
      repeat' apply IsClosed.inter
      all_goals exact isClosed_le (by fun_prop) (by fun_prop)
    · rintro ⟨p0, p1, p2, p3⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩, -⟩
      simp only at h1 h2 h3 h4 h5 h6 h7 h8
      refine ⟨⟨h1, h2⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith
  -- the two bounds
  have feq : ∀ p, f p = c * En 0 S₀ S₁ S₂ S₃ p.1 p.2.1 p.2.2.1 p.2.2.2 - N p / 4 := by
    intro p
    simp only [hf, hN]
    rw [En_eq]
    linear_combination (-(Ns S₀ S₁ S₂ S₃ p.1 p.2.1 p.2.2.1 p.2.2.2) / 4) * hcc
  have near : ∀ p ∈ K, |c * En 0 S₀ S₁ S₂ S₃ p.1 p.2.1 p.2.2.1 p.2.2.2 - c * G p.1| ≤ δ + N p / 8 := by
    rintro p ⟨h0, h1, h2, h3, h4⟩
    rw [← mul_sub, abs_mul, hca, one_mul]
    exact (hs p.1 h0 p.2.1 h1 p.2.2.1 h2 p.2.2.2 h3 h4).2.2.2.2
  have up : ∀ p ∈ K, f p ≤ c * G p.1 + δ - N p / 8 := by
    intro p hp
    have := (abs_le.1 (near p hp)).2
    rw [feq]; linarith
  have low : ∀ s ∈ Icc x z, ∃ p ∈ K, c * G s - 2 * δ ≤ f p := by
    intro s hs'
    obtain ⟨s1, h1, s2, h2, s3, h3, h4⟩ := hcen s hs'
    have hp : (s, s1, s2, s3) ∈ K := ⟨hs', h1, h2, h3, h4.trans (by linarith)⟩
    refine ⟨(s, s1, s2, s3), hp, ?_⟩
    have := (abs_le.1 (near _ hp)).1
    have h5 : N (s, s1, s2, s3) ≤ δ := h4
    rw [feq]; simp only at this ⊢; linarith
  obtain ⟨p0, hp0, hp1⟩ := low y hy
  obtain ⟨q, hq, hmax⟩ := Kc.exists_isMaxOn ⟨p0, hp0⟩ hfc.continuousOn
  have hq1 : c * G y - 2 * δ ≤ f q := hp1.trans (hmax hp0)
  have hq2 := up q hq
  have hq3 := N0 q
  obtain ⟨p1, hp1, hp2⟩ := low q.1 hq.1
  have hq4 : c * G q.1 - 2 * δ ≤ f q := hp2.trans (hmax hp1)
  have hq5 : N q < m := by linarith
  have nx : q.1 ≠ x := fun h => by rw [h] at hq2; linarith
  have nz : q.1 ≠ z := fun h => by rw [h] at hq2; linarith
  obtain ⟨h0, h1, h2, h3, h4⟩ := hq
  obtain ⟨o1, o2, o3, ⟨θ, t0, t1, t2, t3⟩, -⟩ := hs q.1 h0 q.2.1 h1 q.2.2.1 h2 q.2.2.2 h3 h4
  have hloc : IsLocalMax f q := by
    have e : ∀ᶠ p in 𝓝 q, p ∈ K := by
      have a1 : ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 q, x < p.1 :=
        continuousAt_const.eventually_lt (by fun_prop) (lt_of_le_of_ne h0.1 nx.symm)
      have a2 : ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 q, p.1 < z :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (lt_of_le_of_ne h0.2 nz)
      have a3 : ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 q, p.1 + l₁ < p.2.1 := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) o1.1
      have a4 : ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 q, p.2.1 < p.1 + r₁ := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) o1.2
      have a5 : ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 q, p.1 + l₂ < p.2.2.1 := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) o2.1
      have a6 : ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 q, p.2.2.1 < p.1 + r₂ := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) o2.2
      have a7 : ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 q, p.1 + l₃ < p.2.2.2 := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) o3.1
      have a8 : ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 q, p.2.2.2 < p.1 + r₃ := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) o3.2
      have a9 : ∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 q, N p < m := hNc.continuousAt.eventually_lt continuousAt_const hq5
      filter_upwards [a1, a2, a3, a4, a5, a6, a7, a8, a9] with p b1 b2 b3 b4 b5 b6 b7 b8 b9
      exact ⟨⟨b1.le, b2.le⟩, ⟨b3.le, b4.le⟩, ⟨b5.le, b6.le⟩, ⟨b7.le, b8.le⟩, b9.le⟩
    filter_upwards [e] with p hp using hmax hp
  have conv : ∀ {g : ℝ → ℝ} {s : ℝ}, IsLocalMax (fun t => c * g t) s → IsLocalExtr g s := by
    intro g s h
    rcases hc with rfl | rfl
    · refine Or.inr (show IsLocalMax g s from ?_)
      simpa using h
    · refine Or.inl (show IsLocalMin g s from ?_)
      simpa using h.neg
  refine hno q.1 h0 q.2.1 h1 q.2.2.1 h2 q.2.2.2 h3 (crit_square hc t0 t1 t2 t3 (conv ?_) (conv ?_) (conv ?_) (conv ?_))
  · exact IsLocalMax.comp_continuous (g := fun t : ℝ => (t, q.2.1, q.2.2.1, q.2.2.2)) (b := q.1) hloc (by fun_prop)
  · exact IsLocalMax.comp_continuous (g := fun t : ℝ => (q.1, t, q.2.2.1, q.2.2.2)) (b := q.2.1) hloc (by fun_prop)
  · exact IsLocalMax.comp_continuous (g := fun t : ℝ => (q.1, q.2.1, t, q.2.2.2)) (b := q.2.2.1) hloc (by fun_prop)
  · exact IsLocalMax.comp_continuous (g := fun t : ℝ => (q.1, q.2.1, q.2.2.1, t)) (b := q.2.2.2) hloc (by fun_prop)

/-! ### Local estimates -/

theorem mv {f f' : ℝ → ℝ} {C u v : ℝ} (h : ∀ t ∈ uIcc u v, HasDerivAt f (f' t) t) (hC : ∀ t ∈ uIcc u v, |f' t| ≤ C) :
    |f v - f u| ≤ C * |v - u| := by
  have := (convex_uIcc u v).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := C)
    (fun t ht => (h t ht).hasDerivWithinAt) (fun t ht => by simpa using hC t ht) left_mem_uIcc right_mem_uIcc
  simpa using this

theorem sin_sub_self {x : ℝ} (h : |x| ≤ 1) : |Real.sin x - x| ≤ |x| ^ 3 := by
  have h1 := Real.sin_bound h
  have h0 := abs_nonneg x
  have h2 : |x| ^ 5 ≤ |x| ^ 3 := pow_le_pow_of_le_one h0 h (by norm_num)
  have h3 : |x ^ 3| = |x| ^ 3 := abs_pow _ _
  have h4 : |Real.sin x - x| ≤ |Real.sin x - (x - x ^ 3 / 6)| + |x ^ 3| / 6 := by
    have := abs_sub (Real.sin x - (x - x ^ 3 / 6)) (x ^ 3 / 6)
    rw [abs_div, abs_of_pos (show (0:ℝ) < 6 by norm_num)] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  rw [h3] at h4
  have := pow_nonneg h0 3
  linarith

theorem one_sub_cos {x : ℝ} : 0 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x ^ 2 / 2 :=
  ⟨by linarith [Real.cos_le_one x], by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]⟩

/-- The data of a strand near the point `u`, in the frame of the tangent of `Γ` at `u`.  `θ` is the tangent angle, `κ = θ'`, `w` the
length element of the parallel curve, `b` the slope, `(x, y)` the coordinates.  The other functions are the integrals which occur in
the expansion. -/
structure Loc (K Λ h ω u : ℝ) (θ κ b w x y V Y H F : ℝ → ℝ) : Prop where
  dθ : ∀ s, HasDerivAt θ (κ s) s
  dx : ∀ s, HasDerivAt x (w s * Real.cos (θ s) - b s * Real.sin (θ s)) s
  dy : ∀ s, HasDerivAt y (w s * Real.sin (θ s) + b s * Real.cos (θ s)) s
  dV : ∀ s, HasDerivAt V (w s * (1 - Real.cos (θ s)) + b s * Real.sin (θ s)) s
  dY : ∀ s, HasDerivAt Y (y s * (w s * Real.cos (θ s) - b s * Real.sin (θ s))) s
  dH : ∀ s, HasDerivAt H (θ s ^ 2 / 2 + b s * θ s) s
  dF : ∀ s, HasDerivAt F (θ s + b s) s
  θ0 : θ u = 0
  x0 : x u = 0
  y0 : y u = 0
  V0 : V u = 0
  Y0 : Y u = 0
  H0 : H u = 0
  F0 : F u = 0
  bκ : ∀ s, |κ s| ≤ K
  bb : ∀ s ∈ Icc (u - h) (u + 2 * h), |b s| ≤ Λ * h
  bw : ∀ s ∈ Icc (u - h) (u + 2 * h), |w s - 1| ≤ ω

/-- The smallness conditions of the local estimates. -/
structure Small (K Λ B h ω : ℝ) : Prop where
  hK : 0 ≤ K
  hΛ : 0 ≤ Λ
  hB : B = K + Λ + 1
  h0 : 0 < h
  hh : B ^ 2 * h ≤ 1 / 1000
  ω0 : 0 ≤ ω
  hω : ω ≤ 1 / 100

/-- The smallness conditions can be satisfied. -/
example : Small 1 1 3 (1 / 9000) (1 / 100) := by constructor <;> norm_num

namespace Small

variable {K Λ B h ω : ℝ}

theorem B1 (S : Small K Λ B h ω) : 1 ≤ B := by have := S.hK; have := S.hΛ; have := S.hB; linarith
theorem KB (S : Small K Λ B h ω) : K ≤ B := by have := S.hΛ; have := S.hB; linarith
theorem LB (S : Small K Λ B h ω) : Λ ≤ B := by have := S.hK; have := S.hB; linarith
theorem Bh (S : Small K Λ B h ω) : B * h ≤ 1 / 1000 := by
  have h1 := S.B1
  have h2 := S.hh
  have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (zero_le_one.trans h1) S.h0.le)
  nlinarith
theorem h1 (S : Small K Λ B h ω) : h ≤ 1 / 1000 := by
  have h1 := S.B1
  have h2 := S.Bh
  have h3 := mul_le_mul_of_nonneg_right h1 S.h0.le
  linarith

end Small

namespace Loc

variable {K Λ B h ω u : ℝ} {θ κ b w x y V Y H F : ℝ → ℝ}

theorem sub_le {h u s : ℝ} (hs : s ∈ Icc (u - h) (u + 2 * h)) (h0 : 0 < h) : |s - u| ≤ 2 * h :=
  abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem mem_of {h u s t r : ℝ} (hs : s ∈ Icc (u - h) (u + 2 * h)) (ht : t ∈ Icc (u - h) (u + 2 * h)) (hr : r ∈ uIcc s t) :
    r ∈ Icc (u - h) (u + 2 * h) :=
  (convex_Icc _ _).ordConnected.uIcc_subset hs ht hr

theorem mem_u {h u : ℝ} (h0 : 0 < h) : u ∈ Icc (u - h) (u + 2 * h) := ⟨by linarith, by linarith⟩

theorem θ_le (L : Loc K Λ h ω u θ κ b w x y V Y H F) (S : Small K Λ B h ω) (s : ℝ) : |θ s| ≤ B * |s - u| := by
  have := mv (u := u) (v := s) (fun t _ => L.dθ t) (fun t _ => L.bκ t)
  rw [L.θ0, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right S.KB (abs_nonneg _))

/-- The pointwise bounds on the window. -/
theorem pt (L : Loc K Λ h ω u θ κ b w x y V Y H F) (S : Small K Λ B h ω) {s : ℝ} (hs : s ∈ Icc (u - h) (u + 2 * h)) :
    |θ s| ≤ 2 * (B * h) ∧ |b s| ≤ B * h ∧ |w s - 1| ≤ ω ∧ |w s| ≤ 101 / 100 ∧ |Real.sin (θ s)| ≤ 2 * (B * h) ∧
      |1 - Real.cos (θ s)| ≤ 2 * (B * h) ^ 2 := by
  have h1 := L.θ_le S s
  have h2 := sub_le hs S.h0
  have hB := S.B1
  have hθ : |θ s| ≤ 2 * (B * h) := by
    have := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hB)
    linarith
  refine ⟨hθ, (L.bb s hs).trans (mul_le_mul_of_nonneg_right S.LB S.h0.le), L.bw s hs, ?_, Real.abs_sin_le_abs.trans hθ, ?_⟩
  · have h3 := abs_le.1 (L.bw s hs)
    have := S.hω
    rw [abs_le]; constructor <;> linarith
  · rw [abs_of_nonneg one_sub_cos.1]
    refine one_sub_cos.2.trans ?_
    have := pow_le_pow_left₀ (abs_nonneg _) hθ 2
    rw [sq_abs] at this
    linarith


/-- The bounds of the derivatives on the window. -/
theorem der (L : Loc K Λ h ω u θ κ b w x y V Y H F) (S : Small K Λ B h ω) {s : ℝ} (hs : s ∈ Icc (u - h) (u + 2 * h)) :
    |w s * Real.cos (θ s) - b s * Real.sin (θ s) - 1| ≤ ω + 5 * (B * h) ^ 2 ∧
    |w s * Real.sin (θ s) + b s * Real.cos (θ s)| ≤ 4 * (B * h) ∧
    |w s * (1 - Real.cos (θ s)) + b s * Real.sin (θ s)| ≤ 5 * (B * h) ^ 2 ∧
    |θ s ^ 2 / 2 + b s * θ s| ≤ 4 * (B * h) ^ 2 ∧ |θ s + b s| ≤ 3 * (B * h) ∧
    |w s * (1 - Real.cos (θ s)) + b s * Real.sin (θ s) - (θ s ^ 2 / 2 + b s * θ s)| ≤ 2 * (B * h) ^ 2 * (ω + h) ∧
    |w s * Real.sin (θ s) + b s * Real.cos (θ s) - (θ s + b s)| ≤ 2 * (B * h) * (ω + h) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := L.pt S hs
  have hB := S.Bh
  have hBB := S.hh
  have hh := S.h0
  have hω := S.ω0
  have hω' := S.hω
  have B0 : 0 ≤ B * h := mul_nonneg (zero_le_one.trans S.B1) hh.le
  have hθ1 : |θ s| ≤ 1 := h1.trans (by linarith)
  have h7 := (sin_sub_self hθ1).trans (pow_le_pow_left₀ (abs_nonneg _) h1 3)
  have h8 := (Real.cos_bound hθ1).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h1 4) (by norm_num))
  have hBh : (B * h) ^ 2 ≤ h / 1000 := by nlinarith
  set β := B * h with hβ
  have p1 : ∀ {a b p q : ℝ}, |a| ≤ p → |b| ≤ q → |a * b| ≤ p * q := fun {a b p q} ha hb => by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hc1 : |Real.cos (θ s)| ≤ 1 := Real.abs_cos_le_one _
  have a1 := abs_le.1 (p1 h4 h6)
  have a2 := abs_le.1 (p1 h2 h5)
  have a3 := abs_le.1 h3
  have a4 := abs_le.1 (p1 h4 h5)
  have a5 := abs_le.1 (p1 h2 hc1)
  have a6 := abs_le.1 (p1 h1 h1)
  have a7 := abs_le.1 (p1 h2 h1)
  have a8 := abs_le.1 h1
  have a9 := abs_le.1 h2
  have a10 := abs_le.1 (p1 h3 h6)
  have a11 := abs_le.1 h8
  have a12 := abs_le.1 (p1 h2 h7)
  have a13 := abs_le.1 h7
  have a14 := abs_le.1 (p1 h3 h5)
  have a15 := abs_le.1 (p1 h2 h6)
  have b2 : 0 ≤ β ^ 2 := sq_nonneg _
  have b3 : β ^ 3 ≤ β ^ 2 * (1 / 1000) := by
    have := mul_le_mul_of_nonneg_left hB b2
    linarith [show β ^ 3 = β ^ 2 * β by ring]
  have b30 : 0 ≤ β ^ 3 := pow_nonneg B0 3
  have b4 : β ^ 4 ≤ β ^ 2 * (h / 1000) := by
    have := mul_le_mul_of_nonneg_left hBh b2
    linarith [show β ^ 4 = β ^ 2 * β ^ 2 by ring]
  have b5 : β ^ 3 ≤ β * (h / 1000) := by
    have := mul_le_mul_of_nonneg_left hBh B0
    linarith [show β ^ 3 = β * β ^ 2 by ring]
  have b6 : 0 ≤ β * h := mul_nonneg B0 hh.le
  have b7 : 0 ≤ β ^ 2 * h := mul_nonneg b2 hh.le
  have b8 : 0 ≤ β * ω := mul_nonneg B0 hω
  have b9 : 0 ≤ β ^ 2 * ω := mul_nonneg b2 hω
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> ring_nf at * <;> linarith

theorem mono_x (L : Loc K Λ h ω u θ κ b w x y V Y H F) (S : Small K Λ B h ω) {s t : ℝ}
    (hs : s ∈ Icc (u - h) (u + 2 * h)) (ht : t ∈ Icc (u - h) (u + 2 * h)) :
    |(x t - x s) - (t - s)| ≤ (ω + 5 * (B * h) ^ 2) * |t - s| := by
  have := mv (f := fun r => x r - r) (u := s) (v := t) (fun r _ => (L.dx r).sub (hasDerivAt_id r))
    (fun r hr => (L.der S (mem_of hs ht hr)).1)
  rwa [show x t - t - (x s - s) = (x t - x s) - (t - s) by ring] at this

theorem small2 (S : Small K Λ B h ω) : ω + 5 * (B * h) ^ 2 ≤ 1 / 50 := by
  have h1 := S.Bh
  have h2 := S.hω
  have B0 : 0 ≤ B * h := mul_nonneg (zero_le_one.trans S.B1) S.h0.le
  nlinarith

theorem inv_x (L : Loc K Λ h ω u θ κ b w x y V Y H F) (S : Small K Λ B h ω) {s t : ℝ}
    (hs : s ∈ Icc (u - h) (u + 2 * h)) (ht : t ∈ Icc (u - h) (u + 2 * h)) : |t - s| ≤ 50 / 49 * |x t - x s| := by
  have h1 := (L.mono_x S hs ht).trans (mul_le_mul_of_nonneg_right (small2 S) (abs_nonneg _))
  have h2 := abs_sub_abs_le_abs_sub (t - s) (x t - x s)
  rw [abs_sub_comm (t - s)] at h2
  linarith

theorem lip_y (L : Loc K Λ h ω u θ κ b w x y V Y H F) (S : Small K Λ B h ω) {s t : ℝ}
    (hs : s ∈ Icc (u - h) (u + 2 * h)) (ht : t ∈ Icc (u - h) (u + 2 * h)) : |y t - y s| ≤ 4 * (B * h) * |t - s| :=
  mv (fun r _ => L.dy r) (fun _ hr => (L.der S (mem_of hs ht hr)).2.1)

theorem lip_V (L : Loc K Λ h ω u θ κ b w x y V Y H F) (S : Small K Λ B h ω) {s t : ℝ}
    (hs : s ∈ Icc (u - h) (u + 2 * h)) (ht : t ∈ Icc (u - h) (u + 2 * h)) : |V t - V s| ≤ 5 * (B * h) ^ 2 * |t - s| :=
  mv (fun r _ => L.dV r) (fun _ hr => (L.der S (mem_of hs ht hr)).2.2.1)

theorem lip_H (L : Loc K Λ h ω u θ κ b w x y V Y H F) (S : Small K Λ B h ω) {s t : ℝ}
    (hs : s ∈ Icc (u - h) (u + 2 * h)) (ht : t ∈ Icc (u - h) (u + 2 * h)) : |H t - H s| ≤ 4 * (B * h) ^ 2 * |t - s| :=
  mv (fun r _ => L.dH r) (fun _ hr => (L.der S (mem_of hs ht hr)).2.2.2.1)

theorem lip_F (L : Loc K Λ h ω u θ κ b w x y V Y H F) (S : Small K Λ B h ω) {s t : ℝ}
    (hs : s ∈ Icc (u - h) (u + 2 * h)) (ht : t ∈ Icc (u - h) (u + 2 * h)) : |F t - F s| ≤ 3 * (B * h) * |t - s| :=
  mv (fun r _ => L.dF r) (fun _ hr => (L.der S (mem_of hs ht hr)).2.2.2.2.1)

theorem VH (L : Loc K Λ h ω u θ κ b w x y V Y H F) (S : Small K Λ B h ω) {t : ℝ}
    (ht : t ∈ Icc (u - h) (u + 2 * h)) : |V t - H t| ≤ 2 * (B * h) ^ 2 * (ω + h) * |t - u| := by
  have := mv (f := fun r => V r - H r) (u := u) (v := t) (fun r _ => (L.dV r).sub (L.dH r))
    (fun _ hr => (L.der S (mem_of (mem_u S.h0) ht hr)).2.2.2.2.2.1)
  simpa [L.V0, L.H0] using this

theorem yF (L : Loc K Λ h ω u θ κ b w x y V Y H F) (S : Small K Λ B h ω) {t : ℝ}
    (ht : t ∈ Icc (u - h) (u + 2 * h)) : |y t - F t| ≤ 2 * (B * h) * (ω + h) * |t - u| := by
  have := mv (f := fun r => y r - F r) (u := u) (v := t) (fun r _ => (L.dy r).sub (L.dF r))
    (fun _ hr => (L.der S (mem_of (mem_u S.h0) ht hr)).2.2.2.2.2.2)
  simpa [L.y0, L.F0] using this

/-- The integral of `y dx` over a short interval. -/
theorem lip_Y (L : Loc K Λ h ω u θ κ b w x y V Y H F) (S : Small K Λ B h ω) {s t : ℝ}
    (hs : s ∈ Icc (u - h) (u + 2 * h)) (ht : t ∈ Icc (u - h) (u + 2 * h)) :
    |Y t - Y s - y s * (x t - x s)| ≤ 5 * (B * h) * |t - s| ^ 2 := by
  have B0 : 0 ≤ B * h := mul_nonneg (zero_le_one.trans S.B1) S.h0.le
  have := mv (f := fun r => Y r - y s * x r) (u := s) (v := t) (C := 5 * (B * h) * |t - s|)
    (fun r _ => (L.dY r).sub ((L.dx r).const_mul (y s))) (fun r hr => by
      have hr' := mem_of hs ht hr
      have h1 := L.lip_y S hs hr'
      have h2 := abs_le.1 (((L.der S hr').1).trans (small2 S))
      have h3 : |r - s| ≤ |t - s| := by
        have := abs_sub_left_of_mem_uIcc hr
        simpa [abs_sub_comm] using this
      rw [← sub_mul, abs_mul]
      have h4 : |w r * Real.cos (θ r) - b r * Real.sin (θ r)| ≤ 51 / 50 := by
        rw [abs_le]; constructor <;> linarith
      calc _ ≤ 4 * (B * h) * |t - s| * (51 / 50) :=
            mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h3 (by linarith))) h4 (abs_nonneg _)
              (mul_nonneg (by linarith) (abs_nonneg _))
        _ ≤ 5 * (B * h) * |t - s| := by nlinarith [mul_nonneg B0 (abs_nonneg (t - s))])
  calc _ = |Y t - y s * x t - (Y s - y s * x s)| := by congr 1; ring
    _ ≤ _ := this
    _ = _ := by ring

end Loc

/-! ### The expansion of the functional -/

/-- The remainder of the expansion, as a polynomial in the normalised variables. -/
noncomputable def Rem (v : Fin 17 → ℝ) : ℝ :=
  let h := v 0; let X1 := v 1; let X2 := v 2; let X3 := v 3; let eta := v 4; let ze := v 5; let xi := v 6; let al := v 7;
  let be := v 8; let ga := v 9; let al3 := v 10; let be3 := v 11; let ga3 := v 12; let mu := v 13; let mu3 := v 14; let v3 := v 15;
  -X1*al^2/8 + X1*ga*h^2/4 - X1*ga3*h^2/4 - X1*xi/4 - X1*ze/4 + 3*X2*al^2/8 - 3*X2*ga*h^2/4 - X2*ga3*h^2/4 - X2*xi/4
    + 3*X2*ze/4 - X3*al^2/8 + X3*ga*h^2/4 + 3*X3*ga3*h^2/4 + 3*X3*xi/4 - X3*ze/4 - al^3/8 + al^2*al3*h/8 - al^2*be*h^2/8
    + al^2*be3*h^2/8 + al^2*eta/4 - al^2*ga3*h^3/4 - al^2*h*xi/4 + al^2*h*ze/4 + al*ga*h^2/4 + al*ga3*h^2/4 + al*xi/4
    + al*ze/4 - al3*ga*h^3/4 - al3*ga3*h^3/4 + al3*h*xi/4 + al3*h*ze/4 + be*ga*h^4/4 + be*ga3*h^4/4 + be*h^2*xi/4
    + be*h^2*ze/4 + be/2 - be3*ga*h^4/4 - be3*ga3*h^4/4 + be3*h^2*xi/4 + be3*h^2*ze/4 - be3/2 - eta*ga*h^2/2
    + eta*ga3*h^2/2 + eta*xi/2 - eta*ze/2 + ga*ga3*h^5/2 + ga*h^3*xi/2 - ga*h^3*ze/2 + mu - mu3 - v3

theorem Rem_bdd (M : ℝ) : ∃ C, 0 ≤ C ∧ ∀ v : Fin 17 → ℝ, (∀ i, |v i| ≤ M) → |Rem v| ≤ C := by
  have hc : Continuous Rem := by unfold Rem; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_univ_pi (fun _ : Fin 17 => isCompact_Icc (a := -M) (b := M))).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|C|, abs_nonneg _, fun v hv => (hC v fun i _ => abs_le.1 (hv i)).trans (le_abs_self C)⟩

/-- The functional in the local frame. -/
noncomputable def Eloc (h x₁ y₁ Y₁ x₂ y₂ Y₂ V₂ θ₂ c₂ σ₂ x₃ y₃ Y₃ V₃ θ₃ c₃ σ₃ : ℝ) : ℝ :=
  Y₂ - Y₁ - Y₃ + (x₁ * y₁ - x₂ * y₂ + x₃ * y₃) / 2 - h / 2 * (x₂ * c₂ + y₂ * σ₂ - x₃ * c₃ - y₃ * σ₃) + h * (x₂ - x₃)
    + h * (V₂ - V₃) - h ^ 2 / 2 * (θ₂ - θ₃) + qf 0 0 x₁ y₁ (x₂ - h * σ₂) (y₂ + h * c₂) (x₃ - h * σ₃) (y₃ + h * c₃)

theorem abs_div_pow {a M h : ℝ} (hh : 0 < h) (n : ℕ) (ha : |a| ≤ M * h ^ n) : |a / h ^ n| ≤ M := by
  rw [abs_div, abs_of_pos (pow_pos hh n), div_le_iff₀ (pow_pos hh n)]; exact ha

/-- **Expansion of the functional**, up to an error of fifth order. -/
theorem Eloc_expand (M : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {h x₁ y₁ Y₁ x₂ y₂ Y₂ V₂ θ₂ c₂ σ₂ x₃ y₃ Y₃ V₃ θ₃ c₃ σ₃ : ℝ}, 0 < h → h ≤ M →
    |x₁ - h| ≤ M * h ^ 2 → |x₂ - h| ≤ M * h ^ 2 → |x₃| ≤ M * h ^ 2 → |y₂| ≤ M * h ^ 2 → |y₁ - y₂| ≤ M * h ^ 3 →
    |y₃| ≤ M * h ^ 3 → |θ₂| ≤ M * h ^ 1 → |σ₂ - θ₂| ≤ M * h ^ 3 → |c₂ - (1 - θ₂ ^ 2 / 2)| ≤ M * h ^ 4 → |θ₃| ≤ M * h ^ 2 →
    |σ₃ - θ₃| ≤ M * h ^ 3 → |c₃ - 1| ≤ M * h ^ 4 → |Y₂ - Y₁ - y₁ * (x₂ - x₁)| ≤ M * h ^ 5 → |Y₃| ≤ M * h ^ 5 →
    |V₃| ≤ M * h ^ 4 →
    |Eloc h x₁ y₁ Y₁ x₂ y₂ Y₂ V₂ θ₂ c₂ σ₂ x₃ y₃ Y₃ V₃ θ₃ c₃ σ₃ - (h ^ 2 / 2 + h * V₂ - y₂ ^ 2 / 2
      + (0 - y₁ - (x₂ - h * σ₂) + (y₃ + h * c₃)) * (0 + x₁ - (y₂ + h * c₂) - (x₃ - h * σ₃)) / 4)| ≤ C * h ^ 5 := by
  obtain ⟨C, C0, hC⟩ := Rem_bdd M
  refine ⟨C, C0, ?_⟩
  intro h x₁ y₁ Y₁ x₂ y₂ Y₂ V₂ θ₂ c₂ σ₂ x₃ y₃ Y₃ V₃ θ₃ c₃ σ₃ hh hM h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have M0 : 0 ≤ M := hh.le.trans hM
  have hb := hC ![h, (x₁ - h) / h ^ 2, (x₂ - h) / h ^ 2, x₃ / h ^ 2, y₂ / h ^ 2, (y₁ - y₂) / h ^ 3, y₃ / h ^ 3, θ₂ / h ^ 1,
    (σ₂ - θ₂) / h ^ 3, (c₂ - (1 - θ₂ ^ 2 / 2)) / h ^ 4, θ₃ / h ^ 2, (σ₃ - θ₃) / h ^ 3, (c₃ - 1) / h ^ 4,
    (Y₂ - Y₁ - y₁ * (x₂ - x₁)) / h ^ 5, Y₃ / h ^ 5, V₃ / h ^ 4, 0] (by
      intro i
      fin_cases i
      · exact (abs_of_pos hh).le.trans hM
      · exact abs_div_pow hh 2 h1
      · exact abs_div_pow hh 2 h2
      · exact abs_div_pow hh 2 h3
      · exact abs_div_pow hh 2 h4
      · exact abs_div_pow hh 3 h5
      · exact abs_div_pow hh 3 h6
      · exact abs_div_pow hh 1 h7
      · exact abs_div_pow hh 3 h8
      · exact abs_div_pow hh 4 h9
      · exact abs_div_pow hh 2 h10
      · exact abs_div_pow hh 3 h11
      · exact abs_div_pow hh 4 h12
      · exact abs_div_pow hh 5 h13
      · exact abs_div_pow hh 5 h14
      · exact abs_div_pow hh 4 h15
      · simpa using M0)
  have key : ∀ X1 X2 X3 eta ze xi al be ga al3 be3 ga3 mu mu3 v3 : ℝ,
      x₁ = h + X1 * h ^ 2 → x₂ = h + X2 * h ^ 2 → x₃ = X3 * h ^ 2 → y₂ = eta * h ^ 2 → y₁ = y₂ + ze * h ^ 3 → y₃ = xi * h ^ 3 →
      θ₂ = al * h ^ 1 → σ₂ = θ₂ + be * h ^ 3 → c₂ = 1 - θ₂ ^ 2 / 2 + ga * h ^ 4 → θ₃ = al3 * h ^ 2 → σ₃ = θ₃ + be3 * h ^ 3 →
      c₃ = 1 + ga3 * h ^ 4 → Y₂ = Y₁ + y₁ * (x₂ - x₁) + mu * h ^ 5 → Y₃ = mu3 * h ^ 5 → V₃ = v3 * h ^ 4 →
      Eloc h x₁ y₁ Y₁ x₂ y₂ Y₂ V₂ θ₂ c₂ σ₂ x₃ y₃ Y₃ V₃ θ₃ c₃ σ₃ - (h ^ 2 / 2 + h * V₂ - y₂ ^ 2 / 2
      + (0 - y₁ - (x₂ - h * σ₂) + (y₃ + h * c₃)) * (0 + x₁ - (y₂ + h * c₂) - (x₃ - h * σ₃)) / 4)
        = Rem ![h, X1, X2, X3, eta, ze, xi, al, be, ga, al3, be3, ga3, mu, mu3, v3, 0] * h ^ 5 := by
    intro X1 X2 X3 eta ze xi al be ga al3 be3 ga3 mu mu3 v3 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
    rw [e13, e14, e15, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]
    simp only [Eloc, qf, Rem, Matrix.cons_val]
    ring
  have hn := hh.ne'
  have dv : ∀ (a : ℝ) (n : ℕ), a / h ^ n * h ^ n = a := fun a n => div_mul_cancel₀ a (pow_ne_zero n hn)
  have k2 := key ((x₁ - h) / h ^ 2) ((x₂ - h) / h ^ 2) (x₃ / h ^ 2) (y₂ / h ^ 2) ((y₁ - y₂) / h ^ 3) (y₃ / h ^ 3) (θ₂ / h ^ 1)
    ((σ₂ - θ₂) / h ^ 3) ((c₂ - (1 - θ₂ ^ 2 / 2)) / h ^ 4) (θ₃ / h ^ 2) ((σ₃ - θ₃) / h ^ 3) ((c₃ - 1) / h ^ 4)
    ((Y₂ - Y₁ - y₁ * (x₂ - x₁)) / h ^ 5) (Y₃ / h ^ 5) (V₃ / h ^ 4) (by rw [dv]; ring) (by rw [dv]; ring) (by rw [dv])
    (by rw [dv]) (by rw [dv]; ring) (by rw [dv]) (by rw [dv]) (by rw [dv]; ring) (by rw [dv]; ring) (by rw [dv])
    (by rw [dv]; ring) (by rw [dv]; ring) (by rw [dv]; ring) (by rw [dv]) (by rw [dv])
  rw [k2, abs_mul, abs_of_pos (pow_pos hh 5)]
  exact mul_le_mul_of_nonneg_right hb (pow_pos hh 5).le

/-- `Ns` in the local frame. -/
noncomputable def Nloc (h : ℝ) (θ x y : ℝ → ℝ) (s₁ s₂ s₃ : ℝ) : ℝ :=
  nsq 0 0 (x s₁) (y s₁) (x s₂ - h * Real.sin (θ s₂)) (y s₂ + h * Real.cos (θ s₂))
    (x s₃ - h * Real.sin (θ s₃)) (y s₃ + h * Real.cos (θ s₃))

theorem nsq_bounds {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ r : ℝ} (hr : 0 ≤ r) (h : nsq a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ ≤ r ^ 2) :
    |a₀ - a₁ + a₂ - a₃| ≤ r ∧ |b₀ - b₁ + b₂ - b₃| ≤ r ∧ |a₀ - b₁ - a₂ + b₃| ≤ r ∧ |b₀ + a₁ - b₂ - a₃| ≤ r := by
  unfold nsq at h
  have h1 := sq_nonneg (a₀ - a₁ + a₂ - a₃)
  have h2 := sq_nonneg (b₀ - b₁ + b₂ - b₃)
  have h3 := sq_nonneg (a₀ - b₁ - a₂ + b₃)
  have h4 := sq_nonneg (b₀ + a₁ - b₂ - a₃)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine abs_le_of_sq_le_sq ?_ hr <;> linarith

theorem nsq_le_of {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ r : ℝ} (h1 : |a₀ - a₁ + a₂ - a₃| ≤ r) (h2 : |b₀ - b₁ + b₂ - b₃| ≤ r)
    (h3 : |a₀ - b₁ - a₂ + b₃| ≤ r) (h4 : |b₀ + a₁ - b₂ - a₃| ≤ r) : nsq a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ ≤ 4 * r ^ 2 := by
  have k1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have k2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  have k3 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  have k4 := pow_le_pow_left₀ (abs_nonneg _) h4 2
  rw [sq_abs] at k1 k2 k3 k4
  unfold nsq; linarith

theorem mul_abs_le {a b p q : ℝ} (ha : |a| ≤ p) (hb : |b| ≤ q) : |a * b| ≤ p * q := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

namespace Loc

variable {K Λ B h ω u : ℝ} {θ κ b w x y V Y H F : ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- The shape of a near-square with two points on each strand. -/
theorem geo (L : Loc K Λ h ω u θ κ b w x y V Y H F) (S : Small K Λ B h ω) {s₁ s₂ s₃ : ℝ}
    (h1 : s₁ ∈ Icc u (u + 2 * h)) (h2 : s₂ ∈ Icc u (u + 2 * h)) (h3 : s₃ ∈ Icc (u - h) (u + h))
    (hN : Nloc h θ x y s₁ s₂ s₃ ≤ h ^ 4) :
    |x s₁ - h| ≤ 17 * (B * h ^ 2) ∧ |x s₂ - h| ≤ 17 * (B * h ^ 2) ∧ |x s₃| ≤ 17 * (B * h ^ 2) ∧
      |s₁ - u - h| ≤ 18 * (B * h ^ 2) + 2 * ω * h ∧ |s₂ - u - h| ≤ 18 * (B * h ^ 2) + 2 * ω * h ∧
      |s₃ - u| ≤ 18 * (B * h ^ 2) ∧ |s₂ - s₁| ≤ 35 * (B * h ^ 2) := by
  have hh := S.h0
  have mu := mem_u (h := h) (u := u) hh
  have m1 : s₁ ∈ Icc (u - h) (u + 2 * h) := ⟨by linarith [h1.1], h1.2⟩
  have m2 : s₂ ∈ Icc (u - h) (u + 2 * h) := ⟨by linarith [h2.1], h2.2⟩
  have m3 : s₃ ∈ Icc (u - h) (u + 2 * h) := ⟨h3.1, by linarith [h3.2]⟩
  obtain ⟨n1, n2, n3, n4⟩ := nsq_bounds (r := h ^ 2) (by positivity) (hN.trans (by ring_nf; exact le_rfl))
  have B0 : 0 ≤ B * h := mul_nonneg (zero_le_one.trans S.B1) hh.le
  have l1 : |s₁ - u| ≤ 2 * h := sub_le m1 hh
  have l2 : |s₂ - u| ≤ 2 * h := sub_le m2 hh
  have l3 : |s₃ - u| ≤ h := abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have y1 := L.lip_y S mu m1
  have y2 := L.lip_y S mu m2
  have y3 := L.lip_y S mu m3
  rw [L.y0, sub_zero] at y1 y2 y3
  have y1' := abs_le.1 (y1.trans (mul_le_mul_of_nonneg_left l1 (by linarith)))
  have y2' := abs_le.1 (y2.trans (mul_le_mul_of_nonneg_left l2 (by linarith)))
  have y3' := abs_le.1 (y3.trans (mul_le_mul_of_nonneg_left l3 (by linarith)))
  obtain ⟨-, -, -, -, q1, q2⟩ := L.pt S m2
  obtain ⟨-, -, -, -, q3, q4⟩ := L.pt S m3
  have hab : |h| ≤ h := (abs_of_pos hh).le
  have r1 := abs_le.1 (mul_abs_le hab q1)
  have r2 := abs_le.1 (mul_abs_le hab q2)
  have r3 := abs_le.1 (mul_abs_le hab q3)
  have r4 := abs_le.1 (mul_abs_le hab q4)
  have hBh := S.Bh
  have hBB : (B * h) ^ 2 ≤ h / 1000 := by nlinarith [S.hh]
  have z1 : h * (2 * (B * h) ^ 2) ≤ B * h ^ 2 / 2 := by
    have : (B * h) ^ 2 ≤ B * h * (1 / 1000) := by rw [sq]; exact mul_le_mul_of_nonneg_left hBh B0
    nlinarith [mul_nonneg B0 hh.le]
  have z2 : h ^ 2 ≤ B * h ^ 2 := le_mul_of_one_le_left (sq_nonneg h) S.B1
  have z3 : h * (B * h) = B * h ^ 2 := by ring
  have z4 : (B * h) * h = B * h ^ 2 := by ring
  set β := B * h ^ 2
  have n1' := abs_le.1 n1
  have n2' := abs_le.1 n2
  have n3' := abs_le.1 n3
  have n4' := abs_le.1 n4
  have x1 : |x s₁ - h| ≤ 17 * β := by rw [abs_le]; constructor <;> linarith
  have x2 : |x s₂ - h| ≤ 17 * β := by rw [abs_le]; constructor <;> linarith
  have x3 : |x s₃| ≤ 17 * β := by rw [abs_le]; constructor <;> linarith
  have x12 : |x s₂ - x s₁| ≤ 34 * β := by
    have a1 := abs_le.1 x1; have a2 := abs_le.1 x2
    rw [abs_le]; constructor <;> linarith
  have t3 := L.inv_x S mu m3
  have t12 := L.inv_x S m1 m2
  rw [L.x0, sub_zero] at t3
  have β0 : 0 ≤ β := (sq_nonneg h).trans z2
  have close : ∀ {s}, s ∈ Icc (u - h) (u + 2 * h) → |s - u| ≤ 2 * h → |x s - h| ≤ 17 * β →
      |s - u - h| ≤ 18 * β + 2 * ω * h := by
    intro s hs hs' hx
    have e := (L.mono_x S mu hs).trans (mul_le_mul_of_nonneg_left hs' (by have := S.ω0; positivity))
    rw [L.x0, sub_zero] at e
    have e1 := abs_le.1 e
    have e2 := abs_le.1 hx
    have e3 : (ω + 5 * (B * h) ^ 2) * (2 * h) ≤ 2 * ω * h + β := by nlinarith
    rw [abs_le]; constructor <;> linarith
  exact ⟨x1, x2, x3, close m1 l1 x1, close m2 l2 x2, by linarith, by linarith⟩


/-- The functional in the local frame, as a function of the three parameters. -/
noncomputable def El (h : ℝ) (θ x y V Y : ℝ → ℝ) (s₁ s₂ s₃ : ℝ) : ℝ :=
  Eloc h (x s₁) (y s₁) (Y s₁) (x s₂) (y s₂) (Y s₂) (V s₂) (θ s₂) (Real.cos (θ s₂)) (Real.sin (θ s₂))
    (x s₃) (y s₃) (Y s₃) (V s₃) (θ s₃) (Real.cos (θ s₃)) (Real.sin (θ s₃))

theorem pow_B (hB : 1 ≤ B) {c C r : ℝ} {n : ℕ} (hn : n ≤ 6) (hc : 0 ≤ c) (hcC : c ≤ C) (hr : 0 ≤ r) :
    c * B ^ n * r ≤ C * B ^ 6 * r := by
  have h1 : B ^ n ≤ B ^ 6 := pow_le_pow_right₀ hB hn
  have h2 : 0 ≤ B ^ n := pow_nonneg (zero_le_one.trans hB) n
  exact mul_le_mul_of_nonneg_right (mul_le_mul hcC h1 h2 (hc.trans hcC)) hr

set_option maxHeartbeats 1000000 in
/-- The expansion for near-squares, with the local integrals at the end of the second side. -/
theorem expand1 (M : ℝ) (hM : M = 10000 * B ^ 6) : ∃ C, 0 ≤ C ∧ ∀ {K Λ h ω u : ℝ} {θ κ b w x y V Y H F : ℝ → ℝ},
    Small K Λ B h ω → Loc K Λ h ω u θ κ b w x y V Y H F →
    ∀ s₁ ∈ Icc u (u + 2 * h), ∀ s₂ ∈ Icc u (u + 2 * h), ∀ s₃ ∈ Icc (u - h) (u + h), Nloc h θ x y s₁ s₂ s₃ ≤ h ^ 4 →
      |El h θ x y V Y s₁ s₂ s₃ - (h ^ 2 / 2 + h * V s₂ - y s₂ ^ 2 / 2)| ≤ C * h ^ 5 + Nloc h θ x y s₁ s₂ s₃ / 8 := by
  obtain ⟨C, C0, hC⟩ := Eloc_expand M
  refine ⟨C, C0, ?_⟩
  intro K Λ h ω u θ κ b w x y V Y H F S L s₁ h1 s₂ h2 s₃ h3 hN
  obtain ⟨x1, x2, x3, -, -, t3, t12⟩ := L.geo S h1 h2 h3 hN
  have hh := S.h0
  have hB := S.B1
  have B0 := zero_le_one.trans hB
  have mu := mem_u (h := h) (u := u) hh
  have m1 : s₁ ∈ Icc (u - h) (u + 2 * h) := ⟨by linarith [h1.1], h1.2⟩
  have m2 : s₂ ∈ Icc (u - h) (u + 2 * h) := ⟨by linarith [h2.1], h2.2⟩
  have m3 : s₃ ∈ Icc (u - h) (u + 2 * h) := ⟨h3.1, by linarith [h3.2]⟩
  have l2 : |s₂ - u| ≤ 2 * h := sub_le m2 hh
  have hβ : 0 ≤ B * h := mul_nonneg B0 hh.le
  have h1' : h ≤ 1 := S.h1.trans (by norm_num)
  have y2 : |y s₂| ≤ 8 * B ^ 1 * h ^ 2 := by
    have := (L.lip_y S mu m2).trans (mul_le_mul_of_nonneg_left l2 (by linarith))
    rw [L.y0, sub_zero] at this
    exact this.trans (le_of_eq (by ring))
  have y12 : |y s₁ - y s₂| ≤ 140 * B ^ 2 * h ^ 3 := by
    rw [abs_sub_comm]
    exact ((L.lip_y S m1 m2).trans (mul_le_mul_of_nonneg_left t12 (by linarith))).trans (le_of_eq (by ring))
  have y3 : |y s₃| ≤ 72 * B ^ 2 * h ^ 3 := by
    have := (L.lip_y S mu m3).trans (mul_le_mul_of_nonneg_left t3 (by linarith))
    rw [L.y0, sub_zero] at this
    exact this.trans (le_of_eq (by ring))
  have θ2 : |θ s₂| ≤ 2 * B ^ 1 * h ^ 1 := ((L.pt S m2).1).trans (le_of_eq (by ring))
  have θ2' : |θ s₂| ≤ 1 := ((L.pt S m2).1).trans (by have := S.Bh; linarith)
  have θ3 : |θ s₃| ≤ 18 * B ^ 2 * h ^ 2 :=
    ((L.θ_le S s₃).trans (mul_le_mul_of_nonneg_left t3 B0)).trans (le_of_eq (by ring))
  have θ3' : |θ s₃| ≤ 1 := ((L.pt S m3).1).trans (by have := S.Bh; linarith)
  have σ2 : |Real.sin (θ s₂) - θ s₂| ≤ 8 * B ^ 3 * h ^ 3 :=
    ((sin_sub_self θ2').trans (pow_le_pow_left₀ (abs_nonneg _) θ2 3)).trans (le_of_eq (by ring))
  have c2 : |Real.cos (θ s₂) - (1 - θ s₂ ^ 2 / 2)| ≤ 5 / 6 * B ^ 4 * h ^ 4 :=
    ((Real.cos_bound θ2').trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) θ2 4) (by norm_num))).trans
      (le_of_eq (by ring))
  have σ3 : |Real.sin (θ s₃) - θ s₃| ≤ 5832 * B ^ 6 * h ^ 3 := by
    refine ((sin_sub_self θ3').trans (pow_le_pow_left₀ (abs_nonneg _) θ3 3)).trans ?_
    have : h ^ 6 ≤ h ^ 3 := pow_le_pow_of_le_one hh.le h1' (by norm_num)
    calc (18 * B ^ 2 * h ^ 2) ^ 3 = 5832 * B ^ 6 * h ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have c3 : |Real.cos (θ s₃) - 1| ≤ 162 * B ^ 4 * h ^ 4 := by
    rw [abs_sub_comm, abs_of_nonneg one_sub_cos.1]
    have := pow_le_pow_left₀ (abs_nonneg _) θ3 2
    rw [sq_abs] at this
    refine one_sub_cos.2.trans ?_
    linarith [show (18 * B ^ 2 * h ^ 2) ^ 2 = 324 * B ^ 4 * h ^ 4 by ring]
  have Y12 : |Y s₂ - Y s₁ - y s₁ * (x s₂ - x s₁)| ≤ 6125 * B ^ 3 * h ^ 5 :=
    ((L.lip_Y S m1 m2).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) t12 2) (by linarith))).trans
      (le_of_eq (by ring))
  have Y3 : |Y s₃| ≤ 1620 * B ^ 3 * h ^ 5 := by
    have := (L.lip_Y S mu m3).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) t3 2) (by linarith))
    rw [L.y0, L.Y0, zero_mul, sub_zero, sub_zero] at this
    exact this.trans (le_of_eq (by ring))
  have V3 : |V s₃| ≤ 90 * B ^ 3 * h ^ 4 := by
    have := (L.lip_V S mu m3).trans (mul_le_mul_of_nonneg_left t3 (by positivity))
    rw [L.V0, sub_zero] at this
    exact this.trans (le_of_eq (by ring))
  have pw : ∀ {a c : ℝ} {n k : ℕ}, |a| ≤ c * B ^ n * h ^ k → n ≤ 6 → 0 ≤ c → c ≤ 10000 → |a| ≤ M * h ^ k := by
    intro a c n k ha hn hc hc'
    rw [hM]
    exact ha.trans (pow_B hB hn hc hc' (pow_nonneg hh.le k))
  have hhM : h ≤ M := by
    rw [hM]; have := one_le_pow₀ hB (n := 6); linarith
  have key := hC hh hhM (pw (c := 17) (n := 1) (x1.trans (le_of_eq (by ring))) (by norm_num) (by norm_num) (by norm_num))
    (pw (c := 17) (n := 1) (x2.trans (le_of_eq (by ring))) (by norm_num) (by norm_num) (by norm_num))
    (pw (c := 17) (n := 1) (x3.trans (le_of_eq (by ring))) (by norm_num) (by norm_num) (by norm_num))
    (pw y2 (by norm_num) (by norm_num) (by norm_num)) (pw y12 (by norm_num) (by norm_num) (by norm_num))
    (pw y3 (by norm_num) (by norm_num) (by norm_num)) (pw θ2 (by norm_num) (by norm_num) (by norm_num))
    (pw σ2 (by norm_num) (by norm_num) (by norm_num)) (pw c2 (by norm_num) (by norm_num) (by norm_num))
    (pw θ3 (by norm_num) (by norm_num) (by norm_num)) (pw σ3 (by norm_num) (by norm_num) (by norm_num))
    (pw c3 (by norm_num) (by norm_num) (by norm_num)) (pw Y12 (by norm_num) (by norm_num) (by norm_num))
    (pw Y3 (by norm_num) (by norm_num) (by norm_num)) (pw V3 (by norm_num) (by norm_num) (by norm_num)) (V₂ := V s₂)
  have k1 := abs_le.1 key
  unfold El
  have e1 := sq_nonneg (0 - x s₁ + (x s₂ - h * Real.sin (θ s₂)) - (x s₃ - h * Real.sin (θ s₃)))
  have e2 := sq_nonneg (0 - y s₁ + (y s₂ + h * Real.cos (θ s₂)) - (y s₃ + h * Real.cos (θ s₃)))
  have e3 : Nloc h θ x y s₁ s₂ s₃ = (0 - x s₁ + (x s₂ - h * Real.sin (θ s₂)) - (x s₃ - h * Real.sin (θ s₃))) ^ 2
    + (0 - y s₁ + (y s₂ + h * Real.cos (θ s₂)) - (y s₃ + h * Real.cos (θ s₃))) ^ 2
    + (0 - y s₁ - (x s₂ - h * Real.sin (θ s₂)) + (y s₃ + h * Real.cos (θ s₃))) ^ 2
    + (0 + x s₁ - (y s₂ + h * Real.cos (θ s₂)) - (x s₃ - h * Real.sin (θ s₃))) ^ 2 := rfl
  set f := 0 - y s₁ - (x s₂ - h * Real.sin (θ s₂)) + (y s₃ + h * Real.cos (θ s₃))
  set g := 0 + x s₁ - (y s₂ + h * Real.cos (θ s₂)) - (x s₃ - h * Real.sin (θ s₃))
  have e4 := sq_nonneg (f - g)
  have e5 := sq_nonneg (f + g)
  rw [abs_le]; constructor <;> nlinarith


set_option maxHeartbeats 1000000 in
/-- **Local expansion**: the functional of a near-square is a function of `u` up to `C (ω + h) h⁴` and `Nloc / 8`. -/
theorem expand2 (hB : 1 ≤ B) : ∃ C, 0 ≤ C ∧ ∀ {K Λ h ω u : ℝ} {θ κ b w x y V Y H F : ℝ → ℝ},
    Small K Λ B h ω → Loc K Λ h ω u θ κ b w x y V Y H F →
    ∀ s₁ ∈ Icc u (u + 2 * h), ∀ s₂ ∈ Icc u (u + 2 * h), ∀ s₃ ∈ Icc (u - h) (u + h), Nloc h θ x y s₁ s₂ s₃ ≤ h ^ 4 →
      |El h θ x y V Y s₁ s₂ s₃ - (h ^ 2 / 2 + h * H (u + h) - F (u + h) ^ 2 / 2)|
        ≤ C * ((ω + h) * h ^ 4) + Nloc h θ x y s₁ s₂ s₃ / 8 := by
  obtain ⟨C, C0, hC⟩ := expand1 (B := B) _ rfl
  refine ⟨C + 400 * B ^ 3, by positivity, ?_⟩
  intro K Λ h ω u θ κ b w x y V Y H F S L s₁ h1 s₂ h2 s₃ h3 hN
  have key := hC S L s₁ h1 s₂ h2 s₃ h3 hN
  obtain ⟨-, -, -, -, t2, -, -⟩ := L.geo S h1 h2 h3 hN
  have hh := S.h0
  have B0 := zero_le_one.trans hB
  have hω := S.ω0
  have mu := mem_u (h := h) (u := u) hh
  have m2 : s₂ ∈ Icc (u - h) (u + 2 * h) := ⟨by linarith [h2.1], h2.2⟩
  have mh : u + h ∈ Icc (u - h) (u + 2 * h) := ⟨by linarith, by linarith⟩
  have l2 : |s₂ - u| ≤ 2 * h := sub_le m2 hh
  have hβ : 0 ≤ B * h := mul_nonneg B0 hh.le
  set ε := ω + h with hε
  have ε0 : 0 ≤ ε := by linarith
  have t2' : |s₂ - (u + h)| ≤ 18 * B * ε * h := by
    rw [← sub_sub]
    refine t2.trans ?_
    have : 2 * ω * h ≤ 18 * B * ω * h := by
      have := mul_nonneg hω hh.le
      nlinarith
    rw [hε]; linarith
  have a1 := (L.VH S m2).trans (mul_le_mul_of_nonneg_left l2 (by positivity))
  have a2 := (L.lip_H S mh m2).trans (mul_le_mul_of_nonneg_left t2' (by positivity))
  have a3 := (L.yF S m2).trans (mul_le_mul_of_nonneg_left l2 (by positivity))
  have a4 := (L.lip_F S mh m2).trans (mul_le_mul_of_nonneg_left t2' (by positivity))
  have a5 := (L.lip_y S mu m2).trans (mul_le_mul_of_nonneg_left l2 (by linarith))
  have a6 := L.lip_F S mu mh
  rw [L.y0, sub_zero] at a5
  rw [L.F0, sub_zero, add_sub_cancel_left, abs_of_pos hh] at a6
  have b0 : 0 ≤ ε * h ^ 2 := by positivity
  have b2 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB (by norm_num)
  have b1 : B ≤ B ^ 2 := by nlinarith
  have c1 : |V s₂ - H (u + h)| ≤ 76 * B ^ 3 * (ε * h ^ 3) := by
    have := abs_add_le (V s₂ - H s₂) (H s₂ - H (u + h))
    rw [sub_add_sub_cancel] at this
    refine this.trans ((add_le_add a1 a2).trans ?_)
    have : 4 * B ^ 2 * (ε * h ^ 3) ≤ 4 * B ^ 3 * (ε * h ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have c2 : |y s₂ - F (u + h)| ≤ 58 * B ^ 2 * (ε * h ^ 2) := by
    have := abs_add_le (y s₂ - F s₂) (F s₂ - F (u + h))
    rw [sub_add_sub_cancel] at this
    refine this.trans ((add_le_add a3 a4).trans ?_)
    have : 4 * B * (ε * h ^ 2) ≤ 4 * B ^ 2 * (ε * h ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have c3 : |y s₂ + F (u + h)| ≤ 11 * B * h ^ 2 := by
    refine (abs_add_le _ _).trans ((add_le_add a5 a6).trans (le_of_eq (by ring)))
  have c4 := abs_le.1 (mul_abs_le c2 c3)
  have c5 := abs_le.1 (mul_abs_le (abs_of_pos hh).le c1)
  have c6 : C * h ^ 5 ≤ C * (ε * h ^ 4) := by
    refine mul_le_mul_of_nonneg_left ?_ C0
    have : 0 ≤ ω * h ^ 4 := by positivity
    rw [hε]; linarith
  have c7 : 0 ≤ B ^ 3 * (ε * h ^ 4) := by positivity
  have k1 := abs_le.1 key
  rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- For every `u` there is a near-square with first vertex at `u`. -/
theorem center (L : Loc K Λ h ω u θ κ b w x y V Y H F) (S : Small K Λ B h ω) :
    ∃ s₁ ∈ Icc u (u + 2 * h), ∃ s₂ ∈ Icc u (u + 2 * h), ∃ s₃ ∈ Icc (u - h) (u + h),
      Nloc h θ x y s₁ s₂ s₃ ≤ 40000 * B ^ 4 * ((ω + h) * h ^ 4) := by
  have hh := S.h0
  have hB := S.B1
  have B0 := zero_le_one.trans hB
  have hβ : 0 ≤ B * h := mul_nonneg B0 hh.le
  have hBh := S.Bh
  have mu := mem_u (h := h) (u := u) hh
  have cx : Continuous x := continuous_iff_continuousAt.2 fun s => (L.dx s).continuousAt
  have hab : |h| ≤ h := (abs_of_pos hh).le
  have ends : ∀ {t}, t ∈ Icc (u - h) (u + 2 * h) → |x t - (t - u)| ≤ 1 / 50 * |t - u| := by
    intro t ht
    have := (L.mono_x S mu ht).trans (mul_le_mul_of_nonneg_right (small2 S) (abs_nonneg _))
    rwa [L.x0, sub_zero] at this
  have e1 := abs_le.1 (ends (t := u + 2 * h) ⟨by linarith, le_rfl⟩)
  have e2 := abs_le.1 (ends (t := u + h) ⟨by linarith, by linarith⟩)
  have e3 := abs_le.1 (ends (t := u - h) ⟨by linarith, by linarith⟩)
  rw [add_sub_cancel_left, abs_of_pos (by linarith : 0 < 2 * h)] at e1
  rw [add_sub_cancel_left, abs_of_pos hh] at e2
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos hh] at e3
  have x0 := L.x0
  obtain ⟨s₁, h1, hx1⟩ := intermediate_value_Icc (by linarith : u ≤ u + 2 * h) cx.continuousOn
    (show h ∈ Icc (x u) (x (u + 2 * h)) from ⟨by linarith, by linarith⟩)
  have m1 : s₁ ∈ Icc (u - h) (u + 2 * h) := ⟨by linarith [h1.1], h1.2⟩
  have y1 : |y s₁| ≤ 8 * (B * h) * h := by
    have := (L.lip_y S mu m1).trans (mul_le_mul_of_nonneg_left (sub_le m1 hh) (by linarith))
    rw [L.y0, sub_zero] at this
    linarith
  have q1 : |h * Real.sin (θ s₁)| ≤ h * (2 * (B * h)) := mul_abs_le hab (L.pt S m1).2.2.2.2.1
  have sm : B * h * h ≤ h / 1000 := by nlinarith
  have y1' := abs_le.1 y1
  have q1' := abs_le.1 q1
  obtain ⟨s₃, h3, hx3⟩ := intermediate_value_Icc (by linarith : u - h ≤ u + h) cx.continuousOn
    (show -y s₁ ∈ Icc (x (u - h)) (x (u + h)) from ⟨by linarith, by linarith⟩)
  obtain ⟨s₂, h2, hx2⟩ := intermediate_value_Icc (by linarith : u ≤ u + 2 * h) cx.continuousOn
    (show h - y s₁ + h * Real.sin (θ s₁) ∈ Icc (x u) (x (u + 2 * h)) from ⟨by linarith, by linarith⟩)
  have m2 : s₂ ∈ Icc (u - h) (u + 2 * h) := ⟨by linarith [h2.1], h2.2⟩
  have m3 : s₃ ∈ Icc (u - h) (u + 2 * h) := ⟨h3.1, by linarith [h3.2]⟩
  refine ⟨s₁, h1, s₂, h2, s₃, h3, ?_⟩
  set β := B * h with hβd
  have t3 : |s₃ - u| ≤ 9 * β * h := by
    have := L.inv_x S mu m3
    rw [L.x0, sub_zero, hx3, abs_neg] at this
    have := mul_nonneg hβ hh.le
    linarith
  have t12 : |s₂ - s₁| ≤ 11 * β * h := by
    have := L.inv_x S m1 m2
    rw [hx1, hx2] at this
    have h4 : |h - y s₁ + h * Real.sin (θ s₁) - h| ≤ 10 * β * h := by rw [abs_le]; constructor <;> linarith
    have := mul_nonneg hβ hh.le
    linarith
  have θ3 := (L.θ_le S s₃).trans (mul_le_mul_of_nonneg_left t3 B0)
  have σ3 := abs_le.1 (mul_abs_le hab (Real.abs_sin_le_abs.trans θ3))
  have θ12 : |θ s₂ - θ s₁| ≤ B * (11 * β * h) :=
    (mv (fun t _ => L.dθ t) (fun t _ => L.bκ t)).trans
      ((mul_le_mul_of_nonneg_right S.KB (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left t12 B0))
  have σ12 : |Real.sin (θ s₂) - Real.sin (θ s₁)| ≤ B * (11 * β * h) := by
    refine (mv (f := Real.sin) (f' := Real.cos) (C := 1) (fun t _ => Real.hasDerivAt_sin t)
      (fun t _ => Real.abs_cos_le_one t)).trans ?_
    rwa [one_mul]
  have σ12' := abs_le.1 (mul_abs_le hab σ12)
  have y12 := abs_le.1 ((L.lip_y S m1 m2).trans (mul_le_mul_of_nonneg_left t12 (by linarith)))
  have y3 := (L.lip_y S mu m3).trans (mul_le_mul_of_nonneg_left t3 (by linarith))
  rw [L.y0, sub_zero] at y3
  have y3' := abs_le.1 y3
  have c2 := abs_le.1 (mul_abs_le hab (L.pt S m2).2.2.2.2.2)
  have c3 := abs_le.1 (mul_abs_le hab (L.pt S m3).2.2.2.2.2)
  have z1 : h * (B * (11 * β * h)) = 11 * (β ^ 2 * h) := by rw [hβd]; ring
  have z2 : h * (B * (9 * β * h)) = 9 * (β ^ 2 * h) := by rw [hβd]; ring
  have z3 : 4 * β * (11 * β * h) = 44 * (β ^ 2 * h) := by ring
  have z4 : 4 * β * (9 * β * h) = 36 * (β ^ 2 * h) := by ring
  have z5 : h * (2 * β ^ 2) = 2 * (β ^ 2 * h) := by ring
  rw [z1] at σ12'
  rw [z2] at σ3
  rw [z3] at y12
  rw [z4] at y3'
  rw [z5] at c2 c3
  have z6 : 0 ≤ β ^ 2 * h := by positivity
  have fin : Nloc h θ x y s₁ s₂ s₃ ≤ 4 * (100 * (β ^ 2 * h)) ^ 2 := by
    unfold Nloc
    rw [hx1, hx2, hx3]
    refine nsq_le_of ?_ ?_ ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith
  refine fin.trans ?_
  have h1' : h ≤ 1 := S.h1.trans (by norm_num)
  calc 4 * (100 * (β ^ 2 * h)) ^ 2 = 40000 * B ^ 4 * (h ^ 2 * h ^ 4) := by rw [hβd]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
      have := S.ω0
      nlinarith

end Loc

end Parallel

end InscribedSquare

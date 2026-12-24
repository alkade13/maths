module

public import InscribedSquare
public import ParallelRingAux
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Thin rings of parallel turns contain squares if the turns are not round

`thm:parallel`(1) of the manuscript for constant gap and bounded speed.  Let `Γ` be a closed curve of class `C²` and length `l`,
parametrised by arc length, `X' = e^{iφ}`, `φ(s + l) = φ(s) + 2π`, whose curvature `κ = φ'` is not constant.  An arm
`P(s) = X(s) + τ(s) n(s)`, `n = i e^{iφ}`, has parallel turns with gap `p` if `τ(s + l) = τ(s) + p`.

* `parallel_ring`: for all `Λ`, `ϑ > 0` there is `ε > 0` such that every `C¹` arm with `3 + ϑ` turns, gap `0 < p ≤ ε`, `|τ| ≤ ε`,
  `|τ'| ≤ Λ p` contains the vertices of a non-degenerate square, two on one turn and two on the next or the next but one.
* `parallel_ring_profile`: the arms `X + p Θ n` with a fixed `C¹` profile `Θ`, `Θ(s + l) = Θ(s) + 1`, for all `0 < p ≤ p₀`.
* `Parallel.oval`, `parallel_ring_oval`: the hypotheses are satisfied by the closed curves with `φ(s) = s + a sin 2s`, `a ≠ 0`,
  and arms of constant speed near them.

Proof.  Let `G_h(u) = h²/2 + (h²/2) (Var ψ - ⟨τ'²⟩)` over the window `[u, u + h]`, `ψ = φ + τ'`.  If there are no squares between
the arm and its `j`-th next turn, then `G_h`, `h = j p`, has neither an interior maximum nor an interior minimum on an interval
of length `l`, up to `O(ε h⁴)` (`Arm.quasi`; `ParallelRingAux.lean`).  For constant gap `G_h` is exactly `l`-periodic (`Arm.G_per`), so
it is constant up to `O(ε h⁴)` for `h = p` and `h = 2p`.  The terms with the slope cancel in
`G_{2p}(u) - 2 G_p(u) - 2 G_p(u + p) = (F(u + 2p) - 2 F(u + p) + F(u))² / 2`, `F' = ψ` (`Arm.G_comb`).  So the second differences
of `F` are constant up to `o(p²)`, and their telescoping sum shows that `φ` is affine up to `o(1)` (`Arm.affine`).  Since the
curvature is not constant, this is false for small `ε`.

The curve `X` need not be simple.  Not formalised: gaps that are only nearly constant, `Γ` of class `C^{1,1}` and Lipschitz arms,
speed `|τ'| ≤ ε` instead of `|τ'| ≤ Λ p`, and `thm:parallel`(2).
No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Filter Topology Set

namespace InscribedSquare

namespace Parallel

/-! ### Arms near a curve -/

/-- Rigid motions do not change the functional. -/
theorem frame_identity {c₀ σ₀ p q h φ₀ L₀ W₀ x₁ y₁ Y₁ x₂ y₂ Y₂ V₂ θ₂ c₂ σ₂ x₃ y₃ Y₃ V₃ θ₃ c₃ σ₃ : ℝ}
    {a₁ b₁ l₁ a₂ b₂ l₂ w₂ f₂ C₂ S₂ a₃ b₃ l₃ w₃ f₃ C₃ S₃ : ℝ} (hu : c₀ ^ 2 + σ₀ ^ 2 = 1)
    (e1 : a₁ = p + c₀ * x₁ - σ₀ * y₁) (e2 : b₁ = q + σ₀ * x₁ + c₀ * y₁)
    (e3 : l₁ = L₀ + (x₁ * y₁ / 2 - Y₁) + (p * b₁ - q * a₁) / 2)
    (e4 : a₂ = p + c₀ * x₂ - σ₀ * y₂) (e5 : b₂ = q + σ₀ * x₂ + c₀ * y₂)
    (e6 : l₂ = L₀ + (x₂ * y₂ / 2 - Y₂) + (p * b₂ - q * a₂) / 2)
    (e7 : w₂ = W₀ + V₂ + x₂) (e8 : f₂ = φ₀ + θ₂) (e9 : C₂ = c₀ * c₂ - σ₀ * σ₂) (e10 : S₂ = σ₀ * c₂ + c₀ * σ₂)
    (e11 : a₃ = p + c₀ * x₃ - σ₀ * y₃) (e12 : b₃ = q + σ₀ * x₃ + c₀ * y₃)
    (e13 : l₃ = L₀ + (x₃ * y₃ / 2 - Y₃) + (p * b₃ - q * a₃) / 2)
    (e14 : w₃ = W₀ + V₃ + x₃) (e15 : f₃ = φ₀ + θ₃) (e16 : C₃ = c₀ * c₃ - σ₀ * σ₃) (e17 : S₃ = σ₀ * c₃ + c₀ * σ₃) :
    -L₀ + l₁ - (l₂ + h / 2 * (a₂ * C₂ + b₂ * S₂) - h * w₂ + h ^ 2 / 2 * f₂)
      + (l₃ + h / 2 * (a₃ * C₃ + b₃ * S₃) - h * w₃ + h ^ 2 / 2 * f₃)
      + qf p q a₁ b₁ (a₂ - h * S₂) (b₂ + h * C₂) (a₃ - h * S₃) (b₃ + h * C₃)
      = Eloc h x₁ y₁ Y₁ x₂ y₂ Y₂ V₂ θ₂ c₂ σ₂ x₃ y₃ Y₃ V₃ θ₃ c₃ σ₃ := by
  rw [e3, e6, e13, e1, e2, e4, e5, e7, e8, e9, e10, e11, e12, e14, e15, e16, e17]
  unfold Eloc qf
  linear_combination (c₂*c₃*h^2/4 - c₂*h^2*σ₃/4 + c₂*h*x₁/4 - c₂*h*x₂/2 + c₂*h*x₃/4 - c₂*h*y₁/4 + c₂*h*y₃/4 + c₃*h^2*σ₂/4
    - c₃*h*x₂/4 + c₃*h*x₃/2 + c₃*h*y₂/4 + h^2*σ₂*σ₃/4 + h*σ₂*x₁/4 - h*σ₂*x₃/4 + h*σ₂*y₁/4 - h*σ₂*y₂/2 + h*σ₂*y₃/4
    - h*σ₃*x₂/4 - h*σ₃*y₂/4 + h*σ₃*y₃/2 - x₁*x₂/4 + x₁*y₂/4 + x₂*x₃/4 - x₂*y₁/4 - x₂*y₃/4 + x₃*y₂/4 - y₁*y₂/4
    + y₂*y₃/4) * hu

theorem nsq_frame {c₀ σ₀ p q a₁ b₁ a₂ b₂ a₃ b₃ x₁ y₁ x₂ y₂ x₃ y₃ : ℝ} (hu : c₀ ^ 2 + σ₀ ^ 2 = 1)
    (e1 : a₁ = p + c₀ * x₁ - σ₀ * y₁) (e2 : b₁ = q + σ₀ * x₁ + c₀ * y₁)
    (e4 : a₂ = p + c₀ * x₂ - σ₀ * y₂) (e5 : b₂ = q + σ₀ * x₂ + c₀ * y₂)
    (e11 : a₃ = p + c₀ * x₃ - σ₀ * y₃) (e12 : b₃ = q + σ₀ * x₃ + c₀ * y₃) :
    nsq p q a₁ b₁ a₂ b₂ a₃ b₃ = nsq 0 0 x₁ y₁ x₂ y₂ x₃ y₃ := by
  rw [e1, e2, e4, e5, e11, e12]
  unfold nsq
  linear_combination ((0 - x₁ + x₂ - x₃) ^ 2 + (0 - y₁ + y₂ - y₃) ^ 2 + (0 - y₁ - x₂ + y₃) ^ 2 + (0 + x₁ - y₂ - x₃) ^ 2) * hu

/-- An arm `P(s) = X(s) + τ(s) n(s)` near a curve `X` with tangent angle `φ`, with the primitives used in the proof. -/
structure Arm where
  /-- tangent angle of the curve -/
  φ : ℝ → ℝ
  /-- its curvature -/
  κ : ℝ → ℝ
  /-- distance of the arm from the curve -/
  τ : ℝ → ℝ
  /-- slope of the arm -/
  τ' : ℝ → ℝ
  /-- first coordinate of the curve -/
  X₁ : ℝ → ℝ
  /-- second coordinate of the curve -/
  X₂ : ℝ → ℝ
  /-- primitive of the area form along the arm -/
  L : ℝ → ℝ
  /-- primitive of `1 - τ κ` -/
  W : ℝ → ℝ
  /-- primitive of `φ² / 2 + τ' φ` -/
  H : ℝ → ℝ
  /-- primitive of `φ + τ'` -/
  F : ℝ → ℝ
  dφ : ∀ s, HasDerivAt φ (κ s) s
  dτ : ∀ s, HasDerivAt τ (τ' s) s
  d₁ : ∀ s, HasDerivAt X₁ (Real.cos (φ s)) s
  d₂ : ∀ s, HasDerivAt X₂ (Real.sin (φ s)) s
  dL : ∀ s, HasDerivAt L (((X₁ s - τ s * Real.sin (φ s)) * ((1 - τ s * κ s) * Real.sin (φ s) + τ' s * Real.cos (φ s))
    - (X₂ s + τ s * Real.cos (φ s)) * ((1 - τ s * κ s) * Real.cos (φ s) - τ' s * Real.sin (φ s))) / 2) s
  dW : ∀ s, HasDerivAt W (1 - τ s * κ s) s
  dH : ∀ s, HasDerivAt H (φ s ^ 2 / 2 + τ' s * φ s) s
  dF : ∀ s, HasDerivAt F (φ s + τ' s) s

namespace Arm

/-- first coordinate of the arm -/
noncomputable def a (D : Arm) (s : ℝ) : ℝ := D.X₁ s - D.τ s * Real.sin (D.φ s)
/-- second coordinate of the arm -/
noncomputable def b (D : Arm) (s : ℝ) : ℝ := D.X₂ s + D.τ s * Real.cos (D.φ s)

theorem da (D : Arm) (s : ℝ) :
    HasDerivAt D.a ((1 - D.τ s * D.κ s) * Real.cos (D.φ s) - D.τ' s * Real.sin (D.φ s)) s := by
  refine ((D.d₁ s).sub ((D.dτ s).mul (D.dφ s).sin)).congr_deriv ?_
  ring

theorem db (D : Arm) (s : ℝ) :
    HasDerivAt D.b ((1 - D.τ s * D.κ s) * Real.sin (D.φ s) + D.τ' s * Real.cos (D.φ s)) s := by
  refine ((D.d₂ s).add ((D.dτ s).mul (D.dφ s).cos)).congr_deriv ?_
  ring

/-- The strand at distance `h` from the arm, measured on the normals of the curve. -/
noncomputable def strand (D : Arm) (h : ℝ) : Strand where
  a s := D.a s - h * Real.sin (D.φ s)
  b s := D.b s + h * Real.cos (D.φ s)
  L s := D.L s + h / 2 * (D.a s * Real.cos (D.φ s) + D.b s * Real.sin (D.φ s)) - h * D.W s + h ^ 2 / 2 * D.φ s
  a' s := (1 - D.τ s * D.κ s - h * D.κ s) * Real.cos (D.φ s) - D.τ' s * Real.sin (D.φ s)
  b' s := (1 - D.τ s * D.κ s - h * D.κ s) * Real.sin (D.φ s) + D.τ' s * Real.cos (D.φ s)
  ha s := ((D.da s).sub ((D.dφ s).sin.const_mul h)).congr_deriv (by ring)
  hb s := ((D.db s).add ((D.dφ s).cos.const_mul h)).congr_deriv (by ring)
  hL s := by
    refine ((((D.dL s).add ((((D.da s).mul (D.dφ s).cos).add ((D.db s).mul (D.dφ s).sin)).const_mul (h / 2))).sub
      ((D.dW s).const_mul h)).add ((D.dφ s).const_mul (h ^ 2 / 2))).congr_deriv ?_
    have hu := Real.sin_sq_add_cos_sq (D.φ s)
    simp only [a, b]
    generalize Real.sin (D.φ s) = S at *
    generalize Real.cos (D.φ s) = C at *
    linear_combination (h * (1 - D.τ s * D.κ s) - h ^ 2 / 2 * D.κ s) * hu

variable (D : Arm) (u : ℝ)

/-- first coordinate in the frame at `u` -/
noncomputable def x (s : ℝ) : ℝ := Real.cos (D.φ u) * (D.a s - D.a u) + Real.sin (D.φ u) * (D.b s - D.b u)
/-- second coordinate in the frame at `u` -/
noncomputable def y (s : ℝ) : ℝ := -Real.sin (D.φ u) * (D.a s - D.a u) + Real.cos (D.φ u) * (D.b s - D.b u)
/-- `V` in the frame at `u` -/
noncomputable def V (s : ℝ) : ℝ := D.W s - D.W u - D.x u s
/-- the integral of `y dx` in the frame at `u` -/
noncomputable def Y (s : ℝ) : ℝ := D.x u s * D.y u s / 2 - (D.L s - D.L u - (D.a u * D.b s - D.b u * D.a s) / 2)
/-- the integral of `θ² / 2 + τ' θ` with `θ = φ - φ(u)` -/
noncomputable def Hu (s : ℝ) : ℝ := D.H s - D.H u - D.φ u * (D.F s - D.F u) + D.φ u ^ 2 / 2 * (s - u)
/-- the integral of `θ + τ'` with `θ = φ - φ(u)` -/
noncomputable def Fu (s : ℝ) : ℝ := D.F s - D.F u - D.φ u * (s - u)

theorem dx (s : ℝ) : HasDerivAt (D.x u) ((1 - D.τ s * D.κ s) * Real.cos (D.φ s - D.φ u)
    - D.τ' s * Real.sin (D.φ s - D.φ u)) s := by
  refine ((((D.da s).sub_const (D.a u)).const_mul (Real.cos (D.φ u))).add
    (((D.db s).sub_const (D.b u)).const_mul (Real.sin (D.φ u)))).congr_deriv ?_
  rw [Real.cos_sub, Real.sin_sub]; ring

theorem dy (s : ℝ) : HasDerivAt (D.y u) ((1 - D.τ s * D.κ s) * Real.sin (D.φ s - D.φ u)
    + D.τ' s * Real.cos (D.φ s - D.φ u)) s := by
  refine ((((D.da s).sub_const (D.a u)).const_mul (-Real.sin (D.φ u))).add
    (((D.db s).sub_const (D.b u)).const_mul (Real.cos (D.φ u)))).congr_deriv ?_
  rw [Real.cos_sub, Real.sin_sub]; ring

/-- The local data of an arm. -/
theorem loc {K Λ h ω : ℝ} (hκ : ∀ s, |D.κ s| ≤ K) (hτ : ∀ s ∈ Icc (u - h) (u + 2 * h), |D.τ' s| ≤ Λ * h)
    (hω : ∀ s ∈ Icc (u - h) (u + 2 * h), |D.τ s * D.κ s| ≤ ω) :
    Loc K Λ h ω u (fun s => D.φ s - D.φ u) D.κ D.τ' (fun s => 1 - D.τ s * D.κ s) (D.x u) (D.y u) (D.V u) (D.Y u)
      (D.Hu u) (D.Fu u) where
  dθ s := (D.dφ s).sub_const _
  dx s := D.dx u s
  dy s := D.dy u s
  dV s := (((D.dW s).sub_const _).sub (D.dx u s)).congr_deriv (by ring)
  dY s := by
    refine ((((D.dx u s).mul (D.dy u s)).div_const 2).sub (((D.dL s).sub_const (D.L u)).sub
      ((((D.db s).const_mul (D.a u)).sub ((D.da s).const_mul (D.b u))).div_const 2))).congr_deriv ?_
    have hu := Real.sin_sq_add_cos_sq (D.φ u)
    have e1 : D.X₁ s - D.τ s * Real.sin (D.φ s) = D.a s := rfl
    have e2 : D.X₂ s + D.τ s * Real.cos (D.φ s) = D.b s := rfl
    rw [e1, e2, Real.cos_sub, Real.sin_sub]
    simp only [x, y]
    generalize Real.sin (D.φ u) = S at *
    generalize Real.cos (D.φ u) = C at *
    linear_combination (((D.a s - D.a u) * ((1 - D.τ s * D.κ s) * Real.sin (D.φ s) + D.τ' s * Real.cos (D.φ s))
      - (D.b s - D.b u) * ((1 - D.τ s * D.κ s) * Real.cos (D.φ s) - D.τ' s * Real.sin (D.φ s))) / 2) * hu
  dH s := by
    refine ((((D.dH s).sub_const (D.H u)).sub (((D.dF s).sub_const (D.F u)).const_mul (D.φ u))).add
      (((hasDerivAt_id s).sub_const u).const_mul (D.φ u ^ 2 / 2))).congr_deriv ?_
    ring
  dF s := by
    refine (((D.dF s).sub_const (D.F u)).sub (((hasDerivAt_id s).sub_const u).const_mul (D.φ u))).congr_deriv ?_
    ring
  θ0 := by simp
  x0 := by simp [x]
  y0 := by simp [y]
  V0 := by simp [V, x]
  Y0 := by simp [Y, x, mul_comm]
  H0 := by simp [Hu]
  F0 := by simp [Fu]
  bκ := hκ
  bb := hτ
  bw s hs := by simpa using hω s hs

theorem unit : Real.cos (D.φ u) ^ 2 + Real.sin (D.φ u) ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq (D.φ u)]

theorem a_eq (s : ℝ) : D.a s = D.a u + Real.cos (D.φ u) * D.x u s - Real.sin (D.φ u) * D.y u s := by
  simp only [x, y]; linear_combination (-(D.a s - D.a u)) * D.unit u

theorem b_eq (s : ℝ) : D.b s = D.b u + Real.sin (D.φ u) * D.x u s + Real.cos (D.φ u) * D.y u s := by
  simp only [x, y]; linear_combination (-(D.b s - D.b u)) * D.unit u

theorem cos_eq (s : ℝ) : Real.cos (D.φ s) = Real.cos (D.φ u) * Real.cos (D.φ s - D.φ u)
    - Real.sin (D.φ u) * Real.sin (D.φ s - D.φ u) := by rw [← Real.cos_add]; congr 1; ring

theorem sin_eq (s : ℝ) : Real.sin (D.φ s) = Real.sin (D.φ u) * Real.cos (D.φ s - D.φ u)
    + Real.cos (D.φ u) * Real.sin (D.φ s - D.φ u) := by rw [← Real.sin_add]; congr 1; ring

/-- The functional in the frame at `u`. -/
theorem En_loc (h s₁ s₂ s₃ : ℝ) : En 0 (D.strand 0) (D.strand 0) (D.strand h) (D.strand h) u s₁ s₂ s₃ =
    Loc.El h (fun s => D.φ s - D.φ u) (D.x u) (D.y u) (D.V u) (D.Y u) s₁ s₂ s₃ := by
  have key := frame_identity (h := h) (φ₀ := D.φ u) (L₀ := D.L u) (W₀ := D.W u) (D.unit u) (D.a_eq u s₁) (D.b_eq u s₁)
    (Y₁ := D.Y u s₁) (l₁ := D.L s₁) (by simp only [Y]; ring) (D.a_eq u s₂) (D.b_eq u s₂)
    (Y₂ := D.Y u s₂) (l₂ := D.L s₂) (by simp only [Y]; ring) (V₂ := D.V u s₂) (w₂ := D.W s₂) (by simp only [V]; ring)
    (f₂ := D.φ s₂) (θ₂ := D.φ s₂ - D.φ u) (by ring) (D.cos_eq u s₂) (D.sin_eq u s₂) (D.a_eq u s₃) (D.b_eq u s₃)
    (Y₃ := D.Y u s₃) (l₃ := D.L s₃) (by simp only [Y]; ring) (V₃ := D.V u s₃) (w₃ := D.W s₃) (by simp only [V]; ring)
    (f₃ := D.φ s₃) (θ₃ := D.φ s₃ - D.φ u) (by ring) (D.cos_eq u s₃) (D.sin_eq u s₃)
  unfold Loc.El
  rw [← key]
  simp only [En, Qf, strand]
  ring_nf

theorem Ns_loc (h s₁ s₂ s₃ : ℝ) : Ns (D.strand 0) (D.strand 0) (D.strand h) (D.strand h) u s₁ s₂ s₃ =
    Nloc h (fun s => D.φ s - D.φ u) (D.x u) (D.y u) s₁ s₂ s₃ := by
  unfold Nloc
  rw [← nsq_frame (p := D.a u) (q := D.b u) (D.unit u) (D.a_eq u s₁) (D.b_eq u s₁)
    (a₂ := D.a s₂ - h * Real.sin (D.φ s₂)) (b₂ := D.b s₂ + h * Real.cos (D.φ s₂))
    (by rw [D.a_eq u s₂, D.sin_eq u s₂]; ring) (by rw [D.b_eq u s₂, D.cos_eq u s₂]; ring)
    (a₃ := D.a s₃ - h * Real.sin (D.φ s₃)) (b₃ := D.b s₃ + h * Real.cos (D.φ s₃))
    (by rw [D.a_eq u s₃, D.sin_eq u s₃]; ring) (by rw [D.b_eq u s₃, D.cos_eq u s₃]; ring)]
  simp [Ns, strand]


/-- The leading part of the functional: `h² / 2 + h² / 2 (Var ψ - ⟨τ'²⟩)`, `ψ = φ + τ'`, over the window `[u, u + h]`. -/
noncomputable def G (D : Arm) (h u : ℝ) : ℝ :=
  h ^ 2 / 2 + h * (D.H (u + h) - D.H u) - (D.F (u + h) - D.F u) ^ 2 / 2

theorem G_eq (D : Arm) (h u : ℝ) : h ^ 2 / 2 + h * D.Hu u (u + h) - D.Fu u (u + h) ^ 2 / 2 = D.G h u := by
  unfold G Hu Fu; ring

/-- All strands are nearly parallel on the scale of the gap. -/
theorem along (D : Arm) {K Λ h ω u : ℝ} (S : Small K Λ (K + Λ + 1) h ω) (hκ : ∀ s, |D.κ s| ≤ K)
    (hτ : ∀ s ∈ Icc (u - h) (u + 2 * h), |D.τ' s| ≤ Λ * h)
    (hω : ∀ s ∈ Icc (u - h) (u + 2 * h), |D.τ s * D.κ s| ≤ ω) {g s : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ h)
    (hs : s ∈ Icc (u - h) (u + 2 * h)) : (D.strand g).Along (D.φ u) s := by
  obtain ⟨-, h2, h3, -, h5, h6⟩ := (D.loc u hκ hτ hω).pt S hs
  have hBh := S.Bh
  have hω' := S.hω
  have B0 : 0 ≤ (K + Λ + 1) * h := mul_nonneg (zero_le_one.trans S.B1) S.h0.le
  have h7 : |g * D.κ s| ≤ (K + Λ + 1) * h := by
    rw [mul_comm (K + Λ + 1)]
    exact mul_abs_le (by rwa [abs_of_nonneg hg0]) ((hκ s).trans S.KB)
  have k7 := abs_le.1 h7
  have k3 := abs_le.1 h3
  have k6 := abs_le.1 h6
  have kk : ((K + Λ + 1) * h) ^ 2 ≤ 1 / 1000 := by nlinarith
  set v := 1 - D.τ s * D.κ s - g * D.κ s with hv
  have v1 : |v - 1| ≤ 11 / 1000 := by rw [abs_le]; constructor <;> linarith
  have v1' := abs_le.1 v1
  have v2 : |v| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have p1 := abs_le.1 (mul_abs_le v2 h6)
  have p2 := abs_le.1 (mul_abs_le v2 h5)
  have p3 := abs_le.1 (mul_abs_le h2 h5)
  have p4 := abs_le.1 (mul_abs_le h2 (Real.abs_cos_le_one (D.φ s - D.φ u)))
  have e1 : Real.cos (D.φ u) * (D.strand g).a' s + Real.sin (D.φ u) * (D.strand g).b' s =
      v * Real.cos (D.φ s - D.φ u) - D.τ' s * Real.sin (D.φ s - D.φ u) := by
    simp only [strand]; rw [Real.cos_sub, Real.sin_sub]; ring
  have e2 : -Real.sin (D.φ u) * (D.strand g).a' s + Real.cos (D.φ u) * (D.strand g).b' s =
      v * Real.sin (D.φ s - D.φ u) + D.τ' s * Real.cos (D.φ s - D.φ u) := by
    simp only [strand]; rw [Real.cos_sub, Real.sin_sub]; ring
  have q : 95 / 100 ≤ v * Real.cos (D.φ s - D.φ u) - D.τ' s * Real.sin (D.φ s - D.φ u) := by nlinarith
  refine ⟨by rw [e1]; linarith, ?_⟩
  rw [e1, e2, abs_le]
  constructor <;> nlinarith

/-- `S` contains no non-degenerate square with vertices at the parameters `u, s₁` of the arm and `s₂, s₃` of the strand at
distance `h`, where `u ∈ [x, z]`. -/
def NoSq (D : Arm) (h x z : ℝ) : Prop :=
  ∀ u ∈ Icc x z, ∀ s₁ ∈ Icc u (u + 2 * h), ∀ s₂ ∈ Icc u (u + 2 * h), ∀ s₃ ∈ Icc (u - h) (u + h),
    Ns (D.strand 0) (D.strand 0) (D.strand h) (D.strand h) u s₁ s₂ s₃ ≠ 0

/-- **The main estimate.**  Without squares between the arm and the strand at distance `h` the function `G` has neither a
maximum nor a minimum inside `[x, z]`, up to an error `C (ω + h) h⁴`. -/
theorem quasi (K Λ : ℝ) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) : ∃ C, 0 ≤ C ∧ ∀ (D : Arm) {h ω x z : ℝ},
    Small K Λ (K + Λ + 1) h ω → 24 * (C * (ω + h)) < 1 → (∀ s, |D.κ s| ≤ K) →
    (∀ s ∈ Icc (x - h) (z + 2 * h), |D.τ' s| ≤ Λ * h) → (∀ s ∈ Icc (x - h) (z + 2 * h), |D.τ s * D.κ s| ≤ ω) →
    D.NoSq h x z → ∀ c : ℝ, c = 1 ∨ c = -1 → ∀ u ∈ Icc x z,
      c * D.G h u ≤ max (c * D.G h x) (c * D.G h z) + 4 * (C * (ω + h) * h ^ 4) := by
  have hB : 1 ≤ K + Λ + 1 := by linarith
  obtain ⟨C, C0, hC⟩ := Loc.expand2 hB
  refine ⟨C + 40000 * (K + Λ + 1) ^ 4, by positivity, ?_⟩
  intro D h ω x z S hsm hκ hτ hω hno c hc u hu
  have hh := S.h0
  have hω0 := S.ω0
  set C' := C + 40000 * (K + Λ + 1) ^ 4 with hC'
  have hb : 0 ≤ (ω + h) * h ^ 4 := by positivity
  have win : ∀ {s₀}, s₀ ∈ Icc x z → ∀ s ∈ Icc (s₀ - h) (s₀ + 2 * h), s ∈ Icc (x - h) (z + 2 * h) :=
    fun hs s hs' => ⟨by linarith [hs.1, hs'.1], by linarith [hs.2, hs'.2]⟩
  refine extremum (S₀ := D.strand 0) (S₁ := D.strand 0) (S₂ := D.strand h) (S₃ := D.strand h) (l₁ := 0) (r₁ := 2 * h)
    (l₂ := 0) (r₂ := 2 * h) (l₃ := -h) (r₃ := h) (m := h ^ 4) hc (by positivity) ?_ ?_ ?_ ?_ hu
  · have : 0 < h ^ 4 := by positivity
    nlinarith
  · intro s₀ h0 s₁ h1 s₂ h2 s₃ h3 hN
    rw [add_zero] at h1 h2 ⊢
    rw [← sub_eq_add_neg] at h3 ⊢
    have L := D.loc s₀ hκ (fun s hs => hτ s (win h0 s hs)) (fun s hs => hω s (win h0 s hs))
    rw [D.Ns_loc] at hN ⊢
    obtain ⟨-, -, -, t1, t2, t3, -⟩ := L.geo S h1 h2 h3 hN
    have key := hC S L s₁ h1 s₂ h2 s₃ h3 hN
    rw [D.G_eq] at key
    have sm : 18 * ((K + Λ + 1) * h ^ 2) ≤ h * (18 / 1000) := by
      have := mul_le_mul_of_nonneg_right S.Bh hh.le
      linarith
    have sm2 : 2 * ω * h ≤ h * (1 / 50) := by
      have := mul_le_mul_of_nonneg_right S.hω hh.le
      linarith
    have t1' := abs_le.1 t1
    have t2' := abs_le.1 t2
    have t3' := abs_le.1 t3
    have al : ∀ {g s : ℝ}, 0 ≤ g → g ≤ h → s ∈ Icc (s₀ - h) (s₀ + 2 * h) → (D.strand g).Along (D.φ s₀) s :=
      fun hg0 hg hs => D.along S hκ (fun s hs => hτ s (win h0 s hs)) (fun s hs => hω s (win h0 s hs)) hg0 hg hs
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨D.φ s₀,
      al le_rfl hh.le ⟨by linarith, by linarith⟩, al le_rfl hh.le ⟨by linarith [h1.1], h1.2⟩,
      al hh.le le_rfl ⟨by linarith [h2.1], h2.2⟩, al hh.le le_rfl ⟨h3.1, by linarith [h3.2]⟩⟩, ?_⟩
    rw [D.En_loc]
    refine key.trans ?_
    have : C * ((ω + h) * h ^ 4) ≤ C' * ((ω + h) * h ^ 4) :=
      mul_le_mul_of_nonneg_right (by rw [hC']; have : 0 ≤ (K + Λ + 1) ^ 4 := by positivity
                                     linarith) hb
    linarith
  · intro s₀ h0
    have L := D.loc s₀ hκ (fun s hs => hτ s (win h0 s hs)) (fun s hs => hω s (win h0 s hs))
    obtain ⟨s₁, h1, s₂, h2, s₃, h3, h4⟩ := L.center S
    refine ⟨s₁, by rwa [add_zero], s₂, by rwa [add_zero], s₃, by rwa [← sub_eq_add_neg], ?_⟩
    rw [D.Ns_loc]
    refine h4.trans ?_
    have : 40000 * (K + Λ + 1) ^ 4 * ((ω + h) * h ^ 4) ≤ C' * ((ω + h) * h ^ 4) :=
      mul_le_mul_of_nonneg_right (by rw [hC']; linarith) hb
    linarith
  · intro s₀ h0 s₁ h1 s₂ h2 s₃ h3
    rw [add_zero] at h1 h2
    rw [← sub_eq_add_neg] at h3
    exact hno s₀ h0 s₁ h1 s₂ h2 s₃ h3

end Arm

theorem const_of_deriv {g : ℝ → ℝ} (h : ∀ s, HasDerivAt g 0 s) (s : ℝ) : g s = g 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) s 0

/-- A continuous function with nearly constant square is nearly constant. -/
theorem near_const {N : ℝ → ℝ} {e : ℝ} (hN : Continuous N) (h : ∀ u v, N u ^ 2 - N v ^ 2 ≤ e) (u v : ℝ) :
    (N u - N v) ^ 2 ≤ 4 * e := by
  have e0 : 0 ≤ e := by have := h u u; linarith
  by_cases hs : 0 ≤ N u * N v
  · have h1 := h u v
    have h2 := h v u
    rcases le_total (N u ^ 2) (N v ^ 2) with h3 | h3
    · nlinarith [sq_nonneg (N u), mul_nonneg hs hs, abs_le_of_sq_le_sq' h3, sq_abs (N u), sq_abs (N v), abs_mul (N u) (N v),
        abs_of_nonneg hs, abs_nonneg (N u), abs_nonneg (N v), sq_le_sq.1 h3]
    · nlinarith [sq_nonneg (N u), mul_nonneg hs hs, sq_abs (N u), sq_abs (N v), abs_mul (N u) (N v),
        abs_of_nonneg hs, abs_nonneg (N u), abs_nonneg (N v), sq_le_sq.1 h3]
  · push Not at hs
    obtain ⟨z, hz⟩ : ∃ z, N z = 0 := by
      rcases mul_neg_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_range_of_exists_le_of_exists_ge hN ⟨v, h2.le⟩ ⟨u, h1.le⟩
      · exact mem_range_of_exists_le_of_exists_ge hN ⟨u, h1.le⟩ ⟨v, h2.le⟩
    have h1 := h u z
    have h2 := h v z
    rw [hz] at h1 h2
    nlinarith [sq_nonneg (N u + N v)]

/-- Telescoping sum of the second differences. -/
theorem tele (F : ℝ → ℝ) (u p : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (F (u + i * p + 2 * p) - 2 * F (u + i * p + p) + F (u + i * p))
      = (F (u + n * p + p) - F (u + n * p)) - (F (u + p) - F u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [show u + (n + 1) * p + p = u + n * p + 2 * p by ring, show u + ((n:ℝ) + 1) * p = u + n * p + p by ring]
    ring

namespace Arm

theorem F_cont (D : Arm) : Continuous D.F := continuous_iff_continuousAt.2 fun s => (D.dF s).continuousAt

theorem F_shift (D : Arm) {l : ℝ} (hφ : ∀ s, D.φ (s + l) = D.φ s + 2 * Real.pi) (hτ' : ∀ s, D.τ' (s + l) = D.τ' s) :
    ∃ c, ∀ s, D.F (s + l) = D.F s + 2 * Real.pi * s + c := by
  refine ⟨D.F (0 + l) - D.F 0 - 2 * Real.pi * 0, fun s => ?_⟩
  have := const_of_deriv (g := fun s => D.F (s + l) - D.F s - 2 * Real.pi * s) (fun s => by
    refine ((((D.dF (s + l)).comp_add_const s l).sub (D.dF s)).sub
      ((hasDerivAt_id s).const_mul (2 * Real.pi))).congr_deriv ?_
    rw [hφ, hτ']; ring) s
  linarith

theorem H_shift (D : Arm) {l : ℝ} (hφ : ∀ s, D.φ (s + l) = D.φ s + 2 * Real.pi) (hτ' : ∀ s, D.τ' (s + l) = D.τ' s) :
    ∃ c, ∀ s, D.H (s + l) = D.H s + 2 * Real.pi * D.F s + 2 * Real.pi ^ 2 * s + c := by
  refine ⟨D.H (0 + l) - D.H 0 - 2 * Real.pi * D.F 0 - 2 * Real.pi ^ 2 * 0, fun s => ?_⟩
  have := const_of_deriv (g := fun s => D.H (s + l) - D.H s - 2 * Real.pi * D.F s - 2 * Real.pi ^ 2 * s) (fun s => by
    refine (((((D.dH (s + l)).comp_add_const s l).sub (D.dH s)).sub
      ((D.dF s).const_mul (2 * Real.pi))).sub ((hasDerivAt_id s).const_mul (2 * Real.pi ^ 2))).congr_deriv ?_
    rw [hφ, hτ']; ring) s
  linarith

/-- For a constant gap the leading part is exactly periodic. -/
theorem G_per (D : Arm) {l : ℝ} (hφ : ∀ s, D.φ (s + l) = D.φ s + 2 * Real.pi) (hτ' : ∀ s, D.τ' (s + l) = D.τ' s)
    (h : ℝ) : Function.Periodic (D.G h) l := by
  obtain ⟨c, hc⟩ := D.F_shift hφ hτ'
  obtain ⟨c', hc'⟩ := D.H_shift hφ hτ'
  intro u
  unfold G
  rw [show u + l + h = u + h + l by ring, hc, hc, hc', hc']
  ring

/-- **The corrected gaps of one and of two turns.**  The terms with the slope cancel, a square remains. -/
theorem G_comb (D : Arm) (p u : ℝ) :
    D.G (2 * p) u = 2 * D.G p u + 2 * D.G p (u + p) + (D.F (u + 2 * p) - 2 * D.F (u + p) + D.F u) ^ 2 / 2 := by
  unfold G
  rw [show u + p + p = u + 2 * p by ring]
  ring

/-- The oscillation of `G` without squares. -/
theorem osc (D : Arm) {h l x δ : ℝ} (hl : 0 < l) (hp : Function.Periodic (D.G h) l)
    (H : ∀ c : ℝ, c = 1 ∨ c = -1 → ∀ u ∈ Icc x (x + l), c * D.G h u ≤ max (c * D.G h x) (c * D.G h (x + l)) + 4 * δ)
    (u v : ℝ) : |D.G h u - D.G h v| ≤ 8 * δ := by
  have key : ∀ u, |D.G h u - D.G h x| ≤ 4 * δ := by
    intro u
    obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico hl u x
    rw [e]
    have h1 := H 1 (Or.inl rfl) y (Ico_subset_Icc_self hy)
    have h2 := H (-1) (Or.inr rfl) y (Ico_subset_Icc_self hy)
    rw [hp x, max_self] at h1 h2
    rw [abs_le]; constructor <;> linarith
  have h1 := abs_le.1 (key u)
  have h2 := abs_le.1 (key v)
  rw [abs_le]; constructor <;> linarith

/-- The first differences of `F` are `p φ` up to `O(p²)`. -/
theorem F_diff (D : Arm) {K Λ p : ℝ} (hp : 0 < p) (hκ : ∀ s, |D.κ s| ≤ K) (hτ : ∀ s, |D.τ' s| ≤ Λ * p) (v : ℝ) :
    |D.F (v + p) - D.F v - p * D.φ v| ≤ (K + Λ) * p ^ 2 := by
  have := mv (f := fun s => D.F s - D.φ v * s) (C := (K + Λ) * p) (u := v) (v := v + p)
    (fun s _ => (D.dF s).sub ((hasDerivAt_id s).const_mul (D.φ v))) (fun s hs => by
      have h1 := mv (u := v) (v := s) (fun t _ => D.dφ t) (fun t _ => hκ t)
      have h2 : |s - v| ≤ p := by
        rw [uIcc_of_le (by linarith)] at hs
        exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h3 := abs_le.1 (h1.trans (mul_le_mul_of_nonneg_left h2 ((abs_nonneg _).trans (hκ 0))))
      have h4 := abs_le.1 (hτ s)
      rw [abs_le]; constructor <;> linarith)
  rw [add_sub_cancel_left, abs_of_pos hp] at this
  calc _ = |D.F (v + p) - D.φ v * (v + p) - (D.F v - D.φ v * v)| := by congr 1; ring
    _ ≤ _ := this
    _ = _ := by ring

/-- If the second differences of `F` are nearly constant, then `φ` is nearly affine. -/
theorem affine (D : Arm) {K Λ p d η : ℝ} (hp : 0 < p) (hd : 0 < d) (hκ : ∀ s, |D.κ s| ≤ K) (hτ : ∀ s, |D.τ' s| ≤ Λ * p)
    (hη : 0 ≤ η) (hN : ∀ u v, |(D.F (u + 2 * p) - 2 * D.F (u + p) + D.F u) - (D.F (v + 2 * p) - 2 * D.F (v + p) + D.F v)|
      ≤ η * p ^ 2) (x y : ℝ) :
    |(D.φ (x + d) - D.φ x) - (D.φ (y + d) - D.φ y)| ≤ d * η + (4 * (K + Λ) + 2 * K) * p := by
  set n := ⌊d / p⌋₊ with hn
  have n1 : n * p ≤ d := by
    have := Nat.floor_le (div_pos hd hp).le
    rwa [le_div_iff₀ hp] at this
  have n2 : d < n * p + p := by
    have := Nat.lt_floor_add_one (d / p)
    rw [div_lt_iff₀ hp] at this
    linarith
  have s1 : |∑ i ∈ Finset.range n, (D.F (x + i * p + 2 * p) - 2 * D.F (x + i * p + p) + D.F (x + i * p))
      - ∑ i ∈ Finset.range n, (D.F (y + i * p + 2 * p) - 2 * D.F (y + i * p + p) + D.F (y + i * p))| ≤ n * (η * p ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (η * p ^ 2) fun i _ => hN _ _).trans ?_
    simp
  rw [tele, tele] at s1
  have a1 := abs_le.1 (D.F_diff hp hκ hτ (x + n * p))
  have a2 := abs_le.1 (D.F_diff hp hκ hτ x)
  have a3 := abs_le.1 (D.F_diff hp hκ hτ (y + n * p))
  have a4 := abs_le.1 (D.F_diff hp hκ hτ y)
  have a5 := abs_le.1 s1
  have a6 : (n:ℝ) * (η * p ^ 2) ≤ p * (d * η) := by
    have := mul_le_mul_of_nonneg_right n1 (mul_nonneg hη hp.le)
    linarith
  have a7 : |(D.φ (x + n * p) - D.φ x) - (D.φ (y + n * p) - D.φ y)| ≤ d * η + 4 * (K + Λ) * p := by
    refine le_of_mul_le_mul_left ?_ hp
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, abs_le]
    constructor <;> linarith
  have K0 : 0 ≤ K := (abs_nonneg _).trans (hκ 0)
  have a8 : ∀ z, |D.φ (z + d) - D.φ (z + n * p)| ≤ K * p := fun z => by
    refine (mv (fun t _ => D.dφ t) (fun t _ => hκ t)).trans (mul_le_mul_of_nonneg_left ?_ K0)
    rw [abs_le]; constructor <;> linarith
  have b1 := abs_le.1 (a8 x)
  have b2 := abs_le.1 (a8 y)
  have b3 := abs_le.1 a7
  rw [abs_le]; constructor <;> linarith


/-- `Ns = 0` gives a non-degenerate square with vertices on the arm and on the strand. -/
theorem square_of_Ns (D : Arm) {K Λ h ω u s₁ s₂ s₃ : ℝ} (S : Small K Λ (K + Λ + 1) h ω) (hκ : ∀ s, |D.κ s| ≤ K)
    (hτ : ∀ s ∈ Icc (u - h) (u + 2 * h), |D.τ' s| ≤ Λ * h)
    (hω : ∀ s ∈ Icc (u - h) (u + 2 * h), |D.τ s * D.κ s| ≤ ω) (h1 : s₁ ∈ Icc u (u + 2 * h))
    (h2 : s₂ ∈ Icc u (u + 2 * h)) (h3 : s₃ ∈ Icc (u - h) (u + h))
    (hN : Ns (D.strand 0) (D.strand 0) (D.strand h) (D.strand h) u s₁ s₂ s₃ = 0) :
    IsSquare4 (D.a u, D.b u) (D.a s₁, D.b s₁) ((D.strand h).a s₂, (D.strand h).b s₂) ((D.strand h).a s₃, (D.strand h).b s₃) := by
  have L := D.loc u hκ hτ hω
  have hN' := hN
  rw [D.Ns_loc] at hN'
  have hh := S.h0
  have x1 := (L.geo S h1 h2 h3 (hN'.le.trans (by positivity))).1
  have x1' : 0 < D.x u s₁ := by
    have := (abs_le.1 x1).1
    have := mul_le_mul_of_nonneg_right S.Bh hh.le
    linarith
  unfold Ns at hN
  have f1 : (D.strand 0).a u = D.a u := by simp [strand]
  have f2 : (D.strand 0).b u = D.b u := by simp [strand]
  have f3 : (D.strand 0).a s₁ = D.a s₁ := by simp [strand]
  have f4 : (D.strand 0).b s₁ = D.b s₁ := by simp [strand]
  rw [f1, f2, f3, f4] at hN
  obtain ⟨e1, e2, e3, e4⟩ := square_of_nsq hN
  refine ⟨D.a s₁ - D.a u, D.b s₁ - D.b u, ?_, ?_, ?_, ?_⟩
  · intro h
    have h5 := (Prod.mk.inj h).1
    have h6 := (Prod.mk.inj h).2
    have : D.x u s₁ = 0 := by unfold x; rw [h5, h6]; ring
    linarith
  all_goals exact Prod.ext (by simp only; linarith) (by simp only; linarith)

/-- The next turn. -/
theorem shift (D : Arm) {l p : ℝ} (hφ : ∀ s, D.φ (s + l) = D.φ s + 2 * Real.pi) (h₁ : ∀ s, D.X₁ (s + l) = D.X₁ s)
    (h₂ : ∀ s, D.X₂ (s + l) = D.X₂ s) (hτ : ∀ s, D.τ (s + l) = D.τ s + p) (g s : ℝ) :
    (D.strand g).a (s + l) = (D.strand (g + p)).a s ∧ (D.strand g).b (s + l) = (D.strand (g + p)).b s := by
  simp only [strand, a, b]
  rw [hφ, h₁, h₂, hτ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  constructor <;> ring

set_option maxHeartbeats 1000000 in
/-- **Main theorem in coordinates.**  `ε` depends only on the bounds `K` of the curvature and `Λ` of the slope, on the length `l`,
on `ϑ`, and on `γ`, `d`, which measure how far `φ` is from an affine function. -/
theorem core {K Λ l ϑ γ d : ℝ} (hK : 0 ≤ K) (hΛ : 0 ≤ Λ) (hl : 0 < l) (hϑ : 0 < ϑ) (hγ : 0 < γ) (hd : 0 < d) :
    ∃ ε > 0, ∀ (D : Arm) (p α : ℝ), 0 < p → p ≤ ε → (∀ s, |D.κ s| ≤ K) → (∀ s, D.φ (s + l) = D.φ s + 2 * Real.pi) →
      (∀ s, D.X₁ (s + l) = D.X₁ s) → (∀ s, D.X₂ (s + l) = D.X₂ s) → (∀ s, D.τ (s + l) = D.τ s + p) →
      (∀ s ∈ Icc α (α + (3 + ϑ) * l), |D.τ s| ≤ ε) → (∀ s ∈ Icc α (α + (3 + ϑ) * l), |D.τ' s| ≤ Λ * p) →
      (∃ x y, γ ≤ |(D.φ (x + d) - D.φ x) - (D.φ (y + d) - D.φ y)|) →
      ∃ j : ℕ, (j = 1 ∨ j = 2) ∧ ∃ t₀ ∈ Icc α (α + (3 + ϑ) * l), ∃ t₁ ∈ Icc α (α + (3 + ϑ) * l),
        ∃ t₂ ∈ Icc α (α + (3 + ϑ) * l), ∃ t₃ ∈ Icc α (α + (3 + ϑ) * l),
        |t₁ - t₀| ≤ 4 * p ∧ |t₂ - (t₀ + j * l)| ≤ 4 * p ∧ |t₃ - (t₀ + j * l)| ≤ 4 * p ∧
        IsSquare4 (D.a t₀, D.b t₀) (D.a t₁, D.b t₁) (D.a t₂, D.b t₂) (D.a t₃, D.b t₃) := by
  obtain ⟨C, C0, Q⟩ := quasi K Λ hK hΛ
  have B1 : 1 ≤ K + Λ + 1 := by linarith
  have lin : ∀ {a b : ℝ}, 0 < b → ∀ᶠ e in 𝓝[>] (0:ℝ), a * e < b := fun {a b} hb =>
    ((((continuous_const.mul continuous_id).tendsto' 0 0 (by simp) :
      Tendsto (fun e : ℝ => a * e) (𝓝 0) (𝓝 0))).eventually_lt_const hb).filter_mono nhdsWithin_le_nhds
  have pγ : 0 < (γ / (4 * d)) ^ 2 := by positivity
  obtain ⟨ε, ⟨c1, c2, c3, c4, c5, c6⟩, ε0⟩ := (((lin (a := (K + Λ + 1) ^ 2 * 2) (b := 1 / 1000) (by norm_num)).and
    ((lin (a := K) (b := 1 / 100) (by norm_num)).and ((lin (a := 24 * (C * (K + 2))) (b := 1) (by norm_num)).and
    ((lin (a := 6) (b := ϑ * l) (by positivity)).and ((lin (a := 1280 * (C * (K + 2))) (b := (γ / (4 * d)) ^ 2) pγ).and
    (lin (a := 4 * (K + Λ) + 2 * K) (b := γ / 2) (by positivity))))))).and self_mem_nhdsWithin).exists
  have ε0 : 0 < ε := ε0
  refine ⟨ε, ε0, ?_⟩
  intro D p α hp hpε hκ hφ h₁ h₂ hτ hτb hτ' ⟨x, y, hxy⟩
  set J := Icc α (α + (3 + ϑ) * l) with hJ
  -- the slope is periodic
  have per : ∀ s, D.τ' (s + l) = D.τ' s := by
    intro s
    have e1 : HasDerivAt (fun s => D.τ (s + l)) (D.τ' (s + l)) s := (D.dτ (s + l)).comp_add_const s l
    have e2 : HasDerivAt (fun s => D.τ (s + l)) (D.τ' s) s := by
      rw [show (fun s => D.τ (s + l)) = fun s => D.τ s + p from funext hτ]
      exact (D.dτ s).add_const p
    exact e1.unique e2
  have slope : ∀ s, |D.τ' s| ≤ Λ * p := by
    intro s
    obtain ⟨y, hy, e⟩ := (show Function.Periodic D.τ' l from per).exists_mem_Ico hl s α
    rw [e]
    exact hτ' y ⟨hy.1, by nlinarith [hy.2]⟩
  -- the smallness conditions for one and for two turns
  have small : ∀ g, 0 < g → g ≤ 2 * ε → Small K Λ (K + Λ + 1) g (K * ε) := fun g hg hg' =>
    ⟨hK, hΛ, rfl, hg, by nlinarith [mul_le_mul_of_nonneg_left hg' (sq_nonneg (K + Λ + 1))], mul_nonneg hK ε0.le, c2.le⟩
  have cons : ∀ g, g ≤ 2 * ε → C * (K * ε + g) ≤ C * (K + 2) * ε := fun g hg => by
    have := mul_le_mul_of_nonneg_left (show K * ε + g ≤ (K + 2) * ε by linarith) C0
    linarith
  have curv : ∀ s ∈ J, |D.τ s * D.κ s| ≤ K * ε := fun s hs => by
    rw [mul_comm]; exact mul_abs_le (hκ s) (hτb s hs)
  have hpp : 6 * p ≤ ϑ * l := by linarith
  by_contra hno
  -- no squares with the next strand and with the next but one
  have nosq : ∀ j : ℕ, (j = 1 ∨ j = 2) → (∀ s, (D.strand (j * p)).a s = D.a (s + j * l) ∧ (D.strand (j * p)).b s = D.b (s + j * l)) →
      D.NoSq (j * p) (α + 2 * p) (α + 2 * p + l) := by
    intro j hj hs u hu s₁ h1 s₂ h2 s₃ h3 hN
    have j1 : (1:ℝ) ≤ j := by rcases hj with rfl | rfl <;> norm_num
    have j2 : (j:ℝ) ≤ 2 := by rcases hj with rfl | rfl <;> norm_num
    have g1 : p ≤ j * p := by nlinarith
    have g2 : j * p ≤ 2 * p := by nlinarith
    have g3 : j * l ≤ 2 * l := by nlinarith
    have g4 : l ≤ j * l := by nlinarith
    have win : ∀ s ∈ Icc (u - j * p) (u + 2 * (j * p)), s ∈ J := fun s hs =>
      ⟨by linarith [hs.1, hu.1], by linarith [hs.2, hu.2]⟩
    have sq := D.square_of_Ns (small (j * p) (by linarith) (by linarith)) hκ
      (fun s _ => (slope s).trans (mul_le_mul_of_nonneg_left g1 hΛ)) (fun s hs => curv s (win s hs)) h1 h2 h3 hN
    rw [(hs s₂).1, (hs s₂).2, (hs s₃).1, (hs s₃).2] at sq
    refine hno ⟨j, hj, u, win u ⟨by linarith, by linarith⟩, s₁, win s₁ ⟨by linarith [h1.1], h1.2⟩, s₂ + j * l,
      ⟨by linarith [h2.1, hu.1], by linarith [h2.2, hu.2]⟩, s₃ + j * l,
      ⟨by linarith [h3.1, hu.1], by linarith [h3.2, hu.2]⟩, ?_, ?_, ?_, sq⟩
    · rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    · rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
    · rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
  have sh := D.shift hφ h₁ h₂ hτ
  have s0 : ∀ s, (D.strand 0).a s = D.a s ∧ (D.strand 0).b s = D.b s := fun s => by simp [strand]
  have n1 := nosq 1 (Or.inl rfl) (fun s => by
    have := sh 0 s
    rw [zero_add, (s0 _).1, (s0 _).2] at this
    simpa using And.intro this.1.symm this.2.symm)
  have n2 := nosq 2 (Or.inr rfl) (fun s => by
    have e1 := sh p s
    have e2 := sh 0 (s + l)
    rw [zero_add, (s0 _).1, (s0 _).2] at e2
    rw [← e2.1, ← e2.2] at e1
    rw [show s + ((2:ℕ):ℝ) * l = s + l + l by push_cast; ring, show ((2:ℕ):ℝ) * p = p + p by push_cast; ring]
    exact ⟨e1.1.symm, e1.2.symm⟩)
  have G_osc : ∀ j : ℕ, (j = 1 ∨ j = 2) → D.NoSq (j * p) (α + 2 * p) (α + 2 * p + l) →
      ∀ u v, |D.G (j * p) u - D.G (j * p) v| ≤ 8 * (C * (K + 2) * ε * (j * p) ^ 4) := by
    intro j hj hn
    have j1 : (1:ℝ) ≤ j := by rcases hj with rfl | rfl <;> norm_num
    have j2 : (j:ℝ) ≤ 2 := by rcases hj with rfl | rfl <;> norm_num
    have g1 : p ≤ j * p := by nlinarith
    have g2 : j * p ≤ 2 * p := by nlinarith
    have g3 := cons (j * p) (by linarith)
    refine D.osc hl (D.G_per hφ per _) (x := α + 2 * p) ?_
    intro c hc u hu
    refine (Q D (small (j * p) (by linarith) (by linarith)) (by linarith) hκ
      (fun s _ => (slope s).trans (mul_le_mul_of_nonneg_left g1 hΛ))
      (fun s hs => curv s ⟨by linarith [hs.1], by linarith [hs.2]⟩) hn c hc u hu).trans ?_
    have := mul_le_mul_of_nonneg_right g3 (show 0 ≤ (j * p) ^ 4 by positivity)
    linarith
  have o1 := G_osc 1 (Or.inl rfl) n1
  have o2 := G_osc 2 (Or.inr rfl) n2
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at o1 o2
  -- the second differences
  set E := C * (K + 2) * ε with hE
  set N : ℝ → ℝ := fun u => D.F (u + 2 * p) - 2 * D.F (u + p) + D.F u with hN
  have Nc : Continuous N := by
    have := D.F_cont
    simp only [hN]; fun_prop
  have Nsq : ∀ u v, N u ^ 2 - N v ^ 2 ≤ 320 * E * p ^ 4 := by
    intro u v
    have e1 := D.G_comb p u
    have e2 := D.G_comb p v
    have k1 := abs_le.1 (o1 u v)
    have k2 := abs_le.1 (o1 (u + p) (v + p))
    have k3 := abs_le.1 (o2 u v)
    have k4 : 8 * (E * (2 * p) ^ 4) = 128 * (E * p ^ 4) := by ring
    rw [k4] at k3
    simp only [hN]
    linarith
  set η := γ / (4 * d) with hη
  have η0 : 0 < η := by positivity
  have Nn : ∀ u v, |N u - N v| ≤ η * p ^ 2 := by
    intro u v
    refine abs_le_of_sq_le_sq ((near_const Nc Nsq u v).trans ?_) (by positivity)
    have : 1280 * E ≤ η ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ p ^ 4 by positivity)
    linarith [show (η * p ^ 2) ^ 2 = η ^ 2 * p ^ 4 by ring]
  have fin := D.affine hp hd hκ slope η0.le Nn x y
  have f1 : d * η = γ / 4 := by rw [hη]; field_simp
  have f2 : (4 * (K + Λ) + 2 * K) * p ≤ (4 * (K + Λ) + 2 * K) * ε := mul_le_mul_of_nonneg_left hpε (by positivity)
  linarith

end Arm

/-- A continuous function has a primitive. -/
theorem primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) :
    ∃ F : ℝ → E, ∀ s, HasDerivAt F (f s) s :=
  ⟨fun s => ∫ t in (0:ℝ)..s, f t, fun s => (hf.integral_hasStrictDerivAt 0 s).hasDerivAt⟩

/-- The arm `P(s) = X(s) + τ(s) n(s)`, `n = i e^{iφ}`, near a curve `X` with tangent angle `φ`. -/
noncomputable def arm (X : ℝ → ℂ) (φ τ : ℝ → ℝ) (s : ℝ) : ℂ := X s + τ s * (Complex.I * Complex.exp (φ s * Complex.I))

/-- A complex number as a point of the plane. -/
def toPlane (z : ℂ) : Plane := (z.re, z.im)

theorem arm_re (X : ℝ → ℂ) (φ τ : ℝ → ℝ) (s : ℝ) : (arm X φ τ s).re = (X s).re - τ s * Real.sin (φ s) := by
  simp [arm, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

theorem arm_im (X : ℝ → ℂ) (φ τ : ℝ → ℝ) (s : ℝ) : (arm X φ τ s).im = (X s).im + τ s * Real.cos (φ s) := by
  simp [arm, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The primitives exist, so every arm of class `C¹` is an `Arm`. -/
theorem exists_arm {φ κ τ τ' : ℝ → ℝ} {X : ℝ → ℂ} (hφ : ∀ s, HasDerivAt φ (κ s) s) (hκ : Continuous κ)
    (hX : ∀ s, HasDerivAt X (Complex.exp (φ s * Complex.I)) s) (hτ : ∀ s, HasDerivAt τ (τ' s) s) (hτ' : Continuous τ') :
    ∃ D : Arm, D.φ = φ ∧ D.κ = κ ∧ D.τ = τ ∧ D.τ' = τ' ∧ (∀ s, D.X₁ s = (X s).re) ∧ (∀ s, D.X₂ s = (X s).im) := by
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun s => (hφ s).continuousAt
  have cτ : Continuous τ := continuous_iff_continuousAt.2 fun s => (hτ s).continuousAt
  have d1 : ∀ s, HasDerivAt (fun s => (X s).re) (Real.cos (φ s)) s := fun s => by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hX s)
    simpa [Function.comp_def, Complex.exp_ofReal_mul_I_re] using this
  have d2 : ∀ s, HasDerivAt (fun s => (X s).im) (Real.sin (φ s)) s := fun s => by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hX s)
    simpa [Function.comp_def, Complex.exp_ofReal_mul_I_im] using this
  have c1 : Continuous (fun s => (X s).re) := continuous_iff_continuousAt.2 fun s => (d1 s).continuousAt
  have c2 : Continuous (fun s => (X s).im) := continuous_iff_continuousAt.2 fun s => (d2 s).continuousAt
  obtain ⟨L, hL⟩ := primitive (f := fun s => (((X s).re - τ s * Real.sin (φ s)) * ((1 - τ s * κ s) * Real.sin (φ s)
    + τ' s * Real.cos (φ s)) - ((X s).im + τ s * Real.cos (φ s)) * ((1 - τ s * κ s) * Real.cos (φ s)
    - τ' s * Real.sin (φ s))) / 2) (by fun_prop)
  obtain ⟨W, hW⟩ := primitive (f := fun s => 1 - τ s * κ s) (by fun_prop)
  obtain ⟨H, hH⟩ := primitive (f := fun s => φ s ^ 2 / 2 + τ' s * φ s) (by fun_prop)
  obtain ⟨F, hF⟩ := primitive (f := fun s => φ s + τ' s) (by fun_prop)
  exact ⟨⟨φ, κ, τ, τ', _, _, L, W, H, F, hφ, hτ, d1, d2, hL, hW, hH, hF⟩, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- If the curvature is not constant, `φ` is not affine. -/
theorem not_affine {φ κ : ℝ → ℝ} (hφ : ∀ s, HasDerivAt φ (κ s) s) (hne : ¬ ∀ s t, κ s = κ t) :
    ∃ d > 0, ∃ x y, (φ (x + d) - φ x) - (φ (y + d) - φ y) ≠ 0 := by
  by_contra h
  push Not at h
  have key : ∀ s, ∀ d > 0, κ (s + d) = κ s := by
    intro s d hd
    have e1 : HasDerivAt (fun x => φ (x + d) - φ x) (κ (s + d) - κ s) s := ((hφ (s + d)).comp_add_const s d).sub (hφ s)
    have e2 : HasDerivAt (fun x => φ (x + d) - φ x) 0 s := by
      rw [show (fun x => φ (x + d) - φ x) = fun _ => φ (0 + d) - φ 0 from funext fun x => sub_eq_zero.1 (h d hd x 0)]
      exact hasDerivAt_const s _
    exact sub_eq_zero.1 (e1.unique e2)
  refine hne fun s t => ?_
  rcases lt_trichotomy s t with hst | rfl | hst
  · have := key s (t - s) (sub_pos.2 hst)
    rw [add_sub_cancel] at this; exact this.symm
  · rfl
  · have := key t (s - t) (sub_pos.2 hst)
    rwa [add_sub_cancel] at this

end Parallel

open Parallel

/-- **Parallel turns** (`thm:parallel`(1), constant gap, bounded speed).  Let `X` be a closed curve of class `C²` and length `l`,
parametrised by arc length, with tangent angle `φ`, `φ(s + l) = φ(s) + 2π`, and curvature `κ = φ'` which is not constant (so the
curve is not a circle).  For all `Λ` and `ϑ > 0` there is `ε > 0` with the following property.  Let `P(s) = X(s) + τ(s) n(s)` be
an arm of class `C¹` with `3 + ϑ` turns, whose turns are parallel with respect to `X` with the gap `p`: `τ(s + l) = τ(s) + p`,
`0 < p ≤ ε`, and let `|τ| ≤ ε`, `|τ'| ≤ Λ p`.  Then `P` contains the vertices `P(t₀), P(t₁), P(t₂), P(t₃)` of a non-degenerate
square, two on one turn and two on the next turn (`j = 1`) or on the next but one (`j = 2`).  All four parameters are in the
interval `[α, α + (3 + ϑ) l]`, and the hypotheses on `|τ|`, `|τ'|` are needed there only. -/
theorem parallel_ring {φ κ : ℝ → ℝ} {X : ℝ → ℂ} {l : ℝ} (hl : 0 < l) (hφ : ∀ s, HasDerivAt φ (κ s) s) (hκ : Continuous κ)
    (hper : ∀ s, φ (s + l) = φ s + 2 * Real.pi) (hX : ∀ s, HasDerivAt X (Complex.exp (φ s * Complex.I)) s)
    (hXper : ∀ s, X (s + l) = X s) (hne : ¬ ∀ s t, κ s = κ t) {ϑ : ℝ} (hϑ : 0 < ϑ) (Λ : ℝ) :
    ∃ ε > 0, ∀ (p α : ℝ) (τ τ' : ℝ → ℝ), 0 < p → p ≤ ε → (∀ s, HasDerivAt τ (τ' s) s) → Continuous τ' →
      (∀ s, τ (s + l) = τ s + p) → (∀ s ∈ Icc α (α + (3 + ϑ) * l), |τ s| ≤ ε) →
      (∀ s ∈ Icc α (α + (3 + ϑ) * l), |τ' s| ≤ Λ * p) →
      ∃ j : ℕ, (j = 1 ∨ j = 2) ∧ ∃ t₀ ∈ Icc α (α + (3 + ϑ) * l), ∃ t₁ ∈ Icc α (α + (3 + ϑ) * l),
        ∃ t₂ ∈ Icc α (α + (3 + ϑ) * l), ∃ t₃ ∈ Icc α (α + (3 + ϑ) * l),
        |t₁ - t₀| ≤ 4 * p ∧ |t₂ - (t₀ + j * l)| ≤ 4 * p ∧ |t₃ - (t₀ + j * l)| ≤ 4 * p ∧
        IsSquare4 (toPlane (arm X φ τ t₀)) (toPlane (arm X φ τ t₁)) (toPlane (arm X φ τ t₂)) (toPlane (arm X φ τ t₃)) := by
  -- the curvature is periodic and bounded
  have κper : Function.Periodic κ l := fun s => by
    have e1 : HasDerivAt (fun s => φ (s + l)) (κ (s + l)) s := (hφ (s + l)).comp_add_const s l
    have e2 : HasDerivAt (fun s => φ (s + l)) (κ s) s := by
      rw [show (fun s => φ (s + l)) = fun s => φ s + 2 * Real.pi from funext hper]
      exact (hφ s).add_const _
    exact e1.unique e2
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := l)).exists_bound_of_continuousOn hκ.continuousOn
  have hK' : ∀ s, |κ s| ≤ |K| := fun s => by
    obtain ⟨y, hy, e⟩ := κper.exists_mem_Ico hl s 0
    rw [e]
    rw [zero_add] at hy
    exact (hK y (Ico_subset_Icc_self hy)).trans (le_abs_self K)
  obtain ⟨d, hd, x, y, hxy⟩ := not_affine hφ hne
  obtain ⟨ε, hε, H⟩ := Arm.core (abs_nonneg K) (abs_nonneg Λ) hl hϑ (abs_pos.2 hxy) hd
  refine ⟨ε, hε, fun p α τ τ' hp hpε hτ hτ' hτp hb hb' => ?_⟩
  obtain ⟨D, e1, e2, e3, e4, e5, e6⟩ := exists_arm hφ hκ hX hτ hτ'
  obtain ⟨j, hj, t₀, h0, t₁, h1, t₂, h2, t₃, h3, k1, k2, k3, sq⟩ := H D p α hp hpε (by rwa [e2]) (by rwa [e1])
    (fun s => by rw [e5, e5, hXper]) (fun s => by rw [e6, e6, hXper]) (by rwa [e3]) (by rwa [e3])
    (by rw [e4]; exact fun s hs => (hb' s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self Λ) hp.le))
    ⟨x, y, by rw [e1]⟩
  have pt : ∀ s, (D.a s, D.b s) = toPlane (arm X φ τ s) := fun s => by
    unfold toPlane Arm.a Arm.b
    rw [arm_re, arm_im, e1, e3, e5, e6]
  rw [pt, pt, pt, pt] at sq
  exact ⟨j, hj, t₀, h0, t₁, h1, t₂, h2, t₃, h3, k1, k2, k3, sq⟩

/-- **Parallel turns with a fixed profile** (`thm:parallel`(1)).  Let `X` be as in `parallel_ring` and let `Θ` be any function of
class `C¹` with `Θ(s + l) = Θ(s) + 1`.  Then all arms `X + p Θ n` with small gap `p > 0` contain the vertices of a
non-degenerate square, already on `3 + ϑ` turns. -/
theorem parallel_ring_profile {φ κ : ℝ → ℝ} {X : ℝ → ℂ} {l : ℝ} (hl : 0 < l) (hφ : ∀ s, HasDerivAt φ (κ s) s)
    (hκ : Continuous κ) (hper : ∀ s, φ (s + l) = φ s + 2 * Real.pi)
    (hX : ∀ s, HasDerivAt X (Complex.exp (φ s * Complex.I)) s) (hXper : ∀ s, X (s + l) = X s)
    (hne : ¬ ∀ s t, κ s = κ t) {ϑ : ℝ} (hϑ : 0 < ϑ) {Θ Θ' : ℝ → ℝ} (hΘ : ∀ s, HasDerivAt Θ (Θ' s) s)
    (hΘ' : Continuous Θ') (hΘp : ∀ s, Θ (s + l) = Θ s + 1) (α : ℝ) :
    ∃ p₀ > 0, ∀ p, 0 < p → p ≤ p₀ → ∃ t₀ ∈ Icc α (α + (3 + ϑ) * l), ∃ t₁ ∈ Icc α (α + (3 + ϑ) * l),
      ∃ t₂ ∈ Icc α (α + (3 + ϑ) * l), ∃ t₃ ∈ Icc α (α + (3 + ϑ) * l),
      IsSquare4 (toPlane (arm X φ (fun s => p * Θ s) t₀)) (toPlane (arm X φ (fun s => p * Θ s) t₁))
        (toPlane (arm X φ (fun s => p * Θ s) t₂)) (toPlane (arm X φ (fun s => p * Θ s) t₃)) := by
  have cΘ : Continuous Θ := continuous_iff_continuousAt.2 fun s => (hΘ s).continuousAt
  obtain ⟨Λ, hΛ⟩ := (isCompact_Icc (a := α) (b := α + (3 + ϑ) * l)).exists_bound_of_continuousOn hΘ'.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := α) (b := α + (3 + ϑ) * l)).exists_bound_of_continuousOn cΘ.continuousOn
  obtain ⟨ε, hε, H⟩ := parallel_ring hl hφ hκ hper hX hXper hne hϑ Λ
  have M1 : 0 < |M| + 1 := by positivity
  refine ⟨ε / (|M| + 1), by positivity, fun p hp hp0 => ?_⟩
  rw [le_div_iff₀ M1] at hp0
  have hpε : p ≤ ε := by nlinarith [abs_nonneg M]
  obtain ⟨j, -, t₀, h0, t₁, h1, t₂, h2, t₃, h3, -, -, -, sq⟩ := H p α (fun s => p * Θ s) (fun s => p * Θ' s) hp hpε
    (fun s => (hΘ s).const_mul p) (hΘ'.const_mul p) (fun s => by rw [hΘp]; ring)
    (fun s hs => by
      rw [abs_mul, abs_of_pos hp]
      have : |Θ s| ≤ |M| + 1 := ((hM s hs).trans (le_abs_self M)).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left this hp.le).trans hp0)
    (fun s hs => by
      rw [abs_mul, abs_of_pos hp, mul_comm]
      exact mul_le_mul_of_nonneg_right (hΛ s hs) hp.le)
  exact ⟨t₀, h0, t₁, h1, t₂, h2, t₃, h3, sq⟩

/-! ### Examples: the hypotheses can be satisfied -/

/-- **Closed curves that are not circles.**  For `a ≠ 0` the function `φ(s) = s + a sin 2s` is the tangent angle of a closed
curve of class `C²` and length `2π` with the curvature `1 + 2 a cos 2s`, which is not constant.  (The curve is closed because
`φ(s + π) = φ(s) + π`; for `|a| < 1/2` it is convex.) -/
theorem Parallel.oval {a : ℝ} (ha : a ≠ 0) : ∃ X : ℝ → ℂ,
    (∀ s, HasDerivAt (fun s => s + a * Real.sin (2 * s)) (1 + 2 * a * Real.cos (2 * s)) s) ∧
    Continuous (fun s => 1 + 2 * a * Real.cos (2 * s)) ∧
    (∀ s, (s + 2 * Real.pi) + a * Real.sin (2 * (s + 2 * Real.pi)) = (s + a * Real.sin (2 * s)) + 2 * Real.pi) ∧
    (∀ s : ℝ, HasDerivAt X (Complex.exp ((s + a * Real.sin (2 * s) : ℝ) * Complex.I)) s) ∧
    (∀ s, X (s + 2 * Real.pi) = X s) ∧ ¬ ∀ s t, 1 + 2 * a * Real.cos (2 * s) = 1 + 2 * a * Real.cos (2 * t) := by
  obtain ⟨X, hX⟩ := primitive (f := fun s : ℝ => Complex.exp ((s + a * Real.sin (2 * s) : ℝ) * Complex.I)) (by fun_prop)
  refine ⟨X, fun s => ?_, by fun_prop, fun s => ?_, hX, fun s => ?_, fun h => ?_⟩
  · refine ((hasDerivAt_id s).add ((((hasDerivAt_id s).const_mul 2).sin).const_mul a)).congr_deriv ?_
    simp only [id]; ring
  · rw [show 2 * (s + 2 * Real.pi) = 2 * s + (2:ℕ) * (2 * Real.pi) by push_cast; ring, Real.sin_add_nat_mul_two_pi]
    ring
  · -- `X(s + π) + X(s)` is constant
    have key : ∀ s, HasDerivAt (fun s => X (s + Real.pi) + X s) 0 s := fun s => by
      refine (((hX (s + Real.pi)).comp_add_const s Real.pi).add (hX s)).congr_deriv ?_
      rw [show 2 * (s + Real.pi) = 2 * s + 2 * Real.pi by ring, Real.sin_add_two_pi,
        show ((s + Real.pi + a * Real.sin (2 * s) : ℝ) : ℂ) * Complex.I
          = ((s + a * Real.sin (2 * s) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    have cst : ∀ s, X (s + Real.pi) + X s = X (0 + Real.pi) + X 0 := fun s =>
      is_const_of_deriv_eq_zero (f := fun s => X (s + Real.pi) + X s) (fun s => (key s).differentiableAt)
        (fun s => (key s).deriv) s 0
    have h1 := cst s
    have h2 := cst (s + Real.pi)
    rw [show s + 2 * Real.pi = s + Real.pi + Real.pi by ring]
    linear_combination h2 - h1
  · have := h 0 (Real.pi / 2)
    rw [mul_zero, Real.cos_zero, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.cos_pi] at this
    exact ha (by linarith)

/-- There are arms in the sense of the structure `Parallel.Arm` near curves that are not circles. -/
example : ∃ D : Parallel.Arm, D.φ = (fun s => s + 1 / 4 * Real.sin (2 * s)) ∧ D.τ = (fun s => s / (2 * Real.pi)) := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6⟩ := Parallel.oval (a := 1 / 4) (by norm_num)
  obtain ⟨D, e1, -, e3, -⟩ := exists_arm h1 h2 h4 (τ := fun s => s / (2 * Real.pi)) (τ' := fun _ => 1 / (2 * Real.pi))
    (fun s => (hasDerivAt_id s).div_const _) continuous_const
  exact ⟨D, e1, e3⟩

/-- **The hypotheses of `parallel_ring` can be satisfied.**  Arms of constant speed near the oval `φ(s) = s + a sin 2s`,
`a ≠ 0`: for all small `p > 0` the first `3 + ϑ` turns of `X(s) + p s / (2π) n(s)` contain the vertices of a square. -/
theorem parallel_ring_oval {a : ℝ} (ha : a ≠ 0) {ϑ : ℝ} (hϑ : 0 < ϑ) : ∃ X : ℝ → ℂ,
    (∀ s : ℝ, HasDerivAt X (Complex.exp ((s + a * Real.sin (2 * s) : ℝ) * Complex.I)) s) ∧ (∀ s, X (s + 2 * Real.pi) = X s) ∧
    ∃ p₀ > 0, ∀ p, 0 < p → p ≤ p₀ → ∃ t₀ ∈ Icc 0 ((3 + ϑ) * (2 * Real.pi)), ∃ t₁ ∈ Icc 0 ((3 + ϑ) * (2 * Real.pi)),
      ∃ t₂ ∈ Icc 0 ((3 + ϑ) * (2 * Real.pi)), ∃ t₃ ∈ Icc 0 ((3 + ϑ) * (2 * Real.pi)),
      IsSquare4 (toPlane (arm X (fun s => s + a * Real.sin (2 * s)) (fun s => p * (s / (2 * Real.pi))) t₀))
        (toPlane (arm X (fun s => s + a * Real.sin (2 * s)) (fun s => p * (s / (2 * Real.pi))) t₁))
        (toPlane (arm X (fun s => s + a * Real.sin (2 * s)) (fun s => p * (s / (2 * Real.pi))) t₂))
        (toPlane (arm X (fun s => s + a * Real.sin (2 * s)) (fun s => p * (s / (2 * Real.pi))) t₃)) := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6⟩ := Parallel.oval ha
  refine ⟨X, h4, h5, ?_⟩
  have := parallel_ring_profile Real.two_pi_pos h1 h2 h3 h4 h5 h6 hϑ (Θ := fun s => s / (2 * Real.pi))
    (Θ' := fun _ => 1 / (2 * Real.pi)) (fun s => (hasDerivAt_id s).div_const _) continuous_const
    (fun s => by rw [add_div, div_self Real.two_pi_pos.ne']) 0
  simpa only [zero_add] using this

/-- `parallel_ring_oval` for `a = 1/4`, `ϑ = 1/10`. -/
example := parallel_ring_oval (a := 1 / 4) (by norm_num) (ϑ := 1 / 10) (by norm_num)

end InscribedSquare

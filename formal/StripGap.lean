module

public import InscribedSquare
public import Trimming
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

/-!
# Thin strips and extremal gaps (Section 17)

* `poincare_miranda`: the Poincaré–Miranda theorem, from Brouwer's theorem for boxes (typed hypothesis).
* `thin_strip`: the Non-Round Thin-Strip Theorem.  Let `P` be a square with directions `τ i` at its vertices such that
  the linearized problem "a square with vertices on the lines `P i + ℝ τ i`" is non-degenerate.  Then any four arcs that
  cross the boxes `|x| ≤ a`, `|y| ≤ δ` around the vertices lengthwise carry a square, if `K δ ≤ a`.
* `vertex_sweep`: an arc that follows a curve `Γ` closely, once around, inscribes a square unless its end is at a vertex
  of an inscribed square of `Γ`.
* `shift_max`, `shift_min`: `g (x + h (g x)) = g x` has a solution near every local extremum of `g`.
* `gap_max`, `gap_min`: a strand over a straight strand whose gap has a local maximum or minimum inscribes a square of
  side equal to the gap.
* `gap_extremum`: the same for curved strands, for an extremum with a margin.
* `margin_needed`: without a margin this fails, for strands of arbitrarily small curvature.
* `ring_gap_max`: the same over a round strand.
* `cap_square`: closing a strip that widens towards its end by a straight cut creates a square.

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Set Topology Filter

namespace InscribedSquare.Strip

/-! ### Thin strips -/

/-- Poincaré–Miranda on the unit cube. -/
theorem poincare_miranda {n : ℕ} (hB : BrouwerBox n) {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : ContinuousOn F (Icc 0 1)) (h0 : ∀ s ∈ Icc (0 : Fin n → ℝ) 1, ∀ i, s i = 0 → F s i ≤ 0)
    (h1 : ∀ s ∈ Icc (0 : Fin n → ℝ) 1, ∀ i, s i = 1 → 0 ≤ F s i) : ∃ s ∈ Icc (0 : Fin n → ℝ) 1, F s = 0 := by
  obtain ⟨s, hs, he⟩ := hB 0 1 (fun _ => zero_le_one) (fun s i => max 0 (min 1 (s i - F s i))) (by
      refine continuousOn_pi.2 fun i => ?_
      have h1 : ContinuousOn (fun s : Fin n → ℝ => s i) (Icc 0 1) := (continuous_apply i).continuousOn
      have h2 : ContinuousOn (fun s => F s i) (Icc 0 1) := (continuousOn_pi.1 hF) i
      exact continuousOn_const.sup (continuousOn_const.inf (h1.sub h2)))
    (fun s _ => ⟨fun i => le_max_left _ _, fun i => max_le zero_le_one (min_le_left _ _)⟩)
  refine ⟨s, hs, funext fun i => ?_⟩
  have hi := congrFun he i
  beta_reduce at hi
  have a0 : 0 ≤ s i := hs.1 i
  have a1 : s i ≤ 1 := hs.2 i
  rw [Pi.zero_apply]
  rcases eq_or_lt_of_le a0 with e0 | e0
  · have := h0 s hs i e0.symm
    rw [← e0] at hi
    have h2 : min 1 (0 - F s i) ≤ 0 := (le_max_right _ _).trans hi.le
    rcases min_le_iff.1 h2 with h3 | h3
    · linarith
    · linarith
  rcases eq_or_lt_of_le a1 with e1 | e1
  · have := h1 s hs i e1
    rw [e1] at hi
    have h2 : 1 ≤ min 1 (1 - F s i) := by
      by_contra hc
      have : max 0 (min 1 (1 - F s i)) < 1 := max_lt zero_lt_one (not_le.1 hc)
      linarith
    have := le_min_iff.1 h2
    linarith [this.2]
  · -- interior
    have h2 : min 1 (s i - F s i) = s i := by
      rcases le_total 0 (min 1 (s i - F s i)) with h | h
      · rw [max_eq_right h] at hi; exact hi
      · rw [max_eq_left h] at hi; linarith
    rcases min_choice 1 (s i - F s i) with h | h
    · linarith
    · linarith

/-- The four linear equations of a square `A B C D`: `D - A = i (B - A)` and `A + C = B + D`. -/
def eqs : (Fin 4 → Plane) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun V := ![(V 3).1 - (V 0).1 + ((V 1).2 - (V 0).2), (V 3).2 - (V 0).2 - ((V 1).1 - (V 0).1),
    (V 0).1 + (V 2).1 - (V 1).1 - (V 3).1, (V 0).2 + (V 2).2 - (V 1).2 - (V 3).2]
  map_add' V W := by
    funext i; fin_cases i <;> simp <;> ring
  map_smul' c V := by
    funext i; fin_cases i <;> simp <;> ring

theorem square_of_eqs {V : Fin 4 → Plane} (h : eqs V = 0) (hne : V 0 ≠ V 1) : IsSquare4 (V 0) (V 1) (V 2) (V 3) := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  simp [eqs] at e0 e1 e2 e3
  refine ⟨(V 1).1 - (V 0).1, (V 1).2 - (V 0).2, ?_, ?_, ?_, ?_⟩
  · intro hc
    have c1 := congrArg Prod.fst hc; have c2 := congrArg Prod.snd hc
    dsimp only at c1 c2
    exact hne (Prod.ext (by linarith) (by linarith))
  all_goals refine Prod.ext ?_ ?_ <;> dsimp only <;> linarith

/-- The point with coordinates `(x, y)` in the frame `(τ, iτ)` at `P`. -/
def frame (P τ : Plane) (x y : ℝ) : Plane := (P.1 + x * τ.1 - y * τ.2, P.2 + x * τ.2 + y * τ.1)

/-- **Non-Round Thin-Strip Theorem.**  `P 0, …, P 3` is a square and `τ i` are directions at its vertices.  `W` is a
left inverse, up to `eqs`, of the linearization `x ↦ eqs (x i τ i)` (so the square is transverse), and `W` maps normal
displacements of size at most `δ` to tangential displacements of size at most `a` (with `K = ‖W ∘ eqs ∘ ν‖`, this is
`K δ ≤ a`).  Four arcs which cross the boxes `[-a, a] × [-δ, δ]` around the vertices lengthwise (`x i` runs from `≤ -a`
to `≥ a`, in any manner) contain the vertices of a square, one on each arc. -/
theorem thin_strip (hB : BrouwerBox 4) {P τ : Fin 4 → Plane} (hP : eqs P = 0)
    (W : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (hinj : Function.Injective W)
    (hW : ∀ x : Fin 4 → ℝ, W (eqs fun i => (x i * (τ i).1, x i * (τ i).2)) = x) {a δ : ℝ}
    (hK : ∀ y : Fin 4 → ℝ, (∀ i, |y i| ≤ δ) → ∀ i, |W (eqs fun i => (-(y i * (τ i).2), y i * (τ i).1)) i| ≤ a)
    {x y : Fin 4 → ℝ → ℝ} (hx : ∀ i, ContinuousOn (x i) (Icc 0 1)) (hy : ∀ i, ContinuousOn (y i) (Icc 0 1))
    (h0 : ∀ i, x i 0 ≤ -a) (h1 : ∀ i, a ≤ x i 1) (hδ : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, |y i s| ≤ δ)
    (hne : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, frame (P 0) (τ 0) (x 0 s) (y 0 s) ≠ frame (P 1) (τ 1) (x 1 t) (y 1 t)) :
    ∃ s ∈ Icc (0 : Fin 4 → ℝ) 1, IsSquare4 (frame (P 0) (τ 0) (x 0 (s 0)) (y 0 (s 0)))
      (frame (P 1) (τ 1) (x 1 (s 1)) (y 1 (s 1))) (frame (P 2) (τ 2) (x 2 (s 2)) (y 2 (s 2)))
      (frame (P 3) (τ 3) (x 3 (s 3)) (y 3 (s 3))) := by
  set V : (Fin 4 → ℝ) → Fin 4 → Plane := fun s i => frame (P i) (τ i) (x i (s i)) (y i (s i)) with hV
  -- the equations in tangential coordinates
  have key : ∀ s, W (eqs (V s)) = (fun i => x i (s i)) + W (eqs fun i => (-(y i (s i) * (τ i).2), y i (s i) * (τ i).1)) := by
    intro s
    have split : V s = P + ((fun i => (x i (s i) * (τ i).1, x i (s i) * (τ i).2)) +
        fun i => (-(y i (s i) * (τ i).2), y i (s i) * (τ i).1)) := by
      funext i
      refine Prod.ext ?_ ?_ <;> simp only [hV, frame, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> ring
    rw [split, map_add, hP, zero_add, map_add, map_add, hW]
  have mem : ∀ s ∈ Icc (0 : Fin 4 → ℝ) 1, ∀ i, s i ∈ Icc (0:ℝ) 1 := fun s hs i => ⟨hs.1 i, hs.2 i⟩
  have small : ∀ s ∈ Icc (0 : Fin 4 → ℝ) 1, ∀ i,
      |W (eqs fun i => (-(y i (s i) * (τ i).2), y i (s i) * (τ i).1)) i| ≤ a :=
    fun s hs i => hK (fun i => y i (s i)) (fun i => hδ i _ (mem s hs i)) i
  have hVc : ContinuousOn V (Icc 0 1) := by
    refine continuousOn_pi.2 fun i => ?_
    have c1 : ContinuousOn (fun s : Fin 4 → ℝ => x i (s i)) (Icc 0 1) :=
      (hx i).comp (continuous_apply i).continuousOn fun s hs => mem s hs i
    have c2 : ContinuousOn (fun s : Fin 4 → ℝ => y i (s i)) (Icc 0 1) :=
      (hy i).comp (continuous_apply i).continuousOn fun s hs => mem s hs i
    exact ((continuousOn_const.add (c1.mul continuousOn_const)).sub (c2.mul continuousOn_const)).prodMk
      ((continuousOn_const.add (c1.mul continuousOn_const)).add (c2.mul continuousOn_const))
  obtain ⟨s, hs, he⟩ := poincare_miranda hB (F := fun s => W (eqs (V s)))
    ((LinearMap.continuous_of_finiteDimensional (W ∘ₗ eqs)).comp_continuousOn hVc) (fun s hs i hi => by
      rw [key, Pi.add_apply]
      rw [hi]
      have := (abs_le.1 (small s hs i)).2
      have := h0 i
      linarith) (fun s hs i hi => by
      rw [key, Pi.add_apply]
      rw [hi]
      have := (abs_le.1 (small s hs i)).1
      have := h1 i
      linarith)
  have hz : eqs (V s) = 0 := hinj (by rw [map_zero]; exact he)
  exact ⟨s, hs, square_of_eqs hz (hne _ (mem s hs 0) _ (mem s hs 1))⟩

/-! ### Limit shapes: every point is a vertex -/

/-- **Vertex sweep.**  Let `Γ` be a Jordan curve such that `Γ t₀` is not a vertex of an inscribed square, and let
`g k → Γ` uniformly, where every `g k` has an inscribed square of side at least `√η` (for `C¹` limits this holds for
all Jordan curves near `Γ`, by Theorem A of the paper).  Then for large `k` the curve `g k` has a square without
vertices near the parameter `t₀`.  So an arc that follows `Γ` once around, starting and ending near `Γ t₀`, inscribes
a square, however its ends are joined. -/
theorem vertex_sweep (Γ : JordanCurve) {t₀ : T}
    (hv : ∀ b c d : T, ¬ IsSquare4 (Γ.toFun t₀) (Γ.toFun b) (Γ.toFun c) (Γ.toFun d)) {g : ℕ → T → Plane}
    (hlim : TendstoUniformly g Γ.toFun atTop) {η : ℝ} (hη : 0 < η)
    (hsq : ∀ k, ∃ a b c d : T, IsSquare4 (g k a) (g k b) (g k c) (g k d) ∧ η ≤ sqd (g k a) (g k b)) :
    ∃ h > 0, ∀ᶠ k in atTop, ∃ a b c d : T, IsSquare4 (g k a) (g k b) (g k c) (g k d) ∧
      h ≤ dist a t₀ ∧ h ≤ dist b t₀ ∧ h ≤ dist c t₀ ∧ h ≤ dist d t₀ := by
  by_contra H
  push Not at H
  -- squares with first vertex close to `t₀`
  have near : ∀ n : ℕ, ∃ k ≥ n, ∃ a b c d : T, IsSquare4 (g k a) (g k b) (g k c) (g k d) ∧
      η ≤ sqd (g k a) (g k b) ∧ dist a t₀ < 1 / ((n:ℝ) + 1) := by
    intro n
    obtain ⟨k, hk, h⟩ := (frequently_atTop.1 (H _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))) n
    obtain ⟨a, b, c, d, hS, hs⟩ := hsq k
    obtain ⟨-, m1, m2, m3, -, -⟩ := hS.metric
    have h' := h a b c d hS
    by_cases ha : dist a t₀ < 1 / ((n:ℝ) + 1)
    · exact ⟨k, hk, a, b, c, d, hS, hs, ha⟩
    by_cases hb : dist b t₀ < 1 / ((n:ℝ) + 1)
    · exact ⟨k, hk, b, c, d, a, hS.rotate, by rw [m1]; exact hs, hb⟩
    by_cases hc : dist c t₀ < 1 / ((n:ℝ) + 1)
    · exact ⟨k, hk, c, d, a, b, hS.rotate.rotate, by rw [m2]; exact hs, hc⟩
    · exact ⟨k, hk, d, a, b, c, hS.rotate.rotate.rotate, by rw [m3]; exact hs,
        h' (not_lt.1 ha) (not_lt.1 hb) (not_lt.1 hc)⟩
  choose k hk a b c d hS hs ha using near
  obtain ⟨⟨b', c', d'⟩, -, φ, hφ, hlim'⟩ := isCompact_univ.tendsto_subseq (x := fun n => (b n, c n, d n)) fun _ => mem_univ _
  have hk' : Tendsto (fun n => k (φ n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (hφ.id_le n).trans (hk _)) tendsto_id
  have ha' : Tendsto (fun n => a (φ n)) atTop (𝓝 t₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (ha _).le)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  have conv : ∀ {x : ℕ → T} {y : T}, Tendsto (fun n => x (φ n)) atTop (𝓝 y) →
      Tendsto (fun n => g (k (φ n)) (x (φ n))) atTop (𝓝 (Γ.toFun y)) := fun hx =>
    (TendstoUniformly.tendsto_comp (F := fun n => g (k (φ n)))
      (fun U hU => hk'.eventually (hlim U hU)) Γ.continuous'.continuousAt hx)
  have p := (Prod.tendsto_iff _ _).1 hlim'
  have q := (Prod.tendsto_iff _ _).1 p.2
  exact hv b' c' d' (isSquare4_of_tendsto (conv ha') (conv p.1) (conv q.1) (conv q.2) hη (fun n => hS _) fun n => hs _).1

/-! ### Extremal gaps -/

/-- If `g` has a maximum at `x₀` on `[x₀ - H, x₀ + H]` and the shifts `h (g x)` are in `[0, H]`, then
`g (x + h (g x)) = g x` for some `x ≤ x₀ ≤ x + h (g x)`. -/
theorem shift_max {g h : ℝ → ℝ} {x₀ H : ℝ} (hg : ContinuousOn g (Icc (x₀ - H) (x₀ + H))) (hh : Continuous h)
    (hH : ∀ x ∈ Icc (x₀ - H) (x₀ + H), 0 ≤ h (g x) ∧ h (g x) ≤ H)
    (hmax : ∀ x ∈ Icc (x₀ - H) (x₀ + H), g x ≤ g x₀) (h0 : 0 ≤ H) :
    ∃ x, x₀ - H ≤ x ∧ x ≤ x₀ ∧ x₀ ≤ x + h (g x) ∧ g (x + h (g x)) = g x := by
  have hsub : Icc (x₀ - H) x₀ ⊆ Icc (x₀ - H) (x₀ + H) := Icc_subset_Icc_right (by linarith)
  have c1 : ContinuousOn (fun x => x + h (g x)) (Icc (x₀ - H) x₀) :=
    continuousOn_id.add (hh.comp_continuousOn (hg.mono hsub))
  have maps : ∀ x ∈ Icc (x₀ - H) x₀, x + h (g x) ∈ Icc (x₀ - H) (x₀ + H) := by
    intro x hx
    have := hH x (hsub hx)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- `x₁` with `x₁ + h (g x₁) = x₀`
  obtain ⟨x₁, hx₁, e₁⟩ : x₀ ∈ (fun x => x + h (g x)) '' Icc (x₀ - H) x₀ := by
    refine intermediate_value_Icc (by linarith) c1 ⟨?_, ?_⟩
    · have := (hH (x₀ - H) ⟨le_rfl, by linarith⟩).2; linarith
    · have := (hH x₀ ⟨by linarith, by linarith⟩).1; linarith
  beta_reduce at e₁
  have hsub' : Icc x₁ x₀ ⊆ Icc (x₀ - H) x₀ := Icc_subset_Icc_left hx₁.1
  have c2 : ContinuousOn (fun x => g (x + h (g x)) - g x) (Icc x₁ x₀) :=
    (hg.comp (c1.mono hsub') fun x hx => maps x (hsub' hx)).sub (hg.mono (hsub'.trans hsub))
  obtain ⟨x, hx, e⟩ : (0:ℝ) ∈ (fun x => g (x + h (g x)) - g x) '' Icc x₁ x₀ := by
    refine intermediate_value_Icc' hx₁.2 c2 ⟨?_, ?_⟩
    · have := hmax _ (maps x₀ ⟨by linarith, le_rfl⟩); linarith
    · rw [e₁]; have := hmax x₁ (hsub hx₁); linarith
  beta_reduce at e
  by_cases hge : x₀ ≤ x + h (g x)
  · exact ⟨x, (hsub' hx).1, hx.2, hge, by linarith⟩
  · -- otherwise move on to the last zero; the first point after it where the shift passes `x₀` works as well
    push Not at hge
    -- on `[x, x₀]` choose the largest `x'` with `x' + h (g x') = x₀`
    have hx' : x ∈ Icc (x₀ - H) x₀ := hsub' hx
    set Z := Icc x x₀ ∩ {z | z + h (g z) ≤ x₀} with hZ
    have cZ : ContinuousOn (fun z => z + h (g z)) (Icc x x₀) := c1.mono (Icc_subset_Icc_left hx'.1)
    have hZc : IsClosed Z := cZ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hZk : IsCompact Z := isCompact_Icc.of_isClosed_subset hZc inter_subset_left
    obtain ⟨z, hz, hzmax⟩ := hZk.exists_isGreatest ⟨x, ⟨le_rfl, hx.2⟩, hge.le⟩
    have z0 : z ≤ x₀ := hz.1.2
    have zI : z ∈ Icc (x₀ - H) x₀ := ⟨hx'.1.trans hz.1.1, z0⟩
    have ez : z + h (g z) = x₀ := by
      by_contra hne
      have hlt : z + h (g z) < x₀ := lt_of_le_of_ne hz.2 hne
      obtain ⟨w, hw, ew⟩ : x₀ ∈ (fun x => x + h (g x)) '' Icc z x₀ := by
        refine intermediate_value_Icc z0 (c1.mono (Icc_subset_Icc_left zI.1)) ⟨hlt.le, ?_⟩
        have := (hH x₀ ⟨by linarith, by linarith⟩).1; linarith
      have := hzmax ⟨⟨hz.1.1.trans hw.1, hw.2⟩, le_of_eq ew⟩
      have : w = z := le_antisymm this hw.1
      subst this
      exact hne ew
    have after : ∀ w ∈ Icc z x₀, x₀ ≤ w + h (g w) := by
      intro w hw
      by_contra hc
      have := hzmax ⟨⟨hz.1.1.trans hw.1, hw.2⟩, (not_le.1 hc).le⟩
      have : w = z := le_antisymm this hw.1
      subst this
      exact hc (le_of_eq ez.symm)
    have c3 : ContinuousOn (fun x => g (x + h (g x)) - g x) (Icc z x₀) :=
      (hg.comp (c1.mono (Icc_subset_Icc_left zI.1)) fun x hx => maps x ⟨zI.1.trans hx.1, hx.2⟩).sub
        (hg.mono ((Icc_subset_Icc_left zI.1).trans hsub))
    obtain ⟨w, hw, ew⟩ : (0:ℝ) ∈ (fun x => g (x + h (g x)) - g x) '' Icc z x₀ := by
      refine intermediate_value_Icc' z0 c3 ⟨?_, ?_⟩
      · have := hmax _ (maps x₀ ⟨by linarith, le_rfl⟩); linarith
      · rw [ez]; have := hmax z (hsub zI); linarith
    beta_reduce at ew
    exact ⟨w, zI.1.trans hw.1, hw.2, after w hw, by linarith⟩

/-- The same for a minimum. -/
theorem shift_min {g h : ℝ → ℝ} {x₀ H : ℝ} (hg : ContinuousOn g (Icc (x₀ - H) (x₀ + H))) (hh : Continuous h)
    (hH : ∀ x ∈ Icc (x₀ - H) (x₀ + H), 0 ≤ h (g x) ∧ h (g x) ≤ H)
    (hmin : ∀ x ∈ Icc (x₀ - H) (x₀ + H), g x₀ ≤ g x) (h0 : 0 ≤ H) :
    ∃ x, x₀ - H ≤ x ∧ x ≤ x₀ ∧ x₀ ≤ x + h (g x) ∧ g (x + h (g x)) = g x := by
  have hh' : Continuous fun y : ℝ => h (-y) := hh.comp continuous_neg
  obtain ⟨x, h1, h2, h3, h4⟩ := shift_max (g := fun x => -g x) (h := fun y => h (-y)) (x₀ := x₀) (H := H)
    hg.neg hh' (fun x hx => by simpa using hH x hx) (fun x hx => by simpa using hmin x hx) h0
  simp only [neg_neg, neg_inj] at h3 h4
  exact ⟨x, h1, h2, h3, h4⟩

/-- **Gap-Extremum Lemma, maximum.**  Two strands `y = 0` and `y = g x`.  If the gap `g` has a local maximum at `x₀`,
over the interval of radius `g x₀` around `x₀`, the two strands inscribe a square of side `g x`, `x` near `x₀`.
There is no condition on the curvature.  To the right of `x₀` the strands may meet (`g = 0`): so a strip that has
become wider cannot be closed by strands of this form without creating a square. -/
theorem gap_max {g : ℝ → ℝ} {x₀ : ℝ} (hg : ContinuousOn g (Icc (x₀ - g x₀) (x₀ + g x₀)))
    (h0 : 0 ≤ g x₀) (hnn : ∀ x ∈ Icc (x₀ - g x₀) (x₀ + g x₀), 0 ≤ g x) (hpos : ∀ x ∈ Icc (x₀ - g x₀) x₀, 0 < g x)
    (hmax : ∀ x ∈ Icc (x₀ - g x₀) (x₀ + g x₀), g x ≤ g x₀) :
    ∃ x ∈ Icc (x₀ - g x₀) x₀, x₀ ≤ x + g x ∧ IsSquare4 (x, 0) (x + g x, 0) (x + g x, g (x + g x)) (x, g x) := by
  obtain ⟨x, h1, h2, h3, h4⟩ := shift_max (h := id) hg continuous_id
    (fun x hx => ⟨hnn x hx, hmax x hx⟩) hmax h0
  simp only [id] at h3 h4
  have := hpos x ⟨h1, h2⟩
  refine ⟨x, ⟨h1, h2⟩, h3, g x, 0, ?_, ?_, ?_, ?_⟩
  · intro h; exact this.ne' (congrArg Prod.fst h)
  · simp
  · rw [h4]; simp
  · simp

/-- **Gap-Extremum Lemma, minimum**, over an interval of radius `H ≥ sup g`. -/
theorem gap_min {g : ℝ → ℝ} {x₀ H : ℝ} (hg : ContinuousOn g (Icc (x₀ - H) (x₀ + H)))
    (hpos : ∀ x ∈ Icc (x₀ - H) (x₀ + H), 0 < g x ∧ g x ≤ H) (h0 : 0 ≤ H)
    (hmin : ∀ x ∈ Icc (x₀ - H) (x₀ + H), g x₀ ≤ g x) :
    ∃ x ∈ Icc (x₀ - H) x₀, x₀ ≤ x + g x ∧ IsSquare4 (x, 0) (x + g x, 0) (x + g x, g (x + g x)) (x, g x) := by
  obtain ⟨x, h1, h2, h3, h4⟩ := shift_min (h := id) hg continuous_id
    (fun x hx => ⟨(hpos x hx).1.le, (hpos x hx).2⟩) hmin h0
  simp only [id] at h3 h4
  have := (hpos x ⟨h1, by linarith⟩).1
  refine ⟨x, ⟨h1, h2⟩, h3, g x, 0, ?_, ?_, ?_, ?_⟩
  · intro h; exact this.ne' (congrArg Prod.fst h)
  · simp
  · rw [h4]; simp
  · simp

/-- **Gap-Extremum Lemma for curved strands.**  Lower strand `y = f x` with `f` `L`-Lipschitz, upper strand
`y = f x + g x`, `g` continuous.  If the gap has a local maximum or minimum at `x₀` with margin `2 L² s` against the points
at distance `s` (for `s` between the bounds `s₀`, `s₁` of the gap), the strands inscribe a square of side about `g`.
A margin is needed: `code/endgame_lab/gap_threshold.py`. -/
theorem gap_extremum (hB : BrouwerBox 2) {f g : ℝ → ℝ} {L x₀ s₀ s₁ : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v, |f u - f v| ≤ L * |u - v|) (hg : Continuous g) (h0 : 0 < s₀) (h01 : s₀ ≤ s₁)
    (hlow : ∀ u, |u - x₀| ≤ (1 + L) * s₁ → (1 + L ^ 2) * s₀ ≤ g u)
    (hhigh : ∀ u, |u - x₀| ≤ (1 + L) * s₁ → g u ≤ (1 - L ^ 2) * s₁)
    (hext : (∀ d, |d| ≤ L * s₁ → ∀ s ∈ Icc s₀ s₁,
        g (x₀ + d + s) + 2 * L ^ 2 * s ≤ g (x₀ + d) ∧ g (x₀ + d - s) + 2 * L ^ 2 * s ≤ g (x₀ + d)) ∨
      (∀ d, |d| ≤ L * s₁ → ∀ s ∈ Icc s₀ s₁,
        g (x₀ + d) + 2 * L ^ 2 * s ≤ g (x₀ + d + s) ∧ g (x₀ + d) + 2 * L ^ 2 * s ≤ g (x₀ + d - s))) :
    ∃ x s Δ : ℝ, x₀ - s ≤ x ∧ x ≤ x₀ ∧ s ∈ Icc s₀ s₁ ∧ IsSquare4 (x, f x) (x + s, f (x + s))
      (x + s - Δ, f (x + s - Δ) + g (x + s - Δ)) (x - Δ, f (x - Δ) + g (x - Δ)) := by
  have hfc : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun u v => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]; exact hf u v
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ d, |d| ≤ L * s₁ → ∀ s ∈ Icc s₀ s₁,
      σ * (g (x₀ + d + s) - g (x₀ + d)) + 2 * L ^ 2 * s ≤ 0 ∧ 2 * L ^ 2 * s ≤ σ * (g (x₀ + d) - g (x₀ + d - s)) := by
    rcases hext with h | h
    · exact ⟨1, Or.inl rfl, fun d hd s hs => by have := h d hd s hs; constructor <;> linarith [this.1, this.2]⟩
    · exact ⟨-1, Or.inr rfl, fun d hd s hs => by have := h d hd s hs; constructor <;> linarith [this.1, this.2]⟩
  let sz : (Fin 2 → ℝ) → ℝ := fun z => s₀ + z 1 * (s₁ - s₀)
  let xz : (Fin 2 → ℝ) → ℝ := fun z => x₀ - z 0 * sz z
  let Δz : (Fin 2 → ℝ) → ℝ := fun z => f (xz z + sz z) - f (xz z)
  let E1 : (Fin 2 → ℝ) → ℝ := fun z => f (xz z) + sz z - (f (xz z - Δz z) + g (xz z - Δz z))
  let E2 : (Fin 2 → ℝ) → ℝ := fun z => f (xz z + sz z) + sz z - (f (xz z + sz z - Δz z) + g (xz z + sz z - Δz z))
  have cs : Continuous sz := by fun_prop
  have cx : Continuous xz := by fun_prop
  have cΔ : Continuous Δz := by fun_prop
  have c1 : Continuous E1 := by fun_prop
  have c2 : Continuous E2 := by fun_prop
  have hsz : ∀ z ∈ Icc (0 : Fin 2 → ℝ) 1, sz z ∈ Icc s₀ s₁ := by
    intro z hz
    have a := hz.1 1; have b := hz.2 1
    simp only [Pi.zero_apply, Pi.one_apply] at a b
    constructor <;> simp only [sz] <;> nlinarith
  have hΔ : ∀ z ∈ Icc (0 : Fin 2 → ℝ) 1, |Δz z| ≤ L * sz z := by
    intro z hz
    have := hf (xz z + sz z) (xz z)
    rwa [add_sub_cancel_left, abs_of_pos (h0.trans_le (hsz z hz).1)] at this
  have err : ∀ z ∈ Icc (0 : Fin 2 → ℝ) 1, ∀ u, |f (u - Δz z) - f u| ≤ L ^ 2 * sz z := by
    intro z hz u
    have h1 := hf (u - Δz z) u
    rw [sub_sub_cancel_left, abs_neg] at h1
    have h2 := mul_le_mul_of_nonneg_left (hΔ z hz) hL
    linarith [show L * (L * sz z) = L ^ 2 * sz z by ring]
  have near : ∀ z ∈ Icc (0 : Fin 2 → ℝ) 1, |xz z - Δz z - x₀| ≤ (1 + L) * s₁ := by
    intro z hz
    have a := hz.1 0; have b := hz.2 0
    simp only [Pi.zero_apply, Pi.one_apply] at a b
    have c := hsz z hz
    have hs0 : 0 < sz z := h0.trans_le c.1
    have d := abs_le.1 (hΔ z hz)
    have e1 : z 0 * sz z ≤ s₁ := by nlinarith [c.2]
    have e2 : 0 ≤ z 0 * sz z := mul_nonneg a hs0.le
    have e3 : L * sz z ≤ L * s₁ := mul_le_mul_of_nonneg_left c.2 hL
    have e4 : 0 ≤ s₁ := hs0.le.trans c.2
    rw [abs_le]
    constructor <;> simp only [xz] <;> linarith [d.1, d.2]
  obtain ⟨z, hz, he⟩ := poincare_miranda hB (F := fun z => ![σ * (E1 z - E2 z), E1 z])
    (Continuous.continuousOn (by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const.mul (c1.sub c2)
      · exact c1)) (fun z hz i hi => by
      have c := hsz z hz
      have dd : |-Δz z| ≤ L * s₁ := by rw [abs_neg]; exact (hΔ z hz).trans (mul_le_mul_of_nonneg_left c.2 hL)
      fin_cases i
      · change σ * (E1 z - E2 z) ≤ 0
        change z 0 = 0 at hi
        have hx : xz z = x₀ := by simp only [xz, hi]; ring
        have m := (hs _ dd _ c).1
        have r1 := abs_le.1 (err z hz x₀)
        have r2 := abs_le.1 (err z hz (x₀ + sz z))
        simp only [E1, E2, hx]
        rw [show x₀ + -Δz z + sz z = x₀ + sz z - Δz z by ring, show x₀ + -Δz z = x₀ - Δz z by ring] at m
        have hd : Δz z = f (x₀ + sz z) - f x₀ := by simp only [Δz, hx]
        rcases hσ with rfl | rfl <;> linarith [r1.1, r1.2, r2.1, r2.2]
      · change E1 z ≤ 0
        change z 1 = 0 at hi
        have hx : sz z = s₀ := by simp only [sz, hi]; ring
        have r1 := abs_le.1 (err z hz (xz z))
        have m := hlow _ (near z hz)
        simp only [E1]
        rw [hx] at r1 ⊢
        linarith [r1.1, r1.2]) (fun z hz i hi => by
      have c := hsz z hz
      have dd : |-Δz z| ≤ L * s₁ := by rw [abs_neg]; exact (hΔ z hz).trans (mul_le_mul_of_nonneg_left c.2 hL)
      fin_cases i
      · change 0 ≤ σ * (E1 z - E2 z)
        change z 0 = 1 at hi
        have hx : xz z = x₀ - sz z := by simp only [xz, hi]; ring
        have m := (hs _ dd _ c).2
        have r1 := abs_le.1 (err z hz x₀)
        have r2 := abs_le.1 (err z hz (x₀ - sz z))
        simp only [E1, E2, hx, sub_add_cancel]
        rw [show x₀ + -Δz z - sz z = x₀ - sz z - Δz z by ring, show x₀ + -Δz z = x₀ - Δz z by ring] at m
        have hd : Δz z = f x₀ - f (x₀ - sz z) := by simp only [Δz, hx, sub_add_cancel]
        rcases hσ with rfl | rfl <;> linarith [r1.1, r1.2, r2.1, r2.2]
      · change 0 ≤ E1 z
        change z 1 = 1 at hi
        have hx : sz z = s₁ := by simp only [sz, hi]; ring
        have r1 := abs_le.1 (err z hz (xz z))
        have m := hhigh _ (near z hz)
        simp only [E1]
        rw [hx] at r1 ⊢
        linarith [r1.1, r1.2])
  have e0 : σ * (E1 z - E2 z) = 0 := congrFun he 0
  have e1 : E1 z = 0 := congrFun he 1
  have e2 : E2 z = 0 := by rcases hσ with rfl | rfl <;> linarith
  have c := hsz z hz
  have a := hz.1 0; have b := hz.2 0
  simp only [Pi.zero_apply, Pi.one_apply] at a b
  have hs0 : 0 < sz z := h0.trans_le c.1
  simp only [E1] at e1
  simp only [E2] at e2
  refine ⟨xz z, sz z, Δz z, ?_, ?_, c, sz z, Δz z, ?_, ?_, ?_, ?_⟩
  · simp only [xz]; nlinarith
  · simp only [xz]; nlinarith
  · intro h; exact hs0.ne' (congrArg Prod.fst h)
  · exact Prod.ext rfl (by simp only [Δz]; ring)
  · have hd : Δz z = f (xz z + sz z) - f (xz z) := rfl
    exact Prod.ext rfl (by dsimp only; linarith)
  · exact Prod.ext rfl (by dsimp only; linarith)

/-- **A margin is needed.**  The strands `y = f x = x/10 + x²/200` and `y = f x + 1 - x²/10⁵` have curvature at most `1/100`
and (vertical) gap about `1`, with a strict maximum at `0`; but no square whose lower side has
horizontal extent at least `1/2` has two adjacent vertices on the lower strand, the first one with `|x| ≤ 5`, and the other two on the upper strand. -/
theorem margin_needed {f g : ℝ → ℝ} (hf : ∀ x, f x = x / 10 + x ^ 2 / 200) (hg : ∀ x, g x = 1 - x ^ 2 / 100000)
    {x s Δ : ℝ} (hx : |x| ≤ 5) (hs : 1 / 2 ≤ s) (hΔ : Δ = f (x + s) - f x)
    (h1 : f (x - Δ) + g (x - Δ) = f x + s) (h2 : f (x + s - Δ) + g (x + s - Δ) = f (x + s) + s) : False := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  rw [hf, hf] at hΔ
  rw [hf, hf, hg] at h1 h2
  have e : s * (2 * x + s + 998 * Δ) = 0 := by linear_combination 100000 * h1 - 100000 * h2
  have e' := (mul_eq_zero.1 e).resolve_left (by linarith : (0:ℝ) < s).ne'
  have e2 : Δ = s * (1 / 10 + (2 * x + s) / 200) := by rw [hΔ]; ring
  have e3 : 1 / 2 * (1 / 20) ≤ s * (1 / 10 + (2 * x + s) / 200) :=
    mul_le_mul hs (by linarith) (by norm_num) (by linarith)
  linarith

/-- **A widening strip cannot be closed by a straight cut.**  Lower strand `y = 0`, upper strand `y = g x` for `x ≤ L`,
cut `{L} × [0, g L]`.  If the gap is largest at the cut, there is a square with one side on the lower strand, one vertex
on the upper strand and one on the cut. -/
theorem cap_square {g : ℝ → ℝ} {L : ℝ} (hg : ContinuousOn g (Icc (L - g L) L)) (hL : 0 < g L)
    (hpos : ∀ x ∈ Icc (L - g L) L, 0 < g x) (hmax : ∀ x ∈ Icc (L - g L) L, g x ≤ g L) :
    ∃ x ∈ Icc (L - g L) L, 0 < g x ∧ g x ≤ g L ∧ IsSquare4 (x, 0) (L, 0) (L, g x) (x, g x) := by
  obtain ⟨x, hx, e⟩ : L ∈ (fun x => x + g x) '' Icc (L - g L) L := by
    refine intermediate_value_Icc (f := fun x => x + g x) (by linarith) (continuous_id'.continuousOn.add hg) ⟨?_, ?_⟩
    · have := hmax (L - g L) ⟨le_rfl, by linarith⟩; change L - g L + g (L - g L) ≤ L; linarith
    · change L ≤ L + g L; linarith
  beta_reduce at e
  have := hpos x hx
  refine ⟨x, hx, this, hmax x hx, g x, 0, ?_, ?_, ?_, ?_⟩
  · intro h; exact this.ne' (congrArg Prod.fst h)
  · simp [e]
  · simp [e]
  · simp

/-! ### Round strands -/

/-- The square with two vertices `e^{i(ϑ ± b)}` on the unit circle and the side outside: its outer vertices. -/
noncomputable def outer (ϑ b s : ℝ) : Plane :=
  (Real.cos ϑ * (Real.cos b + 2 * Real.sin b) - Real.sin ϑ * (s * Real.sin b),
    Real.sin ϑ * (Real.cos b + 2 * Real.sin b) + Real.cos ϑ * (s * Real.sin b))

noncomputable def inner (ϑ b s : ℝ) : Plane :=
  (Real.cos ϑ * Real.cos b - Real.sin ϑ * (s * Real.sin b), Real.sin ϑ * Real.cos b + Real.cos ϑ * (s * Real.sin b))

theorem inner_on_circle (ϑ b : ℝ) {s : ℝ} (hs : s ^ 2 = 1) : (inner ϑ b s).1 ^ 2 + (inner ϑ b s).2 ^ 2 = 1 := by
  have h1 := Real.sin_sq_add_cos_sq ϑ
  have h2 := Real.sin_sq_add_cos_sq b
  simp only [inner]
  linear_combination (Real.cos b ^ 2 + s ^ 2 * Real.sin b ^ 2) * h1 + h2 + Real.sin b ^ 2 * hs

theorem ring_square (ϑ : ℝ) {b : ℝ} (hb : Real.sin b ≠ 0) :
    IsSquare4 (inner ϑ b (-1)) (outer ϑ b (-1)) (outer ϑ b 1) (inner ϑ b 1) := by
  refine ⟨Real.cos ϑ * (2 * Real.sin b), Real.sin ϑ * (2 * Real.sin b), ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    have c := (mul_eq_zero.1 h1).resolve_right (by simpa using hb)
    have s := (mul_eq_zero.1 h2).resolve_right (by simpa using hb)
    have := Real.sin_sq_add_cos_sq ϑ
    rw [c, s] at this; norm_num at this
  all_goals refine Prod.ext ?_ ?_ <;> simp only [inner, outer] <;> ring

/-- Radius and half opening angle of the outer side, seen from the centre. -/
noncomputable def rad (b : ℝ) : ℝ := √((Real.cos b + 2 * Real.sin b) ^ 2 + Real.sin b ^ 2)
noncomputable def ang (b : ℝ) : ℝ := Real.arctan (Real.sin b / (Real.cos b + 2 * Real.sin b))

theorem outer_polar (ϑ : ℝ) {b s : ℝ} (hc : 0 < Real.cos b + 2 * Real.sin b) (hs : s = 1 ∨ s = -1) :
    outer ϑ b s = (rad b * Real.cos (ϑ + s * ang b), rad b * Real.sin (ϑ + s * ang b)) := by
  set X := Real.cos b + 2 * Real.sin b
  set Y := Real.sin b
  have hR : rad b = X * √(1 + (Y / X) ^ 2) := by
    unfold rad
    rw [show X ^ 2 + Y ^ 2 = X ^ 2 * (1 + (Y / X) ^ 2) by field_simp, Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hc.le]
  have hq : (0:ℝ) < √(1 + (Y / X) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have c1 : rad b * Real.cos (ang b) = X := by
    rw [hR]; change _ * Real.cos (Real.arctan (Y / X)) = X; rw [Real.cos_arctan, mul_one_div, mul_div_assoc, div_self hq.ne', mul_one]
  have c2 : rad b * Real.sin (ang b) = Y := by
    rw [hR]; change _ * Real.sin (Real.arctan (Y / X)) = Y; rw [Real.sin_arctan, mul_assoc, mul_div_cancel₀ _ hq.ne', mul_div_cancel₀ _ hc.ne']
  rcases hs with rfl | rfl
  · refine Prod.ext ?_ ?_ <;> simp only [outer, one_mul, Real.cos_add, Real.sin_add]
    · linear_combination -Real.cos ϑ * c1 + Real.sin ϑ * c2
    · linear_combination -Real.sin ϑ * c1 - Real.cos ϑ * c2
  · refine Prod.ext ?_ ?_ <;> simp only [outer, neg_mul, one_mul, ← sub_eq_add_neg, Real.cos_sub, Real.sin_sub]
    · linear_combination -Real.cos ϑ * c1 - Real.sin ϑ * c2
    · linear_combination -Real.sin ϑ * c1 + Real.cos ϑ * c2

/-- **Gap-Extremum Lemma over a round strand.**  Inner strand: the unit circle.  Outer strand: `r(ϑ) = rad (b ϑ)`, where
`b` is a continuous function with values in `(0, 1]` (the gap, measured by the squares that fit into it).  If `b` has a
local maximum at `x₀` over `[x₀ - H, x₀ + H]`, `H` a bound for the opening angles, the strands inscribe a square with one
side on each strand. -/
theorem ring_gap_max {b : ℝ → ℝ} {x₀ H : ℝ} (hb : ContinuousOn b (Icc (x₀ - H) (x₀ + H)))
    (hpos : ∀ x ∈ Icc (x₀ - H) (x₀ + H), 0 < b x ∧ b x ≤ 1) (h0 : 0 ≤ H) (hH : ∀ y ∈ Ioc (0:ℝ) 1, 2 * ang y ≤ H)
    (hmax : ∀ x ∈ Icc (x₀ - H) (x₀ + H), b x ≤ b x₀) :
    ∃ x y ϑ β : ℝ, x ∈ Icc (x₀ - H) (x₀ + H) ∧ y ∈ Icc (x₀ - H) (x₀ + H) ∧ 0 < β ∧
      IsSquare4 (inner ϑ β (-1)) (rad (b x) * Real.cos x, rad (b x) * Real.sin x)
        (rad (b y) * Real.cos y, rad (b y) * Real.sin y) (inner ϑ β 1) := by
  have sc : ∀ y ∈ Icc (0:ℝ) 1, 0 < Real.cos y ∧ 0 ≤ Real.sin y := by
    intro y hy
    have := Real.pi_gt_three
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩, Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [hy.2])⟩
  have cl : ∀ y : ℝ, max 0 (min 1 y) ∈ Icc (0:ℝ) 1 := fun y => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcont : Continuous fun y : ℝ => 2 * ang (max 0 (min 1 y)) := by
    unfold ang
    refine continuous_const.mul (Real.continuous_arctan.comp (Continuous.div (by fun_prop) (by fun_prop) fun y => ?_))
    obtain ⟨h1, h2⟩ := sc _ (cl y)
    linarith
  have ang_nonneg : ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ ang y := by
    intro y hy
    obtain ⟨h1, h2⟩ := sc y hy
    unfold ang
    exact Real.arctan_nonneg.2 (div_nonneg h2 (by linarith))
  have clamp : ∀ x ∈ Icc (x₀ - H) (x₀ + H), max 0 (min 1 (b x)) = b x := fun x hx => by
    rw [min_eq_right (hpos x hx).2, max_eq_right (hpos x hx).1.le]
  obtain ⟨x, h1, h2, h3, h4⟩ := shift_max (h := fun y => 2 * ang (max 0 (min 1 y))) hb hcont (fun x hx => by
    rw [clamp x hx]
    exact ⟨mul_nonneg zero_le_two (ang_nonneg _ ⟨(hpos x hx).1.le, (hpos x hx).2⟩), hH _ (hpos x hx)⟩) hmax h0
  have hx : x ∈ Icc (x₀ - H) (x₀ + H) := ⟨h1, by linarith⟩
  rw [clamp x hx] at h3 h4
  obtain ⟨p1, p2⟩ := hpos x hx
  obtain ⟨q1, q2⟩ := sc (b x) ⟨p1.le, p2⟩
  have hs : 0 < Real.sin (b x) := Real.sin_pos_of_pos_of_lt_pi p1 (by linarith [Real.pi_gt_three])
  refine ⟨x, x + 2 * ang (b x), x + ang (b x), b x, hx, ⟨by linarith [ang_nonneg _ ⟨p1.le, p2⟩], ?_⟩, p1, ?_⟩
  · have := hH _ (hpos x hx); linarith
  · have e := ring_square (x + ang (b x)) hs.ne'
    rw [outer_polar _ (by linarith) (Or.inr rfl), outer_polar _ (by linarith) (Or.inl rfl)] at e
    rw [h4]
    have e1 : x + ang (b x) + -1 * ang (b x) = x := by ring
    have e2 : x + ang (b x) + 1 * ang (b x) = x + 2 * ang (b x) := by ring
    rwa [e1, e2] at e

end InscribedSquare.Strip

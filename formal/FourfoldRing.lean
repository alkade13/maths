module

public import RingCoil
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Slow passage through a thin ring around a curve that is swept by squares

`ring_inscribes` (file `RingCoil`) treats round rings.  Here the round circle is replaced by a curve `Γ` that is swept
by a family of inscribed squares.

* `swept_ring`: the abstract statement.  Near `Γ` a point is described by an angle `θ` and a level `σ`.  The squares
  near the family have levels `x₁, x₂, x₃` and `w₁x₁ - w₂x₂ + w₃x₃` at their four vertices, up to an error `η‖x‖`, with weights
  `wᵢ > 0`.  A path that enters a ring from outside, winds many times in a thinner ring and leaves on the inner side
  passes through the four vertices of such a square.
* `fourfold_ring`: for every curve `Γ(θ) = e^{ρ(θ)} e^{iθ}` with `ρ` of class `C¹` and `ρ(θ + π/2) = ρ(θ)`, that is for every star-shaped
  `C¹` curve with `iΓ = Γ`, all sufficiently thin rings around `Γ` have this property.

Leray--Schauder continuation in dimension seven is an explicit hypothesis.
No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Filter Topology Set

namespace InscribedSquare

/-- Leray--Schauder continuation for maps to `E` bounded by `d` (compare `LeraySchauder4`). -/
def LeraySchauderE (E : Type) [NormedAddCommGroup E] (d : ℝ) : Prop :=
  ∀ F : ℝ × E → E, Continuous F → (∀ p, ‖F p‖ ≤ d) → ∀ X Z : ℝ, X ≤ Z →
    ∃ K : Set (ℝ × E), IsPreconnected K ∧ (∀ q ∈ K, q.1 ∈ Icc X Z ∧ F q = q.2) ∧ (∃ q ∈ K, q.1 = X) ∧ ∃ q ∈ K, q.1 = Z

namespace Tube

/-- Four angles and three levels. -/
abbrev E7 := (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)

/-- The cube `[-r, r]³`. -/
def box (r : ℝ) : Set (ℝ × ℝ × ℝ) := {x | |x.1| ≤ r ∧ |x.2.1| ≤ r ∧ |x.2.2| ≤ r}

/-- Projection to the cube. -/
noncomputable def clamp (r : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (proj (-r) r x.1, proj (-r) r x.2.1, proj (-r) r x.2.2)

theorem abs_proj {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : |proj (-r) r t| ≤ r := abs_le.2 (proj_mem (by linarith) t)

theorem clamp_mem {r : ℝ} (hr : 0 ≤ r) (x : ℝ × ℝ × ℝ) : clamp r x ∈ box r :=
  ⟨abs_proj hr _, abs_proj hr _, abs_proj hr _⟩

theorem clamp_eq {r : ℝ} {x : ℝ × ℝ × ℝ} (h : x ∈ box r) : clamp r x = x := by
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext (proj_eq (abs_le.1 h1)) (Prod.ext (proj_eq (abs_le.1 h2)) (proj_eq (abs_le.1 h3)))

theorem continuous_clamp (r : ℝ) : Continuous (clamp r) := by
  have := continuous_proj (-r) r
  unfold clamp; fun_prop

/-- If the clamped value of `t` is interior, nothing was clamped. -/
theorem proj_inner {r t : ℝ} (h : |t| < r) : proj (-r) r t = t := proj_eq (abs_le.1 h.le)

theorem norm3 {x : ℝ × ℝ × ℝ} {r : ℝ} (h : x ∈ box r) : ‖x‖ ≤ r := by
  obtain ⟨h1, h2, h3⟩ := h
  exact max_le h1 (max_le h2 h3)

theorem le_norm3 (x : ℝ × ℝ × ℝ) : |x.1| ≤ ‖x‖ ∧ |x.2.1| ≤ ‖x‖ ∧ |x.2.2| ≤ ‖x‖ :=
  ⟨norm_fst_le x, (norm_fst_le x.2).trans (norm_snd_le x), (norm_snd_le x.2).trans (norm_snd_le x)⟩

/-- Angles and levels of the squares near the family.  `A k` is the correction of the angle, `L k` the level of the
vertex number `k = 0, 1, 2, 3`, as functions of the base angle `φ` and of `x`. -/
structure Family (s η w₀ w₁ : ℝ) where
  A : Fin 4 → ℝ → (ℝ × ℝ × ℝ) → ℝ
  L : Fin 4 → ℝ → (ℝ × ℝ × ℝ) → ℝ
  w : Fin 3 → ℝ → ℝ
  contA : ∀ k, ContinuousOn (fun p : ℝ × (ℝ × ℝ × ℝ) => A k p.1 p.2) (univ ×ˢ box (2 * s))
  contL : ∀ k, ContinuousOn (fun p : ℝ × (ℝ × ℝ × ℝ) => L k p.1 p.2) (univ ×ˢ box (2 * s))
  small : ∀ k φ, ∀ x ∈ box (2 * s), |A k φ x| ≤ 1 / 10
  l0 : ∀ φ, ∀ x ∈ box (2 * s), |L 0 φ x - x.1| ≤ η * ‖x‖
  l1 : ∀ φ, ∀ x ∈ box (2 * s), |L 1 φ x - x.2.1| ≤ η * ‖x‖
  l2 : ∀ φ, ∀ x ∈ box (2 * s), |L 2 φ x - x.2.2| ≤ η * ‖x‖
  l3 : ∀ φ, ∀ x ∈ box (2 * s), |L 3 φ x - (w 0 φ * x.1 - w 1 φ * x.2.1 + w 2 φ * x.2.2)| ≤ η * ‖x‖
  hw : ∀ k φ, w k φ ∈ Icc w₀ w₁

/-- Connected families of quadruples whose first three points match a square of the family and whose fourth
point has the right angle. -/
theorem tube_family (hLS : ∀ d, LeraySchauderE E7 d) {s η w₀ w₁ : ℝ} (hs : 0 < s) (hη : η ≤ 1 / 10)
    (T : Family s η w₀ w₁) {Θ S : ℝ → ℝ} (hΘ : Continuous Θ) (hS : Continuous S)
    (hSs : ∀ t, |S t| ≤ s) {E : ℝ} (hE : ∀ t, |Θ t - t| ≤ E) (L₂ L₃ L₄ : ℝ) {X Z : ℝ} (hXZ : X ≤ Z) :
    ∃ K : Set (ℝ × E7), IsPreconnected K ∧ (∃ q ∈ K, q.1 = X) ∧ (∃ q ∈ K, q.1 = Z) ∧
      ∀ q ∈ K, q.1 ∈ Icc X Z ∧ q.2.2 ∈ box (2 * s) ∧
        (Θ q.2.1.1 = q.1 + T.A 0 q.1 q.2.2 ∧ Θ q.2.1.2.1 = q.1 + L₂ + T.A 1 q.1 q.2.2 ∧
          Θ q.2.1.2.2.1 = q.1 + L₃ + T.A 2 q.1 q.2.2 ∧ Θ q.2.1.2.2.2 = q.1 + L₄ + T.A 3 q.1 q.2.2) ∧
        S q.2.1.1 = T.L 0 q.1 q.2.2 ∧ S q.2.1.2.1 = T.L 1 q.1 q.2.2 ∧ S q.2.1.2.2.1 = T.L 2 q.1 q.2.2 := by
  let t₁ : ℝ × E7 → ℝ := fun x => x.1 + x.2.1.1
  let t₂ : ℝ × E7 → ℝ := fun x => x.1 + L₂ + x.2.1.2.1
  let t₃ : ℝ × E7 → ℝ := fun x => x.1 + L₃ + x.2.1.2.2.1
  let t₄ : ℝ × E7 → ℝ := fun x => x.1 + L₄ + x.2.1.2.2.2
  have h1 : Continuous t₁ := by fun_prop
  have h2 : Continuous t₂ := by fun_prop
  have h3 : Continuous t₃ := by fun_prop
  have h4 : Continuous t₄ := by fun_prop
  have h2s : (0:ℝ) ≤ 2 * s := by linarith
  let y : ℝ × E7 → ℝ × ℝ × ℝ := fun x => clamp (2 * s) x.2.2
  have hy : Continuous y := (continuous_clamp _).comp (by fun_prop)
  have hym : ∀ x, y x ∈ box (2 * s) := fun x => clamp_mem h2s _
  have cA : ∀ k, Continuous fun x : ℝ × E7 => T.A k x.1 (y x) := fun k =>
    (T.contA k).comp_continuous (continuous_fst.prodMk hy) fun x => ⟨mem_univ _, hym x⟩
  have cL : ∀ k, Continuous fun x : ℝ × E7 => T.L k x.1 (y x) := fun k =>
    (T.contL k).comp_continuous (continuous_fst.prodMk hy) fun x => ⟨mem_univ _, hym x⟩
  have cp := continuous_proj (-(2 * s)) (2 * s)
  let F : ℝ × E7 → E7 := fun x =>
    ((T.A 0 x.1 (y x) - (Θ (t₁ x) - t₁ x), T.A 1 x.1 (y x) - (Θ (t₂ x) - t₂ x),
      T.A 2 x.1 (y x) - (Θ (t₃ x) - t₃ x), T.A 3 x.1 (y x) - (Θ (t₄ x) - t₄ x)),
     (proj (-(2 * s)) (2 * s) ((y x).1 + (S (t₁ x) - T.L 0 x.1 (y x))),
      proj (-(2 * s)) (2 * s) ((y x).2.1 + (S (t₂ x) - T.L 1 x.1 (y x))),
      proj (-(2 * s)) (2 * s) ((y x).2.2 + (S (t₃ x) - T.L 2 x.1 (y x)))))
  have hF : Continuous F := by
    refine Continuous.prodMk (((cA 0).sub ((hΘ.comp h1).sub h1)).prodMk (((cA 1).sub ((hΘ.comp h2).sub h2)).prodMk
      (((cA 2).sub ((hΘ.comp h3).sub h3)).prodMk ((cA 3).sub ((hΘ.comp h4).sub h4))))) ?_
    exact (cp.comp ((continuous_fst.comp hy).add ((hS.comp h1).sub (cL 0)))).prodMk
      ((cp.comp ((continuous_fst.comp (continuous_snd.comp hy)).add ((hS.comp h2).sub (cL 1)))).prodMk
        (cp.comp ((continuous_snd.comp (continuous_snd.comp hy)).add ((hS.comp h3).sub (cL 2)))))
  have key : ∀ x y : ℝ, |x| ≤ 1/10 → |y| ≤ E → |x - y| ≤ 1/10 + E + 2 * s := fun x y hx hy =>
    (abs_sub x y).trans (by linarith)
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 0)
  have hFb : ∀ x, ‖F x‖ ≤ 1/10 + E + 2 * s := fun x => by
    have hp : ∀ t, |proj (-(2 * s)) (2 * s) t| ≤ 1/10 + E + 2 * s := fun t => (abs_proj h2s t).trans (by linarith)
    exact max_le (max_le (key _ _ (T.small 0 _ _ (hym x)) (hE _)) (max_le (key _ _ (T.small 1 _ _ (hym x)) (hE _))
      (max_le (key _ _ (T.small 2 _ _ (hym x)) (hE _)) (key _ _ (T.small 3 _ _ (hym x)) (hE _)))))
      (max_le (hp _) (max_le (hp _) (hp _)))
  obtain ⟨K, hK, hKF, ⟨x₀, hx₀, hx₀X⟩, ⟨x₁, hx₁, hx₁Z⟩⟩ := hLS _ F hF hFb X Z hXZ
  let g : ℝ × E7 → ℝ × E7 := fun x => (x.1, (t₁ x, t₂ x, t₃ x, t₄ x), x.2.2)
  have hg : Continuous g := continuous_fst.prodMk ((h1.prodMk (h2.prodMk (h3.prodMk h4))).prodMk (by fun_prop))
  refine ⟨g '' K, hK.image g hg.continuousOn, ⟨g x₀, ⟨x₀, hx₀, rfl⟩, hx₀X⟩, ⟨g x₁, ⟨x₁, hx₁, rfl⟩, hx₁Z⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hxI, hxF⟩ := hKF x hx
  have f1 : T.A 0 x.1 (y x) - (Θ (t₁ x) - t₁ x) = x.2.1.1 := congrArg (fun z => z.1.1) hxF
  have f2 : T.A 1 x.1 (y x) - (Θ (t₂ x) - t₂ x) = x.2.1.2.1 := congrArg (fun z => z.1.2.1) hxF
  have f3 : T.A 2 x.1 (y x) - (Θ (t₃ x) - t₃ x) = x.2.1.2.2.1 := congrArg (fun z => z.1.2.2.1) hxF
  have f4 : T.A 3 x.1 (y x) - (Θ (t₄ x) - t₄ x) = x.2.1.2.2.2 := congrArg (fun z => z.1.2.2.2) hxF
  have m1 : proj (-(2 * s)) (2 * s) ((y x).1 + (S (t₁ x) - T.L 0 x.1 (y x))) = x.2.2.1 := congrArg (fun z => z.2.1) hxF
  have m2 : proj (-(2 * s)) (2 * s) ((y x).2.1 + (S (t₂ x) - T.L 1 x.1 (y x))) = x.2.2.2.1 :=
    congrArg (fun z => z.2.2.1) hxF
  have m3 : proj (-(2 * s)) (2 * s) ((y x).2.2 + (S (t₃ x) - T.L 2 x.1 (y x))) = x.2.2.2.2 :=
    congrArg (fun z => z.2.2.2) hxF
  have hb : x.2.2 ∈ box (2 * s) := ⟨by rw [← m1]; exact abs_proj h2s _, by rw [← m2]; exact abs_proj h2s _, by
    rw [← m3]; exact abs_proj h2s _⟩
  have hyx : y x = x.2.2 := clamp_eq hb
  rw [hyx] at f1 f2 f3 f4 m1 m2 m3
  have hn := norm3 hb
  have hin : ∀ u v l : ℝ, |l - u| ≤ η * ‖x.2.2‖ → |v| ≤ s → |u + (v - l)| < 2 * s := fun u v l hu hv => by
    have h5 : η * ‖x.2.2‖ ≤ s / 5 := by nlinarith [norm_nonneg x.2.2]
    have h6 := abs_le.1 (hu.trans h5); have h7 := abs_le.1 hv
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  rw [proj_inner (hin _ _ _ (T.l0 _ _ hb) (hSs _))] at m1
  rw [proj_inner (hin _ _ _ (T.l1 _ _ hb) (hSs _))] at m2
  rw [proj_inner (hin _ _ _ (T.l2 _ _ hb) (hSs _))] at m3
  refine ⟨hxI, hb, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change Θ (t₁ x) = x.1 + T.A 0 x.1 x.2.2
    have : t₁ x = x.1 + x.2.1.1 := rfl
    linarith
  · change Θ (t₂ x) = x.1 + L₂ + T.A 1 x.1 x.2.2
    have : t₂ x = x.1 + L₂ + x.2.1.2.1 := rfl
    linarith
  · change Θ (t₃ x) = x.1 + L₃ + T.A 2 x.1 x.2.2
    have : t₃ x = x.1 + L₃ + x.2.1.2.2.1 := rfl
    linarith
  · change Θ (t₄ x) = x.1 + L₄ + T.A 3 x.1 x.2.2
    have : t₄ x = x.1 + L₄ + x.2.1.2.2.2 := rfl
    linarith
  · change S (t₁ x) = T.L 0 x.1 x.2.2
    linarith
  · change S (t₂ x) = T.L 1 x.1 x.2.2
    linarith
  · change S (t₃ x) = T.L 2 x.1 x.2.2
    linarith

set_option maxHeartbeats 1000000 in
/-- **Swept rings.**  Let `t ↦ (θ t, σ t)`, `a ≤ t ≤ b`, be a path in the ring `|σ| ≤ s` that starts at level `s` and ends at
level `-s`.  Suppose that `|σ| ≤ κs` for `c ≤ t ≤ d`, that `θ` never runs backwards by more than `ω`, that it advances
by at most `ω` before `c` and after `d`, and that it gains at least `7πN + 10` between `c` and `d`, where `ω ≤ πN`.  Then four
points of the path have the angles and the levels of a square of the family. -/
theorem swept_ring (hLS : ∀ d, LeraySchauderE E7 d) {s η κ w₀ w₁ : ℝ} (hs : 0 < s) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10)
    (hw₀ : 0 ≤ w₀) (hκ : κ + 2 * η + 2 * (w₁ * (κ + 2 * η)) < w₀ * (1 - 2 * η)) (T : Family s η w₀ w₁)
    {θ σ : ℝ → ℝ} {a b c d ω : ℝ} {N : ℕ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hθ : ContinuousOn θ (Icc a b)) (hσ : ContinuousOn σ (Icc a b))
    (hring : ∀ t ∈ Icc a b, |σ t| ≤ s) (ha : σ a = s) (hb : σ b = -s)
    (hthin : ∀ t ∈ Icc c d, |σ t| ≤ κ * s)
    (hback : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, t ≤ t' → θ t - θ t' ≤ ω)
    (hin : ∀ t ∈ Icc a c, θ t ≤ θ a + ω) (hout : ∀ t ∈ Icc d b, θ b - ω ≤ θ t)
    (hω : ω ≤ Real.pi * N) (hlong : 7 * (Real.pi * N) + 10 ≤ θ d - θ c) :
    ∃ φ : ℝ, ∃ x ∈ box (2 * s), ∃ t₁ ∈ Icc a b, ∃ t₂ ∈ Icc a b, ∃ t₃ ∈ Icc a b, ∃ t₄ ∈ Icc a b,
      (θ t₁ = φ + T.A 0 φ x ∧ θ t₂ = φ + (2 * Real.pi * N + Real.pi / 2) + T.A 1 φ x ∧
        θ t₃ = φ + (2 * Real.pi * (N + (N + 1 : ℕ)) + Real.pi) + T.A 2 φ x ∧
        θ t₄ = φ + (2 * Real.pi * (N + 1 : ℕ) - Real.pi / 2) + T.A 3 φ x) ∧
      σ t₁ = T.L 0 φ x ∧ σ t₂ = T.L 1 φ x ∧ σ t₃ = T.L 2 φ x ∧ σ t₄ = T.L 3 φ x := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d2
  have ma : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have mb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have mc : c ∈ Icc a b := ⟨hac, hcd.trans hdb⟩
  have md : d ∈ Icc a b := ⟨hac.trans hcd, hdb⟩
  have hω0 : 0 ≤ ω := by have := hback a ma a ma le_rfl; linarith
  obtain ⟨n, hn⟩ : ∃ n, n = Real.pi * N := ⟨_, rfl⟩
  rw [← hn] at hω hlong
  set Θ : ℝ → ℝ := fun t => θ (proj a b t) + (t - proj a b t) with hΘdef
  set S : ℝ → ℝ := fun t => σ (proj a b t) with hSdef
  have hΘ : Continuous Θ := by
    have h1 := hθ.comp_continuous (continuous_proj a b) (proj_mem hab)
    exact h1.add (continuous_id.sub (continuous_proj a b))
  have hS : Continuous S := hσ.comp_continuous (continuous_proj a b) (proj_mem hab)
  have hSb : ∀ t, |S t| ≤ s := fun t => hring _ (proj_mem hab t)
  obtain ⟨E, hE⟩ : ∃ E, ∀ t, |Θ t - t| ≤ E := by
    obtain ⟨E, hE⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn (hθ.sub continuousOn_id)
    refine ⟨E, fun t => ?_⟩
    have := hE _ (proj_mem hab t)
    have e : Θ t - t = θ (proj a b t) - proj a b t := by simp only [hΘdef]; ring
    rw [e]; simpa using this
  have eΘ : ∀ t ∈ Icc a b, Θ t = θ t := fun t ht => by simp only [hΘdef, proj_eq ht]; ring
  have lΘ : ∀ t, t ≤ a → Θ t ≤ θ a := fun t ht => by simp only [hΘdef, proj_low hab ht]; linarith
  have uΘ : ∀ t, b ≤ t → θ b ≤ Θ t := fun t ht => by simp only [hΘdef, proj_high hab ht]; linarith
  have g_a : ∀ t, a ≤ t → θ a - ω ≤ Θ t := fun t ht => by
    rcases le_total t b with h | h
    · rw [eΘ t ⟨ht, h⟩]; linarith [hback a ma t ⟨ht, h⟩ ht]
    · linarith [uΘ t h, hback a ma b mb hab]
  have l_b : ∀ t, t ≤ b → Θ t ≤ θ b + ω := fun t ht => by
    rcases le_total a t with h | h
    · rw [eΘ t ⟨h, ht⟩]; linarith [hback t ⟨h, ht⟩ b mb ht]
    · linarith [lΘ t h, hback a ma b mb hab]
  have l_c : ∀ t, t ≤ c → Θ t ≤ θ a + ω ∧ Θ t ≤ θ c + ω := fun t ht => by
    rcases le_total a t with h | h
    · have hm' : t ∈ Icc a b := ⟨h, ht.trans mc.2⟩
      rw [eΘ t hm']; exact ⟨hin t ⟨h, ht⟩, by linarith [hback t hm' c mc ht]⟩
    · have := hback a ma c mc hac
      constructor <;> linarith [lΘ t h]
  have g_d : ∀ t, d ≤ t → θ b - ω ≤ Θ t ∧ θ d - ω ≤ Θ t := fun t ht => by
    rcases le_total t b with h | h
    · have hm' : t ∈ Icc a b := ⟨md.1.trans ht, h⟩
      rw [eΘ t hm']; exact ⟨hout t ⟨ht, h⟩, by linarith [hback d md t hm' ht]⟩
    · have := hback d md b mb hdb
      constructor <;> linarith [uΘ t h]
  have h_ac := hback a ma c mc hac
  have h_db := hback d md b mb hdb
  have thin : ∀ t, c < t → t < d → |S t| ≤ κ * s := fun t h1 h2 => by
    have h3 := hthin t ⟨h1.le, h2.le⟩
    have h4 : S t = σ t := by simp only [hSdef, proj_eq (show t ∈ Icc a b from ⟨hac.trans h1.le, h2.le.trans hdb⟩)]
    rwa [h4]
  obtain ⟨L₂, hL₂⟩ : ∃ L, L = 2*Real.pi*N + Real.pi/2 := ⟨_, rfl⟩
  obtain ⟨L₃, hL₃⟩ : ∃ L, L = 2*Real.pi*(N+(N+1:ℕ)) + Real.pi := ⟨_, rfl⟩
  obtain ⟨L₄, hL₄⟩ : ∃ L, L = 2*Real.pi*(N+1:ℕ) - Real.pi/2 := ⟨_, rfl⟩
  have e2 : L₂ = 2*n + Real.pi/2 := by rw [hL₂, hn]; ring
  have e3 : L₃ = 4*n + 3*Real.pi := by rw [hL₃, hn]; push_cast; ring
  have e4 : L₄ = 2*n + 3*Real.pi/2 := by rw [hL₄, hn]; push_cast; ring
  have hn0 : 0 ≤ n := hω0.trans hω
  obtain ⟨K, hK, ⟨x₀, hx₀, hX⟩, ⟨x₁, hx₁, hZ⟩, hKF⟩ := tube_family hLS hs hη T hΘ hS hSb hE L₂ L₃ L₄
    (X := θ a - ω - 1/5) (Z := θ b + ω - L₃ + 1/5) (by linarith)
  let G : ℝ × E7 → ℝ := fun q => T.L 3 q.1 q.2.2 - S q.2.1.2.2.2
  have hG : ContinuousOn G K := by
    refine ContinuousOn.sub ?_ (hS.comp (by fun_prop)).continuousOn
    exact (T.contL 3).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun q hq => ⟨mem_univ _, (hKF q hq).2.1⟩
  -- the sign of the fourth level
  have sgn : ∀ φ : ℝ, ∀ x ∈ box (2 * s), ∀ l₁ l₂ l₃ : ℝ, l₁ = T.L 0 φ x → l₂ = T.L 1 φ x → l₃ = T.L 2 φ x →
      (l₁ = s → |l₂| ≤ κ * s → |l₃| ≤ κ * s → κ * s < T.L 3 φ x) ∧
      (l₃ = -s → |l₁| ≤ κ * s → |l₂| ≤ κ * s → T.L 3 φ x < -(κ * s)) := by
    intro φ x hx l₁ l₂ l₃ h1 h2 h3
    have hx' : η * ‖x‖ ≤ 2 * η * s := by nlinarith [norm3 hx]
    have b0 := abs_le.1 ((T.l0 φ x hx).trans hx'); have b1 := abs_le.1 ((T.l1 φ x hx).trans hx')
    have b2 := abs_le.1 ((T.l2 φ x hx).trans hx'); have b3 := abs_le.1 ((T.l3 φ x hx).trans hx')
    rw [← h1] at b0; rw [← h2] at b1; rw [← h3] at b2
    obtain ⟨u0, v0⟩ := T.hw 0 φ; obtain ⟨u1, v1⟩ := T.hw 1 φ; obtain ⟨u2, v2⟩ := T.hw 2 φ
    have hsκ := mul_lt_mul_of_pos_right hκ hs
    set m : ℝ := κ * s + 2 * η * s with hm
    have hw : ∀ w y : ℝ, w₀ ≤ w → w ≤ w₁ → |y| ≤ m → |w * y| ≤ w₁ * m := fun w y h4 h5 h6 => by
      rw [abs_mul, abs_of_nonneg (hw₀.trans h4)]
      exact mul_le_mul h5 h6 (abs_nonneg _) (hw₀.trans (h4.trans h5))
    have hsκ' : κ * s + 2 * η * s + 2 * (w₁ * m) < w₀ * (s - 2 * η * s) := by rw [hm]; linarith
    have hm1 : 0 ≤ s - 2 * η * s := by nlinarith
    constructor
    · intro g1 g2 g3
      have i2 := abs_le.1 g2; have i3 := abs_le.1 g3
      have y1 := abs_le.1 (hw (T.w 1 φ) x.2.1 u1 v1 (abs_le.2 ⟨by linarith, by linarith⟩))
      have y2 := abs_le.1 (hw (T.w 2 φ) x.2.2 u2 v2 (abs_le.2 ⟨by linarith, by linarith⟩))
      have y0 : w₀ * (s - 2 * η * s) ≤ T.w 0 φ * x.1 :=
        mul_le_mul u0 (by linarith) hm1 (hw₀.trans u0)
      linarith
    · intro g3 g1 g2
      have i1 := abs_le.1 g1; have i2 := abs_le.1 g2
      have y0 := abs_le.1 (hw (T.w 0 φ) x.1 u0 v0 (abs_le.2 ⟨by linarith, by linarith⟩))
      have y1 := abs_le.1 (hw (T.w 1 φ) x.2.1 u1 v1 (abs_le.2 ⟨by linarith, by linarith⟩))
      have y2 : w₀ * (s - 2 * η * s) ≤ T.w 2 φ * -x.2.2 :=
        mul_le_mul u2 (by linarith) hm1 (hw₀.trans u2)
      linarith
  have early : ∀ q ∈ K, q.2.1.1 ≤ a → 0 < G q := by
    rintro ⟨φ, ⟨t₁, t₂, t₃, t₄⟩, x⟩ hq h1
    obtain ⟨⟨hφ, -⟩, hx, ⟨f1, f2, f3, f4⟩, g1, g2, g3⟩ := hKF _ hq
    dsimp only at h1 hφ f1 f2 f3 f4 g1 g2 g3 hx ⊢
    have b1 := abs_le.1 (T.small 0 φ x hx); have b2 := abs_le.1 (T.small 1 φ x hx)
    have b3 := abs_le.1 (T.small 2 φ x hx); have b4 := abs_le.1 (T.small 3 φ x hx)
    have i1 := lΘ t₁ h1
    have p1 : S t₁ = s := by simp only [hSdef, proj_low hab h1]; exact ha
    have low : ∀ t L, L₂ ≤ L → L ≤ L₃ → φ + L - 1/10 ≤ Θ t → Θ t ≤ φ + L + 1/10 → c < t ∧ t < d := by
      intro t L l1 l2 l3 l4
      constructor
      · by_contra hc; have := (l_c t (not_lt.1 hc)).1; linarith
      · by_contra hc; have := (g_d t (not_lt.1 hc)).2; linarith
    have r2 := low t₂ L₂ le_rfl (by linarith) (by linarith) (by linarith)
    have r3 := low t₃ L₃ (by linarith) le_rfl (by linarith) (by linarith)
    have r4 := low t₄ L₄ (by linarith) (by linarith) (by linarith) (by linarith)
    have := (sgn φ x hx _ _ _ g1 g2 g3).1 p1 (thin t₂ r2.1 r2.2) (thin t₃ r3.1 r3.2)
    have := abs_le.1 (thin t₄ r4.1 r4.2)
    change 0 < T.L 3 φ x - S t₄
    linarith
  have late : ∀ q ∈ K, b ≤ q.2.1.2.2.1 → G q < 0 := by
    rintro ⟨φ, ⟨t₁, t₂, t₃, t₄⟩, x⟩ hq h1
    obtain ⟨⟨-, hφ⟩, hx, ⟨f1, f2, f3, f4⟩, g1, g2, g3⟩ := hKF _ hq
    dsimp only at h1 hφ f1 f2 f3 f4 g1 g2 g3 hx ⊢
    have b1 := abs_le.1 (T.small 0 φ x hx); have b2 := abs_le.1 (T.small 1 φ x hx)
    have b3 := abs_le.1 (T.small 2 φ x hx); have b4 := abs_le.1 (T.small 3 φ x hx)
    have i1 := uΘ t₃ h1
    have p1 : S t₃ = -s := by simp only [hSdef, proj_high hab h1]; exact hb
    have low : ∀ t L, 0 ≤ L → L ≤ L₄ → φ + L - 1/10 ≤ Θ t → Θ t ≤ φ + L + 1/10 → c < t ∧ t < d := by
      intro t L l1 l2 l3 l4
      constructor
      · by_contra hc; have := (l_c t (not_lt.1 hc)).2; linarith
      · by_contra hc; have := (g_d t (not_lt.1 hc)).1; linarith
    have r1 := low t₁ 0 le_rfl (by linarith) (by linarith) (by linarith)
    have r2 := low t₂ L₂ (by linarith) (by linarith) (by linarith) (by linarith)
    have r4 := low t₄ L₄ (by linarith) le_rfl (by linarith) (by linarith)
    have := (sgn φ x hx _ _ _ g1 g2 g3).2 p1 (thin t₁ r1.1 r1.2) (thin t₂ r2.1 r2.2)
    have := abs_le.1 (thin t₄ r4.1 r4.2)
    change T.L 3 φ x - S t₄ < 0
    linarith
  have G0 : 0 < G x₀ := by
    refine early x₀ hx₀ ?_
    obtain ⟨-, hx, ⟨f1, -⟩, -⟩ := hKF _ hx₀
    have b1 := abs_le.1 (T.small 0 x₀.1 _ hx)
    by_contra hc
    have := g_a x₀.2.1.1 (not_le.1 hc).le
    linarith
  have G1 : G x₁ < 0 := by
    refine late x₁ hx₁ ?_
    obtain ⟨-, hx, ⟨-, -, f3, -⟩, -⟩ := hKF _ hx₁
    have b3 := abs_le.1 (T.small 2 x₁.1 _ hx)
    by_contra hc
    have := l_b x₁.2.1.2.2.1 (not_le.1 hc).le
    linarith
  obtain ⟨⟨φ, ⟨t₁, t₂, t₃, t₄⟩, x⟩, hq, hq0⟩ := hK.intermediate_value hx₁ hx₀ hG ⟨G1.le, G0.le⟩
  have n1 : a < t₁ := by
    by_contra hc; exact (early _ hq (not_lt.1 hc)).ne' hq0
  have n3 : t₃ < b := by
    by_contra hc; exact (late _ hq (not_lt.1 hc)).ne hq0
  replace hq0 : T.L 3 φ x - S t₄ = 0 := hq0
  obtain ⟨-, hx, ⟨f1, f2, f3, f4⟩, g1, g2, g3⟩ := hKF _ hq
  dsimp only at f1 f2 f3 f4 g1 g2 g3 hx
  have b1 := abs_le.1 (T.small 0 φ x hx); have b2 := abs_le.1 (T.small 1 φ x hx)
  have b3 := abs_le.1 (T.small 2 φ x hx); have b4 := abs_le.1 (T.small 3 φ x hx)
  have i1 := g_a t₁ n1.le
  have i3 := l_b t₃ n3.le
  have lo : ∀ t, θ a < Θ t → a < t := fun t h => by
    by_contra hc; have := lΘ t (not_lt.1 hc); linarith
  have hi : ∀ t, Θ t < θ b → t < b := fun t h => by
    by_contra hc; have := uΘ t (not_lt.1 hc); linarith
  have m1 : t₁ ∈ Icc a b := ⟨n1.le, (hi t₁ (by linarith)).le⟩
  have m2 : t₂ ∈ Icc a b := ⟨(lo t₂ (by linarith)).le, (hi t₂ (by linarith)).le⟩
  have m3 : t₃ ∈ Icc a b := ⟨(lo t₃ (by linarith)).le, n3.le⟩
  have m4 : t₄ ∈ Icc a b := ⟨(lo t₄ (by linarith)).le, (hi t₄ (by linarith)).le⟩
  have R : ∀ t ∈ Icc a b, S t = σ t := fun t ht => by simp only [hSdef, proj_eq ht]
  rw [eΘ _ m1] at f1; rw [eΘ _ m2] at f2; rw [eΘ _ m3] at f3; rw [eΘ _ m4] at f4
  rw [R _ m1] at g1; rw [R _ m2] at g2; rw [R _ m3] at g3; rw [R _ m4] at hq0
  exact ⟨φ, x, hx, t₁, m1, t₂, m2, t₃, m3, t₄, m4, ⟨f1, by rw [f2, hL₂], by rw [f3, hL₃], by rw [f4, hL₄]⟩,
    g1, g2, g3, by linarith⟩

end Tube

end InscribedSquare

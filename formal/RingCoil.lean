module

public import NonLiouville
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# No coils around a point: the ring theorem

`ring_inscribes`: a path in polar coordinates that enters a thin round ring from outside, stays for a while in
a much thinner ring, and leaves on the inner side, contains the vertices of a square, provided that the
angle gained in the thinner ring is large compared with the amount by which the angle ever runs
backwards.  The arm need not be a graph over the angle, the radius need not be monotone, the path need not be
injective, and nothing is assumed about other parts of a curve that contains it.

The proof is a continuation argument.  Leray--Schauder continuation in dimension four is an explicit hypothesis.
No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Filter Topology Set

namespace InscribedSquare

open Spiral

/-- Leray--Schauder continuation for maps to `ℝ⁴` bounded by `d` (compare `LeraySchauder`). -/
def LeraySchauder4 (d : ℝ) : Prop :=
  ∀ F : ℝ × (ℝ × ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ × ℝ, Continuous F → (∀ p, ‖F p‖ ≤ d) → ∀ X Z : ℝ, X ≤ Z →
    ∃ K : Set (ℝ × (ℝ × ℝ × ℝ × ℝ)), IsPreconnected K ∧ (∀ q ∈ K, q.1 ∈ Icc X Z ∧ F q = q.2) ∧
      (∃ q ∈ K, q.1 = X) ∧ ∃ q ∈ K, q.1 = Z

/-- Connected families of near-concentric quadruples on a path `(√P, Θ)` with `Θ - id` bounded. -/
theorem ring_family (hLS : ∀ d, LeraySchauder4 d) {Θ P : ℝ → ℝ} (hΘ : Continuous Θ) (hP : Continuous P)
    (hpos : ∀ t, 0 < P t) {E : ℝ} (hE : ∀ t, |Θ t - t| ≤ E) (L₂ L₃ L₄ : ℝ) {X Z : ℝ} (hXZ : X ≤ Z) :
    ∃ K : Set (ℝ × (ℝ × ℝ × ℝ × ℝ)), IsPreconnected K ∧ (∃ q ∈ K, q.1 = X) ∧ (∃ q ∈ K, q.1 = Z) ∧
      ∀ q ∈ K, q.1 ∈ Icc X Z ∧
        Θ q.2.1 = q.1 + δ ζ₁ (P q.2.2.1 / P q.2.1, P q.2.2.2.1 / P q.2.1) ∧
        Θ q.2.2.1 = q.1 + L₂ + δ ζ₂ (P q.2.2.1 / P q.2.1, P q.2.2.2.1 / P q.2.1) ∧
        Θ q.2.2.2.1 = q.1 + L₃ + δ ζ₃ (P q.2.2.1 / P q.2.1, P q.2.2.2.1 / P q.2.1) ∧
        Θ q.2.2.2.2 = q.1 + L₄ + δ ζ₄ (P q.2.2.1 / P q.2.1, P q.2.2.2.1 / P q.2.1) := by
  obtain ⟨c1, c2, c3, c4⟩ := δ_cont
  let t₁ : ℝ × (ℝ × ℝ × ℝ × ℝ) → ℝ := fun x => x.1 + x.2.1
  let t₂ : ℝ × (ℝ × ℝ × ℝ × ℝ) → ℝ := fun x => x.1 + L₂ + x.2.2.1
  let t₃ : ℝ × (ℝ × ℝ × ℝ × ℝ) → ℝ := fun x => x.1 + L₃ + x.2.2.2.1
  let t₄ : ℝ × (ℝ × ℝ × ℝ × ℝ) → ℝ := fun x => x.1 + L₄ + x.2.2.2.2
  have h1 : Continuous t₁ := by fun_prop
  have h2 : Continuous t₂ := by fun_prop
  have h3 : Continuous t₃ := by fun_prop
  have h4 : Continuous t₄ := by fun_prop
  let s : ℝ × (ℝ × ℝ × ℝ × ℝ) → ℝ × ℝ := fun x => (P (t₂ x) / P (t₁ x), P (t₃ x) / P (t₁ x))
  have hs : Continuous s :=
    ((hP.comp h2).div (hP.comp h1) fun x => (hpos _).ne').prodMk
      ((hP.comp h3).div (hP.comp h1) fun x => (hpos _).ne')
  let F : ℝ × (ℝ × ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ × ℝ := fun x =>
    (δ ζ₁ (s x) - (Θ (t₁ x) - t₁ x), δ ζ₂ (s x) - (Θ (t₂ x) - t₂ x),
      δ ζ₃ (s x) - (Θ (t₃ x) - t₃ x), δ ζ₄ (s x) - (Θ (t₄ x) - t₄ x))
  have hF : Continuous F :=
    ((c1.comp hs).sub ((hΘ.comp h1).sub h1)).prodMk (((c2.comp hs).sub ((hΘ.comp h2).sub h2)).prodMk
      (((c3.comp hs).sub ((hΘ.comp h3).sub h3)).prodMk ((c4.comp hs).sub ((hΘ.comp h4).sub h4))))
  have key : ∀ x y : ℝ, |x| ≤ 1/10 → |y| ≤ E → |x - y| ≤ 1/10 + E := fun x y hx hy =>
    (abs_sub x y).trans (add_le_add hx hy)
  have hFb : ∀ x, ‖F x‖ ≤ 1/10 + E := fun x => by
    obtain ⟨b1, b2, b3, b4⟩ := δ_small (s x)
    exact max_le (key _ _ b1 (hE _)) (max_le (key _ _ b2 (hE _)) (max_le (key _ _ b3 (hE _)) (key _ _ b4 (hE _))))
  obtain ⟨K, hK, hKF, ⟨x₀, hx₀, hx₀X⟩, ⟨x₁, hx₁, hx₁Z⟩⟩ := hLS _ F hF hFb X Z hXZ
  let g : ℝ × (ℝ × ℝ × ℝ × ℝ) → ℝ × (ℝ × ℝ × ℝ × ℝ) := fun x => (x.1, t₁ x, t₂ x, t₃ x, t₄ x)
  have hg : Continuous g := continuous_fst.prodMk (h1.prodMk (h2.prodMk (h3.prodMk h4)))
  refine ⟨g '' K, hK.image g hg.continuousOn, ⟨g x₀, ⟨x₀, hx₀, rfl⟩, hx₀X⟩, ⟨g x₁, ⟨x₁, hx₁, rfl⟩, hx₁Z⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hxI, hxF⟩ := hKF x hx
  have f1 : δ ζ₁ (s x) - (Θ (t₁ x) - t₁ x) = x.2.1 := congrArg Prod.fst hxF
  have f2 : δ ζ₂ (s x) - (Θ (t₂ x) - t₂ x) = x.2.2.1 := congrArg (fun z => z.2.1) hxF
  have f3 : δ ζ₃ (s x) - (Θ (t₃ x) - t₃ x) = x.2.2.2.1 := congrArg (fun z => z.2.2.1) hxF
  have f4 : δ ζ₄ (s x) - (Θ (t₄ x) - t₄ x) = x.2.2.2.2 := congrArg (fun z => z.2.2.2) hxF
  refine ⟨hxI, ?_, ?_, ?_, ?_⟩
  · change Θ (t₁ x) = x.1 + δ ζ₁ (s x)
    have : t₁ x = x.1 + x.2.1 := rfl
    linarith
  · change Θ (t₂ x) = x.1 + L₂ + δ ζ₂ (s x)
    have : t₂ x = x.1 + L₂ + x.2.2.1 := rfl
    linarith
  · change Θ (t₃ x) = x.1 + L₃ + δ ζ₃ (s x)
    have : t₃ x = x.1 + L₃ + x.2.2.2.1 := rfl
    linarith
  · change Θ (t₄ x) = x.1 + L₄ + δ ζ₄ (s x)
    have : t₄ x = x.1 + L₄ + x.2.2.2.2 := rfl
    linarith

/-- Clamp of `t` to `[a, b]`. -/
noncomputable def proj (a b t : ℝ) : ℝ := max a (min b t)

theorem proj_mem {a b : ℝ} (h : a ≤ b) (t : ℝ) : proj a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩
theorem proj_eq {a b t : ℝ} (ht : t ∈ Icc a b) : proj a b t = t := by
  unfold proj; rw [min_eq_right ht.2, max_eq_right ht.1]
theorem proj_low {a b t : ℝ} (h : a ≤ b) (ht : t ≤ a) : proj a b t = a := by
  unfold proj; rw [min_eq_right (ht.trans h), max_eq_left ht]
theorem proj_high {a b t : ℝ} (h : a ≤ b) (ht : b ≤ t) : proj a b t = b := by
  unfold proj; rw [min_eq_left ht, max_eq_right h]
theorem continuous_proj (a b : ℝ) : Continuous (proj a b) := by unfold proj; fun_prop

set_option maxHeartbeats 1000000 in
/-- **Ring theorem.**  Let `t ↦ √ρ(t) e^{iθ(t)}`, `a ≤ t ≤ b`, be a path in the ring `|ρ - m| ≤ m/21` which starts on
the outer circle and ends on the inner circle.  Suppose that `|ρ - m| ≤ m/70` for `c ≤ t ≤ d`, that `θ` never runs
backwards by more than `ω`, that it advances by at most `ω` before `c` and after `d`, and that it gains at
least `7πN + 10` between `c` and `d`, where `ω ≤ πN`.  Then four points of the path are the vertices of a
non-degenerate square. -/
theorem ring_inscribes (hLS : ∀ d, LeraySchauder4 d) {θ ρ : ℝ → ℝ} {a b c d m ω : ℝ} {N : ℕ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hθ : ContinuousOn θ (Icc a b)) (hρ : ContinuousOn ρ (Icc a b))
    (hm : 0 < m) (hring : ∀ t ∈ Icc a b, |ρ t - m| ≤ m/21) (ha : ρ a = 22*m/21) (hb : ρ b = 20*m/21)
    (hthin : ∀ t ∈ Icc c d, |ρ t - m| ≤ m/70)
    (hback : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, t ≤ t' → θ t - θ t' ≤ ω)
    (hin : ∀ t ∈ Icc a c, θ t ≤ θ a + ω) (hout : ∀ t ∈ Icc d b, θ b - ω ≤ θ t)
    (hω : ω ≤ Real.pi * N) (hlong : 7 * (Real.pi * N) + 10 ≤ θ d - θ c) :
    ∃ t₁ ∈ Icc a b, ∃ t₂ ∈ Icc a b, ∃ t₃ ∈ Icc a b, ∃ t₄ ∈ Icc a b,
      IsSquare4 (polar (√(ρ t₁)) (θ t₁)) (polar (√(ρ t₂)) (θ t₂)) (polar (√(ρ t₃)) (θ t₃))
        (polar (√(ρ t₄)) (θ t₄)) := by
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
  -- extension to all times
  set Θ : ℝ → ℝ := fun t => θ (proj a b t) + (t - proj a b t) with hΘdef
  set P : ℝ → ℝ := fun t => ρ (proj a b t) with hPdef
  have hΘ : Continuous Θ := by
    have h1 := hθ.comp_continuous (continuous_proj a b) (proj_mem hab)
    exact h1.add (continuous_id.sub (continuous_proj a b))
  have hP : Continuous P := hρ.comp_continuous (continuous_proj a b) (proj_mem hab)
  have hPb : ∀ t, |P t - m| ≤ m/21 := fun t => hring _ (proj_mem hab t)
  have hPpos : ∀ t, 0 < P t := fun t => by have := abs_le.1 (hPb t); linarith
  obtain ⟨E, hE⟩ : ∃ E, ∀ t, |Θ t - t| ≤ E := by
    obtain ⟨E, hE⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn (hθ.sub continuousOn_id)
    refine ⟨E, fun t => ?_⟩
    have := hE _ (proj_mem hab t)
    have e : Θ t - t = θ (proj a b t) - proj a b t := by simp only [hΘdef]; ring
    rw [e]; simpa using this
  have eΘ : ∀ t ∈ Icc a b, Θ t = θ t := fun t ht => by simp only [hΘdef, proj_eq ht]; ring
  have lΘ : ∀ t, t ≤ a → Θ t ≤ θ a := fun t ht => by simp only [hΘdef, proj_low hab ht]; linarith
  have uΘ : ∀ t, b ≤ t → θ b ≤ Θ t := fun t ht => by simp only [hΘdef, proj_high hab ht]; linarith
  -- where a large or small angle forces the time to be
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
  have thin : ∀ t, c < t → t < d → 69*m/70 ≤ P t ∧ P t ≤ 71*m/70 := fun t h1 h2 => by
    have h3 := hthin t ⟨h1.le, h2.le⟩
    have h4 : P t = ρ t := by simp only [hPdef, proj_eq (show t ∈ Icc a b from ⟨hac.trans h1.le, h2.le.trans hdb⟩)]
    rw [h4]; have := abs_le.1 h3; constructor <;> linarith
  -- the family
  obtain ⟨L₂, hL₂⟩ : ∃ L, L = 2*Real.pi*N + Real.pi/2 := ⟨_, rfl⟩
  obtain ⟨L₃, hL₃⟩ : ∃ L, L = 2*Real.pi*(N+(N+1:ℕ)) + Real.pi := ⟨_, rfl⟩
  obtain ⟨L₄, hL₄⟩ : ∃ L, L = 2*Real.pi*(N+1:ℕ) - Real.pi/2 := ⟨_, rfl⟩
  have e2 : L₂ = 2*n + Real.pi/2 := by rw [hL₂, hn]; ring
  have e3 : L₃ = 4*n + 3*Real.pi := by rw [hL₃, hn]; push_cast; ring
  have e4 : L₄ = 2*n + 3*Real.pi/2 := by rw [hL₄, hn]; push_cast; ring
  have hn0 : 0 ≤ n := hω0.trans hω
  obtain ⟨K, hK, ⟨x₀, hx₀, hX⟩, ⟨x₁, hx₁, hZ⟩, hKF⟩ := ring_family hLS hΘ hP hPpos hE L₂ L₃ L₄
    (X := θ a - ω - 1/5) (Z := θ b + ω - L₃ + 1/5) (by linarith)
  let G : ℝ × (ℝ × ℝ × ℝ × ℝ) → ℝ := fun q => P q.2.1 - P q.2.2.1 + P q.2.2.2.1 - P q.2.2.2.2
  have hG : Continuous G := by fun_prop
  -- early families
  have early : ∀ q ∈ K, q.2.1 ≤ a → 0 < G q := by
    rintro ⟨φ, t₁, t₂, t₃, t₄⟩ hq h1
    obtain ⟨⟨hφ, -⟩, f1, f2, f3, f4⟩ := hKF _ hq
    dsimp only at h1 hφ f1 f2 f3 f4 ⊢
    obtain ⟨b1, b2, b3, b4⟩ := δ_small (P t₂ / P t₁, P t₃ / P t₁)
    rw [abs_le] at b1 b2 b3 b4
    have i1 := lΘ t₁ h1
    have p1 : P t₁ = 22*m/21 := by simp only [hPdef, proj_low hab h1]; exact ha
    have low : ∀ t L, L₂ ≤ L → L ≤ L₃ → φ + L - 1/10 ≤ Θ t → Θ t ≤ φ + L + 1/10 → c < t ∧ t < d := by
      intro t L l1 l2 l3 l4
      constructor
      · by_contra hc; have := (l_c t (not_lt.1 hc)).1; linarith
      · by_contra hc; have := (g_d t (not_lt.1 hc)).2; linarith
    have r2 := low t₂ L₂ le_rfl (by linarith) (by linarith) (by linarith)
    have r3 := low t₃ L₃ (by linarith) le_rfl (by linarith) (by linarith)
    have r4 := low t₄ L₄ (by linarith) (by linarith) (by linarith) (by linarith)
    have := thin t₂ r2.1 r2.2; have := thin t₃ r3.1 r3.2; have := thin t₄ r4.1 r4.2
    change 0 < P t₁ - P t₂ + P t₃ - P t₄
    linarith
  -- late families
  have late : ∀ q ∈ K, b ≤ q.2.2.2.1 → G q < 0 := by
    rintro ⟨φ, t₁, t₂, t₃, t₄⟩ hq h1
    obtain ⟨⟨-, hφ⟩, f1, f2, f3, f4⟩ := hKF _ hq
    dsimp only at h1 hφ f1 f2 f3 f4 ⊢
    obtain ⟨b1, b2, b3, b4⟩ := δ_small (P t₂ / P t₁, P t₃ / P t₁)
    rw [abs_le] at b1 b2 b3 b4
    have i1 := uΘ t₃ h1
    have p1 : P t₃ = 20*m/21 := by simp only [hPdef, proj_high hab h1]; exact hb
    have low : ∀ t L, 0 ≤ L → L ≤ L₄ → φ + L - 1/10 ≤ Θ t → Θ t ≤ φ + L + 1/10 → c < t ∧ t < d := by
      intro t L l1 l2 l3 l4
      constructor
      · by_contra hc; have := (l_c t (not_lt.1 hc)).2; linarith
      · by_contra hc; have := (g_d t (not_lt.1 hc)).1; linarith
    have r1 := low t₁ 0 le_rfl (by linarith) (by linarith) (by linarith)
    have r2 := low t₂ L₂ (by linarith) (by linarith) (by linarith) (by linarith)
    have r4 := low t₄ L₄ (by linarith) le_rfl (by linarith) (by linarith)
    have := thin t₁ r1.1 r1.2; have := thin t₂ r2.1 r2.2; have := thin t₄ r4.1 r4.2
    change P t₁ - P t₂ + P t₃ - P t₄ < 0
    linarith
  have G0 : 0 < G x₀ := by
    refine early x₀ hx₀ ?_
    obtain ⟨-, f1, -⟩ := hKF _ hx₀
    have b1 := abs_le.1 (δ_small (P x₀.2.2.1 / P x₀.2.1, P x₀.2.2.2.1 / P x₀.2.1)).1
    by_contra hc
    have := g_a x₀.2.1 (not_le.1 hc).le
    linarith
  have G1 : G x₁ < 0 := by
    refine late x₁ hx₁ ?_
    obtain ⟨-, -, -, f3, -⟩ := hKF _ hx₁
    have b3 := abs_le.1 (δ_small (P x₁.2.2.1 / P x₁.2.1, P x₁.2.2.2.1 / P x₁.2.1)).2.2.1
    by_contra hc
    have := l_b x₁.2.2.2.1 (not_le.1 hc).le
    linarith
  obtain ⟨⟨φ, t₁, t₂, t₃, t₄⟩, hq, hq0⟩ :=
    hK.intermediate_value hx₁ hx₀ hG.continuousOn ⟨G1.le, G0.le⟩
  have n1 : a < t₁ := by
    by_contra hc; exact (early _ hq (not_lt.1 hc)).ne' hq0
  have n3 : t₃ < b := by
    by_contra hc; exact (late _ hq (not_lt.1 hc)).ne hq0
  replace hq0 : P t₁ - P t₂ + P t₃ - P t₄ = 0 := hq0
  obtain ⟨-, f1, f2, f3, f4⟩ := hKF _ hq
  dsimp only at f1 f2 f3 f4
  obtain ⟨b1, b2, b3, b4⟩ := δ_small (P t₂ / P t₁, P t₃ / P t₁)
  rw [abs_le] at b1 b2 b3 b4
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
  refine ⟨t₁, m1, t₂, m2, t₃, m3, t₄, m4, ?_⟩
  have P1 := hPpos t₁; have P2 := hPpos t₂; have P3 := hPpos t₃; have P4 := hPpos t₄
  have B1 := abs_le.1 (hPb t₁); have B2 := abs_le.1 (hPb t₂); have B3 := abs_le.1 (hPb t₃)
  have ep : cl (P t₂ / P t₁) = P t₂ / P t₁ :=
    cl_eq ((le_div_iff₀ P1).2 (by linarith)) ((div_le_iff₀ P1).2 (by linarith))
  have eq : cl (P t₃ / P t₁) = P t₃ / P t₁ :=
    cl_eq ((le_div_iff₀ P1).2 (by linarith)) ((div_le_iff₀ P1).2 (by linarith))
  have hp : P t₂ / P t₁ ∈ Icc (9/10:ℝ) (11/10) := ep ▸ cl_mem _
  have hq' : P t₃ / P t₁ ∈ Icc (9/10:ℝ) (11/10) := eq ▸ cl_mem _
  have R : ∀ t ∈ Icc a b, P t = ρ t := fun t ht => by simp only [hPdef, proj_eq ht]
  have sq : ∀ t, √(P t) ^ 2 = P t := fun t => Real.sq_sqrt (hPpos t).le
  have main := polar_square (φ := φ) (a := N) (c := N + 1) hp hq' (Real.sqrt_pos.2 P1) (Real.sqrt_pos.2 P2)
    (Real.sqrt_pos.2 P3) (Real.sqrt_pos.2 P4) (by rw [sq, sq]; field_simp) (by rw [sq, sq]; field_simp)
    (by rw [sq, sq]; field_simp; linarith) rfl rfl rfl rfl
  have D : ∀ ζ : ℝ → ℝ → ℂ, δ ζ (P t₂ / P t₁, P t₃ / P t₁) = (ζ (P t₂ / P t₁) (P t₃ / P t₁)).arg := fun ζ => by
    unfold δ; dsimp only; rw [ep, eq]
  rw [← D, ← D, ← D, ← D, ← hL₂, ← hL₃, ← hL₄, ← f1, ← f2, ← f3, ← f4, eΘ _ m1, eΘ _ m2, eΘ _ m3, eΘ _ m4,
    R _ m1, R _ m2, R _ m3, R _ m4] at main
  exact main

end InscribedSquare

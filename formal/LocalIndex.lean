module

public import NonLiouville
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Local square index: escaping squares, parity of sinks, symmetric germs

* `inscribes_of_escaping`: let `gₖ → γ` uniformly, `gₖ = γ` off shrinking neighbourhoods of finitely many
  compact parameter sets `K i`.  If infinitely many `gₖ` have a square that is not contained in one of the
  fixed neighbourhoods `N i` of `K i`, then `γ` inscribes a square.
* `excision`: the case of a single set `K` for which no `gₖ` has a square near `K`
  (theorem "filling" of the paper).
* `sink_law`: if every `gₖ` has an odd number of squares of some kind, of which `w i (mod 2)` lie near
  `K i`, and `∑ w i = 0`, then `γ` inscribes a square.  The oddness (Schnirelmann's theorem) is a hypothesis.
* `even_sinks`: an even number of points with the same local index.
* `typeI_equiv_typeIII`, `typeI_equiv_typeIII_reflect`: a germ that is invariant under a similarity which
  reverses types has as many squares of type I as of type III.

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Filter Topology Set

namespace InscribedSquare

/-! ### Escaping squares -/

/-- All four parameters lie in `N`. -/
def AllIn (N : Set T) (q : T × T × T × T) : Prop := q.1 ∈ N ∧ q.2.1 ∈ N ∧ q.2.2.1 ∈ N ∧ q.2.2.2 ∈ N

/-- The four parameters are the vertices of a square on the loop `g`. -/
def SquareAt (g : T → Plane) (q : T × T × T × T) : Prop :=
  IsSquare4 (g q.1) (g q.2.1) (g q.2.2.1) (g q.2.2.2)

theorem inscribes_of_escaping {ι : Type*} [Finite ι] (γ : JordanCurve) {g : ℕ → T → Plane}
    (hlim : TendstoUniformly g γ.toFun atTop) {K N : ι → Set T} (hK : ∀ i, IsCompact (K i))
    (hN : ∀ i, IsOpen (N i)) (hKN : ∀ i, K i ⊆ N i)
    (hfill : ∀ U : Set T, IsOpen U → (∀ i, K i ⊆ U) → ∀ᶠ k in atTop, ∀ t ∉ U, g k t = γ.toFun t)
    (hsq : ∃ᶠ k in atTop, ∃ q, SquareAt (g k) q ∧ ∀ i, ¬ AllIn (N i) q) :
    InscribesSquare (range γ.toFun) := by
  by_contra hγ
  -- a common radius
  have h1 : ∀ i, ∃ δ > 0, Metric.thickening δ (K i) ⊆ N i := fun i =>
    (hK i).exists_thickening_subset_open (hN i) (hKN i)
  obtain ⟨δ, hδ, h2⟩ : ∃ δ > 0, ∀ i, Metric.thickening δ (K i) ⊆ N i := by
    choose δ hδ h using h1
    cases isEmpty_or_nonempty ι
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min δ
      exact ⟨δ i₀, hδ i₀, fun i => (Metric.thickening_mono (hi₀ i) _).trans (h i)⟩
  set U : Set T := ⋃ i, Metric.thickening (δ/4) (K i) with hU
  have h3 : ∀ᶠ k in atTop, ∀ t ∉ U, g k t = γ.toFun t :=
    hfill U (isOpen_iUnion fun i => Metric.isOpen_thickening) fun i =>
      (Metric.self_subset_thickening (by positivity) _).trans (subset_iUnion (fun i => Metric.thickening (δ/4) (K i)) i)
  obtain ⟨k, ⟨⟨a, b, c, d⟩, hS, hq⟩, hfk, hck⟩ :=
    (hsq.and_eventually (h3.and (parameters_collapse γ hγ hlim (show 0 < δ/4 by positivity)))).exists
  obtain ⟨hb, hc, hd⟩ := hck a b c d hS
  by_cases ha : ∃ i, a ∈ Metric.thickening (δ/2) (K i)
  · -- all four parameters are near one `K i`
    obtain ⟨i, hi⟩ := ha
    obtain ⟨z, hz, haz⟩ := Metric.mem_thickening_iff.1 hi
    have key : ∀ t, dist a t < δ/4 → t ∈ N i := fun t ht => h2 i <| Metric.mem_thickening_iff.2
      ⟨z, hz, by linarith [dist_triangle_left t z a]⟩
    exact hq i ⟨key a (by rw [dist_self]; positivity), key b hb, key c hc, key d hd⟩
  · -- no parameter is near any `K i`: the square lies on `γ`
    push Not at ha
    have key : ∀ t, dist a t < δ/4 → g k t = γ.toFun t := by
      intro t ht
      apply hfk
      intro htU
      obtain ⟨i, hi⟩ := mem_iUnion.1 htU
      obtain ⟨z, hz, htz⟩ := Metric.mem_thickening_iff.1 hi
      exact ha i (Metric.mem_thickening_iff.2 ⟨z, hz, by linarith [dist_triangle a t z]⟩)
    have hS' : IsSquare4 (γ.toFun a) (γ.toFun b) (γ.toFun c) (γ.toFun d) := by
      rw [← key a (by rw [dist_self]; positivity), ← key b hb, ← key c hc, ← key d hd]; exact hS
    exact hγ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, _, ⟨c, rfl⟩, _, ⟨d, rfl⟩, hS'⟩

/-- **Excision (filling).**  Let `K` be a compact set of parameters, `gₖ → γ` uniformly, `gₖ = γ` off
shrinking neighbourhoods of `K`.  If every `gₖ` inscribes a square, but none in a fixed neighbourhood of
`K`, then `γ` inscribes a square. -/
theorem excision (γ : JordanCurve) {g : ℕ → T → Plane} (hlim : TendstoUniformly g γ.toFun atTop)
    {K N : Set T} (hK : IsCompact K) (hN : IsOpen N) (hKN : K ⊆ N)
    (hfill : ∀ U : Set T, IsOpen U → K ⊆ U → ∀ᶠ k in atTop, ∀ t ∉ U, g k t = γ.toFun t)
    (hsq : ∀ k, ∃ q, SquareAt (g k) q) (hno : ∀ k q, SquareAt (g k) q → ¬ AllIn N q) :
    InscribesSquare (range γ.toFun) :=
  inscribes_of_escaping (ι := Unit) γ hlim (K := fun _ => K) (N := fun _ => N) (fun _ => hK) (fun _ => hN)
    (fun _ => hKN) (fun U hU h => hfill U hU (h ())) (Eventually.frequently (Eventually.of_forall fun k => by
      obtain ⟨q, hq⟩ := hsq k
      exact ⟨q, hq, fun _ => hno k q hq⟩))

/-! ### The sink law -/

open Classical in
/-- If a finite set of odd size has `w i` elements (mod 2) in each of finitely many disjoint pieces and
`∑ w i = 0`, then some element is in no piece. -/
theorem exists_outside {α ι : Type*} [Fintype ι] (S : Finset α) (hS : Odd S.card) (P : ι → α → Prop)
    (hP : ∀ i j, i ≠ j → ∀ x, P i x → ¬ P j x) (w : ι → ZMod 2)
    (hw : ∀ i, ((S.filter (P i)).card : ZMod 2) = w i) (h0 : ∑ i, w i = 0) : ∃ x ∈ S, ∀ i, ¬ P i x := by
  by_contra H
  push Not at H
  have e : S = Finset.univ.biUnion fun i => S.filter (P i) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun hx => (H x hx).imp fun i hi => ⟨hx, hi⟩, fun ⟨i, hx, _⟩ => hx⟩
  have c : S.card = ∑ i, (S.filter (P i)).card := by
    conv_lhs => rw [e]
    refine Finset.card_biUnion fun i _ j _ hij => ?_
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    exact hP i j hij x (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2
  have c' : (S.card : ZMod 2) = 0 := by
    rw [c, Nat.cast_sum, Finset.sum_congr rfl fun i _ => hw i, h0]
  rw [ZMod.natCast_eq_zero_iff_even] at c'
  exact (Nat.not_even_iff_odd.2 hS) c'

open Classical in
/-- **Sink law.**  Let `gₖ → γ` be fillings of `γ` at the points of `⋃ K i`.  Suppose that each `gₖ` has an
odd number of squares of some kind (Schnirelmann's theorem for type I squares of generic curves), and that
the number of those near `K i` is `w i` modulo 2.  If `∑ w i = 0`, then `γ` inscribes a square. -/
theorem sink_law {ι : Type*} [Fintype ι] (γ : JordanCurve) {g : ℕ → T → Plane}
    (hlim : TendstoUniformly g γ.toFun atTop) {K N : ι → Set T} (hK : ∀ i, IsCompact (K i))
    (hN : ∀ i, IsOpen (N i)) (hKN : ∀ i, K i ⊆ N i) (hdisj : ∀ i j, i ≠ j → Disjoint (N i) (N j))
    (hfill : ∀ U : Set T, IsOpen U → (∀ i, K i ⊆ U) → ∀ᶠ k in atTop, ∀ t ∉ U, g k t = γ.toFun t)
    (S : ℕ → Finset (T × T × T × T)) (hS : ∀ k, ∀ q ∈ S k, SquareAt (g k) q) (hodd : ∀ k, Odd (S k).card)
    (w : ι → ZMod 2) (hw : ∀ k i, (((S k).filter (AllIn (N i))).card : ZMod 2) = w i)
    (h0 : ∑ i, w i = 0) : InscribesSquare (range γ.toFun) := by
  refine inscribes_of_escaping γ hlim hK hN hKN hfill (Eventually.frequently (Eventually.of_forall fun k => ?_))
  obtain ⟨q, hq, h⟩ := exists_outside (S k) (hodd k) (fun i => AllIn (N i))
    (fun i j hij q hi hj => Set.disjoint_left.1 (hdisj i j hij) hi.1 hj.1) w (hw k) h0
  exact ⟨q, hS k q hq, h⟩

open Classical in
/-- An even number of points with the same local index cannot absorb all squares. -/
theorem even_sinks {ι : Type*} [Fintype ι] (hι : Even (Fintype.card ι)) (γ : JordanCurve) {g : ℕ → T → Plane}
    (hlim : TendstoUniformly g γ.toFun atTop) {K N : ι → Set T} (hK : ∀ i, IsCompact (K i))
    (hN : ∀ i, IsOpen (N i)) (hKN : ∀ i, K i ⊆ N i) (hdisj : ∀ i j, i ≠ j → Disjoint (N i) (N j))
    (hfill : ∀ U : Set T, IsOpen U → (∀ i, K i ⊆ U) → ∀ᶠ k in atTop, ∀ t ∉ U, g k t = γ.toFun t)
    (S : ℕ → Finset (T × T × T × T)) (hS : ∀ k, ∀ q ∈ S k, SquareAt (g k) q) (hodd : ∀ k, Odd (S k).card)
    (w : ZMod 2) (hw : ∀ k i, (((S k).filter (AllIn (N i))).card : ZMod 2) = w) :
    InscribesSquare (range γ.toFun) := by
  refine sink_law γ hlim hK hN hKN hdisj hfill S hS hodd (fun _ => w) hw ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff_even).2 hι, zero_mul]

/-! ### Symmetric germs -/

section germ
variable {P : Type*} [LinearOrder P]

/-- Squares whose counter-clockwise order is the order of the parameters; the first vertex is the first
in time, so every square is listed once. -/
def TypeI (γ : P → Plane) : Set (P × P × P × P) :=
  {q | q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
    IsSquare4 (γ q.1) (γ q.2.1) (γ q.2.2.1) (γ q.2.2.2)}

/-- Squares whose clockwise order is the order of the parameters. -/
def TypeIII (γ : P → Plane) : Set (P × P × P × P) :=
  {q | q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
    IsSquare4 (γ q.2.2.2) (γ q.2.2.1) (γ q.2.1) (γ q.1)}

/-- The similarity `z ↦ (α + iβ) z`. -/
def rotScale (α β : ℝ) (p : Plane) : Plane := (α * p.1 - β * p.2, β * p.1 + α * p.2)

/-- The orientation-reversing similarity `z ↦ (α + iβ) z̄`. -/
def reflScale (α β : ℝ) (p : Plane) : Plane := (α * p.1 + β * p.2, β * p.1 - α * p.2)

theorem ne_zero_iff {u v : ℝ} : (u, v) ≠ (0, 0) ↔ 0 < u ^ 2 + v ^ 2 := by
  constructor
  · intro h
    by_contra hc
    exact h (Prod.ext (by dsimp only; nlinarith [sq_nonneg u, sq_nonneg v]) (by dsimp only; nlinarith [sq_nonneg u, sq_nonneg v]))
  · rintro h h'
    have h1 : u = 0 := congrArg Prod.fst h'
    have h2 : v = 0 := congrArg Prod.snd h'
    rw [h1, h2] at h; norm_num at h

theorem IsSquare4.rotScale {A B C D : Plane} (h : IsSquare4 A B C D) {α β : ℝ} (hab : (α, β) ≠ (0, 0)) :
    IsSquare4 (rotScale α β A) (rotScale α β B) (rotScale α β C) (rotScale α β D) := by
  obtain ⟨u, v, h0, rfl, rfl, rfl⟩ := h
  refine ⟨α * u - β * v, β * u + α * v, ?_, ?_, ?_, ?_⟩
  · rw [ne_zero_iff] at h0 hab ⊢
    have : (α * u - β * v) ^ 2 + (β * u + α * v) ^ 2 = (α ^ 2 + β ^ 2) * (u ^ 2 + v ^ 2) := by ring
    rw [this]; positivity
  all_goals simp only [InscribedSquare.rotScale]; refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

theorem IsSquare4.reflScale {A B C D : Plane} (h : IsSquare4 A B C D) {α β : ℝ} (hab : (α, β) ≠ (0, 0)) :
    IsSquare4 (reflScale α β D) (reflScale α β C) (reflScale α β B) (reflScale α β A) := by
  obtain ⟨u, v, h0, rfl, rfl, rfl⟩ := h
  refine ⟨α * u + β * v, β * u - α * v, ?_, ?_, ?_, ?_⟩
  · rw [ne_zero_iff] at h0 hab ⊢
    have : (α * u + β * v) ^ 2 + (β * u - α * v) ^ 2 = (α ^ 2 + β ^ 2) * (u ^ 2 + v ^ 2) := by ring
    rw [this]; positivity
  all_goals simp only [InscribedSquare.reflScale]; refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-- The inverse of `z ↦ (α+iβ)z`. -/
theorem rotScale_inv {α β : ℝ} (hab : (α, β) ≠ (0, 0)) (p : Plane) :
    rotScale (α / (α ^ 2 + β ^ 2)) (-β / (α ^ 2 + β ^ 2)) (rotScale α β p) = p := by
  have h := ne_zero_iff.1 hab
  simp only [rotScale]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp <;> ring

theorem reflScale_inv {α β : ℝ} (hab : (α, β) ≠ (0, 0)) (p : Plane) :
    reflScale (α / (α ^ 2 + β ^ 2)) (β / (α ^ 2 + β ^ 2)) (reflScale α β p) = p := by
  have h := ne_zero_iff.1 hab
  simp only [reflScale]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp <;> ring

theorem inv_ne {α β : ℝ} (hab : (α, β) ≠ (0, 0)) (ε : ℝ) (hε : ε ^ 2 = 1) :
    (α / (α ^ 2 + β ^ 2), ε * β / (α ^ 2 + β ^ 2)) ≠ (0, 0) := by
  have h := ne_zero_iff.1 hab
  rw [ne_zero_iff]
  have : (α / (α ^ 2 + β ^ 2)) ^ 2 + (ε * β / (α ^ 2 + β ^ 2)) ^ 2 = 1 / (α ^ 2 + β ^ 2) := by
    field_simp; rw [hε]; ring
  rw [this]; positivity

/-- **Symmetric germs, orientation-preserving case.**  If a rotation and scaling about `0` maps the germ to
itself and exchanges the two arms (`σ` reverses the order of the parameters), then squares of type I
correspond to squares of type III.  Central symmetry is the case `α = -1`, `β = 0`, `σ t = -t`. -/
def typeI_equiv_typeIII (γ : P → Plane) (σ : P ≃ P) (hσ : StrictAnti σ) {α β : ℝ} (hab : (α, β) ≠ (0, 0))
    (hγ : ∀ t, γ (σ t) = rotScale α β (γ t)) : TypeI γ ≃ TypeIII γ where
  toFun q := ⟨(σ q.1.2.2.2, σ q.1.2.2.1, σ q.1.2.1, σ q.1.1), by
    obtain ⟨⟨a, b, c, d⟩, h1, h2, h3, h4⟩ := q
    refine ⟨hσ h3, hσ h2, hσ h1, ?_⟩
    dsimp only at h4 ⊢
    rw [hγ, hγ, hγ, hγ]; exact h4.rotScale hab⟩
  invFun q := ⟨(σ.symm q.1.2.2.2, σ.symm q.1.2.2.1, σ.symm q.1.2.1, σ.symm q.1.1), by
    obtain ⟨⟨a, b, c, d⟩, h1, h2, h3, h4⟩ := q
    have hs : ∀ {x y : P}, x < y → σ.symm y < σ.symm x := fun {x y} h => by
      rw [← hσ.lt_iff_gt, σ.apply_symm_apply, σ.apply_symm_apply]; exact h
    have hg : ∀ t, γ (σ.symm t) = rotScale (α / (α ^ 2 + β ^ 2)) (-β / (α ^ 2 + β ^ 2)) (γ t) := fun t => by
      conv_rhs => rw [← σ.apply_symm_apply t, hγ]
      rw [rotScale_inv hab]
    refine ⟨hs h3, hs h2, hs h1, ?_⟩
    dsimp only at h4 ⊢
    rw [hg, hg, hg, hg]
    exact h4.rotScale (by simpa using inv_ne hab (-1) (by norm_num))⟩
  left_inv q := by simp
  right_inv q := by simp

/-- **Symmetric germs, orientation-reversing case.**  The same if a reflection composed with a scaling maps
the germ to itself and preserves the order of the parameters. -/
def typeI_equiv_typeIII_reflect (γ : P → Plane) (σ : P ≃ P) (hσ : StrictMono σ) {α β : ℝ}
    (hab : (α, β) ≠ (0, 0)) (hγ : ∀ t, γ (σ t) = reflScale α β (γ t)) : TypeI γ ≃ TypeIII γ where
  toFun q := ⟨(σ q.1.1, σ q.1.2.1, σ q.1.2.2.1, σ q.1.2.2.2), by
    obtain ⟨⟨a, b, c, d⟩, h1, h2, h3, h4⟩ := q
    refine ⟨hσ h1, hσ h2, hσ h3, ?_⟩
    dsimp only at h4 ⊢
    rw [hγ, hγ, hγ, hγ]; exact h4.reflScale hab⟩
  invFun q := ⟨(σ.symm q.1.1, σ.symm q.1.2.1, σ.symm q.1.2.2.1, σ.symm q.1.2.2.2), by
    obtain ⟨⟨a, b, c, d⟩, h1, h2, h3, h4⟩ := q
    have hs : ∀ {x y : P}, x < y → σ.symm x < σ.symm y := fun {x y} h => by
      rw [← hσ.lt_iff_lt, σ.apply_symm_apply, σ.apply_symm_apply]; exact h
    have hg : ∀ t, γ (σ.symm t) = reflScale (α / (α ^ 2 + β ^ 2)) (β / (α ^ 2 + β ^ 2)) (γ t) := fun t => by
      conv_rhs => rw [← σ.apply_symm_apply t, hγ]
      rw [reflScale_inv hab]
    refine ⟨hs h1, hs h2, hs h3, ?_⟩
    dsimp only at h4 ⊢
    rw [hg, hg, hg, hg]
    exact h4.reflScale (by simpa using inv_ne hab 1 (by norm_num))⟩
  left_inv q := by simp
  right_inv q := by simp

/-- In a symmetric germ the numbers of squares of type I and type III agree, so their sum, which is the
local index modulo 2, is even. -/
theorem symmetric_even (γ : P → Plane) (e : TypeI γ ≃ TypeIII γ) :
    Even ((TypeI γ).ncard + (TypeIII γ).ncard) := by
  have : (TypeI γ).ncard = (TypeIII γ).ncard := Nat.card_congr e
  rw [this]; exact ⟨_, rfl⟩

end germ

end InscribedSquare

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Order.Interval.Set.Infinite

/-!
# Packets of turns

The paper's Proposition `prop:grid` and Corollary `cor:packet`(1),(2).  Nothing is assumed beyond the hypotheses that are visible in the
statements.

* `meets_frontier_iff`, `changes_frontier`: a connected set `Q` meets the boundary of an open set `U` if and only if it meets the closure of `U` and is
  not contained in `U`.  So for nested open sets `U 0 ⊇ U 1 ⊇ …` the statement "`Q` meets the boundary of `U m`" changes at most twice.
* `grid_stabilisation`, `grid_stabilisation_hausdorff` (`prop:grid`): if `n` connected sets of diameter at most `h` cover the boundaries of `M` nested open
  sets, then at least `M / (2 n + 1)` consecutive boundaries have pairwise Hausdorff distance at most `h`.
* `disc_grid`, `disc_packet` (`cor:packet`(1)): the case of a disc of radius `r` with an explicit grid.  With `δ = M ^ (-1/4)` there are at least
  `√M / 19` consecutive boundaries with pairwise Hausdorff distance at most `√2 δ r`.
* `sum_lengths`, `chord_gaps`: disjoint intervals of length at least `d` in `[0, ℓ]` number at most `ℓ / d` (without measure theory).
* `long_gaps_card`, `packet_short_gaps` (`cor:packet`(2)): the layers `{W ≥ m}` of a winding function.  All but at most `2 / δ` of the `M` layers have
  only gaps shorter than `δ r` on the chord.  The chord need not be in the disc.  What is used of the winding function is only that it takes at most
  two consecutive values near each point of the chord that is not on the arc.

A layer is defined as the interior of the closure of `{W ≥ m}`, where `W` is defined off the curve.  With the set `{W ≥ m}` itself, which
does not contain the points of the curve, the statement about the chord would be false: a point of the chord with `W = k` on
one side and `W = k + 1` on the other is in the boundary of every such set with `m ≤ k` (`frontier_naive_layer`).

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Set Topology Filter

namespace InscribedSquare.Packets

/-! ## Indicators of connected sets -/

/-- A connected set `Q` meets the boundary of an open set `U` if and only if it meets the closure of `U` and is not contained in `U`. -/
theorem meets_frontier_iff {X : Type*} [TopologicalSpace X] {Q U : Set X} (hQ : IsPreconnected Q) (hU : IsOpen U) :
    (Q ∩ frontier U).Nonempty ↔ (Q ∩ closure U).Nonempty ∧ ¬ Q ⊆ U := by
  rw [hU.frontier_eq]
  constructor
  · rintro ⟨x, hx, hc, hu⟩
    exact ⟨⟨x, hx, hc⟩, fun h => hu (h hx)⟩
  · rintro ⟨⟨x, hx, hc⟩, hnot⟩
    obtain ⟨y, hy, hyU⟩ := not_subset.1 hnot
    by_contra hcon
    have h1 : ∀ z ∈ Q, z ∈ closure U → z ∈ U := fun z hz hzc => by
      by_contra hzU; exact hcon ⟨z, hz, hzc, hzU⟩
    obtain ⟨z, -, hz1, hz2⟩ := hQ U (closure U)ᶜ hU isClosed_closure.isOpen_compl
      (fun z hz => (em (z ∈ closure U)).imp (h1 z hz) id) ⟨x, hx, h1 x hx hc⟩ ⟨y, hy, fun h => hyU (h1 y hy h)⟩
    exact hz2 (subset_closure hz1)

/-- The indices `m` at which a statement changes its truth value between `m` and `m + 1`. -/
def changes (p : ℕ → Prop) : Set ℕ := {m | ¬ (p m ↔ p (m + 1))}

/-- An antitone sequence of statements changes at most once. -/
theorem changes_antitone {p : ℕ → Prop} (hp : ∀ m n, m ≤ n → p n → p m) : (changes p).Subsingleton := by
  have key : ∀ m ∈ changes p, p m ∧ ¬ p (m + 1) := fun m hm => by
    have := hp m (m + 1) m.le_succ
    simp only [changes, mem_ofPred_eq] at hm
    tauto
  have lt : ∀ m n, m ∈ changes p → n ∈ changes p → ¬ m < n := fun m n hm hn h =>
    (key m hm).2 (hp _ _ h (key n hn).1)
  exact fun m hm n hn => le_antisymm (not_lt.1 (lt n m hn hm)) (not_lt.1 (lt m n hm hn))

/-- For decreasing open sets `U m` the statement "`Q` meets the boundary of `U m`" changes at most twice as `m` grows. -/
theorem changes_frontier {X : Type*} [TopologicalSpace X] {Q : Set X} {U : ℕ → Set X} (hQ : IsPreconnected Q)
    (hU : ∀ m, IsOpen (U m)) (hanti : Antitone U) :
    (changes fun m => (Q ∩ frontier (U m)).Nonempty).Finite ∧ (changes fun m => (Q ∩ frontier (U m)).Nonempty).ncard ≤ 2 := by
  have hA := changes_antitone (p := fun m => (Q ∩ closure (U m)).Nonempty) fun m n h ⟨x, hx, hc⟩ =>
    ⟨x, hx, closure_mono (hanti h) hc⟩
  have hB := changes_antitone (p := fun m => Q ⊆ U m) fun m n h hs => hs.trans (hanti h)
  have hsub : (changes fun m => (Q ∩ frontier (U m)).Nonempty) ⊆
      (changes fun m => (Q ∩ closure (U m)).Nonempty) ∪ changes fun m => Q ⊆ U m := fun m hm => by
    simp only [changes, mem_ofPred_eq, mem_union, meets_frontier_iff hQ (hU _)] at hm ⊢
    tauto
  refine ⟨(hA.finite.union hB.finite).subset hsub, (ncard_le_ncard hsub (hA.finite.union hB.finite)).trans ?_⟩
  refine (ncard_union_le _ _).trans ?_
  have h1 := (ncard_le_one hA.finite).2 fun a ha b hb => hA ha hb
  have h2 := (ncard_le_one hB.finite).2 fun a ha b hb => hB ha hb
  omega

/-! ## A long block without a change -/

/-- `k` cuts divide `M` consecutive indices into at most `k + 1` blocks, so that one of them has at least `M / (k + 1)` elements. -/
theorem long_block (D : Finset ℕ) (k : ℕ) : ∀ M : ℕ, (D.filter fun d => d + 1 < M).card ≤ k →
    ∃ a L, a + L ≤ M ∧ M ≤ (k + 1) * L ∧ ∀ m, a ≤ m → m + 1 < a + L → m ∉ D := by
  induction k with
  | zero =>
    intro M h
    refine ⟨0, M, by omega, by omega, fun m _ hm hD => ?_⟩
    have := Finset.card_eq_zero.1 (Nat.le_zero.1 h)
    exact Finset.notMem_empty m (this ▸ Finset.mem_filter.2 ⟨hD, by omega⟩)
  | succ k ih =>
    intro M h
    rcases (D.filter fun d => d + 1 < M).eq_empty_or_nonempty with h0 | hne
    · refine ⟨0, M, by omega, by nlinarith, fun m _ hm hD => ?_⟩
      exact Finset.notMem_empty m (h0 ▸ Finset.mem_filter.2 ⟨hD, by omega⟩)
    · obtain ⟨d, hd⟩ : ∃ d, d = (D.filter fun d => d + 1 < M).max' hne := ⟨_, rfl⟩
      have hdm := hd ▸ Finset.max'_mem _ hne
      have hmax : ∀ m ∈ D, m + 1 < M → m ≤ d := fun m hm h1 =>
        hd ▸ Finset.le_max' _ m (Finset.mem_filter.2 ⟨hm, h1⟩)
      obtain ⟨hdD, hdM⟩ := Finset.mem_filter.1 hdm
      have hcard : (D.filter fun e => e + 1 < d + 1).card ≤ k := by
        have h1 : (D.filter fun e => e + 1 < d + 1) ⊆ (D.filter fun d => d + 1 < M).erase d := fun e he => by
          obtain ⟨h2, h3⟩ := Finset.mem_filter.1 he
          exact Finset.mem_erase.2 ⟨by omega, Finset.mem_filter.2 ⟨h2, by omega⟩⟩
        have := Finset.card_le_card h1
        rw [Finset.card_erase_of_mem hdm] at this
        omega
      obtain ⟨a, L, h1, h2, h3⟩ := ih (d + 1) hcard
      rcases le_total L (M - (d + 1)) with h4 | h4
      · refine ⟨d + 1, M - (d + 1), by omega, ?_, fun m hm hm' hD => ?_⟩
        · have : (k + 1) * L ≤ (k + 1) * (M - (d + 1)) := Nat.mul_le_mul_left _ h4
          have e : (k + 1 + 1) * (M - (d + 1)) = (k + 1) * (M - (d + 1)) + (M - (d + 1)) := by ring
          omega
        · have := hmax m hD (by omega); omega
      · refine ⟨a, L, by omega, ?_, h3⟩
        have e : (k + 1 + 1) * L = (k + 1) * L + L := by ring
        omega

/-! ## Proposition `prop:grid` -/

/-- **Stabilisation of nested layers.**  Let `U 0 ⊇ U 1 ⊇ …` be open sets, and let `n` connected sets of diameter at most `h` cover the
boundaries of `U m`, `m < M`.  Then there are `L ≥ M / (2 n + 1)` consecutive indices such that each point of one of these boundaries has
distance at most `h` from a point of each other one. -/
theorem grid_stabilisation {X : Type*} [PseudoMetricSpace X] {ι : Type*} [Fintype ι] {U : ℕ → Set X} {Q : ι → Set X}
    {M : ℕ} {h : ℝ} (hU : ∀ m, IsOpen (U m)) (hanti : Antitone U) (hQ : ∀ i, IsPreconnected (Q i))
    (hb : ∀ i, Bornology.IsBounded (Q i)) (hd : ∀ i, Metric.diam (Q i) ≤ h)
    (hcov : ∀ m < M, frontier (U m) ⊆ ⋃ i, Q i) :
    ∃ a L, a + L ≤ M ∧ M ≤ (2 * Fintype.card ι + 1) * L ∧ ∀ m ∈ Ico a (a + L), ∀ m' ∈ Ico a (a + L),
      ∀ x ∈ frontier (U m), ∃ y ∈ frontier (U m'), dist x y ≤ h := by
  classical
  have hc := fun i => changes_frontier (hQ i) hU hanti
  set D : Finset ℕ := Finset.univ.biUnion fun i => (hc i).1.toFinset with hD
  have hcard : D.card ≤ 2 * Fintype.card ι := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans (by simp [mul_comm])
    rw [← ncard_eq_toFinset_card _ (hc i).1]; exact (hc i).2
  obtain ⟨a, L, h1, h2, h3⟩ := long_block D _ M ((Finset.card_filter_le _ _).trans hcard)
  refine ⟨a, L, h1, h2, ?_⟩
  -- the statements are constant on the block
  have hconst : ∀ i, ∀ k, a + k < a + L → ((Q i ∩ frontier (U a)).Nonempty ↔ (Q i ∩ frontier (U (a + k))).Nonempty) := by
    intro i k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ?_
      by_contra hcon
      refine h3 (a + k) (by omega) hk ?_
      rw [hD, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, (hc i).1.mem_toFinset.2 hcon⟩
  intro m hm m' hm' x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov m (by have := hm.2; omega) hx)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm.1
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hm'.1
  obtain ⟨y, hy, hy'⟩ := (hconst i k' hm'.2).1 ((hconst i k hm.2).2 ⟨x, hi, hx⟩)
  exact ⟨y, hy', (Metric.dist_le_diam_of_mem (hb i) hi hy).trans (hd i)⟩

/-- The same statement with the Hausdorff distance (with values in `[0, ∞]`, so that nothing has to be assumed about empty or unbounded
boundaries: on the block either all of them are empty or none is). -/
theorem grid_stabilisation_hausdorff {X : Type*} [PseudoMetricSpace X] {ι : Type*} [Fintype ι] {U : ℕ → Set X} {Q : ι → Set X}
    {M : ℕ} {h : ℝ} (hU : ∀ m, IsOpen (U m)) (hanti : Antitone U) (hQ : ∀ i, IsPreconnected (Q i))
    (hb : ∀ i, Bornology.IsBounded (Q i)) (hd : ∀ i, Metric.diam (Q i) ≤ h)
    (hcov : ∀ m < M, frontier (U m) ⊆ ⋃ i, Q i) :
    ∃ a L, a + L ≤ M ∧ M ≤ (2 * Fintype.card ι + 1) * L ∧ ∀ m ∈ Ico a (a + L), ∀ m' ∈ Ico a (a + L),
      Metric.hausdorffEDist (frontier (U m)) (frontier (U m')) ≤ ENNReal.ofReal h := by
  obtain ⟨a, L, h1, h2, h3⟩ := grid_stabilisation hU hanti hQ hb hd hcov
  refine ⟨a, L, h1, h2, fun m hm m' hm' => Metric.hausdorffEDist_le_of_mem_edist ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := h3 m hm m' hm' x hx
    exact ⟨y, hy, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := h3 m' hm' m hm x hx
    exact ⟨y, hy, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy⟩

/-! ## Corollary `cor:packet` (1): layers in a disc -/

/-- The square number `(i, j)` of the grid that divides the square of side `N s` with lower left corner `z₀` into `N²` squares of side `s`. -/
def cell (z₀ : ℂ) (s : ℝ) (i j : ℕ) : Set ℂ :=
  {z | z.re ∈ Icc (z₀.re + i * s) (z₀.re + (i + 1) * s) ∧ z.im ∈ Icc (z₀.im + j * s) (z₀.im + (j + 1) * s)}

theorem cell_preconnected (z₀ : ℂ) (s : ℝ) (i j : ℕ) : IsPreconnected (cell z₀ s i j) := by
  have h1 := (convex_Icc (𝕜 := ℝ) (z₀.re + i * s) (z₀.re + (i + 1) * s)).linear_preimage Complex.reLm
  have h2 := (convex_Icc (𝕜 := ℝ) (z₀.im + j * s) (z₀.im + (j + 1) * s)).linear_preimage Complex.imLm
  exact (h1.inter h2).isPreconnected

theorem cell_dist {z₀ : ℂ} {s : ℝ} {i j : ℕ} {z w : ℂ} (hz : z ∈ cell z₀ s i j) (hw : w ∈ cell z₀ s i j) :
    dist z w ≤ √2 * s := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hw
  rw [dist_eq_norm]
  refine (Complex.norm_le_sqrt_two_mul_max _).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (Real.sqrt_nonneg 2))
  · rw [Complex.sub_re]; exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [Complex.sub_im]; exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A number in `[a, a + N s]` is in one of `N` intervals of length `s`. -/
theorem exists_cell {a s x : ℝ} {N : ℕ} (hs : 0 < s) (hN : 0 < N) (h0 : a ≤ x) (h1 : x ≤ a + N * s) :
    ∃ i : Fin N, x ∈ Icc (a + (i : ℕ) * s) (a + ((i : ℕ) + 1) * s) := by
  have hq : 0 ≤ (x - a) / s := div_nonneg (by linarith) hs.le
  rcases lt_or_ge ⌊(x - a) / s⌋₊ N with h | h
  · refine ⟨⟨_, h⟩, ?_, ?_⟩
    · have := (le_div_iff₀ hs).1 (Nat.floor_le hq); dsimp only; linarith
    · have := (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one ((x - a) / s)); dsimp only; linarith
  · have h2 : (N : ℝ) ≤ (x - a) / s := (Nat.cast_le.2 h).trans (Nat.floor_le hq)
    have h3 := (le_div_iff₀ hs).1 h2
    have e : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
    refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩ <;> dsimp only <;> rw [e] <;> nlinarith

/-- **Layers in a disc, with a grid of `N²` squares.**  If the nested open sets `U m`, `m < M`, are in a disc of radius `r`, then there are at
least `M / (2 N² + 1)` consecutive ones whose boundaries have pairwise Hausdorff distance at most `√2 · 2r / N`. -/
theorem disc_grid {U : ℕ → Set ℂ} {M N : ℕ} {c : ℂ} {r : ℝ} (hr : 0 < r) (hN : 0 < N) (hU : ∀ m, IsOpen (U m)) (hanti : Antitone U)
    (hdisc : ∀ m < M, U m ⊆ Metric.closedBall c r) :
    ∃ a L, a + L ≤ M ∧ M ≤ (2 * N ^ 2 + 1) * L ∧ ∀ m ∈ Ico a (a + L), ∀ m' ∈ Ico a (a + L),
      Metric.hausdorffEDist (frontier (U m)) (frontier (U m')) ≤ ENNReal.ofReal (√2 * (2 * r / N)) := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
  have hs : 0 < 2 * r / N := by positivity
  have hNs : (N:ℝ) * (2 * r / N) = 2 * r := by field_simp
  have hbd : ∀ i j, Bornology.IsBounded (cell (c - ⟨r, r⟩) (2 * r / N) i j) := fun i j =>
    Metric.isBounded_iff.2 ⟨_, fun _ hx _ hy => cell_dist hx hy⟩
  have key := grid_stabilisation_hausdorff (ι := Fin N × Fin N) (U := U) (M := M) (h := √2 * (2 * r / N))
    (Q := fun p => cell (c - ⟨r, r⟩) (2 * r / N) p.1 p.2) hU hanti (fun p => cell_preconnected _ _ _ _)
    (fun p => hbd _ _) (fun p => Metric.diam_le_of_forall_dist_le (by positivity) fun _ hx _ hy => cell_dist hx hy) ?_
  · simpa [sq] using key
  · intro m hm z hz
    have h1 : z ∈ Metric.closedBall c r :=
      closure_minimal (hdisc m hm) Metric.isClosed_closedBall (frontier_subset_closure hz)
    rw [mem_closedBall_iff_norm] at h1
    have h2 := abs_le.1 ((Complex.abs_re_le_norm _).trans h1)
    have h3 := abs_le.1 ((Complex.abs_im_le_norm _).trans h1)
    rw [Complex.sub_re] at h2; rw [Complex.sub_im] at h3
    obtain ⟨i, hi⟩ := exists_cell (a := (c - ⟨r, r⟩ : ℂ).re) (x := z.re) hs hN (by rw [Complex.sub_re]; dsimp only; linarith)
      (by rw [Complex.sub_re, hNs]; dsimp only; linarith)
    obtain ⟨j, hj⟩ := exists_cell (a := (c - ⟨r, r⟩ : ℂ).im) (x := z.im) hs hN (by rw [Complex.sub_im]; dsimp only; linarith)
      (by rw [Complex.sub_im, hNs]; dsimp only; linarith)
    exact mem_iUnion.2 ⟨(i, j), hi, hj⟩

/-- **Many turns have one shape** (Corollary `cor:packet`(1), with `c₀ = 1/19`).  Let the nested open sets `U m`, `m < M`, be in a disc of
radius `r`, and `δ = M ^ (-1/4)`.  Then at least `√M / 19` consecutive ones have boundaries with pairwise Hausdorff distance at most
`√2 δ r`. -/
theorem disc_packet {U : ℕ → Set ℂ} {M : ℕ} {c : ℂ} {r : ℝ} (hr : 0 < r) (hM : 0 < M) (hU : ∀ m, IsOpen (U m)) (hanti : Antitone U)
    (hdisc : ∀ m < M, U m ⊆ Metric.closedBall c r) :
    ∃ a L : ℕ, a + L ≤ M ∧ (M:ℝ) ^ (1 / 2 : ℝ) / 19 ≤ L ∧ ∀ m ∈ Ico a (a + L), ∀ m' ∈ Ico a (a + L),
      Metric.hausdorffEDist (frontier (U m)) (frontier (U m')) ≤ ENNReal.ofReal (√2 * (M:ℝ) ^ (-(1 / 4) : ℝ) * r) := by
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0:ℝ) < M := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = (M:ℝ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := hx ▸ Real.one_le_rpow hM1 (by norm_num)
  have hx2 : (M:ℝ) ^ (1 / 2 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
  have hx4 : (M:ℝ) = x ^ 4 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
  have hxi : (M:ℝ) ^ (-(1 / 4) : ℝ) = x⁻¹ := by rw [hx, Real.rpow_neg hM0.le]
  have hx0 : 0 < x := by linarith
  have hN : 0 < ⌈2 * x⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hNl : 2 * x ≤ ⌈2 * x⌉₊ := Nat.le_ceil _
  have hNu : (⌈2 * x⌉₊ : ℝ) ≤ 3 * x := by have := Nat.ceil_lt_add_one (show 0 ≤ 2 * x by linarith); linarith
  obtain ⟨a, L, h1, h2, h3⟩ := disc_grid hr hN hU hanti hdisc
  refine ⟨a, L, h1, ?_, fun m hm m' hm' => (h3 m hm m' hm').trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have h4 : (M:ℝ) ≤ (2 * (⌈2 * x⌉₊ : ℝ) ^ 2 + 1) * L := by exact_mod_cast h2
    have h5 : 2 * (⌈2 * x⌉₊ : ℝ) ^ 2 + 1 ≤ 19 * x ^ 2 := by nlinarith
    have h6 : x ^ 2 * x ^ 2 ≤ x ^ 2 * (19 * L) := by
      calc x ^ 2 * x ^ 2 = M := by rw [hx4]; ring
        _ ≤ _ := h4
        _ ≤ 19 * x ^ 2 * L := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg L)
        _ = _ := by ring
    have h7 := le_of_mul_le_mul_left h6 (by positivity)
    rw [hx2, div_le_iff₀ (by norm_num)]; linarith
  · rw [hxi, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
    rw [div_le_iff₀ (by linarith)]
    calc 2 * r = x⁻¹ * r * (2 * x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hNl (by positivity)

/-! ## Corollary `cor:packet` (2): gaps on the chord -/

/-- Pairwise disjoint open intervals `(a i, b i)`, any two of whose ends differ by at most `D`, have total length at most `D`. -/
theorem sum_lengths {ι : Type*} {a b : ι → ℝ} {D : ℝ} (hD : 0 ≤ D) (s : Finset ι) (hab : ∀ i ∈ s, a i < b i)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (hspan : ∀ i ∈ s, ∀ j ∈ s, b i - a j ≤ D) : ∑ i ∈ s, (b i - a i) ≤ D := by
  classical
  -- the total length is at most the distance of the extreme ends
  have key : ∀ n, ∀ t : Finset ι, t.card = n → t ⊆ s → t.Nonempty → ∃ i ∈ t, ∃ j ∈ t, ∑ k ∈ t, (b k - a k) ≤ b i - a j ∧
      ∀ k ∈ t, a k ≤ a i := by
    intro n
    induction n with
    | zero => intro t h0 _ hne; exact absurd h0 hne.card_pos.ne'
    | succ n ih =>
      intro t ht hts hne
      obtain ⟨i, hi, himax⟩ := t.exists_max_image a hne
      rcases (t.erase i).eq_empty_or_nonempty with h0 | h0
      · refine ⟨i, hi, i, hi, ?_, himax⟩
        rw [← Finset.add_sum_erase t _ hi, h0, Finset.sum_empty, add_zero]
      · obtain ⟨k, hk, j, hj, h1, -⟩ := ih (t.erase i) (by rw [Finset.card_erase_of_mem hi, ht]; rfl)
          ((Finset.erase_subset _ _).trans hts) h0
        refine ⟨i, hi, j, Finset.mem_of_mem_erase hj, ?_, himax⟩
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        have hkt := Finset.mem_of_mem_erase hk
        have h2 : b k ≤ a i := by
          by_contra hcon
          push Not at hcon
          obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min hcon (hab i (hts hi)))
          exact disjoint_left.1 (hdis k (hts hkt) i (hts hi) hki)
            ⟨(himax k hkt).trans_lt hx1, hx2.trans_le (min_le_left _ _)⟩ ⟨hx1, hx2.trans_le (min_le_right _ _)⟩
        rw [← Finset.add_sum_erase t _ hi]; linarith
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using hD
  · obtain ⟨i, hi, j, hj, h, -⟩ := key _ s rfl subset_rfl hne
    exact h.trans (hspan i hi j hj)

/-- **Chord gaps, on the line.**  Pairwise disjoint open intervals of length at least `d > 0` in `[0, ℓ]`: there are at most `ℓ / d`. -/
theorem chord_gaps {ι : Type*} {a b : ι → ℝ} {ℓ d : ℝ} (hd : 0 < d) (hℓ : 0 ≤ ℓ) (s : Finset ι) (hab : ∀ i ∈ s, a i + d ≤ b i)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, b i ≤ ℓ) : (s.card : ℝ) ≤ ℓ / d := by
  have h2 := sum_lengths hℓ s (fun i hi => by linarith [hab i hi]) hdis fun i hi j hj => by linarith [h0 j hj, h1 i hi]
  have h3 := Finset.card_nsmul_le_sum s (fun i => b i - a i) d fun i hi => by linarith [hab i hi]
  rw [nsmul_eq_mul] at h3
  rw [le_div_iff₀ hd]; linarith

/-! ## The layers of a winding function, and the gaps in their boundaries -/

/-- A segment `[u, v]` of the chord `[p, q]`, of length at least `d`, is contained in `F` (up to its ends). -/
def LongGap (F : Set ℂ) (p q : ℂ) (d : ℝ) : Prop :=
  ∃ u ∈ segment ℝ p q, ∃ v ∈ segment ℝ p q, d ≤ dist u v ∧ openSegment ℝ u v ⊆ F

theorem LongGap.params {F : Set ℂ} {p q : ℂ} {d : ℝ} (hF : IsClosed F) (hd : 0 < d) (h : LongGap F p q d) :
    ∃ x y : ℝ, x < y ∧ 0 ≤ x ∧ y ≤ 1 ∧ d ≤ (y - x) * ‖q - p‖ ∧ ∀ t ∈ Icc x y, p + t • (q - p) ∈ F := by
  obtain ⟨u, hu, v, hv, hduv, hs⟩ := h
  have hs' : segment ℝ u v ⊆ F := closure_openSegment (𝕜 := ℝ) u v ▸ closure_minimal hs hF
  rw [segment_eq_image'] at hu hv
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  dsimp only at hduv hs'
  have main : ∀ x y : ℝ, x ≤ y → 0 ≤ x → y ≤ 1 → d ≤ dist (p + x • (q - p)) (p + y • (q - p)) →
      segment ℝ (p + x • (q - p)) (p + y • (q - p)) ⊆ F →
      ∃ x y : ℝ, x < y ∧ 0 ≤ x ∧ y ≤ 1 ∧ d ≤ (y - x) * ‖q - p‖ ∧ ∀ t ∈ Icc x y, p + t • (q - p) ∈ F := by
    intro x y hxy h0 h1 h2 h3
    have e : dist (p + x • (q - p)) (p + y • (q - p)) = (y - x) * ‖q - p‖ := by
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [e] at h2
    have hlt : x < y := by
      rcases hxy.eq_or_lt with rfl | h
      · rw [sub_self, zero_mul] at h2; linarith
      · exact h
    refine ⟨x, y, hlt, h0, h1, h2, fun t ht => h3 ?_⟩
    rw [segment_eq_image']
    refine ⟨(t - x) / (y - x), ⟨div_nonneg (by linarith [ht.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [ht.2])⟩, ?_⟩
    have e1 : p + y • (q - p) - (p + x • (q - p)) = (y - x) • (q - p) := by rw [sub_smul]; ring
    dsimp only
    rw [e1, smul_smul, div_mul_cancel₀ _ (by linarith), add_assoc, ← add_smul, add_sub_cancel]
  rcases le_total x y with h | h
  · exact main x y h hx.1 hy.2 hduv hs'
  · exact main y x h hy.1 hx.2 (by rwa [dist_comm]) (by rwa [segment_symm])

/-- **Few layers have a long gap.**  Closed sets `F m`, `m ∈ s`, in a disc of radius `r`, such that every point of the chord `[p, q]` outside a
finite set is in at most one of them: at most `2 r / d` of them contain a segment of the chord of length `d`. -/
theorem long_gaps_card {F : ℕ → Set ℂ} {p q c : ℂ} {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (s : Finset ℕ) {α : Set ℂ}
    (hF : ∀ m ∈ s, IsClosed (F m)) (hdisc : ∀ m ∈ s, F m ⊆ Metric.closedBall c r) (hfin : (α ∩ segment ℝ p q).Finite)
    (hone : ∀ z ∈ segment ℝ p q, z ∉ α → ∀ m ∈ s, ∀ m' ∈ s, z ∈ F m → z ∈ F m' → m = m')
    (hlong : ∀ m ∈ s, LongGap (F m) p q d) : (s.card : ℝ) ≤ 2 * r / d := by
  classical
  have hex : ∀ m : ℕ, ∃ x y : ℝ, m ∈ s → x < y ∧ 0 ≤ x ∧ y ≤ 1 ∧ d ≤ (y - x) * ‖q - p‖ ∧ ∀ t ∈ Icc x y, p + t • (q - p) ∈ F m := by
    intro m
    by_cases hm : m ∈ s
    · obtain ⟨x, y, h⟩ := (hlong m hm).params (hF m hm) hd
      exact ⟨x, y, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hm⟩
  choose x y hxy using hex
  rcases s.eq_empty_or_nonempty with rfl | ⟨m₁, hm₁⟩
  · simp; positivity
  have hℓ : 0 < ‖q - p‖ := by
    obtain ⟨h1, -, -, h2, -⟩ := hxy m₁ hm₁
    by_contra hcon
    have : ‖q - p‖ = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg _)
    rw [this, mul_zero] at h2; linarith
  have hinj : Function.Injective fun t : ℝ => p + t • (q - p) := fun t t' h => by
    have h1 : (t - t') • (q - p) = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel h
    rcases smul_eq_zero.1 h1 with h2 | h2
    · linarith
    · rw [h2, norm_zero] at hℓ; exact absurd hℓ (lt_irrefl _)
  have h1 := sum_lengths (a := fun m => x m * ‖q - p‖) (b := fun m => y m * ‖q - p‖) (D := 2 * r) (by linarith) s
    (fun m hm => mul_lt_mul_of_pos_right (hxy m hm).1 hℓ) ?_ ?_
  · have h2 := Finset.card_nsmul_le_sum s (fun m => y m * ‖q - p‖ - x m * ‖q - p‖) d fun m hm => by
      rw [← sub_mul]; exact (hxy m hm).2.2.2.1
    rw [nsmul_eq_mul] at h2
    rw [le_div_iff₀ hd]; linarith
  · intro m hm m' hm' hne
    rw [disjoint_left]
    rintro t ⟨a1, a2⟩ ⟨b1, b2⟩
    have hlt : max (x m) (x m') < min (y m) (y m') := by
      have a3 := (lt_div_iff₀ hℓ).2 a1; have a4 := (div_lt_iff₀ hℓ).2 a2
      have b3 := (lt_div_iff₀ hℓ).2 b1; have b4 := (div_lt_iff₀ hℓ).2 b2
      exact (max_lt a3 b3).trans (lt_min a4 b4)
    refine ((Ioo_infinite hlt).image hinj.injOn) (hfin.subset ?_)
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    obtain ⟨c1, c2⟩ := max_lt_iff.1 ht1
    obtain ⟨c3, c4⟩ := lt_min_iff.1 ht2
    have hseg : p + t • (q - p) ∈ segment ℝ p q := by
      rw [segment_eq_image']
      exact ⟨t, ⟨(hxy m hm).2.1.trans c1.le, c3.le.trans (hxy m hm).2.2.1⟩, rfl⟩
    refine ⟨?_, hseg⟩
    by_contra hα
    exact hne (hone _ hseg hα m hm m' hm' ((hxy m hm).2.2.2.2 t ⟨c1.le, c3.le⟩) ((hxy m' hm').2.2.2.2 t ⟨c2.le, c4.le⟩))
  · intro m hm m' hm'
    have h2 := hdisc m hm ((hxy m hm).2.2.2.2 (y m) ⟨(hxy m hm).1.le, le_rfl⟩)
    have h3 := hdisc m' hm' ((hxy m' hm').2.2.2.2 (x m') ⟨le_rfl, (hxy m' hm').1.le⟩)
    have h4 := (dist_triangle_right _ _ c).trans (add_le_add h2 h3)
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs] at h4
    calc y m * ‖q - p‖ - x m' * ‖q - p‖ = (y m - x m') * ‖q - p‖ := by ring
      _ ≤ |y m - x m'| * ‖q - p‖ := mul_le_mul_of_nonneg_right (le_abs_self _) hℓ.le
      _ ≤ 2 * r := by linarith

/-- The layer `{W ≥ m}` of an integer-valued function `W` that is defined off the curve `T`, as an open set: a point of `T` belongs to it if
`W ≥ m` on both sides. -/
noncomputable def layer (T : Set ℂ) (W : ℂ → ℤ) (m : ℤ) : Set ℂ := interior (closure {z | z ∉ T ∧ m ≤ W z})

theorem isOpen_layer (T : Set ℂ) (W : ℂ → ℤ) (m : ℤ) : IsOpen (layer T W m) := isOpen_interior

theorem layer_antitone (T : Set ℂ) (W : ℂ → ℤ) : Antitone (layer T W) := fun _ _ h =>
  interior_mono (closure_mono fun _ hz => ⟨hz.1, h.trans hz.2⟩)

/-- If `W` takes at most the two values `k` and `k + 1` near `z`, then `z` is in the boundary of at most one layer, the one with `m = k + 1`. -/
theorem frontier_layer_unique {T : Set ℂ} {W : ℂ → ℤ} (hT : Dense Tᶜ) {z : ℂ} {k m : ℤ}
    (hW : ∀ᶠ w in 𝓝 z, w ∉ T → W w = k ∨ W w = k + 1) (hz : z ∈ frontier (layer T W m)) : m = k + 1 := by
  obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 hW
  rw [(isOpen_layer T W m).frontier_eq] at hz
  rcases lt_trichotomy m (k + 1) with h | h | h
  · exfalso
    refine hz.2 (mem_interior.2 ⟨N, fun w hw => ?_, hNo, hzN⟩)
    have h1 : N ∩ Tᶜ ⊆ {z | z ∉ T ∧ m ≤ W z} := fun w hw => ⟨hw.2, by rcases hN w hw.1 hw.2 with h | h <;> omega⟩
    exact closure_mono h1 (hT.open_subset_closure_inter hNo hw)
  · exact h
  · exfalso
    have h1 : z ∈ closure {z | z ∉ T ∧ m ≤ W z} := closure_minimal interior_subset isClosed_closure hz.1
    obtain ⟨w, hw, hw1, hw2⟩ := mem_closure_iff.1 h1 N hNo hzN
    rcases hN w hw hw1 with h | h <;> omega

/-- Why the closure is needed in the definition of `layer`: the set `{W ≥ m}` off the curve `T` has every point `z` of `T` in its boundary near which `W ≥ m`
on both sides. -/
theorem frontier_naive_layer {T : Set ℂ} {W : ℂ → ℤ} (hT : Dense Tᶜ) {z : ℂ} {m : ℤ} (hz : z ∈ T)
    (hW : ∀ᶠ w in 𝓝 z, w ∉ T → m ≤ W w) : z ∈ frontier {w | w ∉ T ∧ m ≤ W w} := by
  obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 hW
  have h1 : N ∩ Tᶜ ⊆ {w | w ∉ T ∧ m ≤ W w} := fun w hw => ⟨hw.2, hN w hw.1 hw.2⟩
  exact ⟨closure_mono h1 (hT.open_subset_closure_inter hNo hzN), fun h => (interior_subset h).1 hz⟩

/-- If `W` is locally constant off the closed set `T`, the boundaries of the layers are contained in `T`. -/
theorem frontier_layer_subset {T : Set ℂ} {W : ℂ → ℤ} (hT : IsClosed T) (hW : ∀ z ∉ T, ∀ᶠ w in 𝓝 z, W w = W z) (m : ℤ) :
    frontier (layer T W m) ⊆ T := by
  intro z hz
  by_contra hzT
  obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 ((hW z hzT).and (hT.isOpen_compl.mem_nhds hzT))
  rw [(isOpen_layer T W m).frontier_eq] at hz
  rcases le_or_gt m (W z) with h | h
  · exact hz.2 (mem_interior.2 ⟨N, fun w hw => subset_closure ⟨(hN w hw).2, by rw [(hN w hw).1]; exact h⟩, hNo, hzN⟩)
  · have h1 : z ∈ closure {z | z ∉ T ∧ m ≤ W z} := closure_minimal interior_subset isClosed_closure hz.1
    obtain ⟨w, hw, hw1, hw2⟩ := mem_closure_iff.1 h1 N hNo hzN
    rw [(hN w hw).1] at hw2; omega

/-- **The packet and its gaps** (Corollary `cor:packet`(1),(2)).  `α` is a set that meets the chord `[p, q]` in finitely many points, `W` is
an integer-valued function off `α ∪ [p, q]` that takes at most two consecutive values near each point of the chord outside `α` (for the
winding function of an arc `α`, closed by its chord, the values on the two sides differ by one).  Suppose that `M` consecutive layers `{W ≥ m}` are in a
disc of radius `r`, and let `δ = M ^ (-1/4)`.  Then for at least `√M / 19` consecutive ones the boundaries have pairwise Hausdorff distance at
most `√2 δ r`, and at most `2 / δ` of the `M` layers have a segment of the chord of length `δ r` or more in the boundary. -/
theorem packet_short_gaps {α : Set ℂ} {p q c : ℂ} {W : ℂ → ℤ} {m₀ : ℤ} {M : ℕ} {r : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hT : Dense (α ∪ segment ℝ p q)ᶜ) (hfin : (α ∩ segment ℝ p q).Finite)
    (hW : ∀ z ∈ segment ℝ p q, z ∉ α → ∃ k : ℤ, ∀ᶠ w in 𝓝 z, w ∉ α ∪ segment ℝ p q → W w = k ∨ W w = k + 1)
    (hdisc : ∀ m < M, layer (α ∪ segment ℝ p q) W (m₀ + m) ⊆ Metric.closedBall c r) :
    (∃ a L : ℕ, a + L ≤ M ∧ (M:ℝ) ^ (1 / 2 : ℝ) / 19 ≤ L ∧ ∀ m ∈ Ico a (a + L), ∀ m' ∈ Ico a (a + L),
      Metric.hausdorffEDist (frontier (layer (α ∪ segment ℝ p q) W (m₀ + m))) (frontier (layer (α ∪ segment ℝ p q) W (m₀ + m')))
        ≤ ENNReal.ofReal (√2 * (M:ℝ) ^ (-(1 / 4) : ℝ) * r)) ∧
    ({m : ℕ | m < M ∧ LongGap (frontier (layer (α ∪ segment ℝ p q) W (m₀ + m))) p q ((M:ℝ) ^ (-(1 / 4) : ℝ) * r)}.ncard : ℝ)
      ≤ 2 * (M:ℝ) ^ (1 / 4 : ℝ) := by
  classical
  refine ⟨disc_packet (U := fun m : ℕ => layer (α ∪ segment ℝ p q) W (m₀ + m)) hr hM (fun m => isOpen_layer _ _ _)
    (fun m n h => layer_antitone _ _ (by simpa using h)) hdisc, ?_⟩
  have hM0 : (0:ℝ) < M := Nat.cast_pos.2 hM
  have hδ : 0 < (M:ℝ) ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos hM0 _
  set B : Set ℕ := {m : ℕ | m < M ∧ LongGap (frontier (layer (α ∪ segment ℝ p q) W (m₀ + m))) p q ((M:ℝ) ^ (-(1 / 4) : ℝ) * r)}
  have hB : B.Finite := (finite_lt_nat M).subset fun m hm => hm.1
  rw [ncard_eq_toFinset_card B hB]
  refine (long_gaps_card (F := fun m : ℕ => frontier (layer (α ∪ segment ℝ p q) W (m₀ + m))) (c := c) hr.le (mul_pos hδ hr) hB.toFinset
    (fun m _ => isClosed_frontier) (fun m hm => ?_) hfin ?_ fun m hm => ((hB.mem_toFinset.1 hm).2)).trans_eq ?_
  · exact frontier_subset_closure.trans (closure_minimal (hdisc m (hB.mem_toFinset.1 hm).1) Metric.isClosed_closedBall)
  · intro z hz hα m _ m' _ h1 h2
    obtain ⟨k, hk⟩ := hW z hz hα
    have e1 := frontier_layer_unique hT hk h1
    have e2 := frontier_layer_unique hT hk h2
    omega
  · rw [Real.rpow_neg hM0.le]
    have := Real.rpow_pos_of_pos hM0 (1 / 4)
    field_simp

end InscribedSquare.Packets

module

public import NonLiouville
public import TrimmingTheorem
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fast monotone arms have finite length

The last step of the dichotomy for monotone arms: if `r (Y + N)² < 0.9 r (Y)²` for all large `Y`, the arm has finite length.
So a set that contains a monotone arm of infinite length inscribes a square (`inscribes_of_infinite_arm`).

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace InscribedSquare

open Spiral

/-- Length of a bounded piece of a monotone arm. -/
theorem arm_piece {c : Plane} {r : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hr : AntitoneOn r (Icc a b)) (hpos : ∀ u ∈ Icc a b, 0 < r u) :
    μH[1] ((fun u => c + polar (r u) u) '' Icc a b) ≤ ENNReal.ofReal (r a * (b - a + 1)) := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ → Plane, p = fun u => c + polar (r u) u := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, S = fun u => r a * u - r u := ⟨_, rfl⟩
  have ha := hpos a ⟨le_rfl, hab⟩
  have key : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → dist (p u) (p v) ≤ S v - S u := by
    intro u hu v hv huv
    have h1 := hr hu hv huv
    have h2 := hr ⟨le_rfl, hab⟩ hv hv.1
    have h3 := hpos v hv
    have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 huv)
    have aux : ∀ x y : ℝ, |x| ≤ 1 → |x - y| ≤ v - u → |r u * x - r v * y| ≤ r a * (v - u) + (r u - r v) := by
      intro x y hx hxy
      have e : r u * x - r v * y = (r u - r v) * x + r v * (x - y) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 h1), abs_of_pos h3]
      nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hxy h3.le]
    have b1 : |cos u - cos v| ≤ v - u := by
      have := Real.abs_cos_sub_cos_le u v
      rwa [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.2 huv)] at this
    have b2 : |sin u - sin v| ≤ v - u := by
      have := Real.abs_sin_sub_sin_le u v
      rwa [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.2 huv)] at this
    rw [hp, hS, dist_add_left]
    refine max_le ?_ ?_
    · rw [Real.dist_eq]; refine (aux _ _ (abs_cos_le_one u) b1).trans (le_of_eq (by dsimp only; ring))
    · rw [Real.dist_eq]; refine (aux _ _ (abs_sin_le_one u) b2).trans (le_of_eq (by dsimp only; ring))
  have key' : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist (p u) (p v) ≤ |S u - S v| := by
    intro u hu v hv
    rcases le_total u v with h | h
    · exact (key u hu v hv h).trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · rw [dist_comm]; exact (key v hv u hu h).trans (le_abs_self _)
  have hinv : ∀ x ∈ S '' Icc a b, Function.invFunOn S (Icc a b) x ∈ Icc a b ∧ S (Function.invFunOn S (Icc a b) x) = x := by
    intro x hx
    exact ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩
  have hL : LipschitzOnWith 1 (fun x => p (Function.invFunOn S (Icc a b) x)) (S '' Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    obtain ⟨h1, e1⟩ := hinv x hx
    obtain ⟨h2, e2⟩ := hinv y hy
    have := key' _ h1 _ h2
    rw [e1, e2] at this
    rw [Real.dist_eq]; simpa using this
  have himg : p '' Icc a b ⊆ (fun x => p (Function.invFunOn S (Icc a b) x)) '' (S '' Icc a b) := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨h1, e1⟩ := hinv (S u) ⟨u, hu, rfl⟩
    refine ⟨S u, ⟨u, hu, rfl⟩, ?_⟩
    have := key' _ h1 u hu
    rw [e1, sub_self, abs_zero] at this
    exact dist_le_zero.1 this
  have hsub : S '' Icc a b ⊆ Icc (S a) (S b) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨by linarith [key a ⟨le_rfl, hab⟩ u hu hu.1, dist_nonneg (x := p a) (y := p u)],
      by linarith [key u hu b ⟨hab, le_rfl⟩ hu.2, dist_nonneg (x := p u) (y := p b)]⟩
  rw [← hp]
  refine (measure_mono himg).trans ((hL.hausdorffMeasure_image_le zero_le_one).trans ?_)
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul]
  refine (measure_mono hsub).trans ?_
  rw [hausdorffMeasure_real, Real.volume_Icc]
  refine ENNReal.ofReal_le_ofReal ?_
  have := hpos b ⟨hab, le_rfl⟩
  rw [hS]; dsimp only; nlinarith

/-- **Fast arms have finite length.** -/
theorem arm_finite_length {c : Plane} {r : ℝ → ℝ} {u₀ N U : ℝ} (hr : AntitoneOn r (Ici u₀)) (hpos : ∀ u ≥ u₀, 0 < r u)
    (hfast : ∀ Y ≥ U, r (Y + N) ^ 2 < 9/10 * r Y ^ 2) : μH[1] ((fun u => c + polar (r u) u) '' Ici u₀) < ⊤ := by
  obtain ⟨V, hV⟩ : ∃ V, V = max U u₀ := ⟨_, rfl⟩
  have hVU : U ≤ V := hV ▸ le_max_left _ _
  have hV0 : u₀ ≤ V := hV ▸ le_max_right _ _
  have hN : 0 < N := by
    by_contra h
    push Not at h
    have h1 := hfast (V - N) (by linarith)
    rw [sub_add_cancel] at h1
    have h2 := hr (show u₀ ≤ V from hV0) (show u₀ ≤ V - N by linarith) (show V ≤ V - N by linarith)
    have h3 := hpos (V - N) (by linarith)
    nlinarith
  have hstep : ∀ Y ≥ V, r (Y + N) ≤ 19/20 * r Y := fun Y hY => by
    have h1 := hfast Y (hVU.trans hY)
    have h3 := hpos Y (hV0.trans hY)
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith
  have hk : ∀ k : ℕ, r (V + k * N) ≤ (19/20) ^ k * r V := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hstep (V + k * N) (by nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      rw [show V + k * N + N = V + (k + 1 : ℕ) * N by push_cast; ring] at this
      rw [pow_succ]; nlinarith
  have hcov : (fun u => c + polar (r u) u) '' Ici u₀ ⊆ (fun u => c + polar (r u) u) '' Icc u₀ V ∪
      ⋃ k : ℕ, (fun u => c + polar (r u) u) '' Icc (V + k * N) (V + k * N + N) := by
    rintro _ ⟨u, hu, rfl⟩
    rcases le_total u V with h | h
    · exact Or.inl ⟨u, ⟨hu, h⟩, rfl⟩
    · refine Or.inr (mem_iUnion.2 ⟨⌊(u - V) / N⌋₊, u, ⟨?_, ?_⟩, rfl⟩)
      · have := Nat.floor_le (div_nonneg (sub_nonneg.2 h) hN.le)
        rw [le_div_iff₀ hN] at this; linarith
      · have := (Nat.lt_floor_add_one ((u - V) / N)).le
        rw [div_le_iff₀ hN] at this; linarith
  refine (measure_mono hcov).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · exact (arm_piece hV0 (hr.mono Icc_subset_Ici_self) fun u hu => hpos u hu.1).trans_lt ENNReal.ofReal_lt_top
  · refine (measure_iUnion_le _).trans_lt ?_
    have h2 : ∀ k : ℕ, μH[1] ((fun u => c + polar (r u) u) '' Icc (V + k * N) (V + k * N + N)) ≤
        ENNReal.ofReal ((19/20) ^ k * (r V * (N + 1))) := fun k => by
      have h0 : u₀ ≤ V + k * N := by nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      refine (arm_piece (by linarith) (hr.mono fun u hu => h0.trans hu.1) fun u hu => hpos u (h0.trans hu.1)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [add_sub_cancel_left, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hk k) (by linarith)
    refine (tsum_le_tsum h2).trans_lt ?_
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _).tsum_ofReal_lt_top

/-- **Monotone arms of infinite length.**  A set, in particular a Jordan curve, that contains a monotone arm `c + r(u) e^{iu}`, `u ≥ u₀`,
`r → 0`, of infinite length inscribes a square. -/
theorem inscribes_of_infinite_arm (hLS : LeraySchauder (1/10)) {S : Set Plane} {c : Plane} {r : ℝ → ℝ} {u₀ : ℝ}
    (hc : ContinuousOn r (Ici u₀)) (hr : AntitoneOn r (Ici u₀)) (hpos : ∀ u ≥ u₀, 0 < r u) (hlim : Tendsto r atTop (𝓝 0))
    (hinf : μH[1] ((fun u => c + polar (r u) u) '' Ici u₀) = ⊤) (hS : ∀ u ≥ u₀, c + polar (r u) u ∈ S) : InscribesSquare S := by
  refine inscribes_of_spiral hLS hc hr hpos hlim ?_ hS
  by_contra h
  push Not at h
  obtain ⟨N, U, h⟩ := h
  exact (arm_finite_length hr hpos h).ne hinf

end InscribedSquare

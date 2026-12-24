module

public import Packets
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Analysis.Complex.ReImTopology

/-!
# Layers of the curve and layers of its conformal approximations

The part of the section "From the approximations to the curve" of the paper that concerns the layers `U_m`, the interior of the closure of `{W ≥ m}`
(`Packets.layer`). `W` stands for the winding function of an arc `γ[s, t]` of the Jordan curve, closed by its chord, and `W'` for the one of the arc
`γ_ρ[s, t]` of its conformal approximation. The identity `W - W' = 1_S + W_q` of Theorem `thm:transfer`(1) is proved on paper only; there is no topological
winding number in Mathlib. Its consequence `W' ≤ W ≤ W' + 1` off a neighbourhood `N` of the chord is a hypothesis here.

* `layer_interlaced` (Theorems `thm:transfer`(1) and `thm:scalefree`(3)): `U'_m ∖ N ⊆ U_m ∖ N ⊆ U'_{m-1} ∖ N`. Neither curve has to be closed.
* `common_block` (Theorem `thm:scalefree`(3)): in a disc of radius `r`, among `M` consecutive indices `m ≥ 2` there are at least `θ² M / 31 - 1` consecutive
  ones for which all the sets `∂(U_m ∖ N)` and `∂(U'_m ∖ N)` have pairwise Hausdorff distance at most `θ r`. Outside `N` they are contained in the curves
  (`frontier_layer_diff_subset`), and they are not empty if `U'_m ⊄ N` (`frontier_layer_diff_nonempty`).
* `short_gaps` (Corollary `cor:ownlayers`(2), the claim on pieces): at most `|p - q| / d` layers have a piece of the chord `[p, q]` of length at least `d` in
  their boundary. Unlike `packet_short_gaps` this does not assume that the arc meets the chord in finitely many points. `chord_pieces_card`,
  `chord_segments_card` are the versions for finite sets of indices.
* `alternating_circles`, `half_disc_gap`: explicit examples that satisfy the hypotheses.

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Set Topology Filter

namespace InscribedSquare.Packets

/-! ## Interlaced layers -/

/-- **Comparison of layers off a closed set.**  `W'` is locally constant off `T'`.  If `m' ≤ W'` implies `m ≤ W` off `T ∪ T' ∪ N`, then outside
`N` the layer `{W' ≥ m'}` is contained in the layer `{W ≥ m}`. -/
theorem layer_diff_mono {T T' N : Set ℂ} (hd : Dense (T ∪ T')ᶜ) (hN : IsClosed N) {W W' : ℂ → ℤ}
    (hW' : ∀ z ∉ T', ∀ᶠ w in 𝓝 z, W' w = W' z) {m m' : ℤ} (hle : ∀ z, z ∉ T → z ∉ T' → z ∉ N → m' ≤ W' z → m ≤ W z) :
    layer T' W' m' \ N ⊆ layer T W m \ N := by
  rintro z ⟨hz, hzN⟩
  refine ⟨mem_interior.2 ⟨layer T' W' m' ∩ Nᶜ, fun w hw => ?_, (isOpen_layer _ _ _).inter hN.isOpen_compl, hz, hzN⟩, hzN⟩
  refine mem_closure_iff.2 fun O hO hwO => ?_
  obtain ⟨s, ⟨hsO, hsl, hsN⟩, hsT, hsm⟩ := mem_closure_iff.1 (interior_subset hw.1) (O ∩ (layer T' W' m' ∩ Nᶜ))
    (hO.inter ((isOpen_layer _ _ _).inter hN.isOpen_compl)) ⟨hwO, hw⟩
  obtain ⟨V, hV, hVo, hsV⟩ := eventually_nhds_iff.1 (hW' s hsT)
  obtain ⟨u, ⟨huV, huO, huN⟩, hu⟩ := hd.inter_open_nonempty (V ∩ (O ∩ Nᶜ)) (hVo.inter (hO.inter hN.isOpen_compl)) ⟨s, hsV, hsO, hsN⟩
  rw [compl_union] at hu
  exact ⟨u, huO, hu.1, hle u hu.1 hu.2 huN (by rw [hV u huV]; exact hsm)⟩

/-- **Interlaced layers** (Theorem `thm:transfer`(1), the inclusions, and the first claim of Theorem `thm:scalefree`(3)).  If `W' ≤ W ≤ W' + 1` off the closed
set `N` and off the two curves `T`, `T'`, then `U'_m ∖ N ⊆ U_m ∖ N ⊆ U'_{m-1} ∖ N` for the layers `U_m` of `W` and `U'_m` of `W'`. -/
theorem layer_interlaced {T T' N : Set ℂ} (hd : Dense (T ∪ T')ᶜ) (hN : IsClosed N)
    {W W' : ℂ → ℤ} (hW : ∀ z ∉ T, ∀ᶠ w in 𝓝 z, W w = W z) (hW' : ∀ z ∉ T', ∀ᶠ w in 𝓝 z, W' w = W' z)
    (hle : ∀ z, z ∉ T → z ∉ T' → z ∉ N → W' z ≤ W z ∧ W z ≤ W' z + 1) (m : ℤ) :
    layer T' W' m \ N ⊆ layer T W m \ N ∧ layer T W m \ N ⊆ layer T' W' (m - 1) \ N :=
  ⟨layer_diff_mono hd hN hW' fun z h1 h2 h3 h4 => h4.trans (hle z h1 h2 h3).1,
    layer_diff_mono (union_comm T T' ▸ hd) hN hW fun z h1 h2 h3 h4 => by have := (hle z h2 h1 h3).2; omega⟩

/-- Outside `N` the boundary of `U_m ∖ N` is contained in the curve. -/
theorem frontier_layer_diff_subset {T N : Set ℂ} {W : ℂ → ℤ} (hT : IsClosed T) (hN : IsClosed N) (hW : ∀ z ∉ T, ∀ᶠ w in 𝓝 z, W w = W z) (m : ℤ) :
    frontier (layer T W m \ N) \ N ⊆ T := by
  rintro z ⟨hz, hzN⟩
  refine frontier_layer_subset hT hW m ?_
  rw [sdiff_eq] at hz
  have h := frontier_inter_subset _ _ hz
  rw [frontier_compl] at h
  exact (h.resolve_right fun h' => hzN (hN.frontier_subset h'.2)).1

/-! ## A common block -/

/-- A chain `V 0 ⊇ V 1 ⊇ …` of open sets in a disc of radius `r`, `2 M` of them. Then for at least `θ² M / 31 - 1` consecutive `m` all the sets `∂ V (2 m)`,
`∂ V (2 m + 1)` have pairwise Hausdorff distance at most `θ r`. -/
theorem chain_block {V : ℕ → Set ℂ} (hV : ∀ k, IsOpen (V k)) (hanti : Antitone V) {c : ℂ} {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hθ1 : θ ≤ 1) {M : ℕ}
    (hdisc : ∀ k < 2 * M, V k ⊆ Metric.closedBall c r) :
    ∃ a L : ℕ, a + L ≤ M ∧ θ ^ 2 * M / 31 - 1 ≤ L ∧ ∀ m ∈ Ico a (a + L), ∀ m' ∈ Ico a (a + L), ∀ i < 2, ∀ j < 2,
      Metric.hausdorffEDist (frontier (V (2 * m + i))) (frontier (V (2 * m' + j))) ≤ ENNReal.ofReal (θ * r) := by
  have h2 : √2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h20 : 0 < √2 := by positivity
  obtain ⟨N, hN⟩ : ∃ N, N = ⌈2 * √2 / θ⌉₊ := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ Nat.ceil_pos.2 (by positivity)
  have hN0' : (0:ℝ) < N := Nat.cast_pos.2 hN0
  have hNl : 2 * √2 ≤ θ * N := by
    have := Nat.le_ceil (2 * √2 / θ); rw [← hN, div_le_iff₀ hθ] at this; linarith
  have hNu : θ * N ≤ 2 * √2 + 1 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * √2 / θ by positivity)).le
    rw [← hN] at this
    calc θ * N ≤ θ * (2 * √2 / θ + 1) := mul_le_mul_of_nonneg_left this hθ.le
      _ = 2 * √2 + θ := by field_simp
      _ ≤ _ := by linarith
  obtain ⟨b, K, h3, h4, h5⟩ := disc_grid hr hN0 hV hanti hdisc
  have h6 : (2 * M : ℝ) ≤ (2 * (N:ℝ) ^ 2 + 1) * K := by exact_mod_cast h4
  have h7 : θ ^ 2 * (2 * (N:ℝ) ^ 2 + 1) ≤ 31 := by
    have : (θ * N) ^ 2 ≤ (2 * √2 + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hNu 2
    have e : (2 * √2 + 1) ^ 2 = 9 + 4 * √2 := by
      have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num); linear_combination 4 * this
    have : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1
    nlinarith
  have h8 : θ ^ 2 * (2 * M) ≤ 31 * K := by
    calc θ ^ 2 * (2 * M : ℝ) ≤ θ ^ 2 * ((2 * (N:ℝ) ^ 2 + 1) * K) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = θ ^ 2 * (2 * (N:ℝ) ^ 2 + 1) * K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg K)
  have h9 : (K:ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : K ≤ 2 * (K / 2) + 1)
  have hsmall : √2 * (2 * r / N) ≤ θ * r := by
    rw [← mul_div_assoc, div_le_iff₀ hN0']; nlinarith
  rcases Nat.even_or_odd' b with ⟨a, rfl | rfl⟩
  · refine ⟨a, K / 2, by omega, by linarith, fun m hm m' hm' i hi j hj => ?_⟩
    have := hm.1; have := hm.2; have := hm'.1; have := hm'.2
    exact (h5 _ ⟨by omega, by omega⟩ _ ⟨by omega, by omega⟩).trans (ENNReal.ofReal_le_ofReal hsmall)
  · refine ⟨a + 1, (K - 1) / 2, by omega, ?_, fun m hm m' hm' i hi j hj => ?_⟩
    · have h9 : (K:ℝ) ≤ 2 * (((K - 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : K ≤ 2 * ((K - 1) / 2) + 2)
      linarith
    · have := hm.1; have := hm.2; have := hm'.1; have := hm'.2
      exact (h5 _ ⟨by omega, by omega⟩ _ ⟨by omega, by omega⟩).trans (ENNReal.ofReal_le_ofReal hsmall)

/-- **A common block of layers** (Theorem `thm:scalefree`(3)). `W' ≤ W ≤ W' + 1` off the closed set `N` and the curves `T`, `T'`, and `W' ≤ 0` outside a disc
of radius `r` (the winding function of `γ_ρ[s,t]` with its chord). Among the `M` consecutive indices `m₀, …, m₀ + M - 1`, `m₀ ≥ 2`, there are at least
`θ² M / 31 - 1` consecutive ones for which all the sets `∂(U_m ∖ N)`, `∂(U'_m ∖ N)`, of both functions, have pairwise Hausdorff distance at most `θ r`. -/
theorem common_block {T T' N : Set ℂ} (hd : Dense (T ∪ T')ᶜ) (hN : IsClosed N)
    {W W' : ℂ → ℤ} (hW : ∀ z ∉ T, ∀ᶠ w in 𝓝 z, W w = W z) (hW' : ∀ z ∉ T', ∀ᶠ w in 𝓝 z, W' w = W' z)
    (hle : ∀ z, z ∉ T → z ∉ T' → z ∉ N → W' z ≤ W z ∧ W z ≤ W' z + 1)
    {c : ℂ} {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : ∀ z ∉ Metric.closedBall c r, z ∉ T' → W' z ≤ 0) {m₀ : ℤ} (hm : 2 ≤ m₀) (M : ℕ) :
    ∃ a L : ℕ, a + L ≤ M ∧ θ ^ 2 * M / 31 - 1 ≤ L ∧ ∀ m ∈ Ico a (a + L), ∀ m' ∈ Ico a (a + L),
      Metric.hausdorffEDist (frontier (layer T W (m₀ + m) \ N)) (frontier (layer T' W' (m₀ + m') \ N)) ≤ ENNReal.ofReal (θ * r) ∧
      Metric.hausdorffEDist (frontier (layer T W (m₀ + m) \ N)) (frontier (layer T W (m₀ + m') \ N)) ≤ ENNReal.ofReal (θ * r) ∧
      Metric.hausdorffEDist (frontier (layer T' W' (m₀ + m) \ N)) (frontier (layer T' W' (m₀ + m') \ N)) ≤ ENNReal.ofReal (θ * r) := by
  have hi := layer_interlaced hd hN hW hW' hle
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Set ℂ, V = fun k => if k % 2 = 0 then layer T W (m₀ + (k / 2 : ℕ)) \ N else layer T' W' (m₀ + (k / 2 : ℕ)) \ N := ⟨_, rfl⟩
  have e0 : ∀ m : ℕ, V (2 * m + 0) = layer T W (m₀ + m) \ N := fun m => by
    rw [hV]; dsimp only; rw [ite_eq_left (by omega), show (2 * m + 0) / 2 = m by omega]
  have e1 : ∀ m : ℕ, V (2 * m + 1) = layer T' W' (m₀ + m) \ N := fun m => by
    rw [hV]; dsimp only; rw [ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega]
  have hVo : ∀ k, IsOpen (V k) := fun k => by
    rw [hV]; dsimp only; split_ifs <;> exact (isOpen_layer _ _ _).sdiff hN
  have hanti : Antitone V := antitone_nat_of_succ_le fun k => by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact (e1 m).le.trans ((hi _).1.trans (e0 m).ge)
    · have h := (hi (m₀ + (m + 1 : ℕ))).2
      rw [show m₀ + ((m + 1 : ℕ) : ℤ) - 1 = m₀ + m by push_cast; ring] at h
      exact (e0 (m + 1)).le.trans (h.trans (e1 m).ge)
  have hball : ∀ m : ℤ, 1 ≤ m → layer T' W' m ⊆ Metric.closedBall c r := fun m h =>
    interior_subset.trans (closure_minimal (fun z hz => by
      by_contra hcon; have := hB z hcon hz.1; have := hz.2; omega) Metric.isClosed_closedBall)
  have hdisc : ∀ k < 2 * M, V k ⊆ Metric.closedBall c r := fun k _ => by
    refine (hanti (Nat.zero_le k)).trans ((e0 0).le.trans ((hi _).2.trans (sdiff_subset.trans (hball _ ?_))))
    push_cast; omega
  obtain ⟨a, L, h1, h2, h3⟩ := chain_block hVo hanti hr hθ hθ1 hdisc
  refine ⟨a, L, h1, h2, fun m hm m' hm' => ⟨?_, ?_, ?_⟩⟩
  · have := h3 m hm m' hm' 0 (by norm_num) 1 (by norm_num); rwa [e0, e1] at this
  · have := h3 m hm m' hm' 0 (by norm_num) 0 (by norm_num); rwa [e0, e0] at this
  · have := h3 m hm m' hm' 1 (by norm_num) 1 (by norm_num); rwa [e1, e1] at this

/-- In a disc no boundary is empty: if `U'_m` is not contained in `N`, then `∂(U'_m ∖ N)` is not empty. (Then on the block no boundary is empty, since the
Hausdorff distances are finite.) -/
theorem frontier_layer_diff_nonempty {T N : Set ℂ} {W : ℂ → ℤ} {c : ℂ} {r : ℝ} {m : ℤ} (hB : ∀ z ∉ Metric.closedBall c r, z ∉ T → W z ≤ 0) (hm : 1 ≤ m)
    (hne : ¬ layer T W m ⊆ N) : (frontier (layer T W m \ N)).Nonempty := by
  refine nonempty_frontier_iff.2 ⟨sdiff_nonempty.2 hne, fun h => ?_⟩
  have h1 : layer T W m \ N ⊆ Metric.closedBall c r := sdiff_subset.trans (interior_subset.trans (closure_minimal (fun z hz => by
      by_contra hcon; have := hB z hcon hz.1; have := hz.2; omega) Metric.isClosed_closedBall))
  exact NormedSpace.unbounded_univ ℝ ℂ (Metric.isBounded_closedBall.subset (h ▸ h1))

/-! ## Gaps on the chord, without finiteness -/

/-- **Disjoint connected sets on a segment.**  Pairwise disjoint connected subsets of `[p, q]` of diameter at least `d`: there are at most `|p - q| / d`. -/
theorem pieces_card {ι : Type*} {Q : ι → Set ℂ} {p q : ℂ} {d : ℝ} (hd : 0 < d) (s : Finset ι) (hQ : ∀ i ∈ s, Q i ⊆ segment ℝ p q)
    (hc : ∀ i ∈ s, IsPreconnected (Q i)) (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Q i) (Q j)) (hlong : ∀ i ∈ s, d ≤ Metric.diam (Q i)) :
    (s.card : ℝ) ≤ dist p q / d := by
  rw [le_div_iff₀ hd]
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have hℓ : 0 < ‖q - p‖ := by
    by_contra hcon
    have h0 : q = p := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (not_lt.1 hcon) (norm_nonneg _)))
    have h1 := hQ i₀ hi₀
    rw [h0, segment_same] at h1
    have := Metric.diam_mono h1 Bornology.isBounded_singleton
    rw [Metric.diam_singleton] at this
    linarith [hlong i₀ hi₀]
  -- the parameter on the segment
  obtain ⟨L, hL⟩ : ∃ L : ℂ → ℝ, L = fun z => ((z - p) * (starRingEnd ℂ) (q - p)).re / ‖q - p‖ := ⟨_, rfl⟩
  have hLc : Continuous L := by rw [hL]; fun_prop
  have hLp : ∀ t : ℝ, L (p + t • (q - p)) = t * ‖q - p‖ := fun t => by
    rw [hL]; dsimp only
    rw [add_sub_cancel_left, Complex.real_smul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  have hLd : ∀ z ∈ segment ℝ p q, ∀ w ∈ segment ℝ p q, |L z - L w| = dist z w := fun z hz w hw => by
    rw [segment_eq_image'] at hz hw
    obtain ⟨x, -, rfl⟩ := hz; obtain ⟨y, -, rfl⟩ := hw
    dsimp only
    rw [hLp, hLp, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, ← sub_mul, abs_mul, abs_norm, Real.norm_eq_abs]
  have hLr : ∀ z ∈ segment ℝ p q, L z ∈ Icc 0 ‖q - p‖ := fun z hz => by
    rw [segment_eq_image'] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    dsimp only; rw [hLp]
    exact ⟨mul_nonneg hx.1 hℓ.le, mul_le_of_le_one_left hℓ.le hx.2⟩
  refine le_of_forall_lt fun e he => ?_
  obtain ⟨d', hd', hdd⟩ : ∃ d' < d, 0 < d' ∧ e < s.card * d' := by
    have hcard : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨i₀, hi₀⟩
    have h1 : e / s.card < d := by rw [div_lt_iff₀ hcard]; linarith
    obtain ⟨d', h2, h3⟩ := exists_between (max_lt h1 hd)
    refine ⟨d', h3, (le_max_right _ _).trans_lt h2, ?_⟩
    have := (le_max_left _ _).trans_lt h2
    rw [div_lt_iff₀ hcard] at this; linarith
  refine hdd.2.trans_le ?_
  -- two points of `Q i` with distance more than `d'`
  have hex : ∀ i, ∃ a b : ℝ, i ∈ s → a + d' ≤ b ∧ 0 ≤ a ∧ b ≤ ‖q - p‖ ∧ Icc a b ⊆ L '' Q i := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨z, hz, w, hw, hzw⟩ : ∃ z ∈ Q i, ∃ w ∈ Q i, d' < dist z w := by
        by_contra hcon; push Not at hcon
        exact absurd (Metric.diam_le_of_forall_dist_le hdd.1.le hcon) (not_le.2 (hd'.trans_le (hlong i hi)))
      have h1 : (L '' Q i).OrdConnected := ((hc i hi).image L hLc.continuousOn).ordConnected
      have h2 := hLd z (hQ i hi hz) w (hQ i hi hw)
      have h3 := hLr z (hQ i hi hz); have h4 := hLr w (hQ i hi hw)
      rcases le_total (L z) (L w) with h | h
      · exact ⟨L z, L w, fun _ => ⟨by rw [abs_of_nonpos (by linarith)] at h2; linarith, h3.1, h4.2, h1.out (mem_image_of_mem L hz) (mem_image_of_mem L hw)⟩⟩
      · exact ⟨L w, L z, fun _ => ⟨by rw [abs_of_nonneg (by linarith)] at h2; linarith, h4.1, h3.2, h1.out (mem_image_of_mem L hw) (mem_image_of_mem L hz)⟩⟩
    · exact ⟨0, 0, fun h => absurd h hi⟩
  choose a b hab using hex
  have h := chord_gaps (a := a) (b := b) hdd.1 hℓ.le s (fun i hi => (hab i hi).1) (fun i hi j hj hij => ?_) (fun i hi => (hab i hi).2.1)
    fun i hi => (hab i hi).2.2.1
  · rwa [le_div_iff₀ hdd.1, ← dist_eq_norm, dist_comm] at h
  · rw [disjoint_left]
    intro t h1 h2
    obtain ⟨z, hz, rfl⟩ := (hab i hi).2.2.2 (Ioo_subset_Icc_self h1)
    obtain ⟨w, hw, hwz⟩ := (hab j hj).2.2.2 (Ioo_subset_Icc_self h2)
    have h3 := hLd z (hQ i hi hz) w (hQ j hj hw)
    rw [hwz, sub_self, abs_zero] at h3
    exact disjoint_left.1 (hdis i hi j hj hij) hz (dist_eq_zero.1 h3.symm ▸ hw)

/-- **Few layers have a long gap on the chord** (Corollary `cor:packet`(2) without the assumption that `α` meets the chord in finitely many points). Near each
point of the chord `[p, q]` outside `α` the function `W` takes at most two consecutive values. Suppose that for each `m ∈ s` the boundary of the layer
`{W ≥ m}` contains a connected subset `Q` of the chord that does not meet `α` and has diameter at least `d`. Then `s` has at most `|p - q| / d` elements. -/
theorem chord_pieces_card {α : Set ℂ} {p q : ℂ} {W : ℂ → ℤ} {d : ℝ} (hd : 0 < d) (hT : Dense (α ∪ segment ℝ p q)ᶜ)
    (hW : ∀ z ∈ segment ℝ p q, z ∉ α → ∃ k : ℤ, ∀ᶠ w in 𝓝 z, w ∉ α ∪ segment ℝ p q → W w = k ∨ W w = k + 1) (s : Finset ℤ)
    (hlong : ∀ m ∈ s, ∃ Q ⊆ frontier (layer (α ∪ segment ℝ p q) W m) \ α, Q ⊆ segment ℝ p q ∧ IsPreconnected Q ∧ d ≤ Metric.diam Q) :
    (s.card : ℝ) ≤ dist p q / d := by
  classical
  have hex : ∀ m : ℤ, ∃ Q : Set ℂ, m ∈ s → Q ⊆ frontier (layer (α ∪ segment ℝ p q) W m) \ α ∧ Q ⊆ segment ℝ p q ∧ IsPreconnected Q ∧
      d ≤ Metric.diam Q := fun m => by
    by_cases hm : m ∈ s
    · obtain ⟨Q, h⟩ := hlong m hm; exact ⟨Q, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hm⟩
  choose Q hQ using hex
  refine pieces_card hd s (fun m hm => (hQ m hm).2.1) (fun m hm => (hQ m hm).2.2.1) (fun m hm m' hm' hne => ?_) fun m hm => (hQ m hm).2.2.2
  rw [disjoint_left]
  intro z h1 h2
  obtain ⟨k, hk⟩ := hW z ((hQ m hm).2.1 h1) ((hQ m hm).1 h1).2
  have e1 := frontier_layer_unique hT hk ((hQ m hm).1 h1).1
  have e2 := frontier_layer_unique hT hk ((hQ m' hm').1 h2).1
  omega

/-- The same for open segments `(u, v)` of the chord, `|u - v| ≥ d`, and a chord in a disc of radius `r`: at most `2 r / d` layers. -/
theorem chord_segments_card {α : Set ℂ} {p q c : ℂ} {W : ℂ → ℤ} {r d : ℝ} (hd : 0 < d) (hT : Dense (α ∪ segment ℝ p q)ᶜ)
    (hW : ∀ z ∈ segment ℝ p q, z ∉ α → ∃ k : ℤ, ∀ᶠ w in 𝓝 z, w ∉ α ∪ segment ℝ p q → W w = k ∨ W w = k + 1)
    (hc : segment ℝ p q ⊆ Metric.closedBall c r) (s : Finset ℤ)
    (hlong : ∀ m ∈ s, ∃ u ∈ segment ℝ p q, ∃ v ∈ segment ℝ p q, d ≤ dist u v ∧ openSegment ℝ u v ⊆ frontier (layer (α ∪ segment ℝ p q) W m) \ α) :
    (s.card : ℝ) ≤ 2 * r / d := by
  refine (chord_pieces_card hd hT hW s fun m hm => ?_).trans (div_le_div_of_nonneg_right ?_ hd.le)
  · obtain ⟨u, hu, v, hv, h1, h2⟩ := hlong m hm
    refine ⟨openSegment ℝ u v, h2, (openSegment_subset_segment ℝ u v).trans ((convex_segment p q).segment_subset hu hv),
        (convex_openSegment _ _).isPreconnected, ?_⟩
    rw [← Metric.diam_closure, closure_openSegment]
    have h3 : Bornology.IsBounded (segment ℝ u v) := by
      rw [segment_eq_image']; exact (isCompact_Icc.image (by fun_prop)).isBounded
    exact h1.trans (Metric.dist_le_diam_of_mem h3 (left_mem_segment _ _ _) (right_mem_segment _ _ _))
  · have h1 := (dist_triangle_right p q c).trans (add_le_add (hc (left_mem_segment _ _ _)) (hc (right_mem_segment _ _ _)))
    linarith

/-- **The pieces of the chord** (the claim on pieces in Corollary `cor:ownlayers`(2)). `α` is closed, `W` is locally constant off `α ∪ [p, q]`, and near each
point of the chord outside `α` it takes at most two consecutive values (for the winding function of the closed curve `α ∪ [p, q]` the values on the two sides
of the chord differ by one). A *piece* of `∂U_m` is a connected subset `Q` of `∂U_m ∖ α`, for example a component. There are at most `|p - q| / d` integers `m`
for which `∂U_m` has a piece of diameter at least `d`. -/
theorem short_gaps {α : Set ℂ} {p q : ℂ} {W : ℂ → ℤ} {d : ℝ} (hd : 0 < d) (hα : IsClosed α) (hT : Dense (α ∪ segment ℝ p q)ᶜ)
    (hW : ∀ z ∉ α ∪ segment ℝ p q, ∀ᶠ w in 𝓝 z, W w = W z)
    (hW2 : ∀ z ∈ segment ℝ p q, z ∉ α → ∃ k : ℤ, ∀ᶠ w in 𝓝 z, w ∉ α ∪ segment ℝ p q → W w = k ∨ W w = k + 1) :
    {m : ℤ | ∃ Q ⊆ frontier (layer (α ∪ segment ℝ p q) W m) \ α, IsPreconnected Q ∧ d ≤ Metric.diam Q}.Finite ∧
    ({m : ℤ | ∃ Q ⊆ frontier (layer (α ∪ segment ℝ p q) W m) \ α, IsPreconnected Q ∧ d ≤ Metric.diam Q}.ncard : ℝ) ≤ dist p q / d := by
  set B : Set ℤ := {m : ℤ | ∃ Q ⊆ frontier (layer (α ∪ segment ℝ p q) W m) \ α, IsPreconnected Q ∧ d ≤ Metric.diam Q}
  have hTc : IsClosed (α ∪ segment ℝ p q) := hα.union (by rw [segment_eq_image']; exact (isCompact_Icc.image (by fun_prop)).isClosed)
  have key : ∀ s : Finset ℤ, (s : Set ℤ) ⊆ B → (s.card : ℝ) ≤ dist p q / d := fun s hs => chord_pieces_card hd hT hW2 s fun m hm => by
    obtain ⟨Q, h1, h2⟩ := hs hm
    exact ⟨Q, h1, fun z hz => (frontier_layer_subset hTc hW m (h1 hz).1).resolve_left (h1 hz).2, h2⟩
  have hfin : B.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊dist p q / d⌋₊ + 1)
    have h1 := key s hs
    rw [hcard] at h1
    push_cast at h1
    linarith [Nat.lt_floor_add_one (dist p q / d)]
  refine ⟨hfin, ?_⟩
  rw [ncard_eq_toFinset_card B hfin]
  exact key _ (by rw [hfin.coe_toFinset])

/-! ## Examples: the hypotheses can be met -/

/-- The union of the circles with centre `0` and radii `R 0, …, R (K - 1)`. -/
def circles (K : ℕ) (R : ℕ → ℝ) : Set ℂ := {z | ∃ k < K, ‖z‖ = R k}

/-- The number of the discs with centre `0` and radii `R 0, …, R (K - 1)` that contain `z`. -/
noncomputable def count (K : ℕ) (R : ℕ → ℝ) (z : ℂ) : ℤ := ((Finset.range K).filter fun k => ‖z‖ < R k).card

theorem count_locally_constant {K : ℕ} {R : ℕ → ℝ} {z : ℂ} (hz : z ∉ circles K R) : ∀ᶠ w in 𝓝 z, count K R w = count K R z := by
  have h1 : ∀ k ∈ Finset.range K, ∀ᶠ w : ℂ in 𝓝 z, (‖w‖ < R k ↔ ‖z‖ < R k) := fun k hk => by
    rcases lt_trichotomy ‖z‖ (R k) with h | h | h
    · filter_upwards [continuous_norm.continuousAt.eventually_lt_const h] with w hw using ⟨fun _ => h, fun _ => hw⟩
    · exact absurd ⟨k, Finset.mem_range.1 hk, h⟩ hz
    · filter_upwards [continuous_norm.continuousAt.eventually_const_lt h] with w hw using
        ⟨fun h' => absurd h' (not_lt.2 hw.le), fun h' => absurd h' (not_lt.2 h.le)⟩
  filter_upwards [(Filter.eventually_all_finset _).2 h1] with w hw
  rw [count, count, Finset.filter_congr hw]

/-- The complement of finitely many circles around `0` is dense. -/
theorem dense_compl_circles (F : Finset ℝ) (hF : ∀ x ∈ F, x ≠ 0) : Dense {z : ℂ | ‖z‖ ∈ F}ᶜ := by
  have e : {z : ℂ | ‖z‖ ∈ F}ᶜ = ⋂ x ∈ (F : Set ℝ), (Metric.sphere (0:ℂ) x)ᶜ := by
    ext z; simp only [mem_compl_iff, mem_ofPred_eq, mem_iInter, mem_sphere_zero_iff_norm, Finset.mem_coe]
    exact ⟨fun h x hx h' => h (h' ▸ hx), fun h h' => h _ h' rfl⟩
  rw [e]
  refine dense_biInter_of_isOpen (fun x _ => Metric.isClosed_sphere.isOpen_compl) F.countable_toSet fun x hx => ?_
  rw [← interior_eq_empty_iff_dense_compl, interior_sphere _ (hF x hx)]

/-- **Example for `layer_interlaced` and `common_block`.** Two nested families of `K` circles that alternate, with radii `R k = 1 + 1 / (2 k + 1)` and
`R' k = 1 + 1 / (2 k + 2)`. `W'` counts the discs of the second family; `W` counts those of the first family and has another circle of radius `1/4`, inside
which it is larger by `7`. All hypotheses hold with `N` the disc of radius `1/2`; inside `N` the inequality `W ≤ W' + 1` is false; and the `K` layers of both
functions are not contained in `N`. -/
theorem alternating_circles (K : ℕ) : ∃ (T T' N : Set ℂ) (W W' : ℂ → ℤ), Dense (T ∪ T')ᶜ ∧ IsClosed N ∧ (∀ z ∉ T, ∀ᶠ w in 𝓝 z, W w = W z) ∧
    (∀ z ∉ T', ∀ᶠ w in 𝓝 z, W' w = W' z) ∧ (∀ z, z ∉ T → z ∉ T' → z ∉ N → W' z ≤ W z ∧ W z ≤ W' z + 1) ∧
    (∀ z ∉ Metric.closedBall (0:ℂ) 2, z ∉ T' → W' z ≤ 0) ∧ (∃ z ∈ N, z ∉ T ∧ z ∉ T' ∧ W' z + 1 < W z) ∧
    ∀ m : ℤ, m ≤ K → (1:ℂ) ∈ layer T W m \ N ∧ (1:ℂ) ∈ layer T' W' m \ N := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ, R = fun k : ℕ => 1 + 1 / (2 * (k:ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : ℕ → ℝ, R' = fun k : ℕ => 1 + 1 / (2 * (k:ℝ) + 2) := ⟨_, rfl⟩
  have r1 : ∀ k, 1 < R k := fun k => by rw [hR]; dsimp only; linarith [show 0 < 1 / (2 * (k:ℝ) + 1) by positivity]
  have r1' : ∀ k, 1 < R' k := fun k => by rw [hR']; dsimp only; linarith [show 0 < 1 / (2 * (k:ℝ) + 2) by positivity]
  have r2 : ∀ k, R' k < R k := fun k => by
    rw [hR, hR']; dsimp only
    have := one_div_lt_one_div_of_lt (show 0 < 2 * (k:ℝ) + 1 by positivity) (show 2 * (k:ℝ) + 1 < 2 * (k:ℝ) + 2 by linarith); linarith
  have r3 : ∀ k, R (k + 1) < R' k := fun k => by
    rw [hR, hR']; dsimp only
    have := one_div_lt_one_div_of_lt (show 0 < 2 * (k:ℝ) + 2 by positivity) (show 2 * (k:ℝ) + 2 < 2 * ((k + 1 : ℕ):ℝ) + 1 by push_cast; linarith); linarith
  have r4 : ∀ k, R' k ≤ 2 := fun k => by
    rw [hR']; dsimp only
    have := one_div_le_one_div_of_le (show (0:ℝ) < 1 by norm_num) (show (1:ℝ) ≤ 2 * (k:ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) k]); linarith
  -- all discs of a family contain a neighbourhood of the unit circle
  have one : ∀ S : ℕ → ℝ, (∀ k, 1 < S k) → ∀ᶠ w : ℂ in 𝓝 1, ∀ k < K, ‖w‖ < S k := fun S hS => by
    have := (Filter.eventually_all_finset (Finset.range K) (l := 𝓝 (1:ℂ)) (p := fun k w => ‖w‖ < S k)).2 fun k _ =>
      continuous_norm.continuousAt.eventually_lt_const (by dsimp only; rw [norm_one]; exact hS k)
    simpa using this
  have full : ∀ S : ℕ → ℝ, ∀ w : ℂ, (∀ k < K, ‖w‖ < S k) → count K S w = K := fun S w h => by
    rw [count, Finset.filter_true_of_mem fun k hk => h k (Finset.mem_range.1 hk), Finset.card_range]
  refine ⟨circles K R ∪ {z | ‖z‖ = 1 / 4}, circles K R', Metric.closedBall 0 (1 / 2), fun z => count K R z + if ‖z‖ < 1 / 4 then 7 else 0, count K R', ?_,
    Metric.isClosed_closedBall, ?_, fun z hz => count_locally_constant hz, ?_, ?_, ⟨0, by simp, ?_, ?_, ?_⟩, fun m hm => ⟨?_, ?_⟩⟩
  · refine (dense_compl_circles ((Finset.range K).image R ∪ {1 / 4} ∪ (Finset.range K).image R') ?_).mono (compl_subset_compl.2 ?_)
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
      rintro x ((⟨k, -, rfl⟩ | rfl) | ⟨k, -, rfl⟩)
      · linarith [r1 k]
      · norm_num
      · linarith [r1' k]
    · rintro z ((⟨k, hk, h⟩ | h) | ⟨k, hk, h⟩)
      · simp only [mem_ofPred_eq, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact Or.inl (Or.inl ⟨k, hk, h.symm⟩)
      · simp only [mem_ofPred_eq, Finset.mem_union, Finset.mem_singleton]; exact Or.inl (Or.inr h)
      · simp only [mem_ofPred_eq, Finset.mem_union, Finset.mem_image, Finset.mem_range]; exact Or.inr ⟨k, hk, h.symm⟩
  · intro z hz
    rw [mem_union, not_or] at hz
    have h : ∀ᶠ w : ℂ in 𝓝 z, (‖w‖ < 1 / 4 ↔ ‖z‖ < 1 / 4) := by
      rcases lt_or_gt_of_ne (show ‖z‖ ≠ 1 / 4 from hz.2) with h | h
      · filter_upwards [continuous_norm.continuousAt.eventually_lt_const h] with w hw using ⟨fun _ => h, fun _ => hw⟩
      · filter_upwards [continuous_norm.continuousAt.eventually_const_lt h] with w hw using
          ⟨fun h' => absurd h' (not_lt.2 hw.le), fun h' => absurd h' (not_lt.2 h.le)⟩
    filter_upwards [count_locally_constant hz.1, h] with w h1 h2
    simp only [h1, h2]
  · intro z _ _ hz
    rw [mem_closedBall_zero_iff, not_le] at hz
    dsimp only
    rw [ite_eq_right (by linarith), add_zero]
    constructor
    · have : (Finset.range K).filter (fun k => ‖z‖ < R' k) ⊆ (Finset.range K).filter fun k => ‖z‖ < R k := fun k hk => by
        rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans (r2 k)⟩
      rw [count, count]; exact_mod_cast Finset.card_le_card this
    · have : (Finset.range K).filter (fun k => ‖z‖ < R k) ⊆ insert 0 (((Finset.range K).filter fun k => ‖z‖ < R' k).image Nat.succ) := fun k hk => by
        rw [Finset.mem_filter, Finset.mem_range] at hk
        rcases k with _ | k
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hk.2.trans (r3 k)⟩, rfl⟩)
      have := (Finset.card_le_card this).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))
      rw [count, count]; exact_mod_cast this
  · intro z hz _
    rw [mem_closedBall_zero_iff, not_le] at hz
    rw [count, Finset.filter_false_of_mem fun k _ => not_lt.2 ((r4 k).trans hz.le)]; simp
  · rintro (⟨k, -, h⟩ | h)
    · rw [norm_zero] at h; linarith [r1 k]
    · rw [mem_ofPred_eq, norm_zero] at h; norm_num at h
  · rintro ⟨k, -, h⟩
    rw [norm_zero] at h; linarith [r1' k]
  · dsimp only
    rw [full R 0 fun k _ => by rw [norm_zero]; linarith [r1 k], full R' 0 fun k _ => by rw [norm_zero]; linarith [r1' k], norm_zero, ite_eq_left (by norm_num)]
    linarith
  · refine ⟨mem_interior_iff_mem_nhds.2 ?_, by rw [mem_closedBall_zero_iff, norm_one]; norm_num⟩
    filter_upwards [one R r1, continuous_norm.continuousAt.eventually_const_lt (show 1 / 4 < ‖(1:ℂ)‖ by rw [norm_one]; norm_num)] with w h1 h2
    refine subset_closure ⟨?_, ?_⟩
    · rintro (⟨k, hk, h⟩ | h)
      · linarith [h1 k hk]
      · exact h2.ne' h
    · rw [full R w h1, ite_eq_right (not_lt.2 h2.le)]; linarith
  · refine ⟨mem_interior_iff_mem_nhds.2 ?_, by rw [mem_closedBall_zero_iff, norm_one]; norm_num⟩
    filter_upwards [one R' r1'] with w h1
    refine subset_closure ⟨?_, ?_⟩
    · rintro ⟨k, hk, h⟩; linarith [h1 k hk]
    · rw [full R' w h1]; exact hm

/-- `common_block` applied to the example, with `K = 2000` circles in each family, `θ = 1/2` and `M = 1999`: at least `16` consecutive layers, none of them
empty. -/
example : ∃ (T T' N : Set ℂ) (W W' : ℂ → ℤ) (a L : ℕ), a + L ≤ 1999 ∧ 16 ≤ L ∧ ∀ m ∈ Ico a (a + L), ∀ m' ∈ Ico a (a + L),
    (frontier (layer T' W' (2 + m) \ N)).Nonempty ∧
    Metric.hausdorffEDist (frontier (layer T W (2 + m) \ N)) (frontier (layer T' W' (2 + m') \ N)) ≤ ENNReal.ofReal (1 / 2 * 2) := by
  obtain ⟨T, T', N, W, W', h1, h2, h3, h4, h5, h6, -, h7⟩ := alternating_circles 2000
  obtain ⟨a, L, h8, h9, h10⟩ := common_block (θ := 1 / 2) h1 h2 h3 h4 h5 two_pos (by norm_num) (by norm_num) h6 (le_refl 2) 1999
  have h11 : (15:ℝ) < L := lt_of_lt_of_le (by norm_num) h9
  refine ⟨T, T', N, W, W', a, L, h8, by exact_mod_cast h11, fun m hm m' hm' => ⟨?_, (h10 m hm m' hm').1⟩⟩
  have := hm.2
  exact frontier_layer_diff_nonempty h6 (by omega) fun h => (h7 (2 + m) (by push_cast; omega)).2.2 (h (h7 (2 + m) (by push_cast; omega)).2.1)

/-- **Example for `short_gaps`.** `α` is the upper half of the unit circle together with the segment `[0, 1]`, the chord is `[-1, 1]`, and `W` is `1` in the
upper half disc and `0` elsewhere. `α` contains infinitely many points of the chord, so that `packet_short_gaps` does not apply. The boundary of the layer
`m = 1` contains the piece `(-1, 0)`, of length `1`. -/
theorem half_disc_gap : ∃ (α : Set ℂ) (W : ℂ → ℤ), IsClosed α ∧ Dense (α ∪ segment ℝ (-1:ℂ) 1)ᶜ ∧ (∀ z ∉ α ∪ segment ℝ (-1:ℂ) 1, ∀ᶠ w in 𝓝 z, W w = W z) ∧
    (∀ z ∈ segment ℝ (-1:ℂ) 1, z ∉ α → ∃ k : ℤ, ∀ᶠ w in 𝓝 z, w ∉ α ∪ segment ℝ (-1:ℂ) 1 → W w = k ∨ W w = k + 1) ∧
    (α ∩ segment ℝ (-1:ℂ) 1).Infinite ∧ ∃ Q ⊆ frontier (layer (α ∪ segment ℝ (-1:ℂ) 1) W 1) \ α, IsPreconnected Q ∧ 1 ≤ Metric.diam Q := by
  classical
  -- points of the segments on the real axis
  have im1 : ∀ a b : ℝ, segment ℝ (a:ℂ) b = Complex.ofReal '' segment ℝ a b := fun a b =>
    (image_segment ℝ (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ).toAffineMap a b).symm
  have im2 : ∀ a b : ℝ, openSegment ℝ (a:ℂ) b = Complex.ofReal '' openSegment ℝ a b := fun a b =>
    (image_openSegment ℝ (Complex.ofRealCLM : ℝ →ₗ[ℝ] ℂ).toAffineMap a b).symm
  have seg : ∀ a b : ℝ, a ≤ b → segment ℝ (a:ℂ) b = {z : ℂ | z.im = 0 ∧ a ≤ z.re ∧ z.re ≤ b} := fun a b h => by
    ext z
    rw [im1, segment_eq_Icc h]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · rintro ⟨h1, h2⟩; exact ⟨z.re, h2, Complex.ext (by simp) (by simp [h1])⟩
  have s1 := seg (-1) 1 (by norm_num); have s2 := seg 0 1 zero_le_one
  push_cast at s1 s2
  obtain ⟨α, hα⟩ : ∃ α : Set ℂ, α = {z | ‖z‖ = 1 ∧ 0 ≤ z.im} ∪ segment ℝ (0:ℂ) 1 := ⟨_, rfl⟩
  have cα : IsClosed α := by
    rw [hα, s2]
    exact ((isClosed_eq continuous_norm continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)).union
      ((isClosed_eq Complex.continuous_im continuous_const).inter ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const)))
  obtain ⟨W, hWdef⟩ : ∃ W : ℂ → ℤ, W = fun z => if ‖z‖ < 1 ∧ 0 < z.im then 1 else 0 := ⟨_, rfl⟩
  have hsub : α ∪ segment ℝ (-1:ℂ) 1 ⊆ Metric.sphere 0 1 ∪ {z | z.im = 0} := by
    rw [hα, s1, s2]
    rintro z ((h | h) | h)
    · exact Or.inl (mem_sphere_zero_iff_norm.2 h.1)
    · exact Or.inr h.1
    · exact Or.inr h.1
  have hD : Dense (α ∪ segment ℝ (-1:ℂ) 1)ᶜ := by
    refine Dense.mono (compl_subset_compl.2 hsub) (interior_eq_empty_iff_dense_compl.1 ?_)
    rw [interior_union_isClosed_of_interior_empty Metric.isClosed_sphere, interior_sphere _ one_ne_zero]
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    have h0 : {z : ℂ | z.im = 0} ⊆ {z : ℂ | 0 ≤ z.im} := fun w (hw : w.im = 0) => hw.ge
    have h1 : z ∈ interior {z : ℂ | 0 ≤ z.im} := interior_mono h0 hz
    rw [Complex.interior_setOfPred_le_im] at h1
    exact (ne_of_gt h1) (interior_subset hz)
  have hopen : IsOpen {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} := (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  refine ⟨α, W, cα, hD, fun z hz => ?_, fun z _ _ => ⟨0, Eventually.of_forall fun w _ => ?_⟩, ?_, openSegment ℝ (-1:ℂ) 0, ?_,
      (convex_openSegment _ _).isPreconnected, ?_⟩
  · -- `W` is locally constant off the curve
    by_cases h : ‖z‖ < 1 ∧ 0 < z.im
    · filter_upwards [hopen.mem_nhds h] with w hw
      rw [hWdef]; simp only [ite_eq_left h]; exact ite_eq_left hw
    · have h2 : 1 < ‖z‖ ∨ z.im < 0 := by
        by_contra hcon
        push Not at hcon h
        refine hz ?_
        rw [s1, hα]
        rcases hcon.1.lt_or_eq with h3 | h3
        · have h4 : z.im = 0 := le_antisymm (h h3) hcon.2
          have h5 := abs_le.1 ((Complex.abs_re_le_norm z).trans hcon.1)
          exact Or.inr ⟨h4, h5.1, h5.2⟩
        · exact Or.inl (Or.inl ⟨h3, hcon.2⟩)
      have h3 : IsOpen {z : ℂ | 1 < ‖z‖ ∨ z.im < 0} := (isOpen_lt continuous_const continuous_norm).union (isOpen_lt Complex.continuous_im continuous_const)
      filter_upwards [h3.mem_nhds h2] with w hw
      rw [hWdef]; simp only
      rw [ite_eq_right h, ite_eq_right]
      rintro ⟨h4, h5⟩
      rcases hw with hw | hw <;> linarith
  · rw [hWdef]; dsimp only; split_ifs <;> simp
  · have h1 : segment ℝ (0:ℂ) 1 ⊆ α ∩ segment ℝ (-1:ℂ) 1 := fun z hz => by
      refine ⟨hα ▸ Or.inr hz, ?_⟩
      rw [s2] at hz; rw [s1]; exact ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
    refine Infinite.mono h1 ?_
    have e := im1 0 1
    push_cast at e
    rw [e, segment_eq_Icc zero_le_one]
    exact (Icc_infinite one_pos).image Complex.ofReal_injective.injOn
  · -- the piece is in the boundary of the layer
    have e := im2 (-1) 0
    push_cast at e
    rw [e, openSegment_eq_Ioo (by norm_num)]
    rintro _ ⟨x, hx, rfl⟩
    have hxi : ((x:ℂ)).im = 0 := Complex.ofReal_im x
    have hxn : ‖(x:ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ⟨hx.1, by linarith [hx.2]⟩
    have hset : {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} ⊆ {z | z ∉ α ∪ segment ℝ (-1:ℂ) 1 ∧ 1 ≤ W z} := fun z hz => by
      refine ⟨fun h => ?_, by rw [hWdef]; exact (ite_eq_left (c := ‖z‖ < 1 ∧ 0 < z.im) hz).ge⟩
      rcases hsub h with h | h
      · exact hz.1.ne (mem_sphere_zero_iff_norm.1 h)
      · exact hz.2.ne' h
    have hset' : {z | z ∉ α ∪ segment ℝ (-1:ℂ) 1 ∧ 1 ≤ W z} ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => by
      by_contra hcon
      have := hz.2
      rw [hWdef] at this; dsimp only at this
      rw [ite_eq_right fun h => hcon h.2.le] at this
      norm_num at this
    refine ⟨?_, ?_⟩
    · rw [(isOpen_layer _ _ _).frontier_eq]
      constructor
      · refine closure_mono (interior_maximal (hset.trans subset_closure) hopen) ?_
        have h1 : (x:ℂ) ∈ closure {z : ℂ | 0 < z.im} := by rw [Complex.closure_setOfPred_lt_im]; exact hxi.ge
        exact (isOpen_lt continuous_norm continuous_const).inter_closure ⟨hxn, h1⟩
      · intro h
        have h1 : (x:ℂ) ∈ interior {z : ℂ | 0 ≤ z.im} :=
          interior_mono (closure_minimal hset' (isClosed_le continuous_const Complex.continuous_im)) h
        rw [Complex.interior_setOfPred_le_im] at h1
        exact (ne_of_gt h1) hxi
    · rw [hα, s2]
      rintro (h | h)
      · exact hxn.ne h.1
      · have h1 := h.2.1
        have h2 := hx.2
        simp at h1; linarith
  · rw [← Metric.diam_closure, closure_openSegment]
    have h1 : Bornology.IsBounded (segment ℝ (-1:ℂ) 0) := by
      rw [segment_eq_image']; exact (isCompact_Icc.image (by fun_prop)).isBounded
    exact (by rw [dist_zero_right, norm_neg, norm_one] : (1:ℝ) = dist (-1:ℂ) 0).le.trans
      (Metric.dist_le_diam_of_mem h1 (left_mem_segment _ _ _) (right_mem_segment _ _ _))

/-- `short_gaps` applied to the example: at least one layer and at most two have a piece of length `1` or more. -/
example : ∃ (α : Set ℂ) (W : ℂ → ℤ), 1 ∈ {m : ℤ | ∃ Q ⊆ frontier (layer (α ∪ segment ℝ (-1:ℂ) 1) W m) \ α, IsPreconnected Q ∧ 1 ≤ Metric.diam Q} ∧
    ({m : ℤ | ∃ Q ⊆ frontier (layer (α ∪ segment ℝ (-1:ℂ) 1) W m) \ α, IsPreconnected Q ∧ 1 ≤ Metric.diam Q}.ncard : ℝ) ≤ 2 := by
  obtain ⟨α, W, h1, h2, h3, h4, -, h5⟩ := half_disc_gap
  refine ⟨α, W, h5, (short_gaps one_pos h1 h2 h3 h4).2.trans_eq ?_⟩
  rw [dist_eq_norm]; norm_num

end InscribedSquare.Packets

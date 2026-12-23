module

public import Resonance

/-!
# End caps of linked coils

`resonant_path` extends `resonant_crossing`: the first vertex may run along any path `c₀ + ρ(s) e^{i p(s)}` near the unit circle, not
only along a graph over the angle.  `resonant_cap` is the case of a radial segment `p = φ₀`: this is how a double coil ends,
by a cap that joins its two arms.  If the three other coils are still present at the angle of the cap, and one choice of
their strands gives a value of `r₁² - r₂² + r₃²` in the range of the cap, then there is a square with a vertex on the cap.

Brouwer's theorem in dimension `3` is an explicit hypothesis.
No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Set Topology Filter

namespace InscribedSquare.Strip

/-- **Crossing along a path.**  Three strands with radii `r k`, `k = 1, 2, 3`, and a path `(ρ s, p s)` in polar coordinates, all within
`δ ≤ 1/40` of the unit circles about the vertices of a square with side at least `3`.  If `ρ² - r₁² + r₂² - r₃²` is `≤ 0` at
`s = 0` and `≥ 0` at `s = 1`, for all angles of the strands within `7 δ` of `p s`, then there is a square with one vertex on the path
and one on each strand. -/
theorem resonant_path (hB : BrouwerBox 3) {c : Fin 4 → Plane} (hc : eqs c = 0) (hside : 9 ≤ sqd (c 0) (c 1))
    {r : Fin 4 → ℝ → ℝ} (hr : ∀ k, Continuous (r k)) {p ρ : ℝ → ℝ} (hp : Continuous p) (hρ : Continuous ρ)
    {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ 1 / 40) (hrd : ∀ k φ, |r k φ - 1| ≤ δ) (hρd : ∀ s, |ρ s - 1| ≤ δ)
    (hlo : ∀ u : Fin 4 → ℝ, (∀ k, |u k - p 0| ≤ 7 * δ) → ρ 0 ^ 2 - r 1 (u 1) ^ 2 + r 2 (u 2) ^ 2 - r 3 (u 3) ^ 2 ≤ 0)
    (hhi : ∀ u : Fin 4 → ℝ, (∀ k, |u k - p 1| ≤ 7 * δ) → 0 ≤ ρ 1 ^ 2 - r 1 (u 1) ^ 2 + r 2 (u 2) ^ 2 - r 3 (u 3) ^ 2) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ u : Fin 4 → ℝ, (∀ k, |u k - p s| ≤ 7 * δ) ∧ u 0 = p s ∧
      IsSquare4 (strand (c 0) (ρ s) (p s)) (strand (c 1) (r 1 (u 1)) (u 1))
        (strand (c 2) (r 2 (u 2)) (u 2)) (strand (c 3) (r 3 (u 3)) (u 3)) := by
  -- unknowns: the common angle `φ`, the shifts `t`, `t'` of the vertices 1 and 3; the shift of vertex 2 is `q`
  let φ : (Fin 3 → ℝ) → ℝ := fun z => p (z 0)
  let t : (Fin 3 → ℝ) → ℝ := fun z => 3 * δ * (2 * z 1 - 1)
  let t' : (Fin 3 → ℝ) → ℝ := fun z => 3 * δ * (2 * z 2 - 1)
  let a0 : (Fin 3 → ℝ) → ℝ := fun z => ρ (z 0)
  let a1 : (Fin 3 → ℝ) → ℝ := fun z => r 1 (φ z + t z)
  let a3 : (Fin 3 → ℝ) → ℝ := fun z => r 3 (φ z + t' z)
  let X : (Fin 3 → ℝ) → ℝ := fun z => a1 z * Real.cos (t z) + a3 z * Real.cos (t' z) - a0 z
  let Y : (Fin 3 → ℝ) → ℝ := fun z => a1 z * Real.sin (t z) + a3 z * Real.sin (t' z)
  let q : (Fin 3 → ℝ) → ℝ := fun z => Real.arctan (Y z / X z)
  let a2 : (Fin 3 → ℝ) → ℝ := fun z => r 2 (φ z + q z)
  let E1 : (Fin 3 → ℝ) → ℝ := fun z => a3 z * Real.cos (t' z) + a1 z * Real.sin (t z) - a0 z
  let E2 : (Fin 3 → ℝ) → ℝ := fun z => a3 z * Real.sin (t' z) - a1 z * Real.cos (t z) + a0 z
  let G : (Fin 3 → ℝ) → ℝ := fun z => a0 z ^ 2 - a1 z ^ 2 + a2 z ^ 2 - a3 z ^ 2
  have cφ : Continuous φ := hp.comp (continuous_apply 0)
  have ct : Continuous t := by dsimp only [t]; fun_prop
  have ct' : Continuous t' := by dsimp only [t']; fun_prop
  have c0 : Continuous a0 := hρ.comp (continuous_apply 0)
  have c1 : Continuous a1 := (hr 1).comp (cφ.add ct)
  have c3 : Continuous a3 := (hr 3).comp (cφ.add ct')
  have cX : Continuous X := ((c1.mul (Real.continuous_cos.comp ct)).add (c3.mul (Real.continuous_cos.comp ct'))).sub c0
  have cY : Continuous Y := (c1.mul (Real.continuous_sin.comp ct)).add (c3.mul (Real.continuous_sin.comp ct'))
  have b0 : ∀ z, 1 - δ ≤ a0 z ∧ a0 z ≤ 1 + δ := fun z => by
    have := abs_le.1 (hρd (z 0)); exact ⟨by dsimp only [a0]; linarith, by dsimp only [a0]; linarith⟩
  have b1 : ∀ z, 1 - δ ≤ a1 z ∧ a1 z ≤ 1 + δ := fun z => by
    have := abs_le.1 (hrd 1 (φ z + t z)); exact ⟨by dsimp only [a1]; linarith, by dsimp only [a1]; linarith⟩
  have b3 : ∀ z, 1 - δ ≤ a3 z ∧ a3 z ≤ 1 + δ := fun z => by
    have := abs_le.1 (hrd 3 (φ z + t' z)); exact ⟨by dsimp only [a3]; linarith, by dsimp only [a3]; linarith⟩
  have bt : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |t z| ≤ 3 * δ := fun z hz => by
    have l := hz.1 1; have h := hz.2 1
    simp only [Pi.zero_apply, Pi.one_apply] at l h
    exact abs_le.2 ⟨by dsimp only [t]; nlinarith, by dsimp only [t]; nlinarith⟩
  have bt' : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |t' z| ≤ 3 * δ := fun z hz => by
    have l := hz.1 2; have h := hz.2 2
    simp only [Pi.zero_apply, Pi.one_apply] at l h
    exact abs_le.2 ⟨by dsimp only [t']; nlinarith, by dsimp only [t']; nlinarith⟩
  -- elementary bounds for small angles
  have cosb : ∀ x : ℝ, |x| ≤ 3 * δ → 1 - δ / 8 ≤ Real.cos x ∧ Real.cos x ≤ 1 := fun x hx => by
    refine ⟨?_, Real.cos_le_one x⟩
    have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
    have h2 : x ^ 2 ≤ (3 * δ) ^ 2 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    nlinarith
  have sinb : ∀ x : ℝ, |x| ≤ 3 * δ → |Real.sin x| ≤ 3 * δ := fun x hx => (Real.abs_sin_le_abs (x := x)).trans hx
  have sin3 : (299 / 100) * δ ≤ Real.sin (3 * δ) := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.sin_gt_sub_cube (x := 3 * δ) (by linarith)
      nlinarith [mul_pos h h, mul_pos (mul_pos h h) h]
  have bX : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, 9 / 10 ≤ X z := fun z hz => by
    have h1 := (cosb _ (bt z hz)).1; have h2 := (cosb _ (bt' z hz)).1
    have m1 : (1 - δ) * (1 - δ / 8) ≤ a1 z * Real.cos (t z) :=
      mul_le_mul (b1 z).1 h1 (by linarith) (by linarith [(b1 z).1])
    have m2 : (1 - δ) * (1 - δ / 8) ≤ a3 z * Real.cos (t' z) :=
      mul_le_mul (b3 z).1 h2 (by linarith) (by linarith [(b3 z).1])
    dsimp only [X]
    nlinarith [(b0 z).2]
  have bY : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |Y z| ≤ (63 / 10) * δ := fun z hz => by
    have m1 : |a1 z * Real.sin (t z)| ≤ (41 / 40) * (3 * δ) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith [(b1 z).1], by linarith [(b1 z).2]⟩) (sinb _ (bt z hz)) (abs_nonneg _) (by norm_num)
    have m2 : |a3 z * Real.sin (t' z)| ≤ (41 / 40) * (3 * δ) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith [(b3 z).1], by linarith [(b3 z).2]⟩) (sinb _ (bt' z hz)) (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ?_
    linarith
  have bq : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |q z| ≤ 7 * δ := fun z hz => by
    refine Real.abs_arctan_le_abs.trans ?_
    have hX := bX z hz
    rw [abs_div, abs_of_pos (show 0 < X z by linarith), div_le_iff₀ (by linarith)]
    nlinarith [bY z hz]
  have cq : ContinuousOn q (Icc 0 1) := Real.continuous_arctan.comp_continuousOn
    (cY.continuousOn.div cX.continuousOn fun z hz => by have := bX z hz; linarith)
  have c2 : ContinuousOn a2 (Icc 0 1) := (hr 2).comp_continuousOn (cφ.continuousOn.add cq)
  have near : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ k : Fin 4,
      |(![φ z, φ z + t z, φ z + q z, φ z + t' z] : Fin 4 → ℝ) k - φ z| ≤ 7 * δ := fun z hz k => by
    have h1 := bt z hz; have h2 := bt' z hz; have h3 := bq z hz
    fin_cases k
    · simp; linarith
    · simpa using h1.trans (by linarith)
    · simpa using h3
    · simpa using h2.trans (by linarith)
  obtain ⟨z, hz, he⟩ := poincare_miranda hB (F := fun z => ![G z, E1 z, E2 z])
    (by
      refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · exact ((((c0.pow 2).sub (c1.pow 2)).continuousOn.add (c2.pow 2)).sub (c3.pow 2).continuousOn)
      · exact (((c3.mul (Real.continuous_cos.comp ct')).add (c1.mul (Real.continuous_sin.comp ct))).sub c0).continuousOn
      · exact (((c3.mul (Real.continuous_sin.comp ct')).sub (c1.mul (Real.continuous_cos.comp ct))).add c0).continuousOn)
    (fun z hz i hi => by
      fin_cases i
      · change G z ≤ 0
        change z 0 = 0 at hi
        have := hlo ![φ z, φ z + t z, φ z + q z, φ z + t' z] (fun k => by rw [← hi]; exact near z hz k)
        simp only [G, a0, a1, a2, a3, hi]
        simpa using this
      · change E1 z ≤ 0
        change z 1 = 0 at hi
        have ht : t z = -(3 * δ) := by dsimp only [t]; rw [hi]; ring
        have h2 := cosb _ (bt' z hz)
        have m1 : a3 z * Real.cos (t' z) ≤ (1 + δ) * 1 := mul_le_mul (b3 z).2 h2.2 (by linarith [h2.1]) (by linarith)
        have m2 : (39 / 40) * ((299 / 100) * δ) ≤ a1 z * Real.sin (3 * δ) :=
          mul_le_mul (by linarith [(b1 z).1]) sin3 (by linarith) (by linarith [(b1 z).1])
        dsimp only [E1]
        rw [ht, Real.sin_neg]
        linarith [(b0 z).1]
      · change E2 z ≤ 0
        change z 2 = 0 at hi
        have ht : t' z = -(3 * δ) := by dsimp only [t']; rw [hi]; ring
        have h1 := cosb _ (bt z hz)
        have m1 : (1 - δ) * (1 - δ / 8) ≤ a1 z * Real.cos (t z) :=
          mul_le_mul (b1 z).1 h1.1 (by linarith) (by linarith [(b1 z).1])
        have m2 : (39 / 40) * ((299 / 100) * δ) ≤ a3 z * Real.sin (3 * δ) :=
          mul_le_mul (by linarith [(b3 z).1]) sin3 (by linarith) (by linarith [(b3 z).1])
        dsimp only [E2]
        rw [ht, Real.sin_neg]
        nlinarith [(b0 z).2])
    (fun z hz i hi => by
      fin_cases i
      · change 0 ≤ G z
        change z 0 = 1 at hi
        have := hhi ![φ z, φ z + t z, φ z + q z, φ z + t' z] (fun k => by rw [← hi]; exact near z hz k)
        simp only [G, a0, a1, a2, a3, hi]
        simpa using this
      · change 0 ≤ E1 z
        change z 1 = 1 at hi
        have ht : t z = 3 * δ := by dsimp only [t]; rw [hi]; ring
        have h2 := cosb _ (bt' z hz)
        have m1 : (1 - δ) * (1 - δ / 8) ≤ a3 z * Real.cos (t' z) :=
          mul_le_mul (b3 z).1 h2.1 (by linarith) (by linarith [(b3 z).1])
        have m2 : (39 / 40) * ((299 / 100) * δ) ≤ a1 z * Real.sin (3 * δ) :=
          mul_le_mul (by linarith [(b1 z).1]) sin3 (by linarith) (by linarith [(b1 z).1])
        dsimp only [E1]
        rw [ht]
        nlinarith [(b0 z).2]
      · change 0 ≤ E2 z
        change z 2 = 1 at hi
        have ht : t' z = 3 * δ := by dsimp only [t']; rw [hi]; ring
        have h1 := cosb _ (bt z hz)
        have m1 : a1 z * Real.cos (t z) ≤ (1 + δ) * 1 := mul_le_mul (b1 z).2 h1.2 (by linarith [h1.1]) (by linarith)
        have m2 : (39 / 40) * ((299 / 100) * δ) ≤ a3 z * Real.sin (3 * δ) :=
          mul_le_mul (by linarith [(b3 z).1]) sin3 (by linarith) (by linarith [(b3 z).1])
        dsimp only [E2]
        rw [ht]
        linarith [(b0 z).1])
  have g0 : G z = 0 := congrFun he 0
  have g1 : E1 z = 0 := congrFun he 1
  have g2 : E2 z = 0 := congrFun he 2
  have hX := bX z hz
  have ha2 : 0 < a2 z := by
    have := abs_le.1 (hrd 2 (φ z + q z)); dsimp only [a2]; linarith
  -- the fourth vertex has the right distance from its centre
  have hsq : X z ^ 2 + Y z ^ 2 = a2 z ^ 2 := by
    have s1 := Real.sin_sq_add_cos_sq (t z)
    have s2 := Real.sin_sq_add_cos_sq (t' z)
    simp only [G] at g0
    simp only [E1] at g1
    simp only [E2] at g2
    simp only [X, Y]
    generalize a0 z = A0 at *
    generalize a1 z = A1 at *
    generalize a2 z = A2 at *
    generalize a3 z = A3 at *
    generalize Real.sin (t z) = S1 at *
    generalize Real.cos (t z) = C1 at *
    generalize Real.sin (t' z) = S3 at *
    generalize Real.cos (t' z) = C3 at *
    have e3 : A3 * C3 = A0 - A1 * S1 := by linarith
    have e4 : A3 * S3 = A1 * C1 - A0 := by linarith
    have n3 : A3 ^ 2 = (A0 - A1 * S1) ^ 2 + (A1 * C1 - A0) ^ 2 := by
      rw [← e3, ← e4]; linear_combination (-A3 ^ 2) * s2
    have n2 : A2 ^ 2 = A1 ^ 2 + A3 ^ 2 - A0 ^ 2 := by linarith
    rw [n2, n3, e3, e4]
    linear_combination A1 ^ 2 * s1
  have hroot : √(1 + (Y z / X z) ^ 2) = a2 z / X z := by
    have h : 1 + (Y z / X z) ^ 2 = (a2 z / X z) ^ 2 := by
      have hXne : X z ≠ 0 := by linarith
      field_simp
      linarith
    rw [h, Real.sqrt_sq (div_nonneg ha2.le (by linarith))]
  have hXne : X z ≠ 0 := by linarith
  have k1 : a2 z * Real.cos (q z) = X z := by
    simp only [q]; rw [Real.cos_arctan, hroot]; field_simp
  have k2 : a2 z * Real.sin (q z) = Y z := by
    simp only [q]; rw [Real.sin_arctan, hroot]; field_simp
  refine ⟨z 0, ⟨hz.1 0, hz.2 0⟩, ![φ z, φ z + t z, φ z + q z, φ z + t' z], near z hz, rfl, ?_⟩
  let V : Fin 4 → Plane := ![strand (c 0) (a0 z) (φ z), strand (c 1) (a1 z) (φ z + t z),
    strand (c 2) (a2 z) (φ z + q z), strand (c 3) (a3 z) (φ z + t' z)]
  have hV : eqs V = 0 := by
    have p0 := congrFun hc 0; have p1 := congrFun hc 1; have p2 := congrFun hc 2; have p3 := congrFun hc 3
    simp [eqs] at p0 p1 p2 p3
    simp only [E1] at g1
    simp only [E2] at g2
    simp only [X] at k1
    simp only [Y] at k2
    funext i
    fin_cases i
    · simp [eqs, V, strand, Real.cos_add, Real.sin_add]
      linear_combination p0 + Real.cos (φ z) * g1 - Real.sin (φ z) * g2
    · simp [eqs, V, strand, Real.cos_add, Real.sin_add]
      linear_combination p1 + Real.sin (φ z) * g1 + Real.cos (φ z) * g2
    · simp [eqs, V, strand, Real.cos_add, Real.sin_add]
      linear_combination p2 + Real.cos (φ z) * k1 - Real.sin (φ z) * k2
    · simp [eqs, V, strand, Real.cos_add, Real.sin_add]
      linear_combination p3 + Real.sin (φ z) * k1 + Real.cos (φ z) * k2
  refine square_of_eqs hV fun h => ?_
  -- the centres are too far apart for the vertices to coincide
  have h1 : (c 0).1 + a0 z * Real.cos (φ z) = (c 1).1 + a1 z * Real.cos (φ z + t z) := congrArg Prod.fst h
  have h2 : (c 0).2 + a0 z * Real.sin (φ z) = (c 1).2 + a1 z * Real.sin (φ z + t z) := congrArg Prod.snd h
  have s1 := Real.sin_sq_add_cos_sq (φ z)
  have s2 := Real.sin_sq_add_cos_sq (φ z + t z)
  have hle : sqd (c 0) (c 1) ≤ 2 * (a0 z ^ 2 + a1 z ^ 2) := by
    have e1 : (c 0).1 - (c 1).1 = a1 z * Real.cos (φ z + t z) - a0 z * Real.cos (φ z) := by linarith
    have e2 : (c 0).2 - (c 1).2 = a1 z * Real.sin (φ z + t z) - a0 z * Real.sin (φ z) := by linarith
    simp only [sqd]
    rw [e1, e2]
    have i1 : a0 z ^ 2 = (a0 z * Real.cos (φ z)) ^ 2 + (a0 z * Real.sin (φ z)) ^ 2 := by linear_combination (-a0 z ^ 2) * s1
    have i2 : a1 z ^ 2 = (a1 z * Real.cos (φ z + t z)) ^ 2 + (a1 z * Real.sin (φ z + t z)) ^ 2 := by
      linear_combination (-a1 z ^ 2) * s2
    nlinarith [sq_nonneg (a1 z * Real.cos (φ z + t z) + a0 z * Real.cos (φ z)),
      sq_nonneg (a1 z * Real.sin (φ z + t z) + a0 z * Real.sin (φ z))]
  nlinarith [(b0 z).1, (b0 z).2, (b1 z).1, (b1 z).2]

/-- **A cap across linked coils.**  Three strands `c k + r k(φ) e^{iφ}`, `k = 1, 2, 3`, within `δ ≤ 1/40` of the unit circles about vertices of
a square `c` with side at least `3`, and the radial segment `ρ₀ ≤ ρ ≤ ρ₁` at the angle `φ₀` about `c 0`.  If
`ρ₀² ≤ r₁² - r₂² + r₃² ≤ ρ₁²` for all angles within `7 δ` of `φ₀`, then there is a square with one vertex on the segment and one on each strand. -/
theorem resonant_cap (hB : BrouwerBox 3) {c : Fin 4 → Plane} (hc : eqs c = 0) (hside : 9 ≤ sqd (c 0) (c 1))
    {r : Fin 4 → ℝ → ℝ} (hr : ∀ k, Continuous (r k)) {φ₀ ρ₀ ρ₁ δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ 1 / 40)
    (hrd : ∀ k φ, |r k φ - 1| ≤ δ) (hρ₀ : 1 - δ ≤ ρ₀) (hρ : ρ₀ ≤ ρ₁) (hρ₁ : ρ₁ ≤ 1 + δ)
    (hcap : ∀ u : Fin 4 → ℝ, (∀ k, |u k - φ₀| ≤ 7 * δ) →
      ρ₀ ^ 2 ≤ r 1 (u 1) ^ 2 - r 2 (u 2) ^ 2 + r 3 (u 3) ^ 2 ∧ r 1 (u 1) ^ 2 - r 2 (u 2) ^ 2 + r 3 (u 3) ^ 2 ≤ ρ₁ ^ 2) :
    ∃ ρ ∈ Icc ρ₀ ρ₁, ∃ u : Fin 4 → ℝ, (∀ k, |u k - φ₀| ≤ 7 * δ) ∧
      IsSquare4 (strand (c 0) ρ φ₀) (strand (c 1) (r 1 (u 1)) (u 1))
        (strand (c 2) (r 2 (u 2)) (u 2)) (strand (c 3) (r 3 (u 3)) (u 3)) := by
  let g : ℝ → ℝ := fun s => max ρ₀ (min ρ₁ (ρ₀ + s * (ρ₁ - ρ₀)))
  have hg : ∀ s, ρ₀ ≤ g s ∧ g s ≤ ρ₁ := fun s => ⟨le_max_left _ _, max_le hρ (min_le_left _ _)⟩
  have g0 : g 0 = ρ₀ := by simp [g, hρ]
  have g1 : g 1 = ρ₁ := by simp [g, hρ]
  obtain ⟨s, -, u, hu, -, hsq⟩ := resonant_path hB hc hside hr (p := fun _ => φ₀) (ρ := g) continuous_const
    (by dsimp only [g]; fun_prop) h0 hδ hrd (fun s => abs_le.2 ⟨by linarith [(hg s).1], by linarith [(hg s).2]⟩)
    (fun u hu => by rw [g0]; linarith [(hcap u hu).1]) (fun u hu => by rw [g1]; linarith [(hcap u hu).2])
  exact ⟨g s, hg s, u, hu, hsq⟩

end InscribedSquare.Strip

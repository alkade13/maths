module

public import Coil
public import Insertions

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The Trimming Theorem (Theorem 16.5)

A coil contains every shorter coil up to the tip, so shortening the coils of a square-free germ can only create
squares that use a new tip, and the angle of each new tip is free.

* `coil_subset`, `tip_near`: `Γ_{T'} ⊆ Γ_T ∪ tip`, and the tip is within `d T'` of the point `e^{iT'}` of the unit circle.
* `Phi`: the set `Φ_k(η)` of forbidden angles, defined with the *original* set only.
* `trimmed_square_free`: if every shortened coil has its new tip at an angle outside `Φ_k(η)` and `d T' < η`, then the
  trimmed set contains no square.
* `exists_admissible`: such angles exist, in a bounded range, as soon as no `Φ_k(η)` is the whole circle.

The files `TrimCurve.lean` (the trimmed sets are Jordan curves) and `TrimmingTheorem.lean` (length, final statement)
complete the proof.

No `sorry`; only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

open Real Set Filter Topology

namespace InscribedSquare

theorem IsSquare4.rotate {A B C D : Plane} (h : IsSquare4 A B C D) : IsSquare4 B C D A := by
  obtain ⟨u, v, h0, rfl, rfl, rfl⟩ := h
  refine ⟨-v, u, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    exact h0 (Prod.ext (by dsimp only; linarith) (by dsimp only; linarith))
  all_goals refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

namespace Trim

open Coil

/-- The orientation-preserving similarity `z ↦ p + R e^{iα} z`. -/
noncomputable def sim (p : Plane) (R α : ℝ) (z : Plane) : Plane :=
  (p.1 + R * (cos α * z.1 - sin α * z.2), p.2 + R * (sin α * z.1 + cos α * z.2))

theorem sqd_sim (p : Plane) (R α : ℝ) (z w : Plane) : sqd (sim p R α z) (sim p R α w) = R ^ 2 * sqd z w := by
  have h := sin_sq_add_cos_sq α
  simp only [sqd, sim]
  have : (p.1 + R * (cos α * z.1 - sin α * z.2) - (p.1 + R * (cos α * w.1 - sin α * w.2))) ^ 2 +
      (p.2 + R * (sin α * z.1 + cos α * z.2) - (p.2 + R * (sin α * w.1 + cos α * w.2))) ^ 2 =
      R ^ 2 * ((sin α ^ 2 + cos α ^ 2) * ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)) := by ring
  rw [this, h, one_mul]

theorem sim_square {p : Plane} {R α : ℝ} (hR : R ≠ 0) {A B C D : Plane}
    (h : IsSquare4 (sim p R α A) (sim p R α B) (sim p R α C) (sim p R α D)) : IsSquare4 A B C D := by
  obtain ⟨u, v, h0, e1, e2, e3⟩ := h
  have hs := sin_sq_add_cos_sq α
  have key : ∀ X Y : Plane, ∀ a b : ℝ, sim p R α Y = ((sim p R α X).1 + a, (sim p R α X).2 + b) →
      Y = (X.1 + (cos α * a + sin α * b) / R, X.2 + (cos α * b - sin α * a) / R) := by
    intro X Y a b h
    simp only [sim, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have i1 : a = R * (cos α * (Y.1 - X.1) - sin α * (Y.2 - X.2)) := by linarith
    have i2 : b = R * (sin α * (Y.1 - X.1) + cos α * (Y.2 - X.2)) := by linarith
    refine Prod.ext ?_ ?_ <;> dsimp only
    · have : cos α * a + sin α * b = R * ((sin α ^ 2 + cos α ^ 2) * (Y.1 - X.1)) := by rw [i1, i2]; ring
      rw [this, hs]; field_simp; ring
    · have : cos α * b - sin α * a = R * ((sin α ^ 2 + cos α ^ 2) * (Y.2 - X.2)) := by rw [i1, i2]; ring
      rw [this, hs]; field_simp; ring
  have k1 := key A B u v e1
  have k2 := key A C (u - v) (v + u) (by rw [e2]; refine Prod.ext ?_ ?_ <;> dsimp only <;> ring)
  have k3 := key A D (-v) u (by rw [e3]; refine Prod.ext ?_ ?_ <;> dsimp only; ring)
  refine ⟨(cos α * u + sin α * v) / R, (cos α * v - sin α * u) / R, ?_, k1, ?_, ?_⟩
  · intro h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    rw [div_eq_zero_iff, or_iff_left hR] at h1 h2
    have a1 : u = (sin α ^ 2 + cos α ^ 2) * u := by rw [hs, one_mul]
    have a2 : v = (sin α ^ 2 + cos α ^ 2) * v := by rw [hs, one_mul]
    refine h0 (Prod.ext ?_ ?_) <;> dsimp only
    · rw [a1]; linear_combination cos α * h1 - sin α * h2
    · rw [a2]; linear_combination sin α * h1 + cos α * h2
  · rw [k2]; refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · rw [k3]; refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

theorem sim_injective {p : Plane} {R α : ℝ} (hR : R ≠ 0) : Function.Injective (sim p R α) := by
  intro z w h
  have h1 := sqd_sim p R α z w
  rw [h, sqd_eq_zero.2 rfl] at h1
  exact sqd_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero 2 hR))

/-! ### A coil contains every shorter one, up to the tip -/

/-- The radial tip of `coil t`. -/
def tip (t : ℝ) : Set Plane := {v | ∃ δ, d (t + π) ≤ δ ∧ δ ≤ d t ∧ v = pt δ t}

theorem coil_subset {t T : ℝ} (h : t ≤ T) : coil t ⊆ coil T ∪ tip t := by
  rintro v (⟨x, hx, rfl⟩ | ⟨s, h0, h1, rfl⟩ | ⟨s, h0, h1, rfl⟩ | ⟨δ, h0, h1, rfl⟩)
  · exact Or.inl (Or.inl ⟨x, hx, rfl⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨s, h0, h1.trans h, rfl⟩))
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨s, h0, h1.trans (by linarith), rfl⟩)))
  · exact Or.inr ⟨δ, h0, h1, rfl⟩

theorem sqrt_near {δ : ℝ} (h : 0 ≤ δ) : 1 ≤ √(1 + δ) ∧ √(1 + δ) ≤ 1 + δ / 2 :=
  ⟨by rw [one_le_sqrt]; linarith, by
    have := sqrt_one_add_le (show -1 ≤ δ by linarith)
    linarith⟩

theorem sqd_pt (a b θ : ℝ) : sqd (pt a θ) (pt b θ) = (√(1 + a) - √(1 + b)) ^ 2 := by
  have h := sin_sq_add_cos_sq θ
  have : sqd (pt a θ) (pt b θ) = (sin θ ^ 2 + cos θ ^ 2) * (√(1 + a) - √(1 + b)) ^ 2 := by
    simp only [sqd, pt]; ring
  rw [this, h, one_mul]

theorem circle_pt (θ : ℝ) : pt 0 θ = (cos θ, sin θ) := by simp [pt]

/-- Two points on the segment from `e^{it}` to the outer end of the tip are closer than `η` if `d t < η`. -/
theorem tip_near {t η a b : ℝ} (hη : d t < η) (a0 : 0 ≤ a) (ha : a ≤ d t) (b0 : 0 ≤ b) (hb : b ≤ d t) :
    sqd (pt a t) (pt b t) < η ^ 2 := by
  rw [sqd_pt]
  obtain ⟨a1, a2⟩ := sqrt_near a0
  obtain ⟨b1, b2⟩ := sqrt_near b0
  have h0 := d_pos t
  apply sq_lt_sq'
  · linarith
  · linarith

/-! ### The forbidden angles and the set-level theorem -/

/-- `Φ(η)`: all angles `φ` for which there is a square with one vertex within `ηR` of `p + Re^{iφ}`, the other
vertices within `ηR` of `S`, and not all four vertices in `D`.  Only the original set `S` enters. -/
def Phi (S D : Set Plane) (p : Plane) (R η : ℝ) : Set ℝ :=
  {φ | ∃ A B C E : Plane, IsSquare4 A B C E ∧ sqd A (sim p R φ (1, 0)) < (η * R) ^ 2 ∧
    (∃ s ∈ S, sqd B s < (η * R) ^ 2) ∧ (∃ s ∈ S, sqd C s < (η * R) ^ 2) ∧ (∃ s ∈ S, sqd E s < (η * R) ^ 2) ∧
    ¬ (A ∈ D ∧ B ∈ D ∧ C ∈ D ∧ E ∈ D)}

theorem sim_circle (p : Plane) (R α t : ℝ) : sim p R α (pt 0 t) = sim p R (α + t) (1, 0) := by
  simp only [circle_pt, sim, cos_add, sin_add]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

variable {S : Set Plane} {p : ℕ → Plane} {R α T t : ℕ → ℝ} {D : ℕ → Set Plane} {η : ℝ}

/-- `S` carries in `D k` the coil `coil (T k)` of radius `R k`; the sets `D k ⊇ B(p k, 2 R k)` are disjoint. -/
structure Coils (S : Set Plane) (p : ℕ → Plane) (R α T : ℕ → ℝ) (D : ℕ → Set Plane) : Prop where
  R_pos : ∀ k, 0 < R k
  T_pos : ∀ k, 0 < T k
  disj : ∀ i j, i ≠ j → Disjoint (D i) (D j)
  big : ∀ k v, sqd v (p k) ≤ (2 * R k) ^ 2 → v ∈ D k
  eq : ∀ k, S ∩ D k = sim (p k) (R k) (α k) '' coil (T k) ∩ D k

theorem sqd_sim_centre (p : Plane) (R α : ℝ) (z : Plane) : sqd (sim p R α z) p = R ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by
  have h := sqd_sim p R α z (0, 0)
  have : sim p R α (0, 0) = p := by simp [sim]
  rw [this] at h
  rw [h]; simp [sqd]

theorem Coils.big' (h : Coils S p R α T D) (k : ℕ) (z : Plane) (hz : z.1 ^ 2 + z.2 ^ 2 ≤ 4) :
    sim (p k) (R k) (α k) z ∈ D k :=
  h.big k _ (by rw [sqd_sim_centre]; nlinarith [pow_pos (h.R_pos k) 2])

/-- `S` with the coil `coil (T k)` replaced by `coil (t k)` for all `k`. -/
noncomputable def trimmed (S : Set Plane) (p : ℕ → Plane) (R α t : ℕ → ℝ) (D : ℕ → Set Plane) : Set Plane :=
  (S \ ⋃ k, D k) ∪ ⋃ k, sim (p k) (R k) (α k) '' coil (t k) ∩ D k

/-- The admissible new lengths: either nothing changes, or the new tip is short and at an angle outside `Φ_k(η)`. -/
def Admissible (S : Set Plane) (p : ℕ → Plane) (R α T : ℕ → ℝ) (D : ℕ → Set Plane) (η : ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ k, t k = T k ∨ (0 < t k ∧ t k ≤ T k ∧ d (t k) < η ∧ α k + t k ∉ Phi S (D k) (p k) (R k) η)

/-- `V` is a point of the new tip of the `k`-th coil. -/
def NewTip (p : ℕ → Plane) (R α T t : ℕ → ℝ) (D : ℕ → Set Plane) (k : ℕ) (V : Plane) : Prop :=
  t k ≠ T k ∧ V ∈ D k ∧ ∃ z ∈ tip (t k), V = sim (p k) (R k) (α k) z

theorem mem_or_tip (h : Coils S p R α T D) (ht : ∀ k, t k ≤ T k) {V : Plane} (hV : V ∈ trimmed S p R α t D) :
    V ∈ S ∨ ∃ k, NewTip p R α T t D k V := by
  rcases hV with hV | hV
  · exact Or.inl hV.1
  · obtain ⟨k, ⟨z, hz, rfl⟩, hk⟩ := mem_iUnion.1 hV
    by_cases he : t k = T k
    · rw [he] at hz
      have : sim (p k) (R k) (α k) z ∈ S ∩ D k := by rw [h.eq]; exact ⟨⟨z, hz, rfl⟩, hk⟩
      exact Or.inl this.1
    rcases coil_subset (ht k) hz with hz | hz
    · have : sim (p k) (R k) (α k) z ∈ S ∩ D k := by rw [h.eq]; exact ⟨⟨z, hz, rfl⟩, hk⟩
      exact Or.inl this.1
    · exact Or.inr ⟨k, he, hk, z, hz, rfl⟩

theorem mem_of_trimmed (h : Coils S p R α T D) {V : Plane} (hV : V ∈ trimmed S p R α t D) {k : ℕ} (hk : V ∈ D k) :
    ∃ z ∈ coil (t k), V = sim (p k) (R k) (α k) z := by
  rcases hV with hV | hV
  · exact absurd (mem_iUnion.2 ⟨k, hk⟩) hV.2
  · obtain ⟨j, ⟨z, hz, rfl⟩, hj⟩ := mem_iUnion.1 hV
    by_cases e : j = k
    · subst e; exact ⟨z, hz, rfl⟩
    · exact absurd hk (disjoint_left.1 (h.disj j k e) hj)

/-- A point of a new tip is within `ηR` of the original set, `R` the radius of any coil that is not smaller. -/
theorem tip_near_S (h : Coils S p R α T D) (ha : Admissible S p R α T D η t) {j k : ℕ} (hjk : R j ≤ R k)
    {V : Plane} (hV : NewTip p R α T t D j V) : ∃ s ∈ S, sqd V s < (η * R k) ^ 2 := by
  obtain ⟨hne, -, z, ⟨δ, h0, h1, rfl⟩, rfl⟩ := hV
  obtain ⟨p0, p1, p2, -⟩ := (ha j).resolve_left hne
  have hz : pt (d (t j)) (t j) ∈ coil (T j) := Or.inr (Or.inl ⟨t j, p0.le, p1, rfl⟩)
  have hs : sim (p j) (R j) (α j) (pt (d (t j)) (t j)) ∈ S ∩ D j := by
    rw [h.eq]
    refine ⟨⟨_, hz, rfl⟩, h.big' j _ ?_⟩
    have e := sin_sq_add_cos_sq (t j)
    have : (pt (d (t j)) (t j)).1 ^ 2 + (pt (d (t j)) (t j)).2 ^ 2 = 1 + d (t j) := by
      have q := sq_sqrt (show 0 ≤ 1 + d (t j) by linarith [d_pos (t j)])
      simp only [pt, mul_pow, q]
      linear_combination (1 + d (t j)) * e
    rw [this]; linarith [d_le p0.le]
  refine ⟨_, hs.1, ?_⟩
  rw [sqd_sim, mul_pow, mul_comm]
  have h2 := tip_near p2 ((d_pos _).le.trans h0) h1 (d_pos _).le le_rfl
  have h3 := h.R_pos j
  have h4 : R j ^ 2 ≤ R k ^ 2 := pow_le_pow_left₀ h3.le hjk 2
  nlinarith [sqd_nonneg (pt δ (t j)) (pt (d (t j)) (t j)), pow_pos h3 2]

/-- Main step: no square on the trimmed set has a vertex on a new tip whose coil is the largest one involved. -/
theorem no_square_at_tip (h : Coils S p R α T D) (hT : ∀ k, 0 < t k) (ha : Admissible S p R α T D η t)
    {k : ℕ} {A B C E : Plane} (hA : NewTip p R α T t D k A) (mA : A ∈ trimmed S p R α t D)
    (mB : B ∈ trimmed S p R α t D) (mC : C ∈ trimmed S p R α t D) (mE : E ∈ trimmed S p R α t D)
    (nB : ∃ s ∈ S, sqd B s < (η * R k) ^ 2) (nC : ∃ s ∈ S, sqd C s < (η * R k) ^ 2)
    (nE : ∃ s ∈ S, sqd E s < (η * R k) ^ 2) : ¬ IsSquare4 A B C E := by
  intro hq
  obtain ⟨hne, -, z, ⟨δ, h0, h1, rfl⟩, rfl⟩ := hA
  obtain ⟨p0, p1, p2, p3⟩ := (ha k).resolve_left hne
  have hR := h.R_pos k
  have near : sqd (sim (p k) (R k) (α k) (pt δ (t k))) (sim (p k) (R k) (α k + t k) (1, 0)) < (η * R k) ^ 2 := by
    rw [← sim_circle, sqd_sim, mul_pow, mul_comm]
    have := tip_near p2 ((d_pos _).le.trans h0) h1 le_rfl (d_pos (t k)).le
    nlinarith [pow_pos hR 2]
  by_cases hin : sim (p k) (R k) (α k) (pt δ (t k)) ∈ D k ∧ B ∈ D k ∧ C ∈ D k ∧ E ∈ D k
  · obtain ⟨i1, i2, i3, i4⟩ := hin
    obtain ⟨a, ha', ea⟩ := mem_of_trimmed h mA i1
    obtain ⟨b, hb', rfl⟩ := mem_of_trimmed h mB i2
    obtain ⟨c, hc', rfl⟩ := mem_of_trimmed h mC i3
    obtain ⟨e, he', rfl⟩ := mem_of_trimmed h mE i4
    rw [ea] at hq
    exact coil_square_free (hT k) ha' hb' hc' he' (sim_square hR.ne' hq)
  · exact p3 ⟨_, B, C, E, hq, near, nB, nC, nE, hin⟩

/-- **Trimming, set level.**  Let `S` contain no square with all vertices in `U`, let it carry coils in disjoint sets
`D k`, and let the coils be shortened admissibly.  Then the trimmed set contains no square with all vertices in `U`. -/
theorem trimmed_square_free (h : Coils S p R α T D) (ha : Admissible S p R α T D η t) (hη : 0 < η) {U : Set Plane}
    (hS : ∀ A ∈ S ∩ U, ∀ B ∈ S ∩ U, ∀ C ∈ S ∩ U, ∀ E ∈ S ∩ U, ¬ IsSquare4 A B C E) :
    ∀ A ∈ trimmed S p R α t D ∩ U, ∀ B ∈ trimmed S p R α t D ∩ U, ∀ C ∈ trimmed S p R α t D ∩ U,
      ∀ E ∈ trimmed S p R α t D ∩ U, ¬ IsSquare4 A B C E := by
  rintro A ⟨mA, uA⟩ B ⟨mB, uB⟩ C ⟨mC, uC⟩ E ⟨mE, uE⟩ hq
  have hT : ∀ k, 0 < t k := fun k => (ha k).elim (fun e => e ▸ h.T_pos k) fun e => e.1
  have hle : ∀ k, t k ≤ T k := fun k => (ha k).elim (fun e => e.le) fun e => e.2.1
  -- every vertex gets a size: `0` on the original set, `R k` on a new tip
  have size : ∀ V ∈ trimmed S p R α t D, ∃ r : ℝ, (r = 0 ∧ V ∈ S) ∨ ∃ k, r = R k ∧ NewTip p R α T t D k V := by
    intro V hV
    rcases mem_or_tip h hle hV with hV | ⟨k, hk⟩
    · exact ⟨0, Or.inl ⟨rfl, hV⟩⟩
    · exact ⟨R k, Or.inr ⟨k, rfl, hk⟩⟩
  have close : ∀ {V : Plane} {r : ℝ} {k : ℕ}, r ≤ R k →
      ((r = 0 ∧ V ∈ S) ∨ ∃ k, r = R k ∧ NewTip p R α T t D k V) → ∃ s ∈ S, sqd V s < (η * R k) ^ 2 := by
    rintro V r k hr (⟨-, hV⟩ | ⟨j, rfl, hj⟩)
    · exact ⟨V, hV, by rw [sqd_eq_zero.2 rfl]; have := h.R_pos k; positivity⟩
    · exact tip_near_S h ha hr hj
  -- a vertex of maximal size
  have main : ∀ {A B C E : Plane} {a b c e : ℝ}, A ∈ trimmed S p R α t D → B ∈ trimmed S p R α t D →
      C ∈ trimmed S p R α t D → E ∈ trimmed S p R α t D → A ∈ U → B ∈ U → C ∈ U → E ∈ U →
      ((a = 0 ∧ A ∈ S) ∨ ∃ k, a = R k ∧ NewTip p R α T t D k A) →
      ((b = 0 ∧ B ∈ S) ∨ ∃ k, b = R k ∧ NewTip p R α T t D k B) →
      ((c = 0 ∧ C ∈ S) ∨ ∃ k, c = R k ∧ NewTip p R α T t D k C) →
      ((e = 0 ∧ E ∈ S) ∨ ∃ k, e = R k ∧ NewTip p R α T t D k E) →
      b ≤ a → c ≤ a → e ≤ a → ¬ IsSquare4 A B C E := by
    intro A B C E a b c e mA mB mC mE uA uB uC uE sA sB sC sE hb hc he
    rcases sA with ⟨rfl, hA⟩ | ⟨k, rfl, hA⟩
    · have on : ∀ {V : Plane} {r : ℝ}, r ≤ 0 → ((r = 0 ∧ V ∈ S) ∨ ∃ k, r = R k ∧ NewTip p R α T t D k V) → V ∈ S := by
        rintro V r hr (⟨-, hV⟩ | ⟨j, rfl, -⟩)
        · exact hV
        · exact absurd (h.R_pos j) (not_lt.2 hr)
      exact hS A ⟨hA, uA⟩ B ⟨on hb sB, uB⟩ C ⟨on hc sC, uC⟩ E ⟨on he sE, uE⟩
    · exact no_square_at_tip h hT ha hA mA mB mC mE (close hb sB) (close hc sC) (close he sE)
  obtain ⟨a, sA⟩ := size A mA
  obtain ⟨b, sB⟩ := size B mB
  obtain ⟨c, sC⟩ := size C mC
  obtain ⟨e, sE⟩ := size E mE
  rcases le_total a b with x1 | x1 <;> rcases le_total c e with x2 | x2
  · rcases le_total b e with x3 | x3
    · exact main mE mA mB mC uE uA uB uC sE sA sB sC (x1.trans x3) x3 x2 hq.rotate.rotate.rotate
    · exact main mB mC mE mA uB uC uE uA sB sC sE sA (x2.trans x3) x3 x1 hq.rotate
  · rcases le_total b c with x3 | x3
    · exact main mC mE mA mB uC uE uA uB sC sE sA sB x2 (x1.trans x3) x3 hq.rotate.rotate
    · exact main mB mC mE mA uB uC uE uA sB sC sE sA x3 (x2.trans x3) x1 hq.rotate
  · rcases le_total a e with x3 | x3
    · exact main mE mA mB mC uE uA uB uC sE sA sB sC x3 (x1.trans x3) x2 hq.rotate.rotate.rotate
    · exact main mA mB mC mE uA uB uC uE sA sB sC sE x1 (x2.trans x3) x3 hq
  · rcases le_total a c with x3 | x3
    · exact main mC mE mA mB uC uE uA uB sC sE sA sB x2 x3 (x1.trans x3) hq.rotate.rotate
    · exact main mA mB mC mE uA uB uC uE sA sB sC sE x1 x3 (x2.trans x3) hq

/-- An admissible choice of bounded new lengths exists as soon as no `Φ_k(η)` is the whole circle. -/
theorem exists_admissible (hη : 0 < η) (hT : ∀ k, 0 < T k)
    (hNR : ∀ k, ∃ φ : ℝ, ∀ m : ℤ, φ + m * (2 * π) ∉ Phi S (D k) (p k) (R k) η) :
    ∃ M : ℝ, ∃ t : ℕ → ℝ, Admissible S p R α T D η t ∧ ∀ k, 0 < t k ∧ t k ≤ M := by
  -- `M₀` with `d M₀ < η`
  obtain ⟨M₀, h0, hM⟩ : ∃ M₀ : ℝ, 0 < M₀ ∧ d M₀ < η := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / η)
    have hn0 : (0:ℝ) < n := lt_trans (by positivity) hn
    refine ⟨n, hn0, ?_⟩
    have e1 := d_drop (s := 0) (t := n) le_rfl hn0.le
    rw [d_zero, sub_zero] at e1
    have e2 := d_pos n
    have e3 : 1 < n * η := by rwa [div_lt_iff₀ hη] at hn
    have : d n * n < 1 := by linarith
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨M₀ + 2 * π, ?_⟩
  have step : ∀ k, ∃ s : ℝ, (s = T k ∨ (0 < s ∧ s ≤ T k ∧ d s < η ∧ α k + s ∉ Phi S (D k) (p k) (R k) η)) ∧
      0 < s ∧ s ≤ M₀ + 2 * π := by
    intro k
    by_cases hk : T k ≤ M₀ + 2 * π
    · exact ⟨T k, Or.inl rfl, hT k, hk⟩
    push Not at hk
    obtain ⟨φ, hφ⟩ := hNR k
    -- move `φ - α k` into `[M₀, M₀ + 2π)`
    obtain ⟨hs1, hs2⟩ := toIcoMod_mem_Ico two_pi_pos M₀ (φ - α k)
    have hs3 := toIcoMod_add_toIcoDiv_zsmul two_pi_pos M₀ (φ - α k)
    set s := toIcoMod two_pi_pos M₀ (φ - α k)
    refine ⟨s, Or.inr ⟨h0.trans_le hs1, (hs2.trans hk).le, (d_anti hs1).trans_lt hM, ?_⟩, h0.trans_le hs1, hs2.le⟩
    have := hφ (-(toIcoDiv two_pi_pos M₀ (φ - α k)))
    rw [zsmul_eq_mul] at hs3
    push_cast at this
    rwa [show φ + -(toIcoDiv two_pi_pos M₀ (φ - α k) : ℝ) * (2 * π) = α k + s by linarith] at this
  choose t h1 h2 using step
  exact ⟨t, h1, h2⟩

end Trim

end InscribedSquare

module

public import SinkFree
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.NormNum

/-!
# The exact number of squares of the cut-off sink

`arc n` is the polygon with vertices `1, μ, …, μⁿ, ωμⁿ, …, ωμ, ω`: the sink of `SinkFree.lean`, cut off at level
`n` by a chord, parametrised by `[0, 2n + 1]`.

* `sink_count`: for every `n ≥ 20` it has no square of type I and exactly three squares of type III.
* `sink_index_odd`: so the number of squares of type I or III is odd at every cut-off level.

Types are as in `LocalIndex.lean`.  Compare `symmetric_even`: for symmetric germs this number is even.
The base case `n = 20` is an exact enumeration by the kernel; the induction step uses `star_core`.
-/

@[expose] public section

open Set

namespace InscribedSquare.Sink

theorem isSquare4_of {A B C D : Plane} (h0 : B.1 - A.1 ≠ 0) (h1 : C = (B.1 - (B.2 - A.2), B.2 + (B.1 - A.1)))
    (h2 : D = (A.1 - (B.2 - A.2), A.2 + (B.1 - A.1))) : IsSquare4 A B C D := by
  refine ⟨B.1 - A.1, B.2 - A.2, fun h => h0 (congrArg Prod.fst h), ?_, ?_, ?_⟩
  · exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  · rw [h1]; exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  · rw [h2]

/-! ### The base case in integers -/

/-- Vertices of `arc 20`, multiplied by `160·17²⁰`. -/
def iv (j : ℕ) : ℤ × ℤ :=
  bif Nat.ble j 20 then (160 * (vi 20 j).1, 160 * (vi 20 j).2)
  else (32 * (-4 * (vi 20 (41 - j)).1 - 3 * (vi 20 (41 - j)).2), 32 * (3 * (vi 20 (41 - j)).1 - 4 * (vi 20 (41 - j)).2))

/-- The point with parameter `x` on edge `j`. -/
noncomputable def ip (j : ℕ) (x : ℝ) : Plane :=
  ((iv j).1 + x * ((iv (j+1)).1 - (iv j).1), (iv j).2 + x * ((iv (j+1)).2 - (iv j).2))

def ap (j : ℕ) : Pc := ⟨(iv j).1, (iv j).2, (iv (j+1)).1 - (iv j).1, (iv (j+1)).2 - (iv j).2, 0, 0, j, false⟩

/-- Edges `lo, …, lo + n - 1`. -/
def seg (lo : ℕ) : ℕ → List Pc
  | 0 => []
  | n + 1 => ap (lo + n) :: seg lo n

theorem mem_seg {lo j : ℕ} : ∀ n, lo ≤ j → j < lo + n → ap j ∈ seg lo n
  | 0, h1, h2 => absurd h2 (by omega)
  | n + 1, h1, h2 => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show j < (lo + n) + 1 from h2) with h | rfl
    · exact List.mem_cons_of_mem _ (mem_seg n h1 h)
    · exact List.mem_cons_self

/-- Edge numbers `i₁ ≤ i₂ ≤ i₃ ≤ i₄` are the only possible ones; two consecutive edges are excluded below; three
quadruples carry a square. -/
def okIII (i4 i3 i2 i1 : ℕ) : Bool :=
  !Nat.ble i1 i2 || !Nat.ble i2 i3 || Nat.ble i4 (i1 + 1) ||
    (Nat.beq i4 26 && Nat.beq i3 24 && Nat.beq i2 20 && Nat.beq i1 20) ||
    (Nat.beq i4 30 && Nat.beq i3 27 && Nat.beq i2 20 && Nat.beq i1 14) ||
    (Nat.beq i4 30 && Nat.beq i3 28 && Nat.beq i2 20 && Nat.beq i1 17)

def okI (i1 i2 i3 i4 : ℕ) : Bool := !Nat.ble i2 i3 || !Nat.ble i3 i4 || Nat.ble i4 (i1 + 1)

def ruleIII : Rule := fun a b dl cl => dl.all fun d => cl.all fun c => okIII a.k b.k c.k d.k
def ruleI : Rule := fun a b dl cl => dl.all fun d => cl.all fun c => okI a.k b.k c.k d.k

def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allLt n f

theorem allLt_get {f : ℕ → Bool} : ∀ {n : ℕ}, allLt n f = true → ∀ j < n, f j = true
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, h, j, hj => by
    unfold allLt at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact allLt_get h.2 j hj
    · exact h.1

set_option maxRecDepth 100000 in
theorem baseIII : (allLt 41 fun i => allLt (i + 1) fun j =>
    run ruleIII (ap i) (ap j) 31 ⟨0, Q, 0, Q⟩ (seg 0 (j + 1)) (seg 0 (j + 1))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem baseI : (allLt 41 fun j => allLt (j + 1) fun i =>
    run ruleI (ap i) (ap j) 31 ⟨0, Q, 0, Q⟩ (seg j (41 - j)) (seg j (41 - j))) = true := by decide +kernel

theorem corners : (allLt 40 fun j => !((((iv j).1 - (iv (j+1)).1) * ((iv (j+2)).2 - (iv (j+1)).2) -
    ((iv j).2 - (iv (j+1)).2) * ((iv (j+2)).1 - (iv (j+1)).1)) == 0)) = true := by decide +kernel

theorem ap_has {j : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (ap j).Has (ip j x).1 (ip j x).2 :=
  ⟨x, 0, 0, h0, h1, by simp [ap], by simp [ap], by simp [ap, ip], by simp [ap, ip]⟩

/-- Two consecutive edges contain no square. -/
theorem corner_free {i : ℕ} (hi : i ≤ 40) {A B C D : Plane}
    (h : ∀ z, z = A ∨ z = B ∨ z = C ∨ z = D → ∃ j x, i ≤ j ∧ j ≤ i + 1 ∧ j ≤ 40 ∧ 0 ≤ x ∧ x ≤ 1 ∧ z = ip j x) :
    ¬ IsSquare4 A B C D := by
  obtain ⟨m, hm, hmi, him⟩ : ∃ m, m < 40 ∧ m ≤ i ∧ (i + 1 ≤ 40 → i = m) ∧ i ≤ m + 1 := by
    rcases Nat.lt_or_ge i 40 with h | h
    · exact ⟨i, h, le_rfl, fun _ => rfl, by omega⟩
    · exact ⟨39, by norm_num, by omega, by omega, by omega⟩
  have hc := allLt_get corners m hm
  have hne : (((iv m).1 : ℝ) - (iv (m+1)).1) * ((iv (m+2)).2 - (iv (m+1)).2) -
      ((iv m).2 - (iv (m+1)).2) * ((iv (m+2)).1 - (iv (m+1)).1) ≠ 0 := by
    intro h0
    have : ((iv m).1 - (iv (m+1)).1) * ((iv (m+2)).2 - (iv (m+1)).2) -
      ((iv m).2 - (iv (m+1)).2) * ((iv (m+2)).1 - (iv (m+1)).1) = 0 := by exact_mod_cast h0
    rw [this] at hc; simp at hc
  have key : ∀ z, z = A ∨ z = B ∨ z = C ∨ z = D → z ∈ Angle ((iv (m+1)).1, (iv (m+1)).2)
      (((iv m).1 : ℝ) - (iv (m+1)).1, ((iv m).2 : ℝ) - (iv (m+1)).2)
      (((iv (m+2)).1 : ℝ) - (iv (m+1)).1, ((iv (m+2)).2 : ℝ) - (iv (m+1)).2) := by
    intro z hz
    obtain ⟨j, x, j1, j2, j3, x0, x1, rfl⟩ := h z hz
    have : j = m ∨ j = m + 1 := by omega
    rcases this with rfl | rfl
    · exact ⟨1 - x, by linarith, Or.inl (Prod.ext (by simp only [ip]; ring) (by simp only [ip]; ring))⟩
    · exact ⟨x, x0, Or.inr rfl⟩
  exact angle_no_square hne (key A (by tauto)) (key B (by tauto)) (key C (by tauto)) (key D (by tauto))

theorem square_eqs {A B C D : Plane} (h : IsSquare4 A B C D) :
    D.1 = A.1 - (B.2 - A.2) ∧ D.2 = A.2 + (B.1 - A.1) ∧ C.1 = B.1 - (B.2 - A.2) ∧ C.2 = B.2 + (B.1 - A.1) := by
  obtain ⟨u, v, -, e1, e2, e3⟩ := h
  rw [e2, e3, e1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> ring

theorem base_typeI {i1 i2 i3 i4 : ℕ} (h12 : i1 ≤ i2) (h23 : i2 ≤ i3) (h34 : i3 ≤ i4) (h4 : i4 ≤ 40)
    {x1 x2 x3 x4 : ℝ} (a1 : 0 ≤ x1 ∧ x1 ≤ 1) (a2 : 0 ≤ x2 ∧ x2 ≤ 1) (a3 : 0 ≤ x3 ∧ x3 ≤ 1) (a4 : 0 ≤ x4 ∧ x4 ≤ 1) :
    ¬ IsSquare4 (ip i1 x1) (ip i2 x2) (ip i3 x3) (ip i4 x4) := by
  intro h
  have hr := allLt_get (allLt_get baseI i2 (by omega)) i1 (by omega)
  obtain ⟨e1, e2, e3, e4⟩ := square_eqs h
  have hD := ap_has (j := i4) a4.1 a4.2
  have hC := ap_has (j := i3) a3.1 a3.2
  rw [e1, e2] at hD; rw [e3, e4] at hC
  obtain ⟨dl, cl, hcl, mD, mC⟩ := run_square hr (ap_has a1.1 a1.2) (ap_has a2.1 a2.2)
    (mem_seg (41 - i2) (h23.trans h34) (by omega)) hD (mem_seg (41 - i2) h23 (by omega)) hC
  have := List.all_eq_true.1 (List.all_eq_true.1 hcl _ mD) _ mC
  simp only [okI, ap, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at this
  rcases this with (this | this) | this
  · rw [Nat.ble_eq_true_of_le h23] at this; exact absurd this (by simp)
  · rw [Nat.ble_eq_true_of_le h34] at this; exact absurd this (by simp)
  · refine corner_free (i := i1) (by omega) ?_ h
    rintro z (rfl | rfl | rfl | rfl)
    · exact ⟨i1, x1, by omega, by omega, by omega, a1.1, a1.2, rfl⟩
    · exact ⟨i2, x2, by omega, by omega, by omega, a2.1, a2.2, rfl⟩
    · exact ⟨i3, x3, by omega, by omega, by omega, a3.1, a3.2, rfl⟩
    · exact ⟨i4, x4, by omega, by omega, by omega, a4.1, a4.2, rfl⟩

theorem base_typeIII {i1 i2 i3 i4 : ℕ} (h12 : i1 ≤ i2) (h23 : i2 ≤ i3) (h34 : i3 ≤ i4) (h4 : i4 ≤ 40)
    {x1 x2 x3 x4 : ℝ} (a1 : 0 ≤ x1 ∧ x1 ≤ 1) (a2 : 0 ≤ x2 ∧ x2 ≤ 1) (a3 : 0 ≤ x3 ∧ x3 ≤ 1) (a4 : 0 ≤ x4 ∧ x4 ≤ 1)
    (h : IsSquare4 (ip i4 x4) (ip i3 x3) (ip i2 x2) (ip i1 x1)) :
    (i4 = 26 ∧ i3 = 24 ∧ i2 = 20 ∧ i1 = 20) ∨ (i4 = 30 ∧ i3 = 27 ∧ i2 = 20 ∧ i1 = 14) ∨
      (i4 = 30 ∧ i3 = 28 ∧ i2 = 20 ∧ i1 = 17) := by
  have hr := allLt_get (allLt_get baseIII i4 (by omega)) i3 (by omega)
  obtain ⟨e1, e2, e3, e4⟩ := square_eqs h
  have hD := ap_has (j := i1) a1.1 a1.2
  have hC := ap_has (j := i2) a2.1 a2.2
  rw [e1, e2] at hD; rw [e3, e4] at hC
  obtain ⟨dl, cl, hcl, mD, mC⟩ := run_square hr (ap_has a4.1 a4.2) (ap_has a3.1 a3.2)
    (mem_seg (i3 + 1) (Nat.zero_le _) (by omega)) hD (mem_seg (i3 + 1) (Nat.zero_le _) (by omega)) hC
  have := List.all_eq_true.1 (List.all_eq_true.1 hcl _ mD) _ mC
  simp only [okIII, ap, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at this
  rcases this with ((((this | this) | this) | this) | this) | this
  · rw [Nat.ble_eq_true_of_le h12] at this; exact absurd this (by simp)
  · rw [Nat.ble_eq_true_of_le h23] at this; exact absurd this (by simp)
  · have := Nat.le_of_ble_eq_true this
    exfalso
    refine corner_free (i := i1) (by omega) ?_ h
    rintro z (rfl | rfl | rfl | rfl)
    · exact ⟨i4, x4, by omega, by omega, by omega, a4.1, a4.2, rfl⟩
    · exact ⟨i3, x3, by omega, by omega, by omega, a3.1, a3.2, rfl⟩
    · exact ⟨i2, x2, by omega, by omega, by omega, a2.1, a2.2, rfl⟩
    · exact ⟨i1, x1, by omega, by omega, by omega, a1.1, a1.2, rfl⟩
  · left; tauto
  · right; left; tauto
  · right; right; tauto

theorem iv14 : iv 14 = (-48649270319500000000000000, -230643523383375000000000000) := by decide +kernel
theorem iv15 : iv 15 = (24910503654375000000000000, -217817600138125000000000000) := by decide +kernel
theorem iv17 : iv 17 = (130293220593750000000000000, -137809496468750000000000000) := by decide +kernel
theorem iv18 : iv 18 = (155496811250000000000000000, -83275079062500000000000000) := by decide +kernel
theorem iv20 : iv 20 = (150832609375000000000000000, 23077875000000000000000000) := by decide +kernel
theorem iv21 : iv 21 = (-134512812500000000000000000, 72037265625000000000000000) := by decide +kernel
theorem iv24 : iv 24 = (-21548878593750000000000000, 188423529531250000000000000) := by decide +kernel
theorem iv25 : iv 25 = (42084143875000000000000000, 199518618843750000000000000) := by decide +kernel
theorem iv26 : iv 26 = (110762157159375000000000000, 189200382303125000000000000) := by decide +kernel
theorem iv27 : iv 27 = (177305530285625000000000000, 155325256515000000000000000) := by decide +kernel
theorem iv28 : iv 28 = (233662228106437500000000000, 98147881348187500000000000) := by decide +kernel
theorem iv29 : iv 29 = (271705752326950000000000000, 20665681418962500000000000) := by decide +kernel
theorem iv30 : iv 30 = (284166199055936250000000000, -71300960743821250000000000) := by decide +kernel
theorem iv31 : iv 31 = (265607196384155750000000000, -169343487637716000000000000) := by decide +kernel
theorem ip14 (x : ℝ) : ip 14 x = (-48649270319500000000000000 + x * (73559773973875000000000000), -230643523383375000000000000 + x * (12825923245250000000000000)) := by
  change ((((iv 14).1 : ℝ) + x * ((iv 15).1 - (iv 14).1)), (((iv 14).2 : ℝ) + x * ((iv 15).2 - (iv 14).2))) = _
  rw [iv14, iv15]; norm_num
theorem ip17 (x : ℝ) : ip 17 x = (130293220593750000000000000 + x * (25203590656250000000000000), -137809496468750000000000000 + x * (54534417406250000000000000)) := by
  change ((((iv 17).1 : ℝ) + x * ((iv 18).1 - (iv 17).1)), (((iv 17).2 : ℝ) + x * ((iv 18).2 - (iv 17).2))) = _
  rw [iv17, iv18]; norm_num
theorem ip20 (x : ℝ) : ip 20 x = (150832609375000000000000000 + x * (-285345421875000000000000000), 23077875000000000000000000 + x * (48959390625000000000000000)) := by
  change ((((iv 20).1 : ℝ) + x * ((iv 21).1 - (iv 20).1)), (((iv 20).2 : ℝ) + x * ((iv 21).2 - (iv 20).2))) = _
  rw [iv20, iv21]; norm_num
theorem ip24 (x : ℝ) : ip 24 x = (-21548878593750000000000000 + x * (63633022468750000000000000), 188423529531250000000000000 + x * (11095089312500000000000000)) := by
  change ((((iv 24).1 : ℝ) + x * ((iv 25).1 - (iv 24).1)), (((iv 24).2 : ℝ) + x * ((iv 25).2 - (iv 24).2))) = _
  rw [iv24, iv25]; norm_num
theorem ip26 (x : ℝ) : ip 26 x = (110762157159375000000000000 + x * (66543373126250000000000000), 189200382303125000000000000 + x * (-33875125788125000000000000)) := by
  change ((((iv 26).1 : ℝ) + x * ((iv 27).1 - (iv 26).1)), (((iv 26).2 : ℝ) + x * ((iv 27).2 - (iv 26).2))) = _
  rw [iv26, iv27]; norm_num
theorem ip27 (x : ℝ) : ip 27 x = (177305530285625000000000000 + x * (56356697820812500000000000), 155325256515000000000000000 + x * (-57177375166812500000000000)) := by
  change ((((iv 27).1 : ℝ) + x * ((iv 28).1 - (iv 27).1)), (((iv 27).2 : ℝ) + x * ((iv 28).2 - (iv 27).2))) = _
  rw [iv27, iv28]; norm_num
theorem ip28 (x : ℝ) : ip 28 x = (233662228106437500000000000 + x * (38043524220512500000000000), 98147881348187500000000000 + x * (-77482199929225000000000000)) := by
  change ((((iv 28).1 : ℝ) + x * ((iv 29).1 - (iv 28).1)), (((iv 28).2 : ℝ) + x * ((iv 29).2 - (iv 28).2))) = _
  rw [iv28, iv29]; norm_num
theorem ip30 (x : ℝ) : ip 30 x = (284166199055936250000000000 + x * (-18559002671780500000000000), -71300960743821250000000000 + x * (-98042526893894750000000000)) := by
  change ((((iv 30).1 : ℝ) + x * ((iv 31).1 - (iv 30).1)), (((iv 30).2 : ℝ) + x * ((iv 31).2 - (iv 30).2))) = _
  rw [iv30, iv31]; norm_num

/-- The square on the edges 20, 20, 24, 26. -/
theorem solve1 {X Y Z W : ℝ} (h : IsSquare4 (ip 26 X) (ip 24 Y) (ip 20 Z) (ip 20 W)) :
    X = (530029967100/900165200431) ∧ Y = (1451075775/3114758479) ∧
      Z = (5568127031/9509745000) ∧ W = (420371057/4754872500) := by
  obtain ⟨u, v, -, e1, e2, e3⟩ := h
  simp only [ip20, ip24, ip26, Prod.mk.injEq] at e1 e2 e3
  obtain ⟨a1, a2⟩ := e1; obtain ⟨b1, b2⟩ := e2; obtain ⟨c1, c2⟩ := e3
  have E1 := c1; have E2 := c2
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-((-1044467/252489538874626159667968750000000):ℝ)) * (c1 + a2) - ((-6087369/252489538874626159667968750000000):ℝ) * (c2 - a1) - ((418831267/137354309147796630859375000000000000):ℝ) * (b1 - a1 + a2) - ((2441034969/137354309147796630859375000000000000):ℝ) * (b2 - a2 - a1)
  · linear_combination (-((-2123401411/594093032646179199218750000000000000):ℝ)) * (c1 + a2) - ((-12375621177/594093032646179199218750000000000000):ℝ) * (c2 - a1) - ((347807511/74261629080772399902343750000000000):ℝ) * (b1 - a1 + a2) - ((2027093877/74261629080772399902343750000000000):ℝ) * (b2 - a2 - a1)
  · linear_combination (-((30289543/181383991241455078125000000000000000):ℝ)) * (c1 + a2) - ((58844567/60461330413818359375000000000000000):ℝ) * (c2 - a1) - ((272455703/90691995620727539062500000000000000):ℝ) * (b1 - a1 + a2) - ((-528928483/181383991241455078125000000000000000):ℝ) * (b2 - a2 - a1)
  · linear_combination (-((232119707/60461330413818359375000000000000000):ℝ)) * (c1 + a2) - ((176870011/90691995620727539062500000000000000):ℝ) * (c2 - a1) - ((-30289543/181383991241455078125000000000000000):ℝ) * (b1 - a1 + a2) - ((-58844567/60461330413818359375000000000000000):ℝ) * (b2 - a2 - a1)

theorem check1 : IsSquare4 (ip 26 (530029967100/900165200431)) (ip 24 (1451075775/3114758479))
    (ip 20 (5568127031/9509745000)) (ip 20 (420371057/4754872500)) := by
  refine isSquare4_of ?_ ?_ ?_ <;> simp only [ip20, ip24, ip26] <;> norm_num

/-- The square on the edges 14, 20, 27, 30. -/
theorem solve2 {X Y Z W : ℝ} (h : IsSquare4 (ip 30 X) (ip 27 Y) (ip 20 Z) (ip 14 W)) :
    X = (122663740724101300/138459528373725793) ∧ Y = (33605412517405/84546831899283) ∧
      Z = (3839483710459/4529362500000) ∧ W = (86596283626379/248667152644950) := by
  obtain ⟨u, v, -, e1, e2, e3⟩ := h
  simp only [ip14, ip20, ip27, ip30, Prod.mk.injEq] at e1 e2 e3
  obtain ⟨a1, a2⟩ := e1; obtain ⟨b1, b2⟩ := e2; obtain ⟨c1, c2⟩ := e3
  have E1 := c1; have E2 := c2
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-((9286181/3380359579436664868164062500000000):ℝ)) * (c1 + a2) - ((-106516991/6760719158873329736328125000000000):ℝ) * (c2 - a1) - ((3133401/466256493715402050781250000000000):ℝ) * (b1 - a1 + a2) - ((18262107/466256493715402050781250000000000):ℝ) * (b2 - a2 - a1)
  · linear_combination (-((-32989429/129008227385380554199218750000000000):ℝ)) * (c1 + a2) - ((378404719/258016454770761108398437500000000000):ℝ) * (c2 - a1) - ((76246091/8897119130026245117187500000000000):ℝ) * (b1 - a1 + a2) - ((148125979/2965706376675415039062500000000000):ℝ) * (b2 - a2 - a1)
  · linear_combination (-((36133/34556293487548828125000000000000):ℝ)) * (c1 + a2) - ((-414463/69112586975097656250000000000000):ℝ) * (c2 - a1) - ((332269/138225173950195312500000000000000):ℝ) * (b1 - a1 + a2) - ((-197051/30716705322265625000000000000000):ℝ) * (b2 - a2 - a1)
  · linear_combination (-((-550869691/30354877031854248046875000000000000):ℝ)) * (c1 + a2) - ((792689363/30354877031854248046875000000000000):ℝ) * (c2 - a1) - ((-1044467/261679974412536621093750000000000):ℝ) * (b1 - a1 + a2) - ((-2029123/87226658137512207031250000000000):ℝ) * (b2 - a2 - a1)

theorem check2 : IsSquare4 (ip 30 (122663740724101300/138459528373725793)) (ip 27 (33605412517405/84546831899283))
    (ip 20 (3839483710459/4529362500000)) (ip 14 (86596283626379/248667152644950)) := by
  refine isSquare4_of ?_ ?_ ?_ <;> simp only [ip14, ip20, ip27, ip30] <;> norm_num

/-- The square on the edges 17, 20, 28, 30. -/
theorem solve3 {X Y Z W : ℝ} (h : IsSquare4 (ip 30 X) (ip 28 Y) (ip 20 Z) (ip 17 W)) :
    X = (981538060308542100/10991497942460349931) ∧ Y = (19114628232598275/38032864852803979) ∧
      Z = (15672640698001/119853262500000) ∧ W = (172078097093117/334830064337500) := by
  obtain ⟨u, v, -, e1, e2, e3⟩ := h
  simp only [ip17, ip20, ip28, ip30, Prod.mk.injEq] at e1 e2 e3
  obtain ⟨a1, a2⟩ := e1; obtain ⟨b1, b2⟩ := e2; obtain ⟨c1, c2⟩ := e3
  have E1 := c1; have E2 := c2
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-((-899723537/67086779433962096746826171875000000):ℝ)) * (c1 + a2) - ((415815641/67086779433962096746826171875000000):ℝ) * (c2 - a1) - ((-260072283/37013395549772191308593750000000000):ℝ) * (b1 - a1 + a2) - ((-1515754881/37013395549772191308593750000000000):ℝ) * (b2 - a2 - a1)
  · linear_combination (-((-5513071069/4642683697852048217773437500000000000):ℝ)) * (c1 + a2) - ((2547917317/4642683697852048217773437500000000000):ℝ) * (c2 - a1) - ((-374963653/40023135326310760498046875000000000):ℝ) * (b1 - a1 + a2) - ((-2185365471/40023135326310760498046875000000000):ℝ) * (b2 - a2 - a1)
  · linear_combination (-((-6038413/1463052520751953125000000000000000):ℝ)) * (c1 + a2) - ((2790709/1463052520751953125000000000000000):ℝ) * (c2 - a1) - ((1190759/243842086791992187500000000000000):ℝ) * (b1 - a1 + a2) - ((11756953/1463052520751953125000000000000000):ℝ) * (b2 - a2 - a1)
  · linear_combination (-((153015879/8174562117614746093750000000000000):ℝ)) * (c1 + a2) - ((-110307511/4087281058807373046875000000000000):ℝ) * (c2 - a1) - ((1044467/281881452331542968750000000000000):ℝ) * (b1 - a1 + a2) - ((6087369/281881452331542968750000000000000):ℝ) * (b2 - a2 - a1)

theorem check3 : IsSquare4 (ip 30 (981538060308542100/10991497942460349931)) (ip 28 (19114628232598275/38032864852803979))
    (ip 20 (15672640698001/119853262500000)) (ip 17 (172078097093117/334830064337500)) := by
  refine isSquare4_of ?_ ?_ ?_ <;> simp only [ip17, ip20, ip28, ip30] <;> norm_num

/-! ### The cut-off sink -/

/-- Vertices `1, μ, …, μⁿ, ωμⁿ, …, ωμ, ω`. -/
noncomputable def vtx (n j : ℕ) : Plane := if j ≤ n then T^[j] (1, 0) else T^[2 * n + 1 - j] (-4/5, 3/5)

/-- The cut-off sink, parametrised by `[0, 2n + 1]`. -/
noncomputable def arc (n : ℕ) (t : ℝ) : Plane :=
  ((vtx n ⌊t⌋₊).1 + (t - ⌊t⌋₊) * ((vtx n (⌊t⌋₊ + 1)).1 - (vtx n ⌊t⌋₊).1),
    (vtx n ⌊t⌋₊).2 + (t - ⌊t⌋₊) * ((vtx n (⌊t⌋₊ + 1)).2 - (vtx n ⌊t⌋₊).2))

/-- Squares of type I: the counter-clockwise order is the order of the parameters. -/
def squaresI (n : ℕ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 ≤ 2 * n + 1 ∧
    IsSquare4 (arc n q.1) (arc n q.2.1) (arc n q.2.2.1) (arc n q.2.2.2)}

/-- Squares of type III: the clockwise order is the order of the parameters. -/
def squaresIII (n : ℕ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ q.2.2.2 ≤ 2 * n + 1 ∧
    IsSquare4 (arc n q.2.2.2) (arc n q.2.2.1) (arc n q.2.1) (arc n q.1)}

theorem arc_on (n j : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    arc n (j + x) = ((vtx n j).1 + x * ((vtx n (j+1)).1 - (vtx n j).1),
      (vtx n j).2 + x * ((vtx n (j+1)).2 - (vtx n j).2)) := by
  rcases lt_or_eq_of_le h1 with h | rfl
  · have : ⌊(j:ℝ) + x⌋₊ = j := by
      rw [Nat.floor_eq_iff (by positivity)]; constructor <;> linarith
    unfold arc; rw [this]; simp
  · have : ⌊(j:ℝ) + 1⌋₊ = j + 1 := by
      rw [Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith
    unfold arc; rw [this]; push_cast; simp

/-- Edge number of a parameter in `[0, m + 1]`. -/
noncomputable def idx (m : ℕ) (t : ℝ) : ℕ := min ⌊t⌋₊ m

theorem idx_spec {m : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ m + 1) :
    idx m t ≤ m ∧ 0 ≤ t - idx m t ∧ t - idx m t ≤ 1 := by
  have h2 := Nat.floor_le h0
  have h3 := Nat.lt_floor_add_one t
  unfold idx
  rcases le_total ⌊t⌋₊ m with h | h
  · rw [min_eq_left h]; exact ⟨h, by linarith, by linarith⟩
  · rw [min_eq_right h]
    have : (m:ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast h
    exact ⟨le_rfl, by linarith, by linarith⟩

theorem idx_mono {m : ℕ} {s t : ℝ} (h : s ≤ t) : idx m s ≤ idx m t := min_le_min_right _ (Nat.floor_mono h)

theorem square_smul {c : ℝ} (hc : c ≠ 0) {A B C D : Plane} :
    IsSquare4 (c * A.1, c * A.2) (c * B.1, c * B.2) (c * C.1, c * C.2) (c * D.1, c * D.2) ↔ IsSquare4 A B C D := by
  constructor
  · rintro ⟨u, v, h0, e1, e2, e3⟩
    simp only [Prod.mk.injEq] at e1 e2 e3
    refine ⟨u / c, v / c, fun h => h0 ?_, ?_, ?_, ?_⟩
    · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Prod.ext ((div_eq_zero_iff.1 h1).resolve_right hc) ((div_eq_zero_iff.1 h2).resolve_right hc)
    all_goals refine Prod.ext ?_ ?_ <;> dsimp only <;> refine mul_left_cancel₀ hc ?_ <;> field_simp <;> linarith
  · rintro ⟨u, v, h0, rfl, rfl, rfl⟩
    refine ⟨c * u, c * v, fun h => h0 ?_, ?_, ?_, ?_⟩
    · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      exact Prod.ext ((mul_eq_zero.1 h1).resolve_left hc) ((mul_eq_zero.1 h2).resolve_left hc)
    all_goals refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-- The integer data are the vertices of `arc 20`. -/
theorem iv_cast {j : ℕ} (hj : j ≤ 41) :
    ((iv j).1 : ℝ) = sc 20 * (vtx 20 j).1 ∧ ((iv j).2 : ℝ) = sc 20 * (vtx 20 j).2 := by
  unfold iv vtx
  rcases le_or_gt j 20 with h | h
  · rw [ite_eq_left h, Nat.ble_eq_true_of_le h, Bool.cond_true]
    obtain ⟨a1, a2⟩ := vi_cast h
    rw [T_iter]; push_cast; rw [a1, a2]; unfold sc
    constructor <;> (simp only [mul_one, mul_zero, sub_zero, add_zero]; ring)
  · have hb : Nat.ble j 20 = false := by
      cases hb : Nat.ble j 20 with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
    rw [ite_eq_right (by omega), hb, Bool.cond_false]
    obtain ⟨a1, a2⟩ := vi_cast (M := 20) (k := 41 - j) (by omega)
    rw [T_iter]; push_cast; rw [a1, a2]; unfold sc
    constructor <;> ring

theorem sc_ne (M : ℕ) : sc M ≠ 0 := by unfold sc; positivity

theorem arc_ip {j : ℕ} (hj : j ≤ 40) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ip j x = (sc 20 * (arc 20 (j + x)).1, sc 20 * (arc 20 (j + x)).2) := by
  rw [arc_on 20 j h0 h1]
  obtain ⟨a1, a2⟩ := iv_cast (j := j) (by omega)
  obtain ⟨b1, b2⟩ := iv_cast (j := j + 1) (by omega)
  unfold ip
  rw [a1, a2, b1, b2]
  exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

theorem arc_idx {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 * (20:ℕ) + 1) :
    idx 40 t ≤ 40 ∧ 0 ≤ t - idx 40 t ∧ t - idx 40 t ≤ 1 ∧
      ip (idx 40 t) (t - idx 40 t) = (sc 20 * (arc 20 t).1, sc 20 * (arc 20 t).2) := by
  obtain ⟨a, b, c⟩ := idx_spec (m := 40) h0 (by push_cast at h1 ⊢; linarith)
  refine ⟨a, b, c, ?_⟩
  rw [arc_ip a b c]; simp

theorem base_I : squaresI 20 = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨t1, t2, t3, t4⟩ ⟨h0, h1, h2, h3, h4, h⟩
  dsimp only at h0 h1 h2 h3 h4 h
  obtain ⟨a1, b1, c1, e1⟩ := arc_idx h0 (by linarith)
  obtain ⟨a2, b2, c2, e2⟩ := arc_idx (t := t2) (by linarith) (by linarith)
  obtain ⟨a3, b3, c3, e3⟩ := arc_idx (t := t3) (by linarith) (by linarith)
  obtain ⟨a4, b4, c4, e4⟩ := arc_idx (t := t4) (by linarith) (by linarith)
  rw [← square_smul (sc_ne 20), ← e1, ← e2, ← e3, ← e4] at h
  exact base_typeI (idx_mono h1.le) (idx_mono h2.le) (idx_mono h3.le) a4 ⟨b1, c1⟩ ⟨b2, c2⟩ ⟨b3, c3⟩ ⟨b4, c4⟩ h

/-- The parameters of the three squares on `arc 20`. -/
noncomputable def sol₁ : ℝ × ℝ × ℝ × ℝ :=
  (20 + (420371057/4754872500), 20 + (5568127031/9509745000), 24 + (1451075775/3114758479), 26 + (530029967100/900165200431))
noncomputable def sol₂ : ℝ × ℝ × ℝ × ℝ :=
  (14 + (86596283626379/248667152644950), 20 + (3839483710459/4529362500000), 27 + (33605412517405/84546831899283), 30 + (122663740724101300/138459528373725793))
noncomputable def sol₃ : ℝ × ℝ × ℝ × ℝ :=
  (17 + (172078097093117/334830064337500), 20 + (15672640698001/119853262500000), 28 + (19114628232598275/38032864852803979), 30 + (981538060308542100/10991497942460349931))

theorem base_III : squaresIII 20 = {sol₁, sol₂, sol₃} := by
  ext ⟨t1, t2, t3, t4⟩
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h⟩
    dsimp only at h0 h1 h2 h3 h4 h
    obtain ⟨a1, b1, c1, e1⟩ := arc_idx h0 (by linarith)
    obtain ⟨a2, b2, c2, e2⟩ := arc_idx (t := t2) (by linarith) (by linarith)
    obtain ⟨a3, b3, c3, e3⟩ := arc_idx (t := t3) (by linarith) (by linarith)
    obtain ⟨a4, b4, c4, e4⟩ := arc_idx (t := t4) (by linarith) (by linarith)
    rw [← square_smul (sc_ne 20), ← e1, ← e2, ← e3, ← e4] at h
    rcases base_typeIII (idx_mono h1.le) (idx_mono h2.le) (idx_mono h3.le) a4 ⟨b1, c1⟩ ⟨b2, c2⟩ ⟨b3, c3⟩ ⟨b4, c4⟩ h
      with ⟨i4, i3, i2, i1⟩ | ⟨i4, i3, i2, i1⟩ | ⟨i4, i3, i2, i1⟩ <;> rw [i4, i3, i2, i1] at h
    · obtain ⟨x4, x3, x2, x1⟩ := solve1 h
      left; push_cast at x1 x2 x3 x4
      simp only [sol₁, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · obtain ⟨x4, x3, x2, x1⟩ := solve2 h
      right; left; push_cast at x1 x2 x3 x4
      simp only [sol₂, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · obtain ⟨x4, x3, x2, x1⟩ := solve3 h
      right; right; push_cast at x1 x2 x3 x4
      simp only [sol₃, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · have mk : ∀ {i1 i2 i3 i4 : ℕ} {x1 x2 x3 x4 : ℝ}, i4 ≤ 40 → i3 ≤ 40 → i2 ≤ 40 → i1 ≤ 40 →
        (0 ≤ x1 ∧ x1 ≤ 1) → (0 ≤ x2 ∧ x2 ≤ 1) → (0 ≤ x3 ∧ x3 ≤ 1) → (0 ≤ x4 ∧ x4 ≤ 1) →
        ((i1:ℝ) + x1 < i2 + x2) → ((i2:ℝ) + x2 < i3 + x3) → ((i3:ℝ) + x3 < i4 + x4) →
        IsSquare4 (ip i4 x4) (ip i3 x3) (ip i2 x2) (ip i1 x1) →
        ((i1:ℝ) + x1, (i2:ℝ) + x2, (i3:ℝ) + x3, (i4:ℝ) + x4) ∈ squaresIII 20 := by
      intro i1 i2 i3 i4 x1 x2 x3 x4 a4 a3 a2 a1 b1 b2 b3 b4 l1 l2 l3 h
      have : (i4:ℝ) ≤ 40 := by exact_mod_cast a4
      refine ⟨by have := b1.1; positivity, l1, l2, l3, by push_cast; linarith [b4.2], ?_⟩
      rw [arc_ip a4 b4.1 b4.2, arc_ip a3 b3.1 b3.2, arc_ip a2 b2.1 b2.2, arc_ip a1 b1.1 b1.2,
        square_smul (sc_ne 20)] at h
      exact h
    rintro (h | h | h) <;> rw [h]
    · have := mk (i1 := 20) (i2 := 20) (i3 := 24) (i4 := 26) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by constructor <;> norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num) check1
      exact_mod_cast this
    · have := mk (i1 := 14) (i2 := 20) (i3 := 27) (i4 := 30) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by constructor <;> norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num) check2
      exact_mod_cast this
    · have := mk (i1 := 17) (i2 := 20) (i3 := 28) (i4 := 30) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by constructor <;> norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num) check3
      exact_mod_cast this

theorem base_card : (squaresIII 20).ncard = 3 := by
  rw [base_III, ncard_eq_three]
  refine ⟨sol₁, sol₂, sol₃, ?_, ?_, ?_, rfl⟩ <;>
    (intro h; have := congrArg Prod.fst h; simp only [sol₁, sol₂, sol₃] at this; norm_num at this)

/-! ### Induction on the cut-off level -/

/-- A point of an edge of level `k`, or of the chord at a level `≥ 21`. -/
def Near (z : Plane) : Prop :=
  (∃ k, z ∈ T^[k] '' E₁) ∨ (∃ k, z ∈ T^[k] '' E₂) ∨ ∃ k, 21 ≤ k ∧ ∃ x : Plane, x.1 ^ 2 + x.2 ^ 2 ≤ 1 ^ 2 ∧ z = T^[k] x

/-- No square of a cut-off sink has a vertex on an edge of level `0`. -/
theorem outer_free {A B C D : Plane} (hA : A ∈ E₁ ∨ A ∈ E₂) (hB : Near B) (hC : Near C) (hD : Near D) :
    ¬ IsSquare4 A B C D := by
  intro h
  have key : ∀ {z : Plane}, Near z → ∃ s k, Loc 21 s k z ∧ (s = 1 → z ∈ T^[k] '' E₁) ∧ (s = 2 → z ∈ T^[k] '' E₂) := by
    rintro z (⟨k, x, hx, rfl⟩ | ⟨k, x, hx, rfl⟩ | ⟨k, hk, x, hx, rfl⟩)
    · rcases lt_or_ge k 21 with hk | hk
      · exact ⟨1, k, loc_first hk (Or.inl hx), fun _ => ⟨x, hx, rfl⟩, fun h => absurd h (by norm_num)⟩
      · exact ⟨0, 21, loc_deep (by norm_num) hk (E₁_norm (Or.inl hx)), fun h => absurd h (by norm_num),
          fun h => absurd h (by norm_num)⟩
    · rcases lt_or_ge k 21 with hk | hk
      · exact ⟨2, k, loc_second hk hx, fun h => absurd h (by norm_num), fun _ => ⟨x, hx, rfl⟩⟩
      · exact ⟨0, 21, loc_deep (by norm_num) hk (E₂_norm hx), fun h => absurd h (by norm_num),
          fun h => absurd h (by norm_num)⟩
    · exact ⟨0, 21, loc_deep (by norm_num) hk hx, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
  obtain ⟨sB, kB, lB, xB, yB⟩ := key hB
  obtain ⟨sC, kC, lC, xC, yC⟩ := key hC
  obtain ⟨sD, kD, lD, xD, yD⟩ := key hD
  have two : ∀ {z : Plane} {k : ℕ} {S : Set Plane}, k ≤ 1 → z ∈ T^[k] '' S → z ∈ S ∨ z ∈ T '' S := by
    intro z k S hk hz
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · left; simpa using hz
    · right; simpa using hz
  have fin : ∀ {s : ℕ}, (s = 1 ∨ s = 2) → Loc 21 s 0 A →
      (sB = s ∧ kB ≤ 1) ∧ (sC = s ∧ kC ≤ 1) ∧ sD = s ∧ kD ≤ 1 := by
    intro s hs lA
    rcases star_core hs h lA lB lC lD with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ | ⟨h1, h2, h3, -⟩
    · exact ⟨⟨h1, h2 ▸ zero_le_one⟩, ⟨h3, h4 ▸ zero_le_one⟩, h5, h6 ▸ zero_le_one⟩
    · exact ⟨h1, h2, h3⟩
  rcases hA with hA | hA
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := fin (Or.inl rfl) (loc_first (k := 0) (by norm_num) (Or.inl hA))
    exact angle_no_square (by norm_num) (corner₁ (Or.inl hA)) (corner₁ (two h2 (xB h1))) (corner₁ (two h4 (xC h3)))
      (corner₁ (two h6 (xD h5))) h
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := fin (Or.inr rfl) (loc_second (k := 0) (by norm_num) hA)
    exact angle_no_square (by norm_num) (corner₂ (Or.inl hA)) (corner₂ (two h2 (yB h1))) (corner₂ (two h4 (yC h3)))
      (corner₂ (two h6 (yD h5))) h

theorem edge₁ (k : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (((T^[k] (1, 0)).1 + x * ((T^[k+1] (1, 0)).1 - (T^[k] (1, 0)).1),
      (T^[k] (1, 0)).2 + x * ((T^[k+1] (1, 0)).2 - (T^[k] (1, 0)).2)) : Plane) ∈ T^[k] '' E₁ := by
  refine ⟨(1 - 2 * x / 17, 5 * x / 17), ⟨x, h0, h1, rfl⟩, ?_⟩
  rw [T_iter, T_iter, T_iter]; simp only [pw]; push_cast
  refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [pow_succ] <;> field_simp <;> ring

theorem edge₂ (k : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (((T^[k+1] (-4/5, 3/5)).1 + x * ((T^[k] (-4/5, 3/5)).1 - (T^[k+1] (-4/5, 3/5)).1),
      (T^[k+1] (-4/5, 3/5)).2 + x * ((T^[k] (-4/5, 3/5)).2 - (T^[k+1] (-4/5, 3/5)).2)) : Plane) ∈ T^[k] '' E₂ := by
  refine ⟨(-4/5 - 7 * (1 - x) / 85, 3/5 - 26 * (1 - x) / 85), ⟨1 - x, by linarith, by linarith, rfl⟩, ?_⟩
  rw [T_iter, T_iter, T_iter]; simp only [pw]; push_cast
  refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [pow_succ] <;> field_simp <;> ring

theorem arc_edge {n j : ℕ} (hn : 21 ≤ n) (hj : j ≤ 2 * n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Near (arc n (j + x)) ∧ (j = 0 → arc n (j + x) ∈ E₁) ∧ (j = 2 * n → arc n (j + x) ∈ E₂) := by
  rw [arc_on n j h0 h1]
  unfold vtx
  rcases Nat.lt_trichotomy j n with h | rfl | h
  · rw [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)]
    have := edge₁ j h0 h1
    refine ⟨Or.inl ⟨j, this⟩, ?_, fun h' => by omega⟩
    rintro rfl; simpa using this
  · rw [ite_eq_left le_rfl, ite_eq_right (by omega), show 2 * j + 1 - (j + 1) = j by omega]
    refine ⟨Or.inr (Or.inr ⟨j, hn, (1 - 9/5 * x, 3/5 * x), ?_, ?_⟩), fun h' => by omega, fun h' => by omega⟩
    · dsimp only; nlinarith
    · rw [T_iter, T_iter, T_iter]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, 2 * n + 1 - j = k + 1 := ⟨2 * n - j, by omega⟩
    rw [hk, show 2 * n + 1 - (j + 1) = k by omega]
    have := edge₂ k h0 h1
    refine ⟨Or.inr (Or.inl ⟨k, this⟩), fun h' => by omega, fun h' => ?_⟩
    have : k = 0 := by omega
    subst this; simpa using edge₂ 0 h0 h1

theorem arc_near {n : ℕ} (hn : 21 ≤ n) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 * n + 1) :
    Near (arc n t) ∧ (t ≤ 1 → arc n t ∈ E₁) ∧ (2 * n ≤ t → arc n t ∈ E₂) := by
  obtain ⟨a, b, c⟩ := idx_spec (m := 2 * n) h0 (by push_cast; linarith)
  obtain ⟨h2, -, -⟩ := arc_edge hn a b c
  rw [add_sub_cancel] at h2
  refine ⟨h2, fun h => ?_, fun h => ?_⟩
  · have := (arc_edge hn (Nat.zero_le _) h0 h).2.1 rfl
    simpa using this
  · have := (arc_edge hn le_rfl (x := t - 2 * n) (by linarith) (by linarith)).2.2 rfl
    simpa using this

theorem vtx_shift {n j : ℕ} (hj : j ≤ 2 * n + 1) : vtx (n + 1) (j + 1) = T (vtx n j) := by
  unfold vtx
  rcases le_or_gt j n with h | h
  · rw [ite_eq_left h, ite_eq_left (by omega), Function.iterate_succ_apply']
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ← Function.iterate_succ_apply' T]
    congr 2; omega

theorem arc_shift {n : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 * n + 1) : arc (n + 1) (t + 1) = T (arc n t) := by
  obtain ⟨a, b, c⟩ := idx_spec (m := 2 * n) h0 (by push_cast; linarith)
  have e1 := arc_on n (idx (2 * n) t) b c
  have e2 := arc_on (n + 1) (idx (2 * n) t + 1) b c
  rw [add_sub_cancel] at e1
  rw [show (((idx (2 * n) t + 1 : ℕ) : ℝ) + (t - idx (2 * n) t)) = t + 1 by push_cast; ring] at e2
  rw [e1, e2, vtx_shift (by omega), vtx_shift (by omega)]
  simp only [T, rotScale]
  exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

theorem T_square' {A B C D : Plane} (h : IsSquare4 A B C D) : IsSquare4 (T A) (T B) (T C) (T D) :=
  h.rotScale fun h => by have := congrArg Prod.fst h; norm_num at this

/-- All four vertices of a square on `arc (n + 1)` lie on `μ · arc n`. -/
theorem inner {n : ℕ} (hn : 20 ≤ n) {a b c d : ℝ} (ha : 0 ≤ a ∧ a ≤ 2 * (n + 1 : ℕ) + 1)
    (hb : 0 ≤ b ∧ b ≤ 2 * (n + 1 : ℕ) + 1) (hc : 0 ≤ c ∧ c ≤ 2 * (n + 1 : ℕ) + 1) (hd : 0 ≤ d ∧ d ≤ 2 * (n + 1 : ℕ) + 1)
    (h : IsSquare4 (arc (n+1) a) (arc (n+1) b) (arc (n+1) c) (arc (n+1) d)) : 1 < a ∧ a < 2 * n + 2 := by
  have hn' : 21 ≤ n + 1 := by omega
  obtain ⟨-, a1, a2⟩ := arc_near hn' ha.1 ha.2
  have b1 := (arc_near hn' hb.1 hb.2).1
  have c1 := (arc_near hn' hc.1 hc.2).1
  have d1 := (arc_near hn' hd.1 hd.2).1
  constructor
  · by_contra hh; exact outer_free (Or.inl (a1 (not_lt.1 hh))) b1 c1 d1 h
  · by_contra hh
    refine outer_free (Or.inr (a2 ?_)) b1 c1 d1 h
    push_cast; linarith [not_lt.1 hh]

def shift (q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ := (q.1 + 1, q.2.1 + 1, q.2.2.1 + 1, q.2.2.2 + 1)

theorem shift_inj : Function.Injective shift := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [shift, Prod.mk.injEq] at h ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem step_III {n : ℕ} (hn : 20 ≤ n) : squaresIII (n + 1) = shift '' squaresIII n := by
  ext ⟨a, b, c, d⟩
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h⟩
    dsimp only at h0 h1 h2 h3 h4 h
    have ia := inner hn (a := a) ⟨h0, by linarith⟩ ⟨by linarith, h4⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h.rot.rot.rot
    have id := inner hn (a := d) ⟨by linarith, h4⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨h0, by linarith⟩ h
    refine ⟨(a - 1, b - 1, c - 1, d - 1), ⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith,
      by dsimp only; linarith, by dsimp only; linarith, ?_⟩, by simp [shift]⟩
    have e : ∀ t : ℝ, a ≤ t → t ≤ d → arc (n + 1) t = T (arc n (t - 1)) := fun t k1 k2 => by
      rw [← arc_shift (by linarith) (by linarith), sub_add_cancel]
    rw [e d (by linarith) le_rfl, e c (by linarith) (by linarith), e b (by linarith) (by linarith),
      e a le_rfl (by linarith)] at h
    exact T_square h
  · rintro ⟨⟨a', b', c', d'⟩, ⟨h0, h1, h2, h3, h4, h⟩, e⟩
    dsimp only at h0 h1 h2 h3 h4 h
    simp only [shift, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    refine ⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith,
      by push_cast; linarith, ?_⟩
    dsimp only
    rw [arc_shift (by linarith) (by linarith), arc_shift (by linarith) (by linarith),
      arc_shift (by linarith) (by linarith), arc_shift (by linarith) (by linarith)]
    exact T_square' h

theorem step_I {n : ℕ} (hn : 20 ≤ n) (h : squaresI n = ∅) : squaresI (n + 1) = ∅ := by
  rw [eq_empty_iff_forall_notMem] at h ⊢
  rintro ⟨a, b, c, d⟩ ⟨h0, h1, h2, h3, h4, hs⟩
  dsimp only at h0 h1 h2 h3 h4 hs
  have ia := inner hn (a := a) ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, h4⟩ hs
  have id := inner hn (a := d) ⟨by linarith, h4⟩ ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hs.rot.rot.rot
  refine h (a - 1, b - 1, c - 1, d - 1) ⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith,
      by dsimp only; linarith, by dsimp only; linarith, ?_⟩
  have e : ∀ t : ℝ, a ≤ t → t ≤ d → arc (n + 1) t = T (arc n (t - 1)) := fun t k1 k2 => by
    rw [← arc_shift (by linarith) (by linarith), sub_add_cancel]
  rw [e d (by linarith) le_rfl, e c (by linarith) (by linarith), e b (by linarith) (by linarith),
    e a le_rfl (by linarith)] at hs
  exact T_square hs

/-- **Exact count.**  At every cut-off level `n ≥ 20` the cut-off sink has no square of type I and exactly three
squares of type III. -/
theorem sink_count {n : ℕ} (hn : 20 ≤ n) : squaresI n = ∅ ∧ (squaresIII n).ncard = 3 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨base_I, base_card⟩
  | succ n hn ih => exact ⟨step_I hn ih.1, by rw [step_III hn, ncard_image_of_injective _ shift_inj]; exact ih.2⟩

/-- The local index modulo `2`, counted at any cut-off level, is odd. -/
theorem sink_index_odd {n : ℕ} (hn : 20 ≤ n) : Odd ((squaresI n).ncard + (squaresIII n).ncard) := by
  obtain ⟨h1, h2⟩ := sink_count hn
  rw [h1, h2, ncard_empty]; exact ⟨1, rfl⟩

end InscribedSquare.Sink

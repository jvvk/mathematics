import LeanProofs.TwoValued.Bits
import LeanProofs.TwoValued.Grid

/-!
# All column counts equal to two

Size `n = 2q`, scale `k = 1`, shift `ℓ = 2`, every column of `E` has two high entries and every row has one or
`q + 1`. Two rows `h0, h1` are long. The indices split into `S1` (column marked in row `h1` only), `S0` (row `h0`
only), `Bo` (both) and `N` (neither). Every column of the group is a point of the grid
`({h0} ∪ S1) × ({h1} ∪ S0)` or a column of `E` indexed by `N`.
-/

open Matrix

namespace TwoValued

open IsTwoValued (cols rows)

variable {G : Type*} [Group G] {n : ℕ} {φ : G → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}

/-- A finite set and one further point, enumerated with that point first. -/
theorem exists_enum {n p : ℕ} (S : Finset (Fin n)) (x : Fin n) (hx : x ∉ S) (hS : S.card = p) :
    ∃ U : Fin (p + 1) → Fin n, Function.Injective U ∧ U 0 = x ∧ (∀ t, t ≠ 0 → U t ∈ S) ∧
      ∀ m ∈ S, ∃ t, t ≠ 0 ∧ U t = m := by
  refine ⟨Fin.cons x (S.orderEmbOfFin hS), ?_, rfl, ?_, ?_⟩
  · rw [Fin.cons_injective_iff]
    refine ⟨?_, (S.orderEmbOfFin hS).injective⟩
    rintro ⟨i, rfl⟩
    exact hx (S.orderEmbOfFin_mem hS i)
  · intro t ht
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 ht
    simp
  · intro m hm
    have : m ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hm
    obtain ⟨i, hi⟩ := this
    exact ⟨i.succ, Fin.succ_ne_zero i, by simpa using hi⟩

/-- The hypotheses of this file, with the two long rows named. -/
structure ColTwo (φ : G → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) (q : ℕ) (h0 h1 : Fin n) : Prop where
  tv : IsTwoValued φ a b
  hab : a ≠ b
  hq : 0 < q
  hn : n = 2 * q
  mul : ∀ g g' i j, (q : ℤ) * ∑ m, bits b (φ g) i m * bits b (φ g') m j
    = q * bits b (φ (g * g')) i j + (R φ b g i + C φ b g' j - 3)
  C1 : ∀ j, C φ b 1 j = 2
  ne : h0 ≠ h1
  long : ∀ i, R φ b 1 i = 1 + q * ((if i = h0 then 1 else 0) + if i = h1 then 1 else 0)

/-- The two long rows exist. -/
theorem exists_long (h : IsTwoValued φ a b) (hab : a ≠ b) {q : ℕ} (hq : 0 < q) (hn : n = 2 * q)
    (mul : ∀ g g' i j, (q : ℤ) * ∑ m, bits b (φ g) i m * bits b (φ g') m j
      = q * bits b (φ (g * g')) i j + (R φ b g i + C φ b g' j - 3))
    (C1 : ∀ j, C φ b 1 j = 2) (hR : ∀ i, R φ b 1 i = 1 ∨ R φ b 1 i = 1 + q) :
    ∃ h0 h1, ColTwo φ a b q h0 h1 := by
  classical
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : ∀ i, R φ b 1 i = 1 + q * (if R φ b 1 i ≠ 1 then 1 else 0) := by
    intro i
    rcases hR i with h | h
    · rw [h]; simp
    · rw [h]; simp [hq.ne']
  have hs : ∑ i, R φ b 1 i = 2 * n := by
    rw [sum_R_eq_sum_C]; simp [C1]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ e i, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have hc : (Finset.univ.filter fun i ↦ R φ b 1 i ≠ 1).card = 2 := by
    have hn' : (n : ℤ) = 2 * q := by exact_mod_cast hn
    have : (q : ℤ) * ((Finset.univ.filter fun i ↦ R φ b 1 i ≠ 1).card : ℤ) = q * 2 := by
      rw [hn'] at hs; linarith
    exact_mod_cast mul_left_cancel₀ hq0 this
  obtain ⟨h0, h1, hne, hS⟩ := Finset.card_eq_two.1 hc
  refine ⟨h0, h1, h, hab, hq, hn, mul, C1, hne, fun i ↦ ?_⟩
  rw [e i]
  have : R φ b 1 i ≠ 1 ↔ i = h0 ∨ i = h1 := by
    have := Finset.ext_iff.1 hS i
    simpa using this
  simp only [this]
  by_cases i0 : i = h0
  · subst i0; simp [hne]
  · simp [i0]

namespace ColTwo

variable {q : ℕ} {h0 h1 : Fin n}

theorem qpos (c : ColTwo φ a b q h0 h1) : (q : ℤ) ≠ 0 := by exact_mod_cast c.hq.ne'

/-- Exchange of the two long rows. -/
theorem symm (c : ColTwo φ a b q h0 h1) : ColTwo φ a b q h1 h0 :=
  ⟨c.tv, c.hab, c.hq, c.hn, c.mul, c.C1, c.ne.symm, fun i ↦ by rw [c.long i, add_comm (ite _ _ _)]⟩

/-- Every column of every group element has exactly two high entries. -/
theorem C2 (c : ColTwo φ a b q h0 h1) (g : G) (j : Fin n) : C φ b g j = 2 := by
  have e1 : ∑ i, (q : ℤ) * ∑ m, bits b (φ 1) i m * bits b (φ g) m j = q * (2 * C φ b g j) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul]
    have : ∀ m, ∑ i, bits b (φ 1) i m = 2 := c.C1
    simp only [this, ← Finset.mul_sum]; rfl
  have e2 : ∑ i, R φ b 1 i = 2 * n := by rw [sum_R_eq_sum_C]; simp [c.C1]; ring
  have e3 : ∑ i, ((q : ℤ) * bits b (φ (1 * g)) i j + (R φ b 1 i + C φ b g j - 3))
      = q * C φ b g j + (2 * n + n * C φ b g j - 3 * n) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e2, one_mul]
    simp [C]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ c.mul 1 g i j, e3] at e1
  have hn' : (n : ℤ) = 2 * q := by exact_mod_cast c.hn
  rw [hn'] at e1
  exact mul_left_cancel₀ c.qpos (by linarith)

/-- Two high entries exhaust a column. -/
theorem two (c : ColTwo φ a b q h0 h1) {g : G} {j u v : Fin n} (huv : u ≠ v) (hu : bits b (φ g) u j = 1)
    (hv : bits b (φ g) v j = 1) (m : Fin n) : bits b (φ g) m j = if m = u ∨ m = v then 1 else 0 := by
  classical
  by_cases h : m = u ∨ m = v
  · rw [ite_eq_left h]; rcases h with rfl | rfl <;> assumption
  · rw [ite_eq_right h]
    push Not at h
    refine (bits_bin _ _ m j).resolve_right fun e ↦ ?_
    have h1 : ∑ x ∈ ({m, u, v} : Finset (Fin n)), bits b (φ g) x j ≤ C φ b g j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ bits_nonneg _ _ _ _
    rw [Finset.sum_insert (by simp [h.1, h.2]), Finset.sum_pair huv, c.C2, e, hu, hv] at h1
    omega

theorem rowH (c : ColTwo φ a b q h0 h1) (i : Fin n) :
    bits b (φ 1) i h0 + bits b (φ 1) i h1 = 2 * ((if i = h0 then 1 else 0) + if i = h1 then 1 else 0) := by
  have e1 : ∑ j, (q : ℤ) * ∑ m, bits b (φ 1) i m * bits b (φ 1) m j
      = q * (R φ b 1 i + q * (bits b (φ 1) i h0 + bits b (φ 1) i h1)) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have : ∀ m, ∑ j, bits b (φ 1) m j = 1 + q * ((if m = h0 then 1 else 0) + if m = h1 then 1 else 0) := c.long
    simp only [this, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [c.long i]; split_ifs <;> ring
  have e2 : ∑ i, C φ b 1 i = 2 * n := by simp [c.C1]; ring
  have e3 : ∑ j, ((q : ℤ) * bits b (φ (1 * 1)) i j + (R φ b 1 i + C φ b 1 j - 3))
      = q * R φ b 1 i + (n * R φ b 1 i + 2 * n - 3 * n) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e2, one_mul]
    simp [R]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ c.mul 1 1 i j, e3] at e1
  have hn' : (n : ℤ) = 2 * q := by exact_mod_cast c.hn
  rw [hn'] at e1
  have h2 := c.long i
  have h3 : R φ b 1 i + q * (bits b (φ 1) i h0 + bits b (φ 1) i h1) = 3 * R φ b 1 i - 2 :=
    mul_left_cancel₀ c.qpos (by linarith)
  exact mul_left_cancel₀ c.qpos (by linarith)

theorem A_h (c : ColTwo φ a b q h0 h1) : bits b (φ 1) h0 h0 = 1 ∧ bits b (φ 1) h0 h1 = 1 := by
  have := c.rowH h0
  simp only [ite_true, c.ne, ite_false] at this
  have e1 := bits_le b (φ 1) h0 h0
  have e2 := bits_le b (φ 1) h0 h1
  constructor <;> omega

theorem A_short (c : ColTwo φ a b q h0 h1) {i : Fin n} (i0 : i ≠ h0) (i1 : i ≠ h1) :
    bits b (φ 1) i h0 = 0 ∧ bits b (φ 1) i h1 = 0 := by
  have := c.rowH i
  simp only [i0, i1, ite_false] at this
  have e1 := bits_nonneg b (φ 1) i h0
  have e2 := bits_nonneg b (φ 1) i h1
  constructor <;> omega

theorem act_long (c : ColTwo φ a b q h0 h1) (g : G) (j : Fin n) :
    ∑ m, bits b (φ 1) h0 m * bits b (φ g) m j = bits b (φ g) h0 j + 1 := by
  have := c.mul 1 g h0 j
  rw [c.long h0, c.C2, one_mul] at this
  simp only [ite_true, c.ne, ite_false] at this
  exact mul_left_cancel₀ c.qpos (by linarith)

theorem act_short (c : ColTwo φ a b q h0 h1) {i : Fin n} (i0 : i ≠ h0) (i1 : i ≠ h1) (g : G) (j : Fin n) :
    ∑ m, bits b (φ 1) i m * bits b (φ g) m j = bits b (φ g) i j := by
  have := c.mul 1 g i j
  rw [c.long i, c.C2, one_mul] at this
  simp only [i0, i1, ite_false] at this
  exact mul_left_cancel₀ c.qpos (by linarith)

/-- A short row `i` marked at `x` agrees with row `x` in the whole group. -/
theorem same_row (c : ColTwo φ a b q h0 h1) {i x : Fin n} (i0 : i ≠ h0) (i1 : i ≠ h1)
    (hx : bits b (φ 1) i x = 1) (g : G) (j : Fin n) : bits b (φ g) i j = bits b (φ g) x j := by
  classical
  rw [← c.act_short i0 i1 g j, Finset.sum_eq_single x]
  · rw [hx, one_mul]
  · intro m _ hm
    have : bits b (φ 1) i m = 0 := by
      refine (bits_bin _ _ i m).resolve_right fun e ↦ ?_
      have h1 : ∑ y ∈ ({m, x} : Finset (Fin n)), bits b (φ 1) i y ≤ R φ b 1 i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ bits_nonneg _ _ _ _
      rw [Finset.sum_pair hm, c.long i, e, hx] at h1
      simp [i0, i1] at h1
    rw [this, zero_mul]
  · simp

/-- The two long columns agree, and the row counts are read off from them. -/
theorem row_count (c : ColTwo φ a b q h0 h1) (g : G) (i : Fin n) :
    q * bits b (φ g) i h1 = R φ b g i - 1 := by
  classical
  have hcol : ∀ m, bits b (φ 1) m h0 = if m = h0 ∨ m = h1 then 1 else 0 :=
    c.two c.ne c.A_h.1 c.symm.A_h.2
  have := c.mul g 1 i h0
  rw [c.C1, mul_one] at this
  have e : ∑ m, bits b (φ g) i m * bits b (φ 1) m h0 = bits b (φ g) i h0 + bits b (φ g) i h1 := by
    have : ∀ m, bits b (φ g) i m * bits b (φ 1) m h0
        = (if m = h0 then bits b (φ g) i m else 0) + if m = h1 then bits b (φ g) i m else 0 := by
      intro m; rw [hcol]
      by_cases m0 : m = h0
      · subst m0; simp [c.ne]
      · simp [m0]
    simp [this, Finset.sum_add_distrib]
  rw [e] at this; linarith

/-- Columns marked in row `h1` only. -/
noncomputable def S1 (φ : G → Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (h0 h1 : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun m ↦ bits b (φ 1) h1 m = 1 ∧ bits b (φ 1) h0 m = 0
/-- Columns marked in both long rows. -/
noncomputable def Bo (φ : G → Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (h0 h1 : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun m ↦ bits b (φ 1) h0 m = 1 ∧ bits b (φ 1) h1 m = 1
/-- Columns marked in neither long row. -/
noncomputable def N (φ : G → Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (h0 h1 : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun m ↦ bits b (φ 1) h0 m = 0 ∧ bits b (φ 1) h1 m = 0

theorem mem_S1 {m : Fin n} : m ∈ S1 φ b h0 h1 ↔ bits b (φ 1) h1 m = 1 ∧ bits b (φ 1) h0 m = 0 := by simp [S1]
theorem mem_Bo {m : Fin n} : m ∈ Bo φ b h0 h1 ↔ bits b (φ 1) h0 m = 1 ∧ bits b (φ 1) h1 m = 1 := by simp [Bo]
theorem mem_N {m : Fin n} : m ∈ N φ b h0 h1 ↔ bits b (φ 1) h0 m = 0 ∧ bits b (φ 1) h1 m = 0 := by simp [N]

theorem Bo_comm : Bo φ b h1 h0 = Bo φ b h0 h1 := by ext m; rw [mem_Bo, mem_Bo, and_comm]

theorem card_S1 (c : ColTwo φ a b q h0 h1) : (S1 φ b h0 h1).card + (Bo φ b h0 h1).card = q + 1 := by
  have h := c.long h1
  simp only [c.ne.symm, ite_true, ite_false] at h
  have e : ∀ m, bits b (φ 1) h1 m = (if m ∈ S1 φ b h0 h1 then 1 else 0) + if m ∈ Bo φ b h0 h1 then 1 else 0 := by
    intro m
    simp only [mem_S1, mem_Bo]
    rcases bits_bin b (φ 1) h0 m with e0 | e0 <;> rcases bits_bin b (φ 1) h1 m with e1 | e1 <;> simp [e0, e1]
  simp only [R, e, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one] at h
  have : ((S1 φ b h0 h1).card : ℤ) + (Bo φ b h0 h1).card = q + 1 := by linarith
  exact_mod_cast this

theorem card_N (c : ColTwo φ a b q h0 h1) : (N φ b h0 h1).card + 2 = (Bo φ b h0 h1).card := by
  have a1 := c.card_S1
  have a2 := c.symm.card_S1
  rw [Bo_comm] at a2
  have h : ∀ m : Fin n, (1 : ℕ) = (if m ∈ S1 φ b h0 h1 then 1 else 0) + (if m ∈ S1 φ b h1 h0 then 1 else 0)
      + (if m ∈ Bo φ b h0 h1 then 1 else 0) + if m ∈ N φ b h0 h1 then 1 else 0 := by
    intro m
    simp only [mem_S1, mem_Bo, mem_N]
    rcases bits_bin b (φ 1) h0 m with e0 | e0 <;> rcases bits_bin b (φ 1) h1 m with e1 | e1 <;> simp [e0, e1]
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _) fun m _ ↦ h m
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
    mul_one, Finset.card_univ, Fintype.card_fin] at hs
  have := c.hn
  omega

theorem S1_ne (c : ColTwo φ a b q h0 h1) {m : Fin n} (hm : m ∈ S1 φ b h0 h1) : m ≠ h0 ∧ m ≠ h1 := by
  rw [mem_S1] at hm
  constructor
  · rintro rfl; rw [c.A_h.1] at hm; omega
  · rintro rfl; rw [c.A_h.2] at hm; omega

/-- A column not marked in both long rows is marked on the diagonal, unless it is long. -/
theorem diag (c : ColTwo φ a b q h0 h1) {m : Fin n} (hm : bits b (φ 1) h0 m = 0) : bits b (φ 1) m m = 1 := by
  classical
  obtain ⟨x, x0, x1, hx⟩ : ∃ x, x ≠ h0 ∧ x ≠ h1 ∧ bits b (φ 1) x m = 1 := by
    by_contra hno
    push Not at hno
    have : C φ b 1 m ≤ 1 := by
      have e : ∀ x, bits b (φ 1) x m ≤ if x = h1 then 1 else 0 := by
        intro x
        by_cases x1 : x = h1
        · rw [ite_eq_left x1]; exact bits_le _ _ _ _
        · rw [ite_eq_right x1]
          by_cases x0 : x = h0
          · rw [x0, hm]
          · exact ((bits_bin _ _ x m).resolve_right (hno x x0 x1)).le
      exact (Finset.sum_le_sum fun x _ ↦ e x).trans (by simp)
    rw [c.C1] at this; omega
  rw [← c.same_row x0 x1 hx, hx]

theorem col_S1 (c : ColTwo φ a b q h0 h1) {m : Fin n} (hm : m ∈ S1 φ b h0 h1) (i : Fin n) :
    bits b (φ 1) i m = if i = m ∨ i = h1 then 1 else 0 :=
  c.two (c.S1_ne hm).2 (c.diag (mem_S1.1 hm).2) (mem_S1.1 hm).1 i

theorem col_Bo (c : ColTwo φ a b q h0 h1) {m : Fin n} (hm : m ∈ Bo φ b h0 h1) (i : Fin n) :
    bits b (φ 1) i m = if i = h0 ∨ i = h1 then 1 else 0 :=
  c.two c.ne (mem_Bo.1 hm).1 (mem_Bo.1 hm).2 i

theorem h_mem_Bo (c : ColTwo φ a b q h0 h1) : h0 ∈ Bo φ b h0 h1 ∧ h1 ∈ Bo φ b h0 h1 :=
  ⟨mem_Bo.2 ⟨c.A_h.1, c.symm.A_h.2⟩, mem_Bo.2 ⟨c.A_h.2, c.symm.A_h.1⟩⟩

/-- One of the two high entries, when no entry of `Bo` outside the long rows is high. -/
theorem exists_side (c : ColTwo φ a b q h0 h1) (g : G) (j : Fin n)
    (hB : ∀ x ∈ Bo φ b h0 h1, x ≠ h0 → x ≠ h1 → bits b (φ g) x j = 0) :
    ∃ u, (u = h0 ∨ u ∈ S1 φ b h0 h1) ∧ bits b (φ g) u j = 1 := by
  classical
  by_contra hno
  push Not at hno
  have := c.symm.act_long g j
  rw [Finset.sum_eq_single h1] at this
  · rw [c.symm.A_h.1] at this; omega
  · intro m _ hm
    by_cases m0 : m = h0
    · rw [(bits_bin _ _ m j).resolve_right (hno m (Or.inl m0)), mul_zero]
    · rcases bits_bin b (φ 1) h1 m with e1 | e1
      · rw [e1, zero_mul]
      · rcases bits_bin b (φ 1) h0 m with e0 | e0
        · rw [(bits_bin _ _ m j).resolve_right (hno m (Or.inr (mem_S1.2 ⟨e1, e0⟩))), mul_zero]
        · rw [hB m (mem_Bo.2 ⟨e0, e1⟩) m0 hm, mul_zero]
  · simp

/-- **Classification of the columns of the group.** -/
theorem classify (c : ColTwo φ a b q h0 h1) (g : G) (j : Fin n) :
    (∃ u v, (u = h0 ∨ u ∈ S1 φ b h0 h1) ∧ (v = h1 ∨ v ∈ S1 φ b h1 h0) ∧
      ∀ m, bits b (φ g) m j = if m = u ∨ m = v then 1 else 0) ∨
    ∃ m ∈ N φ b h0 h1, (φ g).col j = (φ 1).col m := by
  classical
  by_cases hB : ∀ x ∈ Bo φ b h0 h1, x ≠ h0 → x ≠ h1 → bits b (φ g) x j = 0
  · left
    obtain ⟨u, hu, eu⟩ := c.exists_side g j hB
    obtain ⟨v, hv, ev⟩ := c.symm.exists_side g j fun x hx x0 x1 ↦ hB x (by rwa [Bo_comm] at hx) x1 x0
    refine ⟨u, v, hu, hv, c.two ?_ eu ev⟩
    rintro rfl
    rcases hu with rfl | hu
    · rcases hv with hv | hv
      · exact c.ne hv
      · exact (c.symm.S1_ne hv).2 rfl
    · rcases hv with rfl | hv
      · exact (c.S1_ne hu).2 rfl
      · rw [mem_S1] at hu hv; omega
  · right
    push Not at hB
    obtain ⟨x, hx, x0, x1, hne⟩ := hB
    have ex : bits b (φ g) x j = 1 := (bits_bin _ _ x j).resolve_left hne
    obtain ⟨m, hm⟩ : ∃ m, bits b (φ 1) x m = 1 := by
      by_contra hno
      push Not at hno
      have h2 : R φ b 1 x = 0 := Finset.sum_eq_zero fun m _ ↦ (bits_bin _ _ x m).resolve_right (hno m)
      rw [c.long x] at h2; simp [x0, x1] at h2
    have hxx : bits b (φ 1) x x = 0 := by rw [c.col_Bo hx]; simp [x0, x1]
    have hxm : x ≠ m := by rintro rfl; omega
    have hmm : bits b (φ 1) m m = 1 := by rw [← c.same_row x0 x1 hm, hm]
    have m0 : m ≠ h0 := by rintro rfl; have := (c.A_short x0 x1).1; omega
    have m1 : m ≠ h1 := by rintro rfl; have := (c.A_short x0 x1).2; omega
    have hc := c.two hxm hm hmm
    refine ⟨m, mem_N.2 ⟨?_, ?_⟩, funext fun i ↦ ?_⟩
    · rw [hc]; simp [x0.symm, m0.symm]
    · rw [hc]; simp [x1.symm, m1.symm]
    · refine c.tv.eq_of_bits ?_
      rw [hc, c.two hxm ex (by rw [← c.same_row x0 x1 hm, ex])]

/-- The grid attached to the frame. -/
structure Enum (φ : G → Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (h0 h1 : Fin n) {p : ℕ}
    (U V : Fin (p + 1) → Fin n) : Prop where
  Ui : Function.Injective U
  Vi : Function.Injective V
  U0 : U 0 = h0
  V0 : V 0 = h1
  US : ∀ t, t ≠ 0 → U t ∈ S1 φ b h0 h1
  VS : ∀ t, t ≠ 0 → V t ∈ S1 φ b h1 h0
  Us : ∀ m ∈ S1 φ b h0 h1, ∃ t, t ≠ 0 ∧ U t = m
  Vs : ∀ m ∈ S1 φ b h1 h0, ∃ t, t ≠ 0 ∧ V t = m

theorem exists_enums (c : ColTwo φ a b q h0 h1) {p : ℕ} (hp : p + (Bo φ b h0 h1).card = q + 1) :
    ∃ U V : Fin (p + 1) → Fin n, Enum φ b h0 h1 U V := by
  have a1 := c.card_S1
  have a2 := c.symm.card_S1
  rw [Bo_comm] at a2
  obtain ⟨U, u1, u2, u3, u4⟩ := exists_enum (S1 φ b h0 h1) h0 (fun h ↦ (c.S1_ne h).1 rfl) (p := p) (by omega)
  obtain ⟨V, v1, v2, v3, v4⟩ := exists_enum (S1 φ b h1 h0) h1 (fun h ↦ (c.symm.S1_ne h).1 rfl) (p := p) (by omega)
  exact ⟨U, V, u1, v1, u2, v2, u3, v3, u4, v4⟩

theorem classify_D (c : ColTwo φ a b q h0 h1) {p : ℕ} {U V : Fin (p + 1) → Fin n} (e : Enum φ b h0 h1 U V)
    (g : G) (j : Fin n) :
    (∃ r, (φ g).col j = D a b U V r) ∨ ∃ m ∈ N φ b h0 h1, (φ g).col j = (φ 1).col m := by
  refine (c.classify g j).imp_left ?_
  rintro ⟨u, v, hu, hv, hm⟩
  obtain ⟨s, rfl⟩ : ∃ s, U s = u := by
    rcases hu with rfl | hu
    · exact ⟨0, e.U0⟩
    · obtain ⟨t, -, ht⟩ := e.Us u hu; exact ⟨t, ht⟩
  obtain ⟨t, rfl⟩ : ∃ t, V t = v := by
    rcases hv with rfl | hv
    · exact ⟨0, e.V0⟩
    · obtain ⟨t, -, ht⟩ := e.Vs v hv; exact ⟨t, ht⟩
  refine ⟨(s, t), funext fun m ↦ ?_⟩
  change φ g m j = _
  have := hm m
  simp only [D]
  by_cases hc : m = U s ∨ m = V t
  · rw [ite_eq_left hc] at this ⊢; exact bits_eq_one.1 this
  · rw [ite_eq_right hc] at this ⊢
    refine (c.tv.val g m j).resolve_right fun e ↦ ?_
    rw [bits_eq_one.2 e] at this; omega

/-- If the group fixes the columns indexed by `N`, the grid case applies. -/
theorem layout (c : ColTwo φ a b q h0 h1) {p : ℕ} (hp : p + (Bo φ b h0 h1).card = q + 1)
    {U V : Fin (p + 1) → Fin n} (e : Enum φ b h0 h1 U V)
    (hfix : ∀ g, ∀ m ∈ N φ b h0 h1, (φ g).col m = (φ 1).col m) : Layout φ a b U V := by
  classical
  have disj : ∀ i j, U i ≠ V j := by
    intro i j hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · rw [hi, hj, e.U0, e.V0] at hij; exact c.ne hij
    · have := e.VS j hj; rw [← hij, hi, e.U0] at this; exact (c.symm.S1_ne this).2 rfl
    · have := e.US i hi; rw [hij, hj, e.V0] at this; exact (c.S1_ne this).2 rfl
    · have h1 := mem_S1.1 (e.US i hi); have h2 := mem_S1.1 (e.VS j hj); rw [← hij] at h2; omega
  have hcol : ∀ x : I p, ∀ m, bits b (φ 1) m (Sum.elim U V x)
      = if m = U (cen x).1 ∨ m = V (cen x).2 then 1 else 0 := by
    intro x m
    rcases x with i | j
    · simp only [Sum.elim_inl, cen, e.V0]
      by_cases hi : i = 0
      · subst hi; rw [e.U0]; exact c.col_Bo c.h_mem_Bo.1 m
      · exact c.col_S1 (e.US i hi) m
    · simp only [Sum.elim_inr, cen, e.U0]
      by_cases hj : j = 0
      · subst hj; rw [e.V0]; exact c.col_Bo c.h_mem_Bo.2 m
      · rw [c.symm.col_S1 (e.VS j hj) m]; simp only [or_comm]
  have idxinj : Function.Injective (Sum.elim U V) := e.Ui.sumElim e.Vi disj
  -- labels are never in `N`
  have hNidx : ∀ x : I p, ∀ m ∈ N φ b h0 h1, (φ 1).col (Sum.elim U V x) ≠ (φ 1).col m := by
    intro x m hm heq
    rw [mem_N] at hm
    have hb : ∀ i, bits b (φ 1) i (Sum.elim U V x) = bits b (φ 1) i m := fun i ↦ by
      have : φ 1 i (Sum.elim U V x) = φ 1 i m := congrFun heq i
      simp only [bits, this]
    have e0 := hb h0
    have e1 := hb h1
    rw [hcol, hm.1] at e0
    rw [hcol, hm.2] at e1
    rcases x with i | j
    · simp [cen, e.V0] at e1
    · simp [cen, e.U0] at e0
  have hNlow : ∀ y : I p, ∀ m ∈ N φ b h0 h1, bits b (φ 1) (Sum.elim U V y) m = 0 := by
    intro y m hm
    have hm' := mem_N.1 hm
    have short : ∀ z, z ≠ h0 → z ≠ h1 → z ≠ m → bits b (φ 1) z z = 1 → bits b (φ 1) z m = 0 := by
      intro z z0 z1 zm hzz
      refine (bits_bin _ _ z m).resolve_right fun e' ↦ ?_
      have h2 : ∑ y ∈ ({z, m} : Finset (Fin n)), bits b (φ 1) z y ≤ R φ b 1 z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ bits_nonneg _ _ _ _
      rw [Finset.sum_pair zm, c.long z, e', hzz] at h2
      simp [z0, z1] at h2
    rcases y with i | j
    · by_cases hi : i = 0
      · simp only [Sum.elim_inl, hi, e.U0]; exact hm'.1
      · have hS := e.US i hi
        exact short _ (c.S1_ne hS).1 (c.S1_ne hS).2
          (by rintro h; have := (mem_S1.1 hS).1; simp only [Sum.elim_inl] at h; rw [h] at this; omega)
          (c.diag (mem_S1.1 hS).2)
    · by_cases hj : j = 0
      · simp only [Sum.elim_inr, hj, e.V0]; exact hm'.2
      · have hS := e.VS j hj
        exact short _ (c.symm.S1_ne hS).2 (c.symm.S1_ne hS).1
          (by rintro h; have := (mem_S1.1 hS).1; simp only [Sum.elim_inr] at h; rw [h] at this; omega)
          (c.symm.diag (mem_S1.1 hS).2)
  have hdup : ∀ m ∈ Bo φ b h0 h1, (φ 1).col m = (φ 1).col (U 0) := by
    intro m hm
    funext i
    refine c.tv.eq_of_bits ?_
    rw [c.col_Bo hm, e.U0, c.col_Bo c.h_mem_Bo.1]
  refine ⟨e.Ui, e.Vi, disj, fun x ↦ ?_, fun g x ↦ ?_, fun g y ↦ ?_, fun m hm ↦ ?_⟩
  · funext m
    change φ 1 m _ = _
    have := hcol x m
    simp only [D]
    by_cases hc : m = U (cen x).1 ∨ m = V (cen x).2
    · rw [ite_eq_left hc] at this ⊢; exact bits_eq_one.1 this
    · rw [ite_eq_right hc] at this ⊢
      refine (c.tv.val 1 m _).resolve_right fun e ↦ ?_
      rw [bits_eq_one.2 e] at this; omega
  · refine (c.classify_D e g (Sum.elim U V x)).resolve_right ?_
    rintro ⟨m, hm, heq⟩
    rw [← hfix g m hm] at heq
    have := congrArg (fun y ↦ φ g⁻¹ *ᵥ y) heq
    simp only [c.tv.mulVec_col, inv_mul_cancel] at this
    exact hNidx x m hm this
  · -- the row count
    set i := Sum.elim U V y with hi
    have himg : (Finset.univ.filter fun x : I p ↦ Outer x ∧ φ g i (Sum.elim U V x) = b).image (Sum.elim U V)
        = Finset.univ.filter fun m ↦ (m ∈ S1 φ b h0 h1 ∨ m ∈ S1 φ b h1 h0) ∧ φ g i m = b := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, ⟨hx, hb⟩, rfl⟩
        refine ⟨?_, hb⟩
        rcases x with s | t
        · exact Or.inl (e.US s (by rintro rfl; exact hx.1 rfl))
        · exact Or.inr (e.VS t (by rintro rfl; exact hx.2 rfl))
      · rintro ⟨hS | hS, hb⟩
        · obtain ⟨t, ht, rfl⟩ := e.Us m hS
          exact ⟨Sum.inl t, ⟨⟨by simpa using ht, by simp⟩, hb⟩, rfl⟩
        · obtain ⟨t, ht, rfl⟩ := e.Vs m hS
          exact ⟨Sum.inr t, ⟨⟨by simp, by simpa using ht⟩, hb⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ idxinj, himg]
    have hB : ∀ m ∈ Bo φ b h0 h1, bits b (φ g) i m = bits b (φ g) i h1 := by
      intro m hm
      have h2 : (φ 1).col m = (φ 1).col h1 := (hdup m hm).trans (hdup h1 c.h_mem_Bo.2).symm
      have := congrArg (fun y ↦ (φ g *ᵥ y) i) h2
      simp only [c.tv.mulVec_col, mul_one] at this
      have h3 : φ g i m = φ g i h1 := this
      simp only [bits, h3]
    have hNz : ∀ m ∈ N φ b h0 h1, bits b (φ g) i m = 0 := by
      intro m hm
      have h3 : φ g i m = φ 1 i m := congrFun (hfix g m hm) i
      have := hNlow y m hm
      simp only [bits, ← hi] at this ⊢; rw [h3]; exact this
    have hsplit : ∀ m, bits b (φ g) i m
        = (if (m ∈ S1 φ b h0 h1 ∨ m ∈ S1 φ b h1 h0) ∧ φ g i m = b then 1 else 0)
          + if m ∈ Bo φ b h0 h1 then bits b (φ g) i h1 else 0 := by
      intro m
      by_cases hm : m ∈ Bo φ b h0 h1
      · have hm' := mem_Bo.1 hm
        have : ¬ (m ∈ S1 φ b h0 h1 ∨ m ∈ S1 φ b h1 h0) := by rw [mem_S1, mem_S1]; omega
        simp [hm, this, hB m hm]
      · by_cases hmN : m ∈ N φ b h0 h1
        · have hm' := mem_N.1 hmN
          have : ¬ (m ∈ S1 φ b h0 h1 ∨ m ∈ S1 φ b h1 h0) := by rw [mem_S1, mem_S1]; omega
          simp [hm, this, hNz m hmN]
        · have : m ∈ S1 φ b h0 h1 ∨ m ∈ S1 φ b h1 h0 := by
            rw [mem_Bo] at hm; rw [mem_N] at hmN; rw [mem_S1, mem_S1]
            rcases bits_bin b (φ 1) h0 m with e0 | e0 <;> rcases bits_bin b (φ 1) h1 m with e1 | e1 <;>
              simp [e0, e1] at hm hmN ⊢
          simp [hm, this, bits]
    have hR := c.row_count g i
    have hsum : R φ b g i = ((Finset.univ.filter fun m ↦
        (m ∈ S1 φ b h0 h1 ∨ m ∈ S1 φ b h1 h0) ∧ φ g i m = b).card : ℤ)
          + (Bo φ b h0 h1).card * bits b (φ g) i h1 := by
      rw [R, Finset.sum_congr rfl fun m _ ↦ hsplit m, Finset.sum_add_distrib, Finset.sum_boole,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hU0 : bits b (φ g) i (U 0) = bits b (φ g) i h1 := hB _ (by rw [e.U0]; exact c.h_mem_Bo.1)
    have hp' : (p : ℤ) + (Bo φ b h0 h1).card = q + 1 := by exact_mod_cast hp
    by_cases hb : φ g i (U 0) = b
    · rw [ite_eq_left hb]
      rw [bits_eq_one.2 hb] at hU0
      rw [← hU0] at hR hsum
      have : ((Finset.univ.filter fun m ↦ (m ∈ S1 φ b h0 h1 ∨ m ∈ S1 φ b h1 h0) ∧ φ g i m = b).card : ℤ) = p := by
        linarith
      exact_mod_cast this
    · rw [ite_eq_right hb]
      rw [(bits_bin _ _ _ _).resolve_right fun e' ↦ hb (bits_eq_one.1 e')] at hU0
      rw [← hU0] at hR hsum
      have : ((Finset.univ.filter fun m ↦ (m ∈ S1 φ b h0 h1 ∨ m ∈ S1 φ b h1 h0) ∧ φ g i m = b).card : ℤ) = 1 := by
        linarith
      exact_mod_cast this
  · by_cases hB : m ∈ Bo φ b h0 h1
    · exact Or.inl (hdup m hB)
    · right
      have hmN : m ∈ N φ b h0 h1 := by
        by_contra hmN
        have : m ∈ S1 φ b h0 h1 ∨ m ∈ S1 φ b h1 h0 := by
          rw [mem_Bo] at hB; rw [mem_N] at hmN; rw [mem_S1, mem_S1]
          rcases bits_bin b (φ 1) h0 m with e0 | e0 <;> rcases bits_bin b (φ 1) h1 m with e1 | e1 <;>
            simp [e0, e1] at hB hmN ⊢
        rcases this with hS | hS
        · obtain ⟨t, -, ht⟩ := e.Us m hS; exact hm (Sum.inl t) ht
        · obtain ⟨t, -, ht⟩ := e.Vs m hS; exact hm (Sum.inr t) ht
      refine ⟨fun g ↦ hfix g m hmN, fun y ↦ ?_⟩
      refine (c.tv.val 1 _ m).resolve_right fun e' ↦ ?_
      have := hNlow y m hmN
      rw [bits_eq_one.2 e'] at this; omega

/-- Counting the possible columns. -/
theorem ncard_cols (c : ColTwo φ a b q h0 h1) {p : ℕ} (hp : p + (Bo φ b h0 h1).card = q + 1) :
    (cols φ).ncard ≤ (p + 1) * (p + 1) + (N φ b h0 h1).card := by
  classical
  obtain ⟨U, V, e⟩ := c.exists_enums hp
  have hsub : cols φ ⊆ Set.range (D a b U V) ∪ (φ 1).col '' (N φ b h0 h1 : Set (Fin n)) := by
    rintro _ ⟨g, j, rfl⟩
    rcases c.classify_D e g j with ⟨r, hr⟩ | ⟨m, hm, hr⟩
    · exact Or.inl ⟨r, hr.symm⟩
    · exact Or.inr ⟨m, hm, hr.symm⟩
  refine (Set.ncard_le_ncard hsub ((Set.finite_range _).union ((Finset.finite_toSet _).image _))).trans ?_
  refine (Set.ncard_union_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
  · exact (Set.ncard_image_le (Finset.finite_toSet _)).trans (by rw [Set.ncard_coe_finset])

/-- Size eight with one extra column moved by the group: two grid points are missing. -/
theorem ncard_cols_moved (c : ColTwo φ a b q h0 h1) (hp : 2 + (Bo φ b h0 h1).card = q + 1) {m : Fin n}
    (hN : N φ b h0 h1 = {m}) {g : G} (hg : (φ g).col m ≠ (φ 1).col m) : (cols φ).ncard ≤ 8 := by
  classical
  obtain ⟨U, V, e⟩ := c.exists_enums hp
  have hcl : ∀ g j, (∃ r, (φ g).col j = D a b U V r) ∨ (φ g).col j = (φ 1).col m := by
    intro g j
    refine (c.classify_D e g j).imp_right ?_
    rintro ⟨m', hm', hr⟩
    rw [hN, Finset.mem_singleton] at hm'; rwa [hm'] at hr
  -- a coordinate high in the extra column and low on the grid
  have hmN := mem_N.1 (by rw [hN]; exact Finset.mem_singleton_self m : m ∈ N φ b h0 h1)
  have mS : m ∉ S1 φ b h0 h1 ∧ m ∉ S1 φ b h1 h0 := by rw [mem_S1, mem_S1]; omega
  have m0 : m ≠ h0 := by rintro rfl; have := c.A_h.1; omega
  have m1 : m ≠ h1 := by rintro rfl; have := c.A_h.2; omega
  have hhigh : φ 1 m m = b := bits_eq_one.1 (c.diag hmN.1)
  have hlow : ∀ r, D a b U V r m = a := by
    intro r
    have h1 : m ≠ U r.1 := by
      intro h
      by_cases hr : r.1 = 0
      · rw [hr, e.U0] at h; exact m0 h
      · exact mS.1 (h ▸ e.US _ hr)
    have h2 : m ≠ V r.2 := by
      intro h
      by_cases hr : r.2 = 0
      · rw [hr, e.V0] at h; exact m1 h
      · exact mS.2 (h ▸ e.VS _ hr)
    simp [D, h1, h2]
  obtain ⟨r0, hr0⟩ := (hcl g⁻¹ m).resolve_right (by
    intro h
    have := congrArg (fun y ↦ φ g *ᵥ y) h
    simp only [c.tv.mulVec_col, mul_inv_cancel, mul_one] at this
    exact hg this.symm)
  have hmap : φ g *ᵥ D a b U V r0 = (φ 1).col m := by rw [← hr0, c.tv.mulVec_col, mul_inv_cancel]
  -- images of other grid points are grid points
  have himg : ∀ r, D a b U V r ∈ cols φ → D a b U V r ≠ D a b U V r0 → (φ g *ᵥ D a b U V r) m = a := by
    intro r hr hne
    obtain ⟨k, j, hk⟩ := hr
    rw [hk, c.tv.mulVec_col]
    rcases hcl (g * k) j with ⟨s, hs⟩ | hs
    · rw [hs, hlow]
    · exfalso
      apply hne
      rw [hk, ← hr0]
      have := congrArg (fun y ↦ φ g⁻¹ *ᵥ y) hs
      simpa only [c.tv.mulVec_col, inv_mul_cancel_left, mul_one] using this
  have hDinj : Function.Injective (D a b U V) := by
    have disj : ∀ i j, U i ≠ V j := by
      intro i j hij
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · rw [hi, hj, e.U0, e.V0] at hij; exact c.ne hij
      · have := e.VS j hj; rw [← hij, hi, e.U0] at this; exact (c.symm.S1_ne this).2 rfl
      · have := e.US i hi; rw [hij, hj, e.V0] at this; exact (c.S1_ne this).2 rfl
      · have h1 := mem_S1.1 (e.US i hi); have h2 := mem_S1.1 (e.VS j hj); rw [← hij] at h2; omega
    intro r s h
    have h1 := congrFun h (U s.1)
    have h2 := congrFun h (V s.2)
    simp only [D, or_true, ite_true, e.Ui.eq_iff, e.Vi.eq_iff, disj, (disj _ _).symm, or_false,
      false_or] at h1 h2
    refine Prod.ext ?_ ?_
    · by_contra hne; rw [ite_eq_right (Ne.symm hne)] at h1; exact c.hab h1
    · by_contra hne; rw [ite_eq_right (Ne.symm hne)] at h2; exact c.hab h2
  have rect : ∀ u v, u ≠ r0.1 → v ≠ r0.2 →
      D a b U V (u, v) ∉ cols φ ∨ D a b U V (r0.1, v) ∉ cols φ ∨ D a b U V (u, r0.2) ∉ cols φ := by
    intro u v hu hv
    by_contra hall
    push Not at hall
    obtain ⟨a1, a2, a3⟩ := hall
    have hadd : D a b U V r0 + D a b U V (u, v) = D a b U V (r0.1, v) + D a b U V (u, r0.2) := by
      have disj : ∀ i j, U i ≠ V j := by
        intro i j hij
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · rw [hi, hj, e.U0, e.V0] at hij; exact c.ne hij
        · have := e.VS j hj; rw [← hij, hi, e.U0] at this; exact (c.symm.S1_ne this).2 rfl
        · have := e.US i hi; rw [hij, hj, e.V0] at this; exact (c.S1_ne this).2 rfl
        · have h1 := mem_S1.1 (e.US i hi); have h2 := mem_S1.1 (e.VS j hj); rw [← hij] at h2; omega
      have hs : ∀ (r : Fin 3 × Fin 3) x, D a b U V r x
          = a + (if x = U r.1 then b - a else 0) + if x = V r.2 then b - a else 0 := by
        intro r x
        simp only [D]
        by_cases h1 : x = U r.1
        · have h2 : x ≠ V r.2 := by rw [h1]; exact disj _ _
          rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2]; ring
        · by_cases h2 : x = V r.2
          · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2]; ring
          · rw [ite_eq_right (by tauto), ite_eq_right h1, ite_eq_right h2]; ring
      funext x
      simp only [Pi.add_apply, hs]; ring
    have := congrArg (fun y ↦ (φ g *ᵥ y) m) hadd
    simp only [Matrix.mulVec_add, Pi.add_apply] at this
    rw [hmap, himg _ a1 (fun h ↦ hu (congrArg Prod.fst (hDinj h))),
      himg _ a2 (fun h ↦ hv (congrArg Prod.snd (hDinj h))),
      himg _ a3 (fun h ↦ hu (congrArg Prod.fst (hDinj h))), Matrix.col_apply, hhigh] at this
    exact c.hab (by linarith)
  obtain ⟨u1, u2, v1, v2, w⟩ : ∃ u1 u2 v1 v2 : Fin 3, u1 ≠ r0.1 ∧ u2 ≠ r0.1 ∧ v1 ≠ r0.2 ∧ v2 ≠ r0.2 ∧
      u1 ≠ u2 ∧ v1 ≠ v2 := by
    have : ∀ x : Fin 3, ∃ y z : Fin 3, y ≠ x ∧ z ≠ x ∧ y ≠ z := by decide
    obtain ⟨y, z, h1, h2, h3⟩ := this r0.1
    obtain ⟨y', z', h1', h2', h3'⟩ := this r0.2
    exact ⟨y, z, y', z', h1, h2, h1', h2', h3, h3'⟩
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := w
  obtain ⟨s1, s2, hs, n1, n2⟩ : ∃ s1 s2 : Fin 3 × Fin 3, s1 ≠ s2 ∧ D a b U V s1 ∉ cols φ ∧
      D a b U V s2 ∉ cols φ := by
    rcases rect u1 v1 w1 w3 with r | r | r <;> rcases rect u2 v2 w2 w4 with r' | r' | r' <;>
      refine ⟨_, _, ?_, r, r'⟩ <;> simp [w1, w3, w5, w6, w2.symm, w4.symm]
  let T : Finset (Fin 3 × Fin 3) := (Finset.univ.erase s1).erase s2
  have hT : T.card = 7 := by
    rw [Finset.card_erase_of_mem (by simp [hs.symm]), Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have hsub : cols φ ⊆ insert ((φ 1).col m) (D a b U V '' (T : Set (Fin 3 × Fin 3))) := by
    intro y hy
    obtain ⟨k, j, rfl⟩ := id hy
    rcases hcl k j with ⟨r, hr⟩ | hr
    · refine Or.inr ⟨r, ?_, hr.symm⟩
      rw [hr] at hy
      simp only [T, Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
        Set.mem_singleton_iff]
      exact ⟨by rintro rfl; exact n1 hy, by rintro rfl; exact n2 hy⟩
    · exact Or.inl hr
  have hfin : (D a b U V '' (T : Set (Fin 3 × Fin 3))).Finite := (Finset.finite_toSet _).image _
  refine (Set.ncard_le_ncard hsub (hfin.insert _)).trans ((Set.ncard_insert_le _ _).trans ?_)
  have := Set.ncard_image_le (f := D a b U V) (Finset.finite_toSet T)
  rw [Set.ncard_coe_finset, hT] at this
  omega

/-- Column counts two at sizes six and eight. -/
theorem embeds (c : ColTwo φ a b q h0 h1) (hq : q = 3 ∨ q = 4) : EmbedsInSym G n := by
  classical
  have a1 := c.card_S1
  have a2 := c.card_N
  have hn := c.hn
  obtain ⟨p, hp⟩ : ∃ p, p + (Bo φ b h0 h1).card = q + 1 := ⟨_, a1⟩
  have hcols := c.ncard_cols hp
  by_cases hN0 : (N φ b h0 h1).card = 0
  · obtain ⟨U, V, e⟩ := c.exists_enums hp
    refine (c.layout hp e fun g m hm ↦ ?_).embeds c.tv c.hab
    rw [Finset.card_eq_zero.1 hN0] at hm; simp at hm
  · by_cases hcase : q = 4 ∧ (N φ b h0 h1).card = 1
    · obtain ⟨rfl, hN1⟩ := hcase
      obtain rfl : p = 2 := by omega
      obtain ⟨m, hm⟩ := Finset.card_eq_one.1 hN1
      by_cases hfix : ∀ g, (φ g).col m = (φ 1).col m
      · obtain ⟨U, V, e⟩ := c.exists_enums hp
        refine (c.layout hp e fun g m' hm' ↦ ?_).embeds c.tv c.hab
        rw [hm, Finset.mem_singleton] at hm'; rw [hm']; exact hfix g
      · push Not at hfix
        obtain ⟨g, hg⟩ := hfix
        exact c.tv.embeds_of_cols ((c.ncard_cols_moved hp hm hg).trans (by omega))
    · refine c.tv.embeds_of_cols (hcols.trans ?_)
      have hp2 : p ≤ 1 := by omega
      have : (p + 1) * (p + 1) ≤ 4 := by nlinarith
      rcases hq with rfl | rfl
      · interval_cases p <;> omega
      · interval_cases p <;> omega

end ColTwo

end TwoValued

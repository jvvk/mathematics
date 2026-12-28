import LeanProofs.FiveCell.Main

/-!
# Theorem 2 (five cells in a line) and Theorem 3 (no finite list of period lattices)
-/

namespace FiveCell

/-- Theorem 2(a), five different residues: translations by multiples of five. -/
theorem line_distinct {a b c d e : ℤ}
    (hn : [(a : ZMod 5), (b : ZMod 5), (c : ZMod 5), (d : ZMod 5), (e : ZMod 5)].Nodup) :
    TilesPlane (lineSet {a, b, c, d, e}) := by
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn'
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hn'
  have := tilesPlane_of_count ![a, b, c, d, e]
    ![fun p ↦ decide (row p = 0), fun _ ↦ false, fun _ ↦ false, fun _ ↦ false] fun x y ↦ by
      have r0 : ∀ e : ℤ, (row (x - e, y) = 0) = (row (x, y) = e) := fun e ↦ by
        rw [← sub_eq_zero (a := row (x, y))]; simp only [row]; push_cast; ring_nf
      simp only [Fin.sum_univ_four, Fin.sum_univ_five, Matrix.cons_val, centre, r0,
        Bool.toNat_false, add_zero]
      rcases mem_five' hn (row (x, y)) with h | h | h | h | h <;> rw [h]
      · simp [n1, n2, n3, n4]
      · simp [Ne.symm n1, n5, n6, n7]
      · simp [Ne.symm n2, Ne.symm n5, n8, n9]
      · simp [Ne.symm n3, Ne.symm n6, Ne.symm n8, n10]
      · simp [Ne.symm n4, Ne.symm n7, Ne.symm n9, Ne.symm n10]
  convert this using 2
  ext z; simp [Fin.exists_fin_succ, eq_comm]

/-- Theorem 2(c) for a single cell at `0`. -/
theorem line_c {a b c d m m' : ℤ} {s : ℕ} (hm : Odd m) (hm' : Odd m')
    (hl : b - a = 2 ^ s * m) (hg : d - c = 2 ^ s * m')
    (eab : (a : ZMod 5) = b) (ecd : (c : ZMod 5) = d) (hr : (a : ZMod 5) ≠ 0)
    (hs : (c : ZMod 5) ≠ 0) (hrs : (a : ZMod 5) ≠ c) : TilesPlane (lineSet {0, a, b, c, d}) := by
  by_cases h : (a : ZMod 5) + c = 0
  · exact line_c_opposite hm hm' hl hg eab ecd hr (by linear_combination h)
  · exact line_c_same hm hm' hl hg eab ecd hr hs hrs h

/-- Theorem 2(b) for a single cell at `0`, the pair `a, b` having the smaller valuation. -/
theorem line_b_lt {a b c d m m' : ℤ} {s t : ℕ} (hst : s < t) (hm : Odd m) (hm' : Odd m')
    (hl : b - a = 2 ^ s * m) (hg : d - c = 2 ^ t * m')
    (eab : (a : ZMod 5) = b) (ecd : (c : ZMod 5) = d) (hr : (a : ZMod 5) ≠ 0)
    (hs : (c : ZMod 5) ≠ 0) (hrs : (a : ZMod 5) ≠ c) (hsum : (a : ZMod 5) + c ≠ 0)
    (hodd : Odd a ∨ Odd b ∨ Odd c ∨ Odd d) : TilesPlane (lineSet {0, a, b, c, d}) := by
  have swap : ({0, a, b, c, d} : Finset ℤ) = {0, b, a, c, d} := by ext; simp; tauto
  have neg_odd : Odd (-m) := by simpa using hm
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · -- Case 1
    have hba : Odd (b - a) := by rw [hl]; simpa using hm
    rcases Int.even_or_odd a with h | h
    · exact line_b_one hst hm' hg h (by simpa using hba.add_even h) eab ecd hr hs hrs hsum
    · rw [swap]
      have hb : Even b := by simpa using hba.add_odd h
      exact line_b_one hst hm' hg hb h eab.symm ecd (eab ▸ hr) hs (eab ▸ hrs) (eab ▸ hsum)
  have hne : a - c ≠ 0 := fun h ↦ hrs (by rw [sub_eq_zero.1 h])
  obtain ⟨j, n, hn, hac⟩ := exists_two_pow_mul_odd hne
  rcases lt_or_ge j s with hj | hj
  · exact line_b_two hj (hj.trans hst) hm hm' hn hl hg hac eab ecd hr hs hrs hsum hst
  · -- Case 3: all parameters are odd
    have pow_even : ∀ {k : ℕ}, 1 ≤ k → ∀ z : ℤ, Even (2 ^ k * z) := fun {k} hk z ↦ by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add, pow_one, mul_assoc]; exact even_two_mul _
    have e1 : Even (b - a) := hl ▸ pow_even hs1 m
    have e2 : Even (d - c) := hg ▸ pow_even (le_trans hs1 hst.le) m'
    have e3 : Even (a - c) := hac ▸ pow_even (le_trans hs1 hj) n
    have ha : Odd a := by
      rw [Int.even_sub] at e1 e2 e3
      simp only [← Int.not_even_iff_odd] at hodd ⊢
      tauto
    rcases hj.eq_or_lt with rfl | hj
    · -- exchange `a` and `b`
      rw [swap]
      obtain ⟨q, hq⟩ := hn.add_odd hm
      have hb : Odd b := by simpa using e1.add_odd ha
      exact line_b_three (k := -q) (m := -m) hs1 hst hb neg_odd hm' (by linear_combination -hl) hg
        (by linear_combination -hac - hl - 2 ^ s * hq) eab.symm ecd (eab ▸ hr) hs (eab ▸ hrs)
        (eab ▸ hsum)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hj
      exact line_b_three (k := -(2 ^ i * n)) hs1 hst ha hm hm' hl hg
        (by linear_combination -hac) eab ecd hr hs hrs hsum

/-- A tiling by a line animal on the axis gives one for every line animal with the same
parameters. -/
theorem TilesPlane.line {P : Finset ℤ} (h : TilesPlane (lineSet P)) (p v : ℤ × ℤ) (hv : v ≠ 0) :
    TilesPlane (P.image fun t ↦ p + t • v) := by
  let φ : ℤ × ℤ →+ ℤ × ℤ :=
    { toFun := fun z ↦ (z.1 * v.1 - z.2 * v.2, z.1 * v.2 + z.2 * v.1)
      map_zero' := by simp
      map_add' := fun a b ↦ by ext <;> simp <;> ring }
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun z hz ↦ ?_
    have h1 : z.1 * v.1 - z.2 * v.2 = 0 := congrArg Prod.fst hz
    have h2 : z.1 * v.2 + z.2 * v.1 = 0 := congrArg Prod.snd hz
    have hpos : 0 < v.1 * v.1 + v.2 * v.2 := by
      by_contra hle
      have a1 : v.1 = 0 := by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]
      have a2 : v.2 = 0 := by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]
      exact hv (Prod.ext a1 a2)
    have b1 : z.1 * (v.1 * v.1 + v.2 * v.2) = 0 := by linear_combination v.1 * h1 + v.2 * h2
    have b2 : z.2 * (v.1 * v.1 + v.2 * v.2) = 0 := by linear_combination -v.2 * h1 + v.1 * h2
    exact Prod.ext ((mul_eq_zero.1 b1).resolve_right hpos.ne')
      ((mul_eq_zero.1 b2).resolve_right hpos.ne')
  refine ((TilesBy.map h φ hφ).translate fun k ↦ rot k p).extend id fun k ↦ ?_
  simp only [id, lineSet, Finset.image_image]
  refine Finset.image_congr fun t _ ↦ ?_
  fin_cases k <;> ext <;> simp [φ, rot] <;> ring

theorem image_shift (P : Finset ℤ) (t₀ : ℤ) (p v : ℤ × ℤ) :
    (P.image fun t ↦ p + t • v) = (P.image (· - t₀)).image fun t ↦ (p + t₀ • v) + t • v := by
  rw [Finset.image_image]
  refine Finset.image_congr fun t _ ↦ ?_
  simp only [Function.comp, sub_smul]; abel

/-- The residues modulo 5 of a set of integers. -/
def residues (P : Finset ℤ) : Finset (ZMod 5) := P.image fun t : ℤ ↦ (t : ZMod 5)

/-- Type `2,2,1`: three residues, none shared by more than two of the integers. -/
def TypeTwoTwoOne (P : Finset ℤ) : Prop :=
  (residues P).card = 3 ∧ ∀ r : ZMod 5, (P.filter fun t : ℤ ↦ (t : ZMod 5) = r).card ≤ 2

theorem nodup_of_card {α : Type*} [DecidableEq α] {l : List α} (h : l.toFinset.card = l.length) :
    l.Nodup :=
  Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 h)

theorem card_five {P : Finset ℤ} (hP : P.card = 5) : ∃ a b c d e, P = {a, b, c, d, e} := by
  obtain ⟨a, t, -, rfl, ht⟩ := Finset.card_eq_succ.1 hP
  obtain ⟨b, u, -, rfl, hu⟩ := Finset.card_eq_succ.1 ht
  obtain ⟨c, d, e, -, -, -, rfl⟩ := Finset.card_eq_three.1 hu
  exact ⟨a, b, c, d, e, rfl⟩

section Reorder

variable {α : Type*} [DecidableEq α] (a b c d e : α)

theorem reorder₁ : ({a, b, c, d, e} : Finset α) = {e, a, b, c, d} := by
  ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem reorder₂ : ({a, b, c, d, e} : Finset α) = {d, a, b, c, e} := by
  ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem reorder₃ : ({a, b, c, d, e} : Finset α) = {c, a, b, d, e} := by
  ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem reorder₄ : ({a, b, c, d, e} : Finset α) = {a, d, e, b, c} := by
  ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem reorder₅ : ({a, b, c, d, e} : Finset α) = {a, b, c, e, d} := by
  ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem reorder₆ : ({a, b, c, d, e} : Finset α) = {a, b, d, e, c} := by
  ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

end Reorder

theorem extract_pair {P : Finset ℤ} (hP : P.card = 5) (h : (residues P).card < 5) :
    ∃ x y u v w, P = {x, y, u, v, w} ∧ [x, y, u, v, w].Nodup ∧ (x : ZMod 5) = y := by
  obtain ⟨x, hx, y, hy, hxy, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := P) (t := residues P) (f := fun t : ℤ ↦ (t : ZMod 5)) (by omega)
    fun a ha ↦ Finset.mem_image_of_mem _ ha
  have h3 : ((P.erase x).erase y).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy.symm, hy⟩), Finset.card_erase_of_mem hx, hP]
  obtain ⟨u, v, w, huv, huw, hvw, hQ⟩ := Finset.card_eq_three.1 h3
  have hPe : P = {x, y, u, v, w} := by
    rw [← hQ, Finset.insert_erase (Finset.mem_erase.2 ⟨hxy.symm, hy⟩), Finset.insert_erase hx]
  refine ⟨x, y, u, v, w, hPe, ?_, e⟩
  have hc : [x, y, u, v, w].toFinset.card = [x, y, u, v, w].length := by
    rw [show [x, y, u, v, w].toFinset = P by rw [hPe]; ext; simp, hP]; rfl
  exact nodup_of_card hc

theorem extract_two_pairs {P : Finset ℤ} (hP : P.card = 5) (h : TypeTwoTwoOne P) :
    ∃ z a b c d, P = {z, a, b, c, d} ∧ a ≠ b ∧ c ≠ d ∧ (a : ZMod 5) = b ∧ (c : ZMod 5) = d ∧
      (a : ZMod 5) ≠ z ∧ (c : ZMod 5) ≠ z ∧ (a : ZMod 5) ≠ c := by
  obtain ⟨x, y, u, v, w, rfl, hn, e⟩ := extract_pair hP (by rw [h.1]; norm_num)
  obtain ⟨h3, h2⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hn
  have third : ∀ t ∈ ({x, y, u, v, w} : Finset ℤ), t ≠ x → t ≠ y → (x : ZMod 5) ≠ t := by
    intro t ht hx hy hxt
    have : ({x, y, t} : Finset ℤ) ⊆ ({x, y, u, v, w} : Finset ℤ).filter
        fun t : ℤ ↦ (t : ZMod 5) = x := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · simp
      · simp [e]
      · exact Finset.mem_filter.2 ⟨ht, hxt.symm⟩
    have := (Finset.card_le_card this).trans (h2 x)
    rw [Finset.card_eq_three.2 ⟨x, y, t, n1, hx.symm, hy.symm, rfl⟩] at this
    omega
  have tu := third u (by simp) (Ne.symm n2) (Ne.symm n5)
  have tv := third v (by simp) (Ne.symm n3) (Ne.symm n6)
  have tw := third w (by simp) (Ne.symm n4) (Ne.symm n7)
  have card3 : ({(x : ZMod 5), (u : ZMod 5), (v : ZMod 5), (w : ZMod 5)} : Finset (ZMod 5)).card
      = 3 := by
    rw [← h3]; congr 1; ext r; simp [residues, ← e]
  have key : ∀ x u v w : ZMod 5, x ≠ u → x ≠ v → x ≠ w → ({x, u, v, w} : Finset (ZMod 5)).card = 3 →
      (u = v ∧ u ≠ w) ∨ (u = w ∧ u ≠ v) ∨ (v = w ∧ v ≠ u) := by decide
  rcases key _ _ _ _ tu tv tw card3 with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact ⟨w, x, y, u, v, reorder₁ ..,  n1, n8, e, k1, tw, k2, tu⟩
  · exact ⟨v, x, y, u, w, reorder₂ ..,  n1, n9, e, k1, tv, k2, tu⟩
  · exact ⟨u, x, y, v, w, reorder₃ ..,  n1, n10, e, k1, tu, k2, tv⟩

/-- **Theorem 2.** Let `P` be five integers whose differences have no common factor. The five cells
`p + t v`, `t ∈ P`, tile the plane by translations and rotations if
(a) at least four residues modulo 5 occur (types `1,1,1,1,1` and `2,1,1,1`), or
(b) the type is `2,2,1` and the sum of `P` is not a multiple of 5, or
(c) the type is `2,2,1` and the differences of the two pairs of equal residue are divisible by
exactly the same power of 2. -/
theorem theorem_two (P : Finset ℤ) (hP : P.card = 5)
    (hgcd : ∀ k : ℤ, (∀ x ∈ P, ∀ y ∈ P, k ∣ x - y) → IsUnit k)
    (hT : 4 ≤ (residues P).card ∨
      (TypeTwoTwoOne P ∧ ¬(5 : ℤ) ∣ ∑ t ∈ P, t) ∨
      (TypeTwoTwoOne P ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ x' ∈ P, ∀ y' ∈ P, x ≠ y → x' ≠ y' →
        (x : ZMod 5) = y → (x' : ZMod 5) = y' →
        padicValInt 2 (x - y) = padicValInt 2 (x' - y')))
    (p v : ℤ × ℤ) (hv : v ≠ 0) : TilesPlane (P.image fun t ↦ p + t • v) := by
  have val : ∀ {j : ℕ} {m : ℤ}, Odd m → padicValInt 2 (2 ^ j * m) = j := by
    intro j m hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    rw [padicValInt.mul (by positivity) hm0]
    have h1 : padicValInt 2 ((2 : ℤ) ^ j) = j := by
      have := padicValInt.of_nat (p := 2) (n := 2 ^ j)
      push_cast at this
      rw [this, Nat.multiplicity_prime_pow]
    have h2 : ¬((2 : ℕ) : ℤ) ∣ m := by
      push_cast; exact Int.two_dvd_ne_zero.2 (Int.odd_iff.1 hm)
    rw [h1, padicValInt.eq_zero_of_not_dvd h2, add_zero]
  -- not all differences from a fixed element are even
  have parity : ∀ z ∈ P, ∃ t ∈ P, Odd (t - z) := by
    intro z hz
    by_contra hcon
    push Not at hcon
    have := hgcd 2 fun x hx y hy ↦ by
      have h1 := (hcon x hx).two_dvd
      have h2 := (hcon y hy).two_dvd
      have := dvd_sub h1 h2
      simpa using this
    exact absurd this (by decide)
  have two_pairs : TypeTwoTwoOne P → ((¬(5 : ℤ) ∣ ∑ t ∈ P, t) ∨ ∀ x ∈ P, ∀ y ∈ P, ∀ x' ∈ P,
      ∀ y' ∈ P, x ≠ y → x' ≠ y' → (x : ZMod 5) = y → (x' : ZMod 5) = y' →
        padicValInt 2 (x - y) = padicValInt 2 (x' - y')) →
      TilesPlane (P.image fun t ↦ p + t • v) := by
    intro hty hor
    obtain ⟨z, a, b, c, d, hPe, hab, hcd, eab, ecd, haz, hcz, hac⟩ := extract_two_pairs hP hty
    rw [image_shift P z p v]
    refine TilesPlane.line ?_ _ v hv
    have hshift : P.image (· - z) = {0, a - z, b - z, c - z, d - z} := by
      rw [hPe]; simp [Finset.image_insert]
    rw [hshift]
    obtain ⟨s, m, hm, hl⟩ := exists_two_pow_mul_odd (sub_ne_zero.2 hab.symm)
    obtain ⟨t, m', hm', hg⟩ := exists_two_pow_mul_odd (sub_ne_zero.2 hcd.symm)
    have hl' : (b - z) - (a - z) = 2 ^ s * m := by rw [← hl]; ring
    have hg' : (d - z) - (c - z) = 2 ^ t * m' := by rw [← hg]; ring
    have e1 : ((a - z : ℤ) : ZMod 5) = ((b - z : ℤ) : ZMod 5) := by push_cast; rw [eab]
    have e2 : ((c - z : ℤ) : ZMod 5) = ((d - z : ℤ) : ZMod 5) := by push_cast; rw [ecd]
    have e3 : ((a - z : ℤ) : ZMod 5) ≠ 0 := by push_cast; exact sub_ne_zero.2 haz
    have e4 : ((c - z : ℤ) : ZMod 5) ≠ 0 := by push_cast; exact sub_ne_zero.2 hcz
    have e5 : ((a - z : ℤ) : ZMod 5) ≠ ((c - z : ℤ) : ZMod 5) := by
      push_cast; exact fun h ↦ hac (sub_left_injective h)
    by_cases hst : s = t
    · subst hst; exact line_c hm hm' hl' hg' e1 e2 e3 e4 e5
    rcases hor with hsum | hval
    · have e6 : ((a - z : ℤ) : ZMod 5) + ((c - z : ℤ) : ZMod 5) ≠ 0 := by
        intro h0
        refine hsum ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 ?_)
        have hnd : [z, a, b, c, d].Nodup := by
          refine nodup_of_card ?_
          rw [show [z, a, b, c, d].toFinset = P by rw [hPe]; ext; simp, hP]; rfl
        have hsm : ∑ t ∈ P, t = z + a + b + c + d := by
          rw [show P = [z, a, b, c, d].toFinset by rw [hPe]; ext; simp, List.sum_toFinset _ hnd]
          simp; ring
        rw [hsm]
        have five : (5 : ZMod 5) = 0 := by decide
        push_cast at h0 ⊢
        linear_combination 2 * h0 + z * five - eab - ecd
      obtain ⟨q, hq, hqo⟩ := parity z (by rw [hPe]; simp)
      have hodd : Odd (a - z) ∨ Odd (b - z) ∨ Odd (c - z) ∨ Odd (d - z) := by
        rw [hPe] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · simp at hqo
        all_goals tauto
      rcases lt_or_gt_of_ne hst with h | h
      · exact line_b_lt h hm hm' hl' hg' e1 e2 e3 e4 e5 e6 hodd
      · rw [reorder₄ (0 : ℤ)]
        exact line_b_lt h hm' hm hg' hl' e2 e1 e4 e3 e5.symm (by rwa [add_comm])
          (by rcases hodd with h | h | h | h <;> simp [h])
    · have := hval b (by rw [hPe]; simp) a (by rw [hPe]; simp) d (by rw [hPe]; simp) c
        (by rw [hPe]; simp) hab.symm hcd.symm eab.symm ecd.symm
      rw [hl, hg, val hm, val hm'] at this
      exact absurd this hst
  rcases hT with h4 | ⟨h, hs⟩ | ⟨h, hs⟩
  · by_cases h5 : (residues P).card = 5
    · -- five residues
      obtain ⟨a, b, c, d, e, hPe⟩ := card_five hP
      have hn : [(a : ZMod 5), (b : ZMod 5), (c : ZMod 5), (d : ZMod 5), (e : ZMod 5)].Nodup := by
        refine nodup_of_card ?_
        rw [show [(a : ZMod 5), (b : ZMod 5), (c : ZMod 5), (d : ZMod 5), (e : ZMod 5)].toFinset =
          residues P by rw [hPe]; ext r; simp [residues, eq_comm], h5]
        rfl
      rw [hPe]
      exact (line_distinct hn).line p v hv
    · -- type `2,1,1,1`
      have hle : (residues P).card ≤ 5 := (Finset.card_image_le).trans hP.le
      obtain ⟨x, y, u, w, q, hPe, hnd, e⟩ := extract_pair hP (by omega)
      have hxy : x ≠ y := by simp at hnd; tauto
      have card4 : ({(x : ZMod 5), (u : ZMod 5), (w : ZMod 5), (q : ZMod 5)} : Finset (ZMod 5)).card
          = 4 := by
        rw [show ({(x : ZMod 5), (u : ZMod 5), (w : ZMod 5), (q : ZMod 5)} : Finset (ZMod 5)) =
          residues P by rw [hPe]; ext r; simp [residues, ← e]]
        omega
      have hn4 : [(x : ZMod 5), (u : ZMod 5), (w : ZMod 5), (q : ZMod 5)].Nodup :=
        nodup_of_card (by simpa using card4)
      rw [image_shift P x p v]
      refine TilesPlane.line ?_ _ v hv
      have hshift : P.image (· - x) = {0, y - x, u - x, w - x, q - x} := by
        rw [hPe]; simp [Finset.image_insert]
      rw [hshift]
      have hd0 : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
      have hd : ((y - x : ℤ) : ZMod 5) = 0 := by push_cast; rw [e, sub_self]
      obtain ⟨g, hg, hgo⟩ := parity x (by rw [hPe]; simp)
      have hodd : Odd (y - x) ∨ Odd (u - x) ∨ Odd (w - x) ∨ Odd (q - x) := by
        rw [hPe] at hg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · simp at hgo
        all_goals tauto
      have key : ∀ x u w q : ZMod 5, [x, u, w, q].Nodup → ∃ h,
          ([0, u - x, w - x, q - x, h].Nodup ∧ u - x + (w - x) = h ∧ q - x + (q - x) = h) ∨
          ([0, u - x, q - x, w - x, h].Nodup ∧ u - x + (q - x) = h ∧ w - x + (w - x) = h) ∨
          ([0, w - x, q - x, u - x, h].Nodup ∧ w - x + (q - x) = h ∧ u - x + (u - x) = h) := by
        decide
      obtain ⟨h, ⟨hn, h1, h2⟩ | ⟨hn, h1, h2⟩ | ⟨hn, h1, h2⟩⟩ := key _ _ _ _ hn4
      · exact line_a (h := h) hd0 hd (by push_cast; exact hn) (by push_cast; exact h1)
          (by push_cast; exact h2) hodd
      · rw [reorder₅ (0 : ℤ)]
        exact line_a (h := h) hd0 hd (by push_cast; exact hn) (by push_cast; exact h1)
          (by push_cast; exact h2) (by rcases hodd with h | h | h | h <;> simp [h])
      · rw [reorder₆ (0 : ℤ)]
        exact line_a (h := h) hd0 hd (by push_cast; exact hn) (by push_cast; exact h1)
          (by push_cast; exact h2) (by rcases hodd with h | h | h | h <;> simp [h])
  · exact two_pairs h (.inl hs)
  · exact two_pairs h (.inr hs)

/-! ### Theorem 3 -/

/-- A set of placed copies of `A` that partitions the plane. -/
def IsTiling (A : Finset (ℤ × ℤ)) (T : Set (Fin 4 × (ℤ × ℤ))) : Prop :=
  T.PairwiseDisjoint (placed A) ∧ ⋃ s ∈ T, placed A s = Set.univ

/-- `z` is a period: moving any tile by `z` gives a tile. -/
def IsPeriod (A : Finset (ℤ × ℤ)) (T : Set (Fin 4 × (ℤ × ℤ))) (z : ℤ × ℤ) : Prop :=
  ∀ s ∈ T, ∃ s' ∈ T, placed A s' = (· + z) '' placed A s

/-- **Theorem 3.** For every `n` there is a five-celled animal that tiles the plane, but no tiling
by it has a lattice of periods of index at most `n`. -/
theorem theorem_three (n : ℕ) : ∃ A : Finset (ℤ × ℤ), A.card = 5 ∧ TilesPlane A ∧
    ∀ T, IsTiling A T → ∀ L : AddSubgroup (ℤ × ℤ), (∀ z ∈ L, IsPeriod A T z) →
      L.index ≠ 0 → n < L.index := by
  have hm : (0 : ℤ) < n.factorial := by exact_mod_cast n.factorial_pos
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = n.factorial := ⟨_, rfl⟩
  rw [← hM] at hm
  have hcard : ({0, 5 * M, 1, 3, 2} : Finset ℤ).card = 5 := by
    have h := List.toFinset_card_of_nodup (l := [0, 5 * M, 1, 3, 2]) (by simp; omega)
    simpa using h
  have hinj : Function.Injective fun a : ℤ ↦ ((a, 0) : ℤ × ℤ) := fun a b h ↦ congrArg Prod.fst h
  refine ⟨lineSet {0, 5 * M, 1, 3, 2}, by rw [lineSet, Finset.card_image_of_injective _ hinj, hcard],
    line_a (h := 4) (by omega) ?_ (by decide) (by decide) (by decide) (.inr (.inl odd_one)), ?_⟩
  · have : (5 : ZMod 5) = 0 := by decide
    push_cast; rw [this, zero_mul]
  intro T hT L hL hi
  by_contra hle
  push Not at hle
  -- the index divides `M`, so every rotation of `(5M, 0)` is a period
  obtain ⟨q, hq⟩ : (L.index : ℤ) ∣ M := by
    rw [hM]; exact_mod_cast Nat.dvd_factorial (Nat.pos_of_ne_zero hi) hle
  have hz : ∀ k, rot k (5 * M, 0) ∈ L := fun k ↦ by
    have h1 := L.nsmul_index_mem (rot k (5 * q, 0))
    convert h1 using 1
    fin_cases k <;> ext <;> simp [rot, hq] <;> ring
  -- take any tile and move it
  have h0 : ((0, 0) : ℤ × ℤ) ∈ ⋃ s ∈ T, placed (lineSet {0, 5 * M, 1, 3, 2}) s :=
    hT.2 ▸ Set.mem_univ _
  obtain ⟨⟨k, c⟩, hs, -⟩ := Set.mem_iUnion₂.1 h0
  obtain ⟨s', hs', he⟩ := hL _ (hz k) (k, c) hs
  have cell : ∀ a ∈ ({0, 5 * M, 1, 3, 2} : Finset ℤ),
      rot k (a, 0) + c ∈ placed (lineSet {0, 5 * M, 1, 3, 2}) (k, c) := fun a ha ↦
    ⟨(a, 0), Finset.mem_image_of_mem _ ha, rfl⟩
  have r0 : rot k (0, 0) = 0 := by fin_cases k <;> rfl
  have in1 := cell (5 * M) (by simp)
  have in2 : rot k (5 * M, 0) + c ∈ placed (lineSet {0, 5 * M, 1, 3, 2}) s' := by
    rw [he]
    exact ⟨c, by simpa [r0] using cell 0 (by simp), add_comm _ _⟩
  have same : s' = (k, c) := by
    by_contra hne
    exact Set.disjoint_left.1 (hT.1 hs' hs hne) in2 in1
  -- the tile would contain the cell `10M`
  have in3 : rot k (5 * M, 0) + c + rot k (5 * M, 0) ∈ placed (lineSet {0, 5 * M, 1, 3, 2}) (k, c) := by
    rw [same] at he
    rw [he]; exact ⟨_, in1, rfl⟩
  obtain ⟨a, ha, hae⟩ := in3
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ha
  have ht10 : t = 10 * M := by
    have h1 : rot k (5 * M, 0) + rot k (5 * M, 0) = rot k (t, 0) := by
      have : rot k (5 * M, 0) + rot k (5 * M, 0) + c = rot k (t, 0) + c := by
        rw [← hae]; abel
      exact add_right_cancel this
    fin_cases k <;> simp [rot] at h1 <;> omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  omega

end FiveCell

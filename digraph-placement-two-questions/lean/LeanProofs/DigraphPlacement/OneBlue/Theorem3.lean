import LeanProofs.DigraphPlacement.OneBlue.Constructions
import LeanProofs.DigraphPlacement.OneBlue.Distinct

/-!
# Theorem 3 of `digraph-placement-two-questions`: games with one blue vertex

The listed values are indexed by `OBV`: `num z` for a listed number `z` (`1`, `0`, `-m`, `2^{-j}`,
`-m + 2^{-j}`) and `sw a b t` for the switch `T(a, b, t + 1)`, `a ≤ b`. `OBV.rc` is the paper's
least number of reds.

* `theorem3_list`: every position with one blue vertex equals a listed value, and has at least
  its least number of reds.
* `theorem3_distinct`: the listed values are pairwise distinct.
* `theorem3_realise`: each listed value is a one-blue position with exactly `rc` reds.
* `theorem3_least`: so `rc` is the least number of reds.
* `theorem3_count`: the listed values with least red count at most `k` form the explicit finite
  set `listK k`, of size `C(k+3,3) + k`.
-/

namespace DigraphPlacement

open SGame DNum

/-- The listed values of Theorem 3. `sw a b t` is the paper's `T(a, b, t + 1)`. -/
inductive OBV
  | num : DNum → OBV
  | sw : ℕ → ℕ → ℕ → OBV
  deriving DecidableEq

namespace OBV

def Valid : OBV → Prop
  | num z => Listed z
  | sw a b _ => a ≤ b

def game : OBV → SGame
  | num z => DNum.game z
  | sw a b t => Tsw a b t

/-- The least number of reds. -/
def rc : OBV → ℕ
  | num z => rcN z
  | sw _ b t => b + t + 1

end OBV

variable {V : Type} [DecidableEq V] {c : V → Bool} {adj : V → V → Prop} [DecidableRel adj]

/-- **Theorem 3, the list**: every Digraph placement position with exactly one blue vertex equals
a listed value, and has at least that value's least number of reds. -/
theorem theorem3_list {S : Finset V} {v : V} (h : OneBlue c S v) :
    ∃ p : OBV, p.Valid ∧ p.rc ≤ reds c S ∧ SGame.Equiv (game c adj S) p.game := by
  have hc := classify (adj := adj) S v h
  by_cases hcase : killers c adj S v = ∅ ∨ bP c adj S v < aP c adj S v
  · obtain ⟨z, hz, hrc, -, heq⟩ := hc.1 hcase
    exact ⟨OBV.num z, hz, hrc, heq⟩
  · push Not at hcase
    obtain ⟨t, hrc, heq⟩ := hc.2 hcase
    exact ⟨OBV.sw _ _ t, hcase.2, by simp only [OBV.rc]; omega, heq⟩

/-- **Theorem 3, distinctness**: distinct listed values are distinct games. -/
theorem theorem3_distinct {p q : OBV} (hp : p.Valid) (hq : q.Valid)
    (h : SGame.Equiv p.game q.game) : p = q := by
  rcases p with z | ⟨a, b, t⟩ <;> rcases q with z' | ⟨a', b', t'⟩
  · rw [val_injective ((game_equiv_iff z z').1 h)]
  · exact absurd h.symm (Tsw_ne_num hq t' z)
  · exact absurd h (Tsw_ne_num hp t z')
  · obtain ⟨rfl, rfl, rfl⟩ := Tsw_inj hp hq h
    rfl

/-! ### Explicit positions -/

/-- `v` with `a, d, nq, t` reds of kinds `0, 1, 2, 3`. -/
def mkS (a d nq t : ℕ) : Finset CV :=
  insert none ((Finset.range a).image (fun i => some (0, i)) ∪
    (Finset.range d).image (fun i => some (1, i)) ∪
    (Finset.range nq).image (fun i => some (2, i)) ∪
    (Finset.range t).image (fun i => some (3, i)))

lemma cnt_mkS (a d nq t k : ℕ) (hk3 : k ≤ 3) :
    cnt k (mkS a d nq t) =
      if k = 0 then a else if k = 1 then d else if k = 2 then nq else if k = 3 then t else 0 := by
  unfold cnt mkS
  rw [Finset.filter_insert, if_neg (by simp [kd]), Finset.filter_union, Finset.filter_union,
    Finset.filter_union]
  simp only [Finset.filter_image]
  have hinj : ∀ k' : ℕ, Function.Injective fun i : ℕ => (some (k', i) : CV) := by
    intro k' i j hij; simpa using hij
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  all_goals simp [kd, Function.comp_def, Finset.card_image_of_injective _ (hinj _)]

lemma fam_mkS (a d nq t : ℕ) : Fam (mkS a d nq t) a d nq t := by
  refine ⟨by simp [mkS], ?_, by rw [cnt_mkS _ _ _ _ _ (by norm_num)]; simp,
    by rw [cnt_mkS _ _ _ _ _ (by norm_num)]; simp, by rw [cnt_mkS _ _ _ _ _ (by norm_num)]; simp,
    by rw [cnt_mkS _ _ _ _ _ (by norm_num)]; simp⟩
  intro p hp
  simp only [mkS, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_union, Finset.mem_image,
    Finset.mem_range, Option.some.injEq] at hp
  rcases hp with ((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩ <;> simp

lemma reds_fam {S : Finset CV} {a d nq t : ℕ} (h : Fam S a d nq t) :
    reds cC S = a + d + nq + t := by
  have hsplit : S.filter (fun x => cC x = false) =
      S.filter (fun x => kd x = some 0 ∨ kd x = some 1) ∪
        S.filter (fun x => kd x = some 2 ∨ kd x = some 3) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    cases x with
    | none => simp [cC, kd]
    | some p =>
      by_cases hS : some p ∈ S
      · have := h.2.1 p hS
        simp [hS, cC, kd]
        omega
      · simp [hS]
  unfold reds
  rw [hsplit, Finset.card_union_of_disjoint, card_filter_two (by norm_num),
    card_filter_two (by norm_num), h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  · ring
  · refine Finset.disjoint_filter.2 fun x _ h1 h2 => ?_
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> simp at h2

/-- **Theorem 3, the constructions**: every listed value is a position with one blue vertex and
exactly its least number of reds. -/
theorem theorem3_realise {p : OBV} (hp : p.Valid) :
    ∃ (vq : Bool) (S : Finset CV), OneBlue cC S none ∧ reds cC S = p.rc ∧
      SGame.Equiv (game cC (adjC vq) S) p.game := by
  rcases p with z | ⟨a, b, t⟩
  · rcases z with n | ⟨a, j⟩
    · -- the integers `n ≤ 1`: `1 - n` isolated reds
      have hn : n ≤ 1 := hp
      refine ⟨true, mkS (1 - n).toNat 0 0 0, (fam_mkS _ _ _ _).oneBlue, ?_, ?_⟩
      · rw [reds_fam (fam_mkS _ _ _ _)]; simp [OBV.rc, rcN]
      · have e := fam_num true _ _ _ _ rfl (fam_mkS (1 - n).toNat 0 0 0)
        simp only [f1] at e
        rwa [show (1 : ℤ) - ((1 - n).toNat : ℤ) = n by omega] at e
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · -- `2^{-(j+1)}`: `j + 1` reds that `v` points to
        refine ⟨true, mkS 0 (j + 1) 0 0, (fam_mkS _ _ _ _).oneBlue, ?_, ?_⟩
        · rw [reds_fam (fam_mkS _ _ _ _)]; simp [OBV.rc, rcN]
        · exact fam_num true _ _ _ _ rfl (fam_mkS 0 (j + 1) 0 0)
      · -- `-a + 2^{-(j+1)}`, `a ≥ 1`
        obtain ⟨a0, rfl⟩ : ∃ a0, a = a0 + 1 := ⟨a - 1, by omega⟩
        refine ⟨false, mkS a0 0 1 j, (fam_mkS _ _ _ _).oneBlue, ?_, ?_⟩
        · rw [reds_fam (fam_mkS _ _ _ _)]; simp [OBV.rc, rcN]; try omega
        · exact fam_half _ _ _ _ rfl (fam_mkS a0 0 1 j)
  · -- `T(a, b, t + 1)`
    have hab : a ≤ b := hp
    refine ⟨true, mkS a (b - a) 1 t, (fam_mkS _ _ _ _).oneBlue, ?_, ?_⟩
    · rw [reds_fam (fam_mkS _ _ _ _)]; simp only [OBV.rc]; omega
    · have e := fam_sw _ _ _ _ _ rfl (fam_mkS a (b - a) 1 t)
      rwa [show a + (b - a) = b by omega] at e

/-- **Theorem 3, the least numbers of reds**: a one-blue position equal to a listed value has at
least that value's `rc` reds (and `theorem3_realise` attains it). -/
theorem theorem3_least {p : OBV} (hp : p.Valid) {S : Finset V} {v : V} (h : OneBlue c S v)
    (he : SGame.Equiv (game c adj S) p.game) : p.rc ≤ reds c S := by
  obtain ⟨q, hq, hrc, heq⟩ := theorem3_list (adj := adj) h
  rw [theorem3_distinct hp hq (SGame.Equiv.trans he.symm heq)]
  exact hrc

/-! ### The count -/

/-- The listed values with least red count at most `k`. -/
def listK (k : ℕ) : Finset OBV :=
  (Finset.range (k + 1)).image (fun i : ℕ => OBV.num (int (1 - (i : ℤ)))) ∪
  (Finset.range k).image (fun j => OBV.num (half 0 j)) ∪
  (Finset.range k).biUnion (fun a => (Finset.range (k - a)).image fun j => OBV.num (half (a + 1) j)) ∪
  (Finset.range k).biUnion (fun b =>
    ((Finset.range (b + 1)) ×ˢ (Finset.range (k - b))).image fun p => OBV.sw p.1 b p.2)

theorem mem_listK {k : ℕ} {p : OBV} : p ∈ listK k ↔ p.Valid ∧ p.rc ≤ k := by
  rcases p with z | ⟨a, b, t⟩
  · rcases z with n | ⟨a, j⟩
    · simp only [listK, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_product, OBV.num.injEq, int.injEq, reduceCtorEq, and_false, exists_false,
        false_or, or_false, OBV.Valid, Listed, OBV.rc, rcN, exists_prop]
      constructor
      · rintro ⟨i, hi, rfl⟩; omega
      · rintro ⟨h1, h2⟩; exact ⟨(1 - n).toNat, by omega, by omega⟩
    · simp only [listK, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_product, OBV.num.injEq, half.injEq, reduceCtorEq, and_false, exists_false,
        false_or, or_false, OBV.Valid, Listed, OBV.rc, rcN, true_and, exists_prop]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp only [ite_true]
        constructor
        · rintro (⟨j', hj, h⟩ | ⟨a', -, j', -, h⟩) <;> omega
        · intro hj; exact Or.inl ⟨j, by omega, by simp⟩
      · simp only [show a ≠ 0 by omega, ite_false]
        constructor
        · rintro (⟨j', -, h⟩ | ⟨a', ha', j', hj', h⟩) <;> omega
        · intro hj; exact Or.inr ⟨a - 1, by omega, j, by omega, by omega, rfl⟩
  · simp only [listK, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_product, reduceCtorEq, and_false, exists_false, false_or, OBV.Valid, OBV.rc,
      OBV.sw.injEq, Prod.exists, exists_prop]
    constructor
    · rintro ⟨b', hb', a', t', ⟨ha', ht'⟩, rfl, rfl, rfl⟩; omega
    · rintro ⟨hab, hk⟩; exact ⟨b, by omega, a, t, ⟨by omega, by omega⟩, rfl, rfl, rfl⟩

lemma card_half_part (k : ℕ) :
    ((Finset.range k).biUnion fun a =>
      (Finset.range (k - a)).image fun j => OBV.num (half (a + 1) j)).card =
      (k + 1).choose 2 := by
  rw [Finset.card_biUnion]
  · have : ∀ a ∈ Finset.range k,
        ((Finset.range (k - a)).image fun j => OBV.num (half (a + 1) j)).card = k - a := by
      intro a _
      rw [Finset.card_image_of_injective _ (fun i j h => by simpa using h), Finset.card_range]
    rw [Finset.sum_congr rfl this, ← sum_succ_id k]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun b hb => ?_
    have := Finset.mem_range.1 hb; omega
  · intro a _ a' _ hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    simp only [Finset.mem_image, Finset.mem_range] at hx hx'
    obtain ⟨j, -, rfl⟩ := hx
    obtain ⟨j', -, h⟩ := hx'
    simp only [OBV.num.injEq, half.injEq] at h
    omega

lemma card_sw_part (k : ℕ) :
    ((Finset.range k).biUnion fun b =>
      ((Finset.range (b + 1)) ×ˢ (Finset.range (k - b))).image fun p => OBV.sw p.1 b p.2).card =
      ∑ b ∈ Finset.range k, (b + 1) * (k - b) := by
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_range, Finset.card_range]
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [OBV.sw.injEq] at h
    simp [h.1, h.2.2]
  · intro b _ b' _ hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists] at hx hx'
    obtain ⟨_, _, -, rfl⟩ := hx
    obtain ⟨_, _, -, h⟩ := hx'
    simp only [OBV.sw.injEq] at h
    exact h.2.1.symm

/-- **Theorem 3, the count**: exactly `C(k+3,3) + k` listed values have least red count at most
`k`; by `theorem3_list`, `theorem3_realise`, `theorem3_least` and `theorem3_distinct` these are
exactly the values of one-blue positions with at most `k` reds. -/
theorem theorem3_count (k : ℕ) : (listK k).card = (k + 3).choose 3 + k := by
  unfold listK
  have hinj1 : Function.Injective fun i : ℕ => OBV.num (int (1 - (i : ℤ))) := by
    intro i j h; simp only [OBV.num.injEq, int.injEq] at h; omega
  have hinj2 : Function.Injective fun j : ℕ => OBV.num (half 0 j) := by
    intro i j h; simpa using h
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_range, Finset.card_range, card_half_part, card_sw_part]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have := count_identity hk
      omega
  all_goals
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_product, Prod.exists] at hx hx'
  · obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨j, -, h⟩ := hx'
    simp at h
  · rcases hx with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> obtain ⟨a, -, j, -, h⟩ := hx' <;> simp at h <;> omega
  · rcases hx with (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | ⟨a, -, j, -, rfl⟩ <;>
      obtain ⟨b, -, a', t, -, h⟩ := hx' <;> simp at h

/-- **Theorem 3, the count as stated**: the values of positions with one blue vertex and at most
`k` reds are exactly the `C(k+3,3) + k` members of `listK k`, which are pairwise distinct. -/
theorem theorem3_values (k : ℕ) :
    (∀ {W : Type} [DecidableEq W] (c : W → Bool) (adj : W → W → Prop) [DecidableRel adj]
        (S : Finset W) (v : W), OneBlue c S v → reds c S ≤ k →
        ∃ p ∈ listK k, SGame.Equiv (game c adj S) p.game) ∧
    (∀ p ∈ listK k, ∃ (vq : Bool) (S : Finset CV), OneBlue cC S none ∧ reds cC S ≤ k ∧
        SGame.Equiv (game cC (adjC vq) S) p.game) ∧
    (∀ p ∈ listK k, ∀ q ∈ listK k, SGame.Equiv p.game q.game → p = q) ∧
    (listK k).card = (k + 3).choose 3 + k := by
  refine ⟨fun c adj _ S v h hk => ?_, fun p hp => ?_, fun p hp q hq he => ?_, theorem3_count k⟩
  · obtain ⟨p, hv, hrc, he⟩ := theorem3_list (adj := adj) h
    exact ⟨p, mem_listK.2 ⟨hv, by omega⟩, he⟩
  · obtain ⟨hv, hk⟩ := mem_listK.1 hp
    obtain ⟨vq, S, h, hr, he⟩ := theorem3_realise hv
    exact ⟨vq, S, h, by omega, he⟩
  · exact theorem3_distinct (mem_listK.1 hp).1 (mem_listK.1 hq).1 he

end DigraphPlacement

#print axioms DigraphPlacement.theorem3_list
#print axioms DigraphPlacement.theorem3_distinct
#print axioms DigraphPlacement.theorem3_realise
#print axioms DigraphPlacement.theorem3_least
#print axioms DigraphPlacement.theorem3_count
#print axioms DigraphPlacement.mem_listK
#print axioms DigraphPlacement.theorem3_values

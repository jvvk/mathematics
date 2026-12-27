import LeanProofs.CubeTiling.Flexible
import LeanProofs.CubeTiling.Reserve

/-!
# Filling slots with the help of the flexible set (Section 9)
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M m : ℕ} [NeZero M]

theorem Cov.card {A B : Fin m → ZMod M} {G : Finset (Fin m)} {U : Finset (ZMod M)}
    (h : Cov A B G U) : #U = 4 * #G := by
  obtain ⟨o, h1, h2, rfl⟩ := h
  rw [Finset.card_biUnion h2, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]

/-- `trip` has a value avoiding a small set of slots. -/
theorem trip_avoid {X : Finset (ZMod M)} {b : Fin 3 → ZMod M} {K : ℝ} (h : K ≤ #(trip X b))
    (F : Finset (ZMod M)) (hF : 6 * (#F : ℝ) < K) :
    ∃ z, (∀ i, rep (z + b i) ∈ X \ F) ∧ Function.Injective fun i => rep (z + b i) := by
  classical
  let bad := (univ : Finset (Fin 3)).biUnion fun i => F.biUnion fun s =>
    univ.filter fun z : ZMod M => rep (z + b i) = s
  have hbad : #bad ≤ 6 * #F := by
    refine (Finset.card_biUnion_le_card_mul _ _ (#F * 2) fun i _ =>
      Finset.card_biUnion_le_card_mul _ _ 2 fun s _ => card_rep_eq _ _).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ trip X b, z ∉ bad := by
    by_contra hcon
    push_neg at hcon
    have h1 : (#(trip X b) : ℝ) ≤ 6 * #F := by exact_mod_cast (Finset.card_le_card hcon).trans hbad
    linarith
  have h1 := (mem_filter.1 hz).2
  refine ⟨z, fun i => mem_sdiff.2 ⟨h1.1 i, fun h => hz' ?_⟩, h1.2⟩
  exact mem_biUnion.2 ⟨i, mem_univ _, mem_biUnion.2 ⟨_, h, mem_filter.2 ⟨mem_univ _, rfl⟩⟩⟩

variable {R : ZMod M → ℝ} {r ω : ℝ} {H : Finset (ZMod M)} {A B : Fin m → ZMod M} {E0 μ : ℝ}

/-- One group with the cell `p` in a given slot `s` and the other three cells in `X`. -/
theorem Env.three (V : Env R r ω H A B E0 μ) {X : Finset (ZMod M)} {K : ℝ}
    (hX : ∀ b : Fin 3 → ZMod M, Function.Injective b → K ≤ #(trip X b)) (i : Fin m) {s : ZMod M}
    (hs : s ∈ H) (hAB : A i + B i ≠ s - 1) (F : Finset (ZMod M)) (hF : 6 * (#F : ℝ) < K) :
    ∃ (x : ZMod M) (Q : Finset (ZMod M)), Q ⊆ X \ F ∧ #Q = 3 ∧ cells (A i) (B i) (x, s) = insert s Q := by
  have hBs : B i ≠ s := fun h => V.Bout i (by rw [h, V.Hrep s hs]; exact hs)
  have n1 : (0 : ZMod M) ≠ -1 - A i := fun h => V.Ane i (by linear_combination h)
  have n2 : (0 : ZMod M) ≠ B i - s := fun h => hBs (by linear_combination -h)
  have n3 : -1 - A i ≠ B i - s := fun h => hAB (by linear_combination -h)
  obtain ⟨x, h1, h2⟩ := trip_avoid (hX ![0, -1 - A i, B i - s] (by
    intro a b h
    fin_cases a <;> fin_cases b <;> first
      | rfl | exact absurd h n1 | exact absurd h n2 | exact absurd h n3
      | exact absurd h.symm n1 | exact absurd h.symm n2 | exact absurd h.symm n3)) F hF
  refine ⟨x, univ.image fun j => rep (x + ![0, -1 - A i, B i - s] j), ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨j, _, rfl⟩ := mem_image.1 hv; exact h1 j
  · rw [Finset.card_image_of_injective _ h2]; simp
  · rw [cells_eq]
    have e1 : rep (A i - x) = rep (x + (-1 - A i)) := by rw [← rep_reflect]; congr 1; ring
    have e2 : rep (x + B i - s) = rep (x + (B i - s)) := by congr 1; ring
    rw [e1, e2, V.Hrep s hs]
    ext v
    simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and, Fin.exists_fin_succ]
    simp [eq_comm]
    tauto

/-- Given slots can be filled, one by each of some groups, with help from `X`. -/
theorem Env.fill (V : Env R r ω H A B E0 μ) {X : Finset (ZMod M)} {K : ℝ}
    (hX : ∀ b : Fin 3 → ZMod M, Function.Injective b → K ≤ #(trip X b))
    (S : Finset (ZMod M)) (hS : S ⊆ H \ X) (L : Finset (Fin m)) (hK : 24 * (#S : ℝ) < K)
    (hL : 4 * (#S : ℝ) + μ < #L) :
    ∃ L1 ⊆ L, #L1 = #S ∧ ∃ X1 ⊆ X, #X1 = 3 * #S ∧ Cov A B L1 (S ∪ X1) := by
  classical
  have hμ : 0 ≤ μ := (Nat.cast_nonneg _).trans (V.multB 0)
  haveI : Nonempty (Fin m) := by
    have : (0 : ℝ) < #L := lt_of_le_of_lt (by positivity) hL
    obtain ⟨i, _⟩ := Finset.card_pos.1 (by exact_mod_cast this : 0 < #L)
    exact ⟨i⟩
  obtain ⟨a, h1, h2⟩ := greedy S 4
    (fun s (a : Fin m × ZMod M × Finset (ZMod M)) => a.1 ∈ L ∧ a.2.2 ⊆ X ∧ #a.2.2 = 3 ∧
      cells (A a.1) (B a.1) (a.2.1, s) = insert s a.2.2)
    (fun _ a => ({a.1} : Finset (Fin m)).disjSum a.2.2)
    (fun _ a h => by rw [Finset.card_disjSum, h.2.2.1]; simp)
    (fun s hs F hF => by
      have hl : #F.toLeft ≤ #F := Finset.card_toLeft_le
      have hr : #F.toRight ≤ #F := Finset.card_toRight_le
      obtain ⟨i, hi, -, hAB⟩ := V.pick (univ \ L ∪ F.toLeft) ∅ {s - 1} (by
        have c1 : #(univ \ L ∪ F.toLeft) ≤ (m - #L) + 4 * #S := by
          refine (Finset.card_union_le _ _).trans (add_le_add ?_ (hl.trans hF))
          rw [Finset.card_sdiff_of_subset (subset_univ _)]; simp
        have c2 : #L ≤ m := by simpa using Finset.card_le_univ L
        have c3 : (#(univ \ L ∪ F.toLeft) : ℝ) ≤ (m - #L) + 4 * #S := by
          have : (#(univ \ L ∪ F.toLeft) : ℝ) ≤ ((m - #L : ℕ) : ℝ) + 4 * #S := by exact_mod_cast c1
          rwa [Nat.cast_sub c2] at this
        simp only [Finset.card_empty, Finset.card_singleton, Nat.cast_zero, Nat.cast_one]
        linarith)
      simp only [mem_union, mem_sdiff, mem_univ, true_and, not_or, not_not] at hi
      obtain ⟨x, Q, q1, q2, q3⟩ := V.three hX i (mem_sdiff.1 (hS hs)).1
        (fun h => hAB (mem_singleton.2 h)) F.toRight (by
          have : (#F.toRight : ℝ) ≤ 4 * #S := by exact_mod_cast hr.trans hF
          linarith)
      refine ⟨(i, x, Q), ⟨hi.1, fun v hv => (mem_sdiff.1 (q1 hv)).1, q2, q3⟩, ?_⟩
      rw [Finset.disjoint_left]
      rintro (v | v) hv hvF
      · rw [Finset.inl_mem_disjSum, mem_singleton] at hv
        have hv : v = i := hv
        exact hi.2 (Finset.mem_toLeft.2 (hv ▸ hvF))
      · rw [Finset.inr_mem_disjSum] at hv
        exact (mem_sdiff.1 (q1 hv)).2 (Finset.mem_toRight.2 hvF))
  have hne : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → (a s).1 ≠ (a s').1 ∧ Disjoint (a s).2.2 (a s').2.2 := by
    intro s hs s' hs' h
    have hd := h2 s hs s' hs' h
    refine ⟨fun e => ?_, ?_⟩
    · exact notBoth hd (Sum.inl (a s).1) (by simp) (by simp [e])
    · rw [Finset.disjoint_left]
      intro v h1 h2
      exact notBoth hd (Sum.inr v) (Finset.inr_mem_disjSum.2 h1) (Finset.inr_mem_disjSum.2 h2)
  have hsQ : ∀ s ∈ S, ∀ s' ∈ S, s ∉ (a s').2.2 := fun s hs s' hs' h =>
    (mem_sdiff.1 (hS hs)).2 ((h1 s' hs').2.1 h)
  refine ⟨S.image fun s => (a s).1, ?_, ?_, S.biUnion fun s => (a s).2.2, ?_, ?_, ?_⟩
  · intro i hi; obtain ⟨s, hs, rfl⟩ := mem_image.1 hi; exact (h1 s hs).1
  · refine Finset.card_image_of_injOn fun s hs s' hs' h => ?_
    by_contra hne'
    exact (hne s hs s' hs' hne').1 h
  · exact Finset.biUnion_subset.2 fun s hs => (h1 s hs).2.1
  · rw [Finset.card_biUnion fun s hs s' hs' h => (hne s hs s' hs' h).2,
      Finset.sum_congr rfl fun s hs => (h1 s hs).2.2.1]
    simp [mul_comm]
  · have h := Cov.biUnion (A := A) (B := B) S (fun s => {(a s).1}) (fun s => insert s (a s).2.2)
      (fun s hs => ?_) (fun s hs s' hs' h => by simpa using (hne s hs s' hs' h).1)
      (fun s hs s' hs' h => ?_)
    · rw [Finset.biUnion_singleton] at h
      convert h using 1
      ext v
      simp only [mem_union, mem_biUnion, mem_insert]
      constructor
      · rintro (h | ⟨s, hs, h⟩)
        · exact ⟨v, h, Or.inl rfl⟩
        · exact ⟨s, hs, Or.inr h⟩
      · rintro ⟨s, hs, rfl | h⟩
        · exact Or.inl hs
        · exact Or.inr ⟨s, hs, h⟩
    · have hc := Cov.single (A := A) (B := B) (a s).1 ((a s).2.1, s) (by
        rw [(h1 s hs).2.2.2, Finset.card_insert_of_notMem (hsQ s hs s hs), (h1 s hs).2.2.1])
      rwa [(h1 s hs).2.2.2] at hc
    · rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right, mem_insert, not_or]
      exact ⟨⟨h, hsQ s hs s' hs'⟩, hsQ s' hs' s hs, (hne s hs s' hs' h).2⟩

/-- Some groups can be placed entirely in `X`. -/
theorem Env.fill_inside (V : Env R r ω H A B E0 μ) {X : Finset (ZMod M)} (hXH : X ⊆ H) {K : ℝ}
    (hX : ∀ b : Fin 3 → ZMod M, Function.Injective b → K ≤ #(trip X b))
    (X0 : Finset (ZMod M)) (L : Finset (Fin m)) (hK : 6 * ((#X0 : ℝ) + 4 * #L + 1) < K)
    (hc : #X0 + 4 * #L + 1 < #X) :
    ∃ X2 ⊆ X \ X0, #X2 = 4 * #L ∧ Cov A B L X2 := by
  classical
  obtain ⟨a, h1, h2⟩ := greedy L 4
    (fun i (o : ZMod M × ZMod M) => #(cells (A i) (B i) o) = 4 ∧ cells (A i) (B i) o ⊆ X \ X0)
    (fun i o => cells (A i) (B i) o) (fun _ _ h => h.1.le)
    (fun i _ F hF => by
      obtain ⟨p, hp, hp'⟩ : ∃ p ∈ X, p ∉ X0 ∪ F ∪ {A i + B i + 1} := by
        by_contra hcon
        push_neg at hcon
        have c1 := Finset.card_le_card (show X ⊆ _ from hcon)
        have c2 := Finset.card_union_le (X0 ∪ F) {A i + B i + 1}
        have c3 := Finset.card_union_le X0 F
        rw [Finset.card_singleton] at c2
        omega
      simp only [mem_union, mem_singleton, not_or] at hp'
      obtain ⟨x, Q, q1, q2, q3⟩ := V.three hX i (hXH hp)
        (fun h => hp'.2 (by rw [h]; ring)) (X0 ∪ F ∪ {p}) (by
          have c2 := Finset.card_union_le (X0 ∪ F) {p}
          have c3 := Finset.card_union_le X0 F
          rw [Finset.card_singleton] at c2
          have : #(X0 ∪ F ∪ {p}) ≤ #X0 + 4 * #L + 1 := by omega
          have : (#(X0 ∪ F ∪ {p}) : ℝ) ≤ #X0 + 4 * #L + 1 := by exact_mod_cast this
          linarith)
      have q1' : ∀ v ∈ Q, v ∈ X ∧ v ∉ X0 ∧ v ∉ F ∧ v ≠ p := fun v hv => by
        have := mem_sdiff.1 (q1 hv)
        simp only [mem_union, mem_singleton, not_or] at this
        exact ⟨this.1, this.2.1.1, this.2.1.2, this.2.2⟩
      refine ⟨(x, p), ⟨?_, ?_⟩, ?_⟩
      · rw [q3, Finset.card_insert_of_notMem fun h => (q1' p h).2.2.2 rfl, q2]
      · rw [q3]
        exact insert_subset (mem_sdiff.2 ⟨hp, hp'.1.1⟩) fun v hv =>
          mem_sdiff.2 ⟨(q1' v hv).1, (q1' v hv).2.1⟩
      · rw [q3, Finset.disjoint_insert_left]
        exact ⟨hp'.1.2, Finset.disjoint_left.2 fun v hv => (q1' v hv).2.2.1⟩)
  have hC : Cov A B L (L.biUnion fun i => cells (A i) (B i) (a i)) :=
    ⟨a, fun i hi => (h1 i hi).1, h2, rfl⟩
  exact ⟨_, Finset.biUnion_subset.2 fun i hi => (h1 i hi).2, hC.card, hC⟩

end CubeTiling

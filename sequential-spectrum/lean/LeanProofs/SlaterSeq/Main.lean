/-
Slater's Conjecture 17: every finite set of positive integers is the sequential spectrum of a connected
graph (Theorem 1.2 without the bound on the size).
-/
import LeanProofs.SlaterSeq.Sets
import LeanProofs.SlaterSeq.Paths
import LeanProofs.SlaterSeq.Protect
import LeanProofs.SlaterSeq.Outcome

namespace SlaterSeq

open Finset Classical

set_option maxHeartbeats 4000000 in
/-- The case of a non-empty set. -/
theorem main_vals {n : ℕ} {s : ℕ → ℤ} {T R : ℤ} (hV : Vals n s T R) (S : Finset ℕ)
    (hS : ∀ i ≤ n, ∃ k ∈ S, (k : ℤ) = s i) (hS' : ∀ k ∈ S, ∃ i ≤ n, s i = k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧
      ∀ k : ℕ, 0 < k → (IsSequential G k ↔ k ∈ S) := by
  have hR1 : 1 ≤ R := by have := hV.big; have := hV.T1; omega
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR1
  obtain ⟨w, hw⟩ : ∃ w : ℕ, (w : ℤ) = 2 * R ^ 4 := ⟨(2 * R ^ 4).toNat, Int.toNat_of_nonneg (by omega)⟩
  set m := (w + 2) * (w + 1) with hm
  set P := Fintype.card (Pos n) with hP
  set B := 4 * (w * m) + 10 * w + 10 with hB
  set cL := 2 * P ^ 2 * (12 * n + 1 + m + 501) + 1 with hcL
  set z := cL + (2 * w + 1) + 4 * B + 10 + (12 * n + 1 + m) * P + P with hz
  have hC1 : 1 ≤ bigC z := by
    have : (0 : ℝ) ≤ z := Nat.cast_nonneg _
    unfold bigC; linarith
  obtain ⟨q₁, -, h₁⟩ := exists_even4
  obtain ⟨q₂, h₂⟩ := exists_outcome (c := 1 / 1000) (by norm_num) (by norm_num) hC1
  obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q : ℕ, q₁ ≤ q ∧ q₂ ≤ q ∧ 100 * (2 * z + 1) ≤ q :=
    ⟨q₁ + q₂ + 100 * (2 * z + 1), by omega, by omega, by omega⟩
  have hq3' : 100 * (2 * (z : ℝ) + 1) ≤ q := by exact_mod_cast hq3
  have hqpos : 1 ≤ q := by omega
  set M : ℤ := 100 * (q : ℤ) ^ 20 with hMdef
  set N : ℤ := 200 * (q : ℤ) ^ 20 with hNdef
  have hNM : N = 2 * M := by rw [hNdef, hMdef]; ring
  set Q : ℤ := (q : ℤ) ^ 16 with hQ
  have hqQ : (q : ℤ) ≤ Q := le_self_pow₀ (by exact_mod_cast hqpos) (by norm_num)
  have hzq : 200 * (z : ℤ) + 100 ≤ q := by exact_mod_cast (by omega : 200 * z + 100 ≤ q)
  have hq0 : (0 : ℤ) ≤ q := by omega
  have q18 : (q : ℤ) ^ 18 = q ^ 2 * Q := by rw [hQ]; ring
  have q20 : (q : ℤ) ^ 20 = q ^ 2 * (q : ℤ) ^ 18 := by ring
  have hqq : 200 * (z : ℤ) + 100 ≤ (q : ℤ) ^ 2 := by nlinarith
  have hQ0 : 100 ≤ Q := by omega
  have h18 : (200 * (z : ℤ) + 100) * Q ≤ (q : ℤ) ^ 18 := by rw [q18]; gcongr
  have h18pos : 0 < (q : ℤ) ^ 18 := by positivity
  have h20 : (200 * (z : ℤ) + 100) * (q : ℤ) ^ 18 ≤ (q : ℤ) ^ 20 := by rw [q20]; gcongr
  have hz0 : (0 : ℤ) ≤ z := by positivity
  have hQ18 : 100 * Q ≤ (q : ℤ) ^ 18 := by nlinarith
  have h1820 : 100 * (q : ℤ) ^ 18 ≤ (q : ℤ) ^ 20 := by nlinarith
  have hcLz : cL ≤ z := by omega
  have hBz : 4 * B + 2 * w + 1 + 10 ≤ z := by omega
  have hcL20 : 200 * ((cL : ℤ) * (q : ℤ) ^ 18) ≤ (q : ℤ) ^ 20 := by
    have : (cL : ℤ) ≤ z := by exact_mod_cast hcLz
    nlinarith
  have hBZ : (B : ℤ) = 4 * (w * m) + 10 * w + 10 := by rw [hB]; push_cast; ring
  have hBQ : 4 * (B : ℤ) + 2 * w + 11 ≤ z := by exact_mod_cast hBz
  have hwm : (0 : ℤ) ≤ w * m := by positivity
  have hw1 : 1 ≤ w := by omega
  obtain ⟨A, hA⟩ := h₁ q hq1 N rfl
  -- the sets
  let Z : Finset ℤ := Icc 0 (B : ℤ) ∪ (Icc (N - B) N ∪ Icc (M - B) (M + B))
  let X₀ : Finset ℤ := (core A w Z).filter fun x ↦ 0 ≤ x ∧ x ≤ N - 1
  have hX₀ : ∀ x ∈ X₀, (B : ℤ) < x ∧ x < N - B ∧ (x < M - B ∨ M + B < x) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
    have h4 := (mem_filter.1 h1).2.2
    simp only [Z, mem_union, mem_Icc, not_or] at h4
    omega
  let Mid : Type := X₀ ⊕ Fin m
  let mid : Mid → ℤ := Sum.elim (fun x ↦ (x : ℤ)) fun i ↦ lenPt M w i
  let a₁ : Mid → ℤ := Sum.elim (fun _ ↦ 0) fun i ↦ aPt N w i
  let a₂ : Mid → ℤ := Sum.elim (fun _ ↦ 0) fun i ↦ zPt N M w i
  let HS : Finset ℤ := (hubs n s R).image Prod.snd
  let X : Finset ℤ := X₀ ∪ (HS ∪ {N - 1})
  let I₁ : Finset ℤ := Icc N (N + 2 * Q)
  let I₂ : Finset ℤ := Icc (2 * N - 1 - 2 * Q) (2 * N - 1)
  let I₃ : Finset ℤ := Icc (N + M - w) (N + M + B)
  let Y : Finset ℤ := (A.filter fun y ↦ N ≤ y ∧ y ≤ 2 * N - 1) ∪ (I₁ ∪ (I₂ ∪ I₃))
  have hHS : ∀ x, x ∈ HS ↔ ∃ (j : Fin 3) (p : Fin n × Fin 4), x = hub s (Ks R j) p := by
    intro x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
      obtain ⟨⟨j, p⟩, -, rfl⟩ := mem_image.1 hu
      exact ⟨j, p, rfl⟩
    · rintro ⟨j, p, rfl⟩
      exact mem_image.2 ⟨(j, hub s (Ks R j) p), mem_image.2 ⟨(j, p), mem_univ _, rfl⟩, rfl⟩
  have hHSb : ∀ x ∈ HS, 1 ≤ x ∧ 2 * x ≤ w := by
    intro x hx
    obtain ⟨j, p, rfl⟩ := (hHS x).1 hx
    have := hV.hub_bounds j p
    omega
  have hXm : ∀ x, x ∈ X ↔ x ∈ X₀ ∨ x ∈ HS ∨ x = N - 1 := fun x ↦ by
    simp only [X, mem_union, mem_singleton]
  have hYm : ∀ y, y ∈ Y ↔ (y ∈ A ∧ N ≤ y ∧ y ≤ 2 * N - 1) ∨ (N ≤ y ∧ y ≤ N + 2 * Q) ∨
      (2 * N - 1 - 2 * Q ≤ y ∧ y ≤ 2 * N - 1) ∨ (N + M - w ≤ y ∧ y ≤ N + M + B) := fun y ↦ by
    simp only [Y, I₁, I₂, I₃, mem_union, mem_filter, mem_Icc]
  have subX : X ⊆ Icc 1 (N - 1) := by
    intro x hx
    rw [mem_Icc]
    rcases (hXm x).1 hx with h | h | h
    · have := hX₀ x h; omega
    · have := hHSb x h; omega
    · omega
  have subY : Y ⊆ Icc N (2 * N - 1) := by
    intro y hy
    rw [mem_Icc]
    rcases (hYm y).1 hy with h | h | h | h <;> omega
  have hlenb : ∀ i : Fin m, M - B < lenPt M w i ∧ lenPt M w i < M + B := fun i ↦ by
    have := abs_le.1 (lenPt_bound (M := M) (w := w) i.2)
    omega
  have hlenX : ∀ i : Fin m, lenPt M w i ∉ X := fun i hi ↦ by
    have h1 := hlenb i
    rcases (hXm _).1 hi with h | h | h
    · have := hX₀ _ h; omega
    · have := hHSb _ h; omega
    · omega
  have hstart : ∀ y, N ≤ y → y ≤ N + 2 * Q → y ∈ Y := fun y h1 h2 ↦ (hYm y).2 (.inr (.inl ⟨h1, h2⟩))
  have hendY : ∀ y, 2 * N - 1 - 2 * Q ≤ y → y ≤ 2 * N - 1 → y ∈ Y := fun y h1 h2 ↦
    (hYm y).2 (.inr (.inr (.inl ⟨h1, h2⟩)))
  have hzPt : ∀ i < m, N + M ≤ zPt N M w i ∧ zPt N M w i ≤ N + M + B := fun i hi ↦ by
    have h1 : (w : ℤ) * i ≤ w * m := by gcongr
    have h2 : (0 : ℤ) ≤ w * i := by positivity
    unfold zPt; omega
  have hwinY : ∀ i < m, ∀ y, zPt N M w i - w ≤ y → y ≤ zPt N M w i → y ∈ Y := fun i hi y h1 h2 ↦ by
    have := hzPt i hi
    exact (hYm y).2 (.inr (.inr (.inr (by omega))))
  have haPt : ∀ i < m, aPt N w i ∈ Y := fun i _ ↦ by
    have h0 : (0 : ℤ) ≤ ((i / (w + 1) : ℕ) : ℤ) := Int.natCast_nonneg _
    unfold aPt
    split_ifs with h
    · exact hstart _ (by omega) (by omega)
    · exact hendY _ (by omega) le_rfl
  have hmidcard : (Fintype.card Mid : ℤ) ≤ 501 * (q : ℤ) ^ 18 + m := by
    have h1 : X₀ ⊆ part A N := fun x hx ↦ by
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_Icc.2 (by omega), core_sub h1⟩
    have h2 : (#X₀ : ℝ) ≤ 501 * (q : ℝ) ^ 18 := by
      have h3 := card_part hA rfl hqpos
      have h4 : (#X₀ : ℝ) ≤ #(part A N) := by exact_mod_cast card_le_card h1
      have : (0 : ℝ) ≤ (q : ℝ) ^ 18 := by positivity
      linarith
    have h3 : (#X₀ : ℤ) ≤ 501 * (q : ℤ) ^ 18 := by exact_mod_cast h2
    have h4 : Fintype.card Mid = #X₀ + m := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    rw [h4]; push_cast; linarith
  have hgwN : (w : ℤ) ≤ N := by omega
  have hZc : #Z ≤ z := by
    have h1 : #Z ≤ (B + 1) + ((B + 1) + (2 * B + 1)) := by
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ ((card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_))) <;> rw [Int.card_Icc] <;> omega
    omega
  have hmate : ∀ t : ℤ, 40 * (q : ℤ) ^ 20 ≤ t → t < 40 * (q : ℤ) ^ 20 + cL * (q : ℤ) ^ 18 →
      ∃ y ∈ Y, y + t ∈ Y := by
    intro t ht1 ht2
    have h1 := core_ge hA (g := w) (z := z) (by omega) hgwN Z hZc (by
        have : (w : ℝ) ≤ z := by exact_mod_cast (by omega : w ≤ z)
        push_cast; nlinarith) (s := {0, t}) (card_le_two.trans (by norm_num)) (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_Icc.2 (by omega)) (by
        intro e he e' he' hne
        simp only [mem_insert, mem_singleton] at he he'
        rcases he with rfl | rfl <;> rcases he' with rfl | rfl
        · exact absurd rfl hne
        · rw [zero_sub, abs_neg, abs_of_pos] <;> omega
        · rw [sub_zero, abs_of_pos] <;> omega
        · exact absurd rfl hne) (a := N) (b := N + Q) (by omega) (by omega) (m := 2)
        (card_pair (by omega)) (by
          have : ((Q : ℤ) : ℝ) = (q : ℝ) ^ 16 := by rw [hQ]; push_cast; ring
          push_cast
          rw [this, ← pow_add]
          norm_num only
          linarith)
    have h2 : (0 : ℝ) < ((N + Q : ℤ) - N + 1 : ℝ) / (2 * (q : ℝ) ^ (2 * 2)) := by
      have h3 : (0 : ℝ) < q := by exact_mod_cast hqpos
      have h4 : (0 : ℝ) ≤ Q := by exact_mod_cast (by omega : 0 ≤ Q)
      push_cast
      have : (0 : ℝ) < N + Q - N + 1 := by linarith
      positivity
    obtain ⟨y, hy⟩ := card_pos.1 (by exact_mod_cast h2.trans_le h1 :
      0 < #((Icc N (N + Q)).filter fun i ↦ ∀ e ∈ ({0, t} : Finset ℤ), i + e ∈ core A w Z))
    obtain ⟨h3, h4⟩ := mem_filter.1 hy
    have h5 := mem_Icc.1 h3
    have h6 := core_sub (h4 t (by simp))
    exact ⟨y, hstart y h5.1 (by omega), (hYm _).2 (.inl ⟨h6, by omega, by omega⟩)⟩
  obtain ⟨C, hCf, F, hF1, hF2, hF3⟩ := exists_frame hV (X := X) (Y := Y) (N := N) mid a₁ a₂
    (40 * (q : ℤ) ^ 20) (cL * (q : ℤ) ^ 18) subX subY (by
      rintro (x | i) (x' | i') hne
      · have h1 : (x : ℤ) ≠ x' := fun h ↦ hne (congrArg _ (Subtype.ext h))
        have := core_far (mem_filter.1 x.2).1 (mem_filter.1 x'.2).1 h1
        rw [← hw]; exact this
      · have h1 := hX₀ _ x.2
        have h2 := abs_le.1 (lenPt_bound (M := M) (w := w) i'.2)
        change _ < |(x : ℤ) - lenPt M w i'|
        rw [lt_abs]; omega
      · have h1 := hX₀ _ x'.2
        have h2 := abs_le.1 (lenPt_bound (M := M) (w := w) i.2)
        change _ < |lenPt M w i - (x' : ℤ)|
        rw [lt_abs]; omega
      · rw [← hw]
        exact lenPt_sep hw1 fun h ↦ hne (congrArg _ (Fin.ext h))) (by
      rintro (x | i)
      · have := hX₀ _ x.2
        change _ < (x : ℤ); omega
      · have := hlenb i
        change _ < lenPt M w i; omega) (by
      rintro (x | i)
      · have := hX₀ _ x.2
        change (x : ℤ) < _; omega
      · have := hlenb i
        change lenPt M w i < _; omega) (by omega) (by
      intro x hx
      rcases (hXm x).1 hx with h | h | h
      · exact .inr (.inl ⟨.inl ⟨x, h⟩, rfl⟩)
      · exact .inl ((hHS x).1 h)
      · exact .inr (.inr h)) (fun j p ↦ (hXm _).2 (.inr (.inl ((hHS _).2 ⟨j, p, rfl⟩))))
    ((hXm _).2 (.inr (.inr rfl))) (by
      rintro (x | i) hi
      · exact absurd ((hXm _).2 (.inl x.2)) hi
      · refine ⟨haPt i i.2, hwinY i i.2 (zPt N M w i) (by omega) le_rfl, ?_⟩
        exact lenPt_eq i.2 hNM (by omega)) hmate (by omega) (by omega) (by
      have h1 : (cL : ℤ) = 2 * (P : ℤ) ^ 2 * (12 * n + 1 + m + 501) + 1 := by rw [hcL]; push_cast; ring
      rw [h1]
      have h2 : (12 * (n : ℤ) + 1 + Fintype.card Mid) ≤ (12 * n + 1 + m + 501) * (q : ℤ) ^ 18 := by
        have h3 : (0 : ℤ) ≤ 12 * n + 1 + m := by positivity
        nlinarith
      have h4 : 2 * (P : ℤ) ^ 2 * (12 * n + 1 + Fintype.card Mid) ≤
          2 * (P : ℤ) ^ 2 * ((12 * n + 1 + m + 501) * (q : ℤ) ^ 18) := by gcongr
      nlinarith)
  -- the counting facts
  have hUc : #(Uset n s R) ≤ P := card_image_le.trans (by rw [card_univ])
  have hchoice : Choice A X Y (univ.image F.slot) (Uset n s R) Z (HS ∪ ({N - 1} ∪ (I₁ ∪ (I₂ ∪ I₃))))
      (ends n s R N ∪ (univ ×ˢ Uset n s R).image fun p : Fin m × ℤ ↦ lenPt M w p.1 + p.2) N w q z
      (40 * (q : ℤ) ^ 20 - R ^ 4) (40 * (q : ℤ) ^ 20 + cL * (q : ℤ) ^ 18 + R ^ 4) := by
    refine ⟨subX, subY, fun x hx h0 h1 ↦ (hXm x).2 (.inl (mem_filter.2 ⟨hx, h0, h1⟩)),
      fun y hy h1 h2 ↦ (hYm y).2 (.inl ⟨hy, h1, h2⟩), ?_, ?_, (hXm _).2 (.inr (.inr rfl)), hstart, hendY,
      ?_, ?_, ?_, ?_, by omega, ?_, ?_, hZc⟩
    · intro x hx
      simp only [I₁, I₂, I₃, mem_union, mem_singleton, mem_Icc, part, mem_filter]
      rcases mem_union.1 hx with h | h
      · rcases (hXm x).1 h with h | h | h
        · obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
          exact .inl ⟨by omega, core_sub h1⟩
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
      · rcases (hYm x).1 h with h | h | h | h
        · exact .inl ⟨by omega, h.1⟩
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (.inl h))))
        · exact .inr (.inr (.inr (.inr (.inr h))))
    · have h1 : #HS ≤ w := by
        have h2 : HS ⊆ Icc 1 (w : ℤ) := fun x hx ↦ by
          have := hHSb x hx
          exact mem_Icc.2 (by omega)
        have := card_le_card h2
        rw [Int.card_Icc] at this
        omega
      have h2 : (#(HS ∪ ({N - 1} ∪ (I₁ ∪ (I₂ ∪ I₃)))) : ℤ) ≤ 5 * Q := by
        have h3 := (card_union_le HS ({N - 1} ∪ (I₁ ∪ (I₂ ∪ I₃)))).trans (Nat.add_le_add_left
          ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
            (Nat.add_le_add_left (card_union_le _ _) _)) _)) _)
        rw [card_singleton, Int.card_Icc, Int.card_Icc, Int.card_Icc] at h3
        omega
      have h4 : ((#(HS ∪ ({N - 1} ∪ (I₁ ∪ (I₂ ∪ I₃)))) : ℤ) : ℝ) ≤ ((5 * Q : ℤ) : ℝ) := by
        exact_mod_cast h2
      rw [hQ] at h4
      push_cast at h4
      exact_mod_cast h4
    · intro x hx
      obtain ⟨y, -, rfl⟩ := mem_image.1 hx
      have := F.range y
      exact mem_Icc.2 ⟨by unfold Frame.slot; omega, by unfold Frame.slot; omega⟩
    · intro x hx
      obtain ⟨y, -, rfl⟩ := mem_image.1 hx
      rcases hF2 y with ⟨a, u, hu, he⟩ | h | h
      · rcases a with x | i
        · exact .inl ⟨x, (hXm _).2 (.inl x.2), u, hu, he⟩
        · exact .inr (.inr (mem_union_right _ (mem_image.2 ⟨(i, u), mem_product.2 ⟨mem_univ _, hu⟩,
            he.symm⟩)))
      · exact .inr (.inl h)
      · exact .inr (.inr (mem_union_left _ h))
    · have h1 : (#(univ.image F.slot) : ℤ) ≤ z * (q : ℤ) ^ 18 := by
        refine hF3.trans ?_
        have : (cL : ℤ) ≤ z := by exact_mod_cast hcLz
        gcongr
      have h2 : ((#(univ.image F.slot) : ℤ) : ℝ) ≤ ((z * (q : ℤ) ^ 18 : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      exact_mod_cast h2
    · have h1 : (40 * (q : ℤ) ^ 20 + cL * (q : ℤ) ^ 18 + R ^ 4) - (40 * (q : ℤ) ^ 20 - R ^ 4) + 1 ≤
          z * (q : ℤ) ^ 18 := by
        have h3 : (cL : ℤ) + (2 * w + 1) ≤ z := by omega
        have h4 : ((cL : ℤ) + (2 * w + 1)) * (q : ℤ) ^ 18 ≤ z * (q : ℤ) ^ 18 := by gcongr
        nlinarith
      have h2 := (Int.cast_le (R := ℝ)).2 h1
      push_cast at h2 ⊢
      exact h2
    · intro u hu
      obtain ⟨p, -, rfl⟩ := mem_image.1 hu
      have h1 := hV.off_abs 0 false p
      have h2 : (w : ℤ) ≤ z := by exact_mod_cast (by omega : w ≤ z)
      omega
    · refine (card_union_le _ _).trans ((Nat.add_le_add (card_ends n s R N) card_image_le).trans ?_)
      rw [card_product, card_univ, Fintype.card_fin]
      change (12 * n + 1) * P + m * #(Uset n s R) ≤ z
      have h1 : m * #(Uset n s R) ≤ m * P := Nat.mul_le_mul_left _ hUc
      have h2 : (12 * n + 1) * P + m * P = (12 * n + 1 + m) * P := by ring
      omega
  have hgood := hchoice.good hA rfl (by omega) (by omega) hq3'
  have hwz : (w : ℝ) ≤ z := by exact_mod_cast (by omega : w ≤ z)
  obtain ⟨ω, hconn, hshape⟩ := h₂ q hq2 X Y F.H (Uset n s R) N w w hgood (by omega) (by
      have : (0 : ℝ) ≤ z := Nat.cast_nonneg _
      unfold bigC; push_cast; linarith) (by
      intro u hu u' hu'
      obtain ⟨p, -, rfl⟩ := mem_image.1 hu
      obtain ⟨p', -, rfl⟩ := mem_image.1 hu'
      have h1 := abs_le.1 (hV.off_abs 0 false p)
      have h2 := abs_le.1 (hV.off_abs 0 false p')
      omega)
  have hpos : ∀ k ∈ S, 0 < k → IsSequential (F.G ω) k ∧ (size (F.G ω) : ℤ) = 2 * N - 1 := by
    intro k hk hk0
    obtain ⟨i, hi, he⟩ := hS' k hk
    exact F.positive (by omega) ω ⟨i, by omega⟩ hk0 he
  have hsize : (size (F.G ω) : ℤ) = 2 * N - 1 := by
    obtain ⟨k, hk, he⟩ := hS 0 (Nat.zero_le _)
    have := hV.pos 0 (Nat.zero_le _)
    exact (hpos k hk (by omega)).2
  refine ⟨F.Vert, inferInstance, F.G ω, F.connected (by omega) (hstart N le_rfl (by omega)) ω hconn,
    fun k hk ↦ ⟨fun hseq ↦ ?_, fun hkS ↦ (hpos k hkS hk).1⟩⟩
  obtain ⟨f, hs, hin⟩ := F.restrict (by omega) ω hk hsize hseq
  obtain ⟨u, hu, hfX, hfY⟩ := hshape f k hs
  refine value_mem hV F hS hw (by omega) (M := M) (by omega) ((hXm _).2 (.inr (.inr rfl)))
    (hendY _ (by omega) le_rfl) (fun y h1 h2 ↦ hstart y h1 (by omega)) hwinY (fun i hi ↦ ?_) hs hin hu
    hfX hfY
  obtain ⟨b, h1, h2, h3⟩ := hF1 (.inr ⟨i, hi⟩) (hlenX ⟨i, hi⟩)
  have h4 : F.val b = lenPt M w i := h1
  have h5 := hlenb ⟨i, hi⟩
  dsimp only at h5
  exact ⟨b, by rw [h4]; exact hlenX ⟨i, hi⟩, by omega, h2, h3⟩

/-- **Slater's Conjecture 17.** For every finite set `S` of positive integers there is a finite
connected graph that is `k`-sequential exactly for the `k ∈ S`. -/
theorem slater_conjecture_17 : MainStatement := by
  intro S hSpos
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact main_empty
  obtain ⟨n, hn⟩ : ∃ n, #S = n + 1 := ⟨#S - 1, by have := card_pos.2 hne; omega⟩
  let e := S.orderEmbOfFin hn
  let s : ℕ → ℤ := fun i ↦ if h : i < n + 1 then (e ⟨i, h⟩ : ℤ) else 0
  have hs : ∀ i (h : i < n + 1), s i = e ⟨i, h⟩ := fun i h ↦ dif_pos h
  have heS : ∀ i, e i ∈ S := fun i ↦ S.orderEmbOfFin_mem hn i
  refine main_vals (n := n) (s := s) (T := (S.max' hne : ℕ)) (R := 8 * ((S.max' hne : ℕ) + n + 2))
    ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi j hj he ↦ ?_, fun i hi ↦ ?_, le_rfl⟩ S (fun i hi ↦ ?_)
    fun k hk ↦ ?_
  · rw [hs i (by omega)]; exact_mod_cast hSpos _ (heS _)
  · rw [hs i (by omega)]; exact_mod_cast S.le_max' _ (heS _)
  · rw [hs i (by omega), hs j (by omega)] at he
    have := e.injective (by exact_mod_cast he : e ⟨i, by omega⟩ = e ⟨j, by omega⟩)
    exact Fin.ext_iff.1 this
  · rw [hs i (by omega), hs (i + 1) (by omega)]
    exact_mod_cast e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
  · exact ⟨_, heS _, (hs i (by omega)).symm⟩
  · have : k ∈ Set.range e := by rw [S.range_orderEmbOfFin hn]; exact hk
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, by omega, hs i i.2⟩

end SlaterSeq

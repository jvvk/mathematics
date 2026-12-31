import LeanProofs.ConnectFourTrees.Lower

/-!
# Tools for Case 2

Two threats through one cell give a quick position (`quick_of_two`); local defence with a set of
Bob cells (`ld_set`); Bob loses on two separated boards if he loses on each (`lose_union`); a
star has no target (`no_star_target`).
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A pivot `p` with two completions through `q` and through `d` makes a position quick. -/
lemma quick_of_two {H : Finset (Finset V)} {A B : Finset V} {p q d : V} (hpA : p ∉ A)
    (hpB : p ∉ B) (hqB : q ∉ B) (hdB : d ∉ B) (hqp : q ≠ p) (hdp : d ≠ p) (hqd : q ≠ d)
    (h1 : Complete H (insert q (insert p A))) (h2 : Complete H (insert d (insert p A))) :
    Quick H A B := by
  by_cases hq : q ∈ A
  · refine .inr (.inl ⟨p, hpA, hpB, h1.mono ?_⟩)
    exact insert_subset (mem_insert_of_mem hq) subset_rfl
  by_cases hd : d ∈ A
  · refine .inr (.inl ⟨p, hpA, hpB, h2.mono ?_⟩)
    exact insert_subset (mem_insert_of_mem hd) subset_rfl
  exact .inr (.inr ⟨p, q, d, hpA, hpB, by simp [hqp, hq], hqB, by simp [hdp, hd], hdB, hqd,
    h1, h2⟩)

/-- **Local defence with a set `Y` of Bob cells** on a tree board. -/
theorem ld_set {U P O A0 Y : Finset V} (hPU : P ⊆ U) (hOU : O ⊆ U) (hPO : Disjoint P O)
    (hYP : Disjoint Y P) (hYA : Disjoint Y A0) (hA0U : A0 ⊆ U)
    (hcov : ∀ v ∈ U, v ∉ A0 → v ∉ Y → v ∈ P ∨ v ∈ O)
    (hsep : ∀ t ∈ P4 G, t ⊆ U → Disjoint t A0 → t ⊆ P ∨ t ⊆ O)
    (hmain : SW (res (P4 G) P) (A0 ∩ P) (univ \ P))
    (hout : ¬ MB (res (P4 G) O) (Y ∩ O) (A0 ∪ (univ \ O))) :
    SW (res (P4 G) U) A0 (Y ∪ (univ \ U)) := by
  have hy : LDHyp (res (P4 G) U) A0 (Y ∪ (univ \ U)) P O :=
    { hPO := hPO
      hcov := fun v hvA hvB => by
        simp only [mem_union, mem_sdiff, mem_univ, true_and, not_or, not_not] at hvB
        exact hcov v hvB.2 hvA hvB.1
      hsep := fun t ht hd => hsep t (mem_res.1 ht).1 (mem_res.1 ht).2 hd }
  refine local_defence hy A0 _ subset_rfl subset_rfl ?_ ?_ ?_
  · rw [disjoint_union_right]
    exact ⟨hYA.symm, disjoint_left.2 fun v hv hv' => (mem_sdiff.1 hv').2 (hA0U hv)⟩
  · have e1 : res (res (P4 G) U) P = res (P4 G) P := by rw [res_res_inter, inter_eq_right.2 hPU]
    have e2 : Y ∪ (univ \ U) ∪ (univ \ P) = univ \ P := by
      ext v; simp only [mem_union, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ((h | h) | h)
        · exact fun hv => disjoint_left.1 hYP h hv
        · exact fun hv => h (hPU hv)
        · exact h
      · exact .inr
    rw [e1, e2]; exact hmain
  · have e1 : res (res (P4 G) U) O = res (P4 G) O := by rw [res_res_inter, inter_eq_right.2 hOU]
    have e2 : (Y ∪ (univ \ U)) ∩ O = Y ∩ O := by
      ext v; simp only [mem_inter, mem_union, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact ⟨h, h'⟩
        · exact absurd (hOU h') h
      · rintro ⟨h, h'⟩; exact ⟨.inl h, h'⟩
    rw [e1, e2]; exact hout

/-- **Separated boards.** If every target of `O` lies in `O1` or `O2`, disjoint parts of `O`,
and Maker loses on each part, Maker loses on `O`. -/
theorem lose_union {O O1 O2 M Br : Finset V} (h1O : O1 ⊆ O) (h2O : O2 ⊆ O)
    (h12 : Disjoint O1 O2) (hMBr : Disjoint M Br)
    (ht : ∀ t ∈ P4 G, t ⊆ O → t ⊆ O1 ∨ t ⊆ O2)
    (hl1 : ¬ MB (res (P4 G) O1) (M ∩ O1) (Br ∪ (univ \ O1)))
    (hl2 : ¬ MB (res (P4 G) O2) (M ∩ O2) (Br ∪ (univ \ O2))) :
    ¬ MB (res (P4 G) O) M Br := by
  classical
  let X : Bool → Finset V := fun i => if i then O1 else O2
  have hD : DefHyp (res (P4 G) O) (univ : Finset Bool) X (fun _ => ∅) ∅ id M :=
    { hm := by simp
      hEQ := by simp
      hEX := by simp
      hXQ := by simp
      hov := by
        intro i _ j _ hij v hv
        exfalso
        cases i <;> cases j
        · exact hij rfl
        · simp only [X, mem_inter] at hv; exact disjoint_left.1 h12 hv.2 hv.1
        · simp only [X, mem_inter] at hv; exact disjoint_left.1 h12 hv.1 hv.2
        · exact hij rfl
      ht := by
        intro t ht'
        right
        obtain ⟨htP, htO⟩ := mem_res.1 ht'
        rcases ht t htP htO with h | h
        · exact ⟨true, mem_univ _, h⟩
        · exact ⟨false, mem_univ _, h⟩ }
  refine defence hD ⟨subset_rfl, hMBr, by simp, fun i _ => ?_⟩
  have e : ∀ Z, Z ⊆ O → res (res (P4 G) O) Z = res (P4 G) Z := fun Z hZ => by
    rw [res_res_inter, inter_eq_right.2 hZ]
  cases i
  · show ¬ MB _ _ _
    simp only [X, Bool.false_eq_true, if_false, empty_union, sdiff_empty]
    rw [e O2 h2O]; exact hl2
  · show ¬ MB _ _ _
    simp only [X, if_true, empty_union, sdiff_empty]
    rw [e O1 h1O]; exact hl1

/-- A set in which every vertex other than `x` has only the neighbour `x` contains no target. -/
lemma no_star_target {t S : Finset V} {x : V} (ht : t ∈ P4 G) (htS : t ⊆ S)
    (hS : ∀ v ∈ S, v ≠ x → ∀ w ∈ S, G.Adj v w → w = x) : False := by
  obtain ⟨a, b, c, d, h1, h2, h3, hac, hbd, -, rfl⟩ := mem_P4.1 ht
  have ma : a ∈ S := htS (by simp)
  have mb : b ∈ S := htS (by simp)
  have mc : c ∈ S := htS (by simp)
  have md : d ∈ S := htS (by simp)
  by_cases hb : b = x
  · have hc : c ≠ x := fun e => h2.ne (hb.trans e.symm)
    exact hbd ((hS c mc hc b mb h2.symm).trans (hS c mc hc d md h3).symm)
  · exact hac ((hS b mb hb a ma h1.symm).trans (hS b mb hb c mc h2).symm)

end ConnectFourTrees

import Sperner
open Finset OMA.R_mo_515645_R1
noncomputable section
namespace OMA.S_mo_515645
variable {n k : ℕ}

lemma same_level {x y : OrderedPartition n} (e : x.1.val = y.1.val) (r : Refines x y) : x = y := by
  rcases x with ⟨i,f⟩
  rcases y with ⟨j,t⟩
  have eq : i = j := Fin.ext e
  subst j
  obtain ⟨g,hm,hs,hg⟩ := r
  change Fin i.val → Fin i.val at g
  have inj := (Finite.injective_iff_surjective (f:=g)).mpr hs
  have idg (a : Fin i.val) : g a = a := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      obtain ⟨b,hb⟩ := hs a
      rcases lt_trichotomy b a with h|h|h
      · exact (h.ne ((ih b h).symm.trans hb)).elim
      · exact h ▸ hb
      · have h₁ := (hm h.le).trans_eq hb
        exact h₁.eq_or_lt.resolve_right fun l => l.ne (inj (ih (g a) l))
  have eq' : f = t := Subtype.ext (funext fun a => (idg (f.val a)).symm.trans (hg a))
  rw [eq']

def Antichain (A : Finset (OrderedPartition n)) :=
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Refines x y

open scoped Classical in
theorem width (hn : 1 ≤ n) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ ∃ A : Finset (OrderedPartition n), Antichain A ∧
      A.card = k.factorial * Nat.stirlingSecond n k ∧
      (∀ B : Finset (OrderedPartition n), Antichain B → B.card ≤ A.card) ∧
      (∀ j, 1 ≤ j → j ≤ n → j.factorial * Nat.stirlingSecond n j ≤ A.card) := by
  obtain ⟨k,hk,mx⟩ := exists_max_image (Icc 1 n) (fun j => j.factorial * Nat.stirlingSecond n j)
    ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨lo,hi⟩ := mem_Icc.mp hk
  let A := univ.filter (fun x : OrderedPartition n => x.1.val = k)
  obtain ⟨e,_⟩ := word_level_equiv hi
  have hA : A.card = k.factorial * Nat.stirlingSecond n k := by
    unfold A
    rw [← Fintype.card_subtype, ← Fintype.card_congr e,PartitionRank.cardinal_surjections]
  refine ⟨k,lo,hi,A,?_,hA,?_,?_⟩
  · intro x hx y hy h r
    exact h (same_level ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) r)
  · intro B hb
    obtain ⟨j,hj,hj',bound⟩ := main n hn B hb
    rw [hA]
    exact bound.trans (mx j (mem_Icc.mpr ⟨hj,hj'⟩))
  · intro j hj hj'
    rw [hA]
    exact mx j (mem_Icc.mpr ⟨hj,hj'⟩)

theorem matching (hk : k < n) :
    (∃ e : {x : OrderedPartition n // x.1.val = k} ↪ {x : OrderedPartition n // x.1.val = k+1},
        ∀ x, Refines (e x).val x.val) ∨
    (∃ e : {x : OrderedPartition n // x.1.val = k+1} ↪ {x : OrderedPartition n // x.1.val = k},
        ∀ x, Refines x.val (e x).val) := by
  rcases le_total (k.factorial * Nat.stirlingSecond n k)
      ((k+1).factorial * Nat.stirlingSecond n (k+1)) with h|h
  · exact Or.inl (ranked_match_up OrderedCuts.forward hk h)
  · exact Or.inr (ranked_match_down OrderedCuts.backward hk h)
#print axioms width
#print axioms matching
end OMA.S_mo_515645


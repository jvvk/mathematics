import Mathlib
open Finset
namespace OrderedCuts
variable {ι : Type*} [LinearOrder ι]
def adjacent (U : Finset ι) (j u : ι) := ∀ i, j < i → i < u → i ∈ U
noncomputable section
open scoped Classical
def beforeSet (U : Finset ι) (u : ι) :=
  U.filter (fun i => i < u ∧ adjacent U i u)
def afterSet (U : Finset ι) (u : ι) :=
  U.filter (fun i => u < i ∧ adjacent U u i)
def leftN (U : Finset ι) (u : ι) := (beforeSet U u).card + 1
def rightN (U : Finset ι) (u : ι) := (afterSet U u).card + 1

variable {U V : Finset ι} {u j : ι}

lemma before_mem {i : ι} : i ∈ beforeSet U u ↔ i ∈ U ∧ i < u ∧ adjacent U i u := mem_filter
lemma after_mem {i : ι} : i ∈ afterSet U u ↔ i ∈ U ∧ u < i ∧ adjacent U u i := mem_filter
lemma left_pos (U : Finset ι) (u : ι) : 1 ≤ leftN U u := Nat.succ_pos _
lemma right_pos (U : Finset ι) (u : ι) : 1 ≤ rightN U u := Nat.succ_pos _
lemma runs_le (U : Finset ι) (u : ι) : leftN U u + rightN U u ≤ U.card+2 := by
  have d : Disjoint (beforeSet U u) (afterSet U u) := by
    exact disjoint_left.mpr fun i h k => (before_mem.mp h).2.1.not_gt (after_mem.mp k).2.1
  have h := card_le_card (union_subset (filter_subset (fun i => i < u ∧ adjacent U i u) U)
    (filter_subset (fun i => u < i ∧ adjacent U u i) U))
  change (beforeSet U u ∪ afterSet U u).card ≤ U.card at h
  rw [card_union_of_disjoint d] at h
  unfold leftN rightN; omega

lemma left_mono (h : U ⊆ V) (u : ι) : leftN U u ≤ leftN V u := by
  apply Nat.succ_le_succ
  refine card_le_card fun i hi => ?_
  obtain ⟨a,b,c⟩ := before_mem.mp hi
  exact before_mem.mpr ⟨h a,b,fun z iz zu => h (c z iz zu)⟩
lemma right_mono (h : U ⊆ V) (u : ι) : rightN U u ≤ rightN V u := by
  apply Nat.succ_le_succ
  refine card_le_card fun i hi => ?_
  obtain ⟨a,b,c⟩ := after_mem.mp hi
  exact after_mem.mpr ⟨h a,b,fun z iz zu => h (c z iz zu)⟩

lemma adjacent_len (hj : j ∉ U) (hu : u ∉ U) (lt : j < u) (h : adjacent U j u) :
    rightN U j = leftN U u := by
  have g : afterSet U j = beforeSet U u := by
    ext i
    rw [after_mem,before_mem]
    constructor
    · rintro ⟨a,b,c⟩
      have k : i < u := lt_of_not_ge fun e => (e.eq_or_lt.elim
        (fun q => hu (q.symm ▸ a)) (fun q => hu (c u lt q)))
      exact ⟨a,k,fun z iz zu => h z (b.trans iz) zu⟩
    · rintro ⟨a,b,c⟩
      have k : j < i := lt_of_not_ge fun e => (e.eq_or_lt.elim
        (fun q => hj (q ▸ a)) (fun q => hj (c j q lt)))
      exact ⟨a,k,fun z jz zi => h z jz (zi.trans b)⟩
  unfold leftN rightN
  rw [g]

lemma before_fixed (U : Finset ι) (h : j < u) : leftN (insert u U) j = leftN U j := by
  have e : beforeSet (insert u U) j = beforeSet U j := by
    ext i; rw [before_mem,before_mem]
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨(mem_insert.mp a).resolve_left (b.trans h).ne,b,
        fun z iz zj => (mem_insert.mp (c z iz zj)).resolve_left (zj.trans h).ne⟩
    · exact fun ⟨a,b,c⟩ => ⟨mem_insert_of_mem a,b,fun z iz zj => mem_insert_of_mem (c z iz zj)⟩
  unfold leftN; rw [e]

lemma after_merge (hu : u ∉ U) (lt : j < u) (h : adjacent U j u) :
    rightN (insert u U) j = rightN U j + rightN U u := by
  have e : afterSet (insert u U) j = insert u (afterSet U j ∪ afterSet U u) := by
    ext i
    simp only [mem_insert,mem_union,after_mem]
    constructor
    · rintro ⟨a,b,c⟩
      rcases lt_trichotomy i u with l|l|l
      · exact Or.inr (Or.inl ⟨a.resolve_left l.ne,b,
          fun z jz zi => (mem_insert.mp (c z jz zi)).resolve_left (zi.trans l).ne⟩)
      · exact Or.inl l
      · exact Or.inr (Or.inr ⟨a.resolve_left l.ne',l,
          fun z uz zi => (mem_insert.mp (c z (lt.trans uz) zi)).resolve_left uz.ne'⟩)
    · rintro (rfl|⟨a,b,c⟩|⟨a,b,c⟩)
      · exact ⟨Or.inl rfl,lt,fun z jz zu => mem_insert_of_mem (h z jz zu)⟩
      · exact ⟨Or.inr a,b,fun z jz zi => mem_insert_of_mem (c z jz zi)⟩
      · refine ⟨Or.inr a,lt.trans b,?_⟩
        intro z jz zi
        rcases lt_trichotomy z u with l|l|l
        · exact mem_insert_of_mem (h z jz l)
        · exact mem_insert.mpr (Or.inl l)
        · exact mem_insert_of_mem (c z l zi)
  have d : Disjoint (afterSet U j) (afterSet U u) :=
    disjoint_left.mpr fun i a b => hu ((after_mem.mp a).2.2 u lt (after_mem.mp b).2.1)
  unfold rightN
  rw [e,card_insert_of_notMem (by simp [after_mem,hu]),card_union_of_disjoint d]
  omega

lemma after_fixed (_lt : j < u) (h : ¬adjacent U j u) :
    rightN (insert u U) j = rightN U j := by
  have e : afterSet (insert u U) j = afterSet U j := by
    ext i; rw [after_mem,after_mem]
    constructor
    · rintro ⟨a,b,c⟩
      have l : i < u := lt_of_not_ge fun ge => h fun z jz zu =>
        (mem_insert.mp (c z jz (zu.trans_le ge))).resolve_left zu.ne
      exact ⟨(mem_insert.mp a).resolve_left l.ne,b,fun z jz zi =>
        (mem_insert.mp (c z jz zi)).resolve_left (zi.trans l).ne⟩
    · exact fun ⟨a,b,c⟩ => ⟨mem_insert_of_mem a,b,fun z jz zi => mem_insert_of_mem (c z jz zi)⟩
  unfold rightN; rw [e]

lemma dual_left (U : Finset ι) (u : ι) :
    leftN (ι:=ιᵒᵈ) U u = rightN U u := by
  have e : beforeSet (ι:=ιᵒᵈ) U u = afterSet U u := by
    ext i
    refine (before_mem (ι:=ιᵒᵈ) (U:=U) (i:=i) (u:=u)).trans (Iff.trans ?_ (after_mem (ι:=ι) (U:=U) (i:=i) (u:=u)).symm)
    exact and_congr Iff.rfl (and_congr Iff.rfl
      ⟨fun a i ui ij => a i ij ui,fun a i ij ui => a i ui ij⟩)
  unfold leftN rightN
  rw [e]
  rfl

lemma dual_right (U : Finset ι) (u : ι) :
    rightN (ι:=ιᵒᵈ) U u = leftN U u := (dual_left (ι:=ιᵒᵈ) U u).symm
end
end OrderedCuts

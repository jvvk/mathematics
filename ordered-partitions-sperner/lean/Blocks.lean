import Scan
import TwoSides
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1000000
variable {m : ℕ}
lemma scan_inj (x : ℕ) {U V : Cuts m} (h : scan U x = scan V x) : U = V := by
  induction m generalizing x with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    rw [scan,scan] at h
    conv => lhs; rw [separate U]
    conv => rhs; rw [separate V]
    by_cases a : 0 ∈ U <;> by_cases b : 0 ∈ V <;> simp only [a,b,ite_true,ite_false] at h ⊢
    · rw [ih _ h]
    · rw [scan_head,List.cons.injEq] at h
      have := head_pos (tail U); omega
    · rw [scan_head (tail V),List.cons.injEq] at h
      have := head_pos (tail V); omega
    · rw [ih _ (List.cons.inj h).2]
def comp (U : Cuts m) : Composition (m+1) :=
  ⟨blocks U,fun {_} h => (scan_info U 0).2.2 _ h,by simpa [blocks] using (scan_info U 0).2.1⟩
lemma blocks_onto (xs : List ℕ) (hp : ∀ i ∈ xs, 0 < i) (hs : xs.sum = m+1) :
    ∃ U : Cuts m, blocks U = xs := by
  have inj : Function.Injective (@comp m) := fun _ _ e => scan_inj 0 (congrArg Composition.blocks e)
  have bij := (Fintype.bijective_iff_injective_and_card (@comp m)).2
    ⟨inj,by simp [Cuts,composition_card]⟩
  obtain ⟨U,h⟩ := bij.2 ⟨xs,fun {_} h => hp _ h,hs⟩
  exact ⟨U,congrArg Composition.blocks h⟩
lemma scan_merge (U : Cuts m) (x : ℕ) (j : Fin m) (hj : j ∉ U) :
    let a := pre U x j
    let b := rightN U j
    ∃ P S : List ℕ, scan U x = P ++ a::b::S ∧ scan (insert j U) x = P ++ (a+b)::S := by
  induction m generalizing x with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    dsimp only
    cases j using Fin.cases with
    | zero =>
      have e : tail (insert 0 U) = tail U := by ext; simp
      refine ⟨[],(scan (tail U) 0).tail,?_,?_⟩
      · rw [scan,ite_eq_right hj,pre_zero,right_zero]
        conv => lhs; arg 2; rw [scan_head]
        simp
      · rw [scan,ite_eq_left (mem_insert_self ..),e,pre_zero,right_zero,scan_head]
        simp
    | succ j =>
      rw [pre_succ,right_succ,scan,scan,tail_ins]
      have z : j ∉ tail U := by simpa using hj
      by_cases h : 0 ∈ U
      · simpa [h] using ih (tail U) (x+1) j z
      · obtain ⟨P,S,hp,hs⟩ := ih (tail U) 0 j z
        exact ⟨(x+1)::P,S,by simp [h,hp],by simp [h,hs,Ne.symm (Fin.succ_ne_zero j)]⟩
lemma merge (U : Cuts m) (j : Fin m) (hj : j ∉ U) :
    let a := leftN U j
    let b := rightN U j
    ∃ P S : List ℕ, blocks U = P ++ a::b::S ∧ blocks (insert j U) = P ++ (a+b)::S := by
  simpa [blocks] using scan_merge U 0 j hj
def den (xs : List ℕ) : ℝ := ((xs.map Nat.factorial).prod : ℕ)
lemma den_pos (xs : List ℕ) : 0 < den xs := by
  induction xs with
  | nil => simp [den]
  | cons x xs ih =>
    simp [den] at *
    exact mul_pos (by exact_mod_cast Nat.factorial_pos _) ih
def mass (U : Cuts m) := ((m+1).factorial:ℝ) / den (blocks U)
lemma mass_pos (U : Cuts m) : 0 < mass U := div_pos (by exact_mod_cast Nat.factorial_pos _) (den_pos _)
lemma mass_ins (U : Cuts m) (j : Fin m) (hj : j ∉ U) :
    mass (insert j U) = rate U j * mass U := by
  obtain ⟨P,S,hp,hs⟩ := merge U j hj
  let a := leftN U j
  let b := rightN U j
  have eq : (↑((a+b).choose a):ℝ) * den (blocks U) = den (blocks (insert j U)) := by
    rw [hp,hs]
    change _ * den (P ++ a::b::S) = den (P ++ (a+b)::S)
    simp only [den,List.map_append,List.map_cons,List.prod_append,List.prod_cons]
    norm_cast
    rw [← Nat.add_choose_mul_factorial_mul_factorial a b,Nat.choose_symm_add]
    ring
  unfold mass rate r
  rw [←eq,div_mul_eq_div_div,div_eq_mul_one_div]
  ring
end OrderedCuts


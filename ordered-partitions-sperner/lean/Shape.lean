import Blocks
import Transport
open Finset OMA.R_mo_515645_R1
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1200000
variable {n m k d : ℕ}
abbrev Shape (n k : ℕ) := Fin k → Fin (n+1)
def vals (s : Shape n k) := List.ofFn fun i => (s i).val
def valid (s : Shape n k) := (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n
open scoped Classical in
def wt (s : Shape n k) : ℝ :=
  ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℝ)
lemma wt_valid {s : Shape n k} (h : valid s) :
    wt s = (n.factorial:ℝ) / den (vals s) := by
  have e : (List.map Nat.factorial (vals s)).prod = ∏ i, (s i).val.factorial := by
    rw [vals,List.map_ofFn,List.prod_ofFn]; rfl
  have hp : 0 < ∏ i, (s i).val.factorial := prod_pos fun _ _ => Nat.factorial_pos _
  have he := card_surjective_shape_mul_factorial n k (fun i => (s i).val) h.1 h.2
  unfold valid at h
  unfold den wt
  rw [ite_eq_left h,e,←he,Nat.mul_div_cancel _ hp,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
lemma total_wt (n k : ℕ) : ∑ s : Shape n k, wt s = (↑(k.factorial * Nat.stirlingSecond n k):ℝ) := by
  classical
  let X := {f : Fin n → Fin k // Function.Surjective f}
  let sh (f : X) (i : Fin k) : Fin (n+1) :=
    ⟨(univ.filter fun a => f.1 a = i).card,Nat.lt_succ_of_le (by
      simpa only [Fintype.card_fin] using card_le_univ (univ.filter fun a => f.1 a = i))⟩
  have e (s : Shape n k) : wt s = ((univ.filter fun f => sh f = s).card:ℝ) :=
    congrArg (Nat.cast : ℕ → ℝ) (bounded_shape_weight n k s).symm
  simp_rw [e]
  rw [←Nat.cast_sum,←PartitionRank.cardinal_surjections]
  congr 1
  simpa using (card_eq_sum_card_fiberwise (s := univ) (f := sh) (t := univ)
    (fun x _ => mem_univ (sh x))).symm
lemma len (U : Cuts m) : (blocks U).length + U.card = m+1 := (scan_info U 0).1
lemma sum_bl (U : Cuts m) : (blocks U).sum = m+1 := (comp U).blocks_sum
def pack (k : ℕ) (U : Cuts m) : Shape (m+1) k := fun i =>
  if h : i.val < (blocks U).length then ⟨(blocks U)[i.val],Nat.lt_succ_of_le
    ((comp U).blocks_le (List.getElem_mem h))⟩ else 0
lemma unpack {U : Cuts m} (e : (blocks U).length = k) : vals (pack k U) = blocks U := by
  apply List.ext_getElem
  · simp [vals,e]
  intro i h h'
  simp [vals,pack,h']
lemma vals_inj {s t : Shape n k} (he : vals s = vals t) : s = t := by
  funext i
  exact Fin.ext (congrFun (List.ofFn_injective he) i)
lemma valid_iff (s : Shape n k) : valid s ↔ (∀ i ∈ vals s, 0 < i) ∧ (vals s).sum = n := by
  simp [valid,vals,List.sum_ofFn,List.mem_ofFn]
lemma wt_pack {U : Cuts m} (e : (blocks U).length = k) : wt (pack k U) = mass U := by
  have h : valid (pack k U) := by
    rw [valid_iff,unpack e]
    exact ⟨(scan_info U 0).2.2,sum_bl U⟩
  rw [wt_valid h,unpack e]; rfl
def layer (m d : ℕ) : Finset (Cuts m) := univ.filter fun U => U.card = d
@[simp] lemma in_layer {U : Cuts m} : U ∈ layer m d ↔ U.card = d := by simp [layer]
lemma gather (hd : k+d=m+1) (s : Shape (m+1) k) :
    ∑ U ∈ layer m d, (if pack k U = s then mass U else 0) = wt s := by
  classical
  by_cases hv : valid s
  · obtain ⟨a,b⟩ := (valid_iff s).mp hv
    obtain ⟨U,e⟩ := blocks_onto _ a b
    have el : (blocks U).length = k := by simp [e,vals]
    have u : pack k U = s := vals_inj ((unpack el).trans e)
    rw [sum_eq_single_of_mem U (in_layer.mpr (by have := len U; omega)),ite_eq_left u,←u,wt_pack el]
    intro V hV hne
    refine ite_eq_right (fun he => hne (scan_inj 0 ?_))
    have := in_layer.mp hV
    have g := unpack (U:=V) (k:=k) (by have := len V; omega)
    exact g.symm.trans ((congrArg vals he).trans e.symm)
  · have w : wt s = 0 := by unfold valid at hv; unfold wt; rw [ite_eq_right hv,Nat.cast_zero]
    rw [w]
    refine sum_eq_zero fun U hU => ite_eq_right fun he => hv ?_
    have := in_layer.mp hU
    rw [←he,valid_iff,unpack (U:=U) (k:=k) (by have := len U; omega)]
    exact ⟨(scan_info U 0).2.2,sum_bl U⟩
end OrderedCuts


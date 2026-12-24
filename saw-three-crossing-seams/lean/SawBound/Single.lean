import SawBound.Caps
noncomputable section
namespace SawBound
variable {l r : Side} {d i : ℕ}

abbrev AtOne (l r : Side) (d i : ℕ) :=
  {b : Block l r d // hit 1 i (fun _ => True) single b}

theorem prior_eq (a : Block l none i) (b : Block l r d) (v : List Step)
    (hv : IsBridge v) (e : b.val = a.val ++ v) (j : ℕ) (hj : j < i) :
    single b j ↔ single a j := by
  have ha : endX a.val = ((pad l+i : ℕ) : ℤ) := a.property.2.1
  simp only [single,crossings,e,left_set hv (show ((pad l+j : ℕ) : ℤ) < endX a.val by omega)]

def glueOne (hi : 1 ≤ i) (hd : i < d) (z : AcrossOne l r d i) : AtOne l r d i :=
  let a := z.1.val
  let b := z.2.val
  let w : Block l r d := ⟨a.val ++ b.val,
    (valid_split hi hd a.property.1 b.property.1 a.property.2.1 b.property.2.1).mpr
      ⟨a.property,b.property⟩⟩
  ⟨w,⟨trivial,fun j hj hj' h => z.1.property j hj hj'
    ((prior_eq a w b.val b.property.1 rfl j hj').mp h)⟩,by
    have e : endX a.val = ((pad l+i : ℕ) : ℤ) := a.property.2.1
    change (crossSet (a.val ++ b.val) ((pad l+i : ℕ) : ℤ)).card = 1
    rw [← e,join_set a.property.1 b.property.1,Finset.card_singleton]⟩

theorem glueOne_set (hi : 1 ≤ i) (hd : i < d) (a : AcrossOne l r d i) :
    crossSet (glueOne hi hd a).val.val ((pad l+i : ℕ) : ℤ) = {a.1.val.val.length} := by
  have e : endX a.1.val.val = ((pad l+i : ℕ) : ℤ) := a.1.val.property.2.1
  rw [← e]
  exact join_set a.1.val.property.1 a.2.val.property.1

theorem glueOne_bijective (l r : Side) (hi : 1 ≤ i) (hd : i < d) :
    Function.Bijective (glueOne (l := l) (r := r) hi hd) := by
  constructor
  · intro a b h
    have len := glueOne_set hi hd a
    rw [h,glueOne_set,Finset.singleton_inj] at len
    have e : a.1.val.val ++ a.2.val.val = b.1.val.val ++ b.2.val.val :=
      congrArg (fun w : AtOne l r d i => w.val.val) h
    have eq := List.append_inj e len.symm
    exact Prod.ext (Subtype.ext (Subtype.ext eq.1)) (Subtype.ext (Subtype.ext eq.2))
  · rintro ⟨b,h⟩
    have hx := b.property.2.1
    obtain ⟨k,hk,_,_,hu,hv⟩ := cut_with_width b.property.1
      (y := ((pad l+i : ℕ) : ℤ)) (by omega) (by omega) h.2
    have hy : endX (b.val.drop k) = ((pad none + (d-i) + pad r : ℕ) : ℤ) := by
      have := endX_split b.val k
      unfold xAt at hk
      rw [show pad none = 0 from rfl]
      omega
    have hp := (valid_split (l := l) (r := r) hi hd hu hv hk hy).mp
      (by rw [List.take_append_drop]; exact b.property)
    let a : Block l none i := ⟨b.val.take k,hp.1⟩
    let c : Block none r (d-i) := ⟨b.val.drop k,hp.2⟩
    have hclean : clean a := by
      intro j hj hj' hc
      exact h.1.2 j hj hj' ((prior_eq a b _ hv (List.take_append_drop k b.val).symm j hj').mpr hc)
    refine ⟨(⟨a,hclean⟩,⟨c,trivial⟩),Subtype.ext (Subtype.ext ?_)⟩
    exact List.take_append_drop k b.val

theorem singleCuts : SingleCuts := by
  intro l r d i hi hd
  let e := Equiv.ofBijective _ (glueOne_bijective l r hi hd)
  refine ⟨e.symm,?_⟩
  intro w
  obtain ⟨a,rfl⟩ := e.surjective w
  rw [e.symm_apply_apply]
  have h₁ := (cap_cost _ _ _ a.1.val).1
  have h₂ := (cap_cost _ _ _ a.2.val).2
  unfold cost
  change (a.1.val.val ++ a.2.val.val).length - _ - _ = _ + _
  rw [List.length_append]
  simp only [Option.elim_none,Nat.sub_zero]
  omega
end SawBound

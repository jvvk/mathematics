import TwoSides
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1000000
variable {ι : Type*} [LinearOrder ι] [Fintype ι]
variable {U T : Finset ι} {u : ι}

def observable (g : ℝ → ℝ → ℝ → ℝ → ℝ) (a b d : ℕ) :=
  g (r a d) (r (a+b) d) (r a b) (r (a+d) b)

lemma obs (hu : u ∉ U) (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (z : ∀ x y, g x x y y = 0)
    (nn : ∀ a b, 0 ≤ observable g a b 1) :
    let a := leftN U u
    let b := rightN U u
    ∃ d f, 1 ≤ d ∧ d ≤ U.card+2 ∧ 1 ≤ f ∧ f ≤ U.card+2 ∧
        ∑ j ∈ (insert u U)ᶜ, g (rate U j) (rate (insert u U) j) (rate U u)
          (rate (insert j U) u) ≤ observable g a b d + observable g b a f := by
  intro a b
  refine side_sums hu (nn a b) (nn b a) ?_ ?_ ?_ ?_
  · intro j _ l h
    rw [far_left l h,far_right l h,z]
  · intro j _ l h
    rw [far_right l h,far_left l h,z]
  · intro j hj l h
    obtain ⟨x,y⟩ := near_left hu hj l h
    have w := (near_right hj hu l h).2
    rw [adjacent_len hj hu l h] at w
    rw [x,y,w]
    rfl
  · intro j hj l h
    obtain ⟨x,y⟩ := near_right hu hj l h
    have w := (near_left hj hu l h).2
    rw [← adjacent_len hu hj l h] at w
    rw [x,y,w,show rate U u = r b a from rsym ..]
    rfl

lemma removed (T : Finset ι) (u : ι) (hu : u ∈ T) :
    R rate (T.erase u) - R rate T ≤ 5/6 := by
  let U := T.erase u
  have e : T = insert u U := (insert_erase hu).symm
  have h : u ∉ U := notMem_erase _ _
  obtain ⟨d,f,hd,_,hf,_,w⟩ := obs h (fun x y _ _ => x-y)
    (fun x _ => sub_self x) (fun a b => drop_nn a b 1)
  have ha := left_pos U u
  have hb := right_pos U u
  have k : r (leftN U u) (rightN U u) + dropR (leftN U u) (rightN U u) d +
      dropR (rightN U u) (leftN U u) f ≤ 5/6 := by
    rcases le_total (leftN U u) (rightN U u) with l|l
    · exact (pair_drop ha l hd hf).1
    · rw [rsym]
      linarith only [(pair_drop hb l hf hd).1]
  have l : Uᶜ = insert u (insert u U)ᶜ := by ext i; simp; rintro rfl; exact h
  change R rate U - R rate T ≤ 5/6
  rw [e]
  unfold R
  rw [l,sum_insert (by simp)]
  dsimp only [observable] at w
  rw [sum_sub_distrib] at w
  unfold dropR at k
  change rate U u + _ + _ ≤ _ at k
  linarith only [w,k]

lemma reverse_loss (T : Finset ι) (u : ι) (hu : u ∈ T) :
    (∑ j ∈ Tᶜ, rate T j * delta rate T u j) ≤ 2/9*rate (T.erase u) u := by
  let U := T.erase u
  have h : u ∉ U := notMem_erase _ _
  obtain ⟨d,f,hd,_,hf,_,w⟩ := obs h (fun _ y z v => y*(z-v))
    (fun x y => by ring) (fun a b => mul_nonneg (rp (a+b) 1).le
      (sub_nonneg.mpr (rmono (by omega : a ≤ a+1) b)))
  have k := pair_reverse (left_pos U u) (right_pos U u) hd hf
  dsimp only [observable] at w
  rw [add_comm (rightN U u) (leftN U u),rsym (rightN U u) (leftN U u),
    rsym (rightN U u + f) (leftN U u)] at w
  have z := w.trans k
  rw [show insert u U = T from insert_erase hu] at z
  exact z

lemma unweighted_loss (T : Finset ι) (u : ι) (hu : u ∈ T) :
    (∑ j ∈ Tᶜ, delta rate T u j) ≤ 2*rate (T.erase u) u := by
  let U := T.erase u
  have h : u ∉ U := notMem_erase _ _
  obtain ⟨d,f,hd,_,hf,_,w⟩ := obs h (fun _ _ z v => z-v)
    (fun x y => sub_self y) (fun a b => sub_nonneg.mpr (rmono (by omega : a ≤ a+1) b))
  dsimp only [observable] at w
  rw [rsym (rightN U u) (leftN U u),show insert u U = T from insert_erase hu] at w
  apply w.trans
  change _ ≤ 2*r (leftN U u) (rightN U u)
  linarith [rp (leftN U u + d) (rightN U u),rp (rightN U u + f) (leftN U u)]

lemma loss_cost {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) (T : Finset ι) (u : ι) (hu : u ∈ T) :
    let a := leftN (T.erase u) u
    let b := rightN (T.erase u) u
    ∃ d e, 1 ≤ d ∧ d ≤ T.card+1 ∧ 1 ≤ e ∧ e ≤ T.card+1 ∧
      (∑ j ∈ Tᶜ, (rate (T.erase u) j-rate T j)/(l+s*rate (T.erase u) j)) ≤
      costSide l s a b d + costSide l s b a e := by
  intro a b
  obtain ⟨d,e,hd,hD,he,hE,w⟩ := obs (notMem_erase u T) (fun x y _ _ => (x-y)/(l+s*x))
    (fun x y => by simp) (fun a b => div_nonneg (drop_nn a b 1)
      (add_nonneg hl.le (mul_nonneg hs (rp a 1).le)))
  rw [insert_erase hu] at w
  have := card_erase_add_one hu
  exact ⟨d,e,hd,by omega,he,by omega,w⟩
#print axioms removed
#print axioms reverse_loss
end OrderedCuts

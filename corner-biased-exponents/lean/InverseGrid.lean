import CellPhase
noncomputable section
namespace Corner.Mesh
variable {A : Phase} {h m : ℕ} {a r i : Bounds} {d e : ℤ}
lemma child_index (hd : d=1 ∨ d= -1) (g : permitted d h e m i)
    (k : parityRise a r i) :
    ∃ z, valid (phaseAt d a) h z ∧ z.1=m ∧ signed d (phaseAt d a) h z=e ∧
      rises (phaseAt d a) h z=i := by
  let X := phaseAt d a
  let Y := phaseAt e r
  have u : (bitDiff X.1 Y.1 : ℤ) =
      (r true-a true+(if e=1 then 0 else 1)+(if d=1 then 0 else 1))%2 :=
    diff_mod .. 
  have v : (bitDiff X.2 Y.2 : ℤ) =
      (r false-a false+(if e=1 then 0 else 1)+(if d=1 then 0 else 1))%2 :=
    diff_mod ..
  have t := k true
  have f := k false
  change ∃ z, valid X h z ∧ z.1=m ∧ signed d X h z=e ∧ rises X h z=i
  rcases g with ⟨lt,⟨s,p,l⟩|⟨s,p,l⟩⟩
  · have x := p true
    have y := p false
    have b : reverseChild X Y h m = false := by
      simp only [reverseChild,decide_eq_false_iff_not,not_not]
      split_ifs at u v <;> omega
    refine ⟨(m,Y,(i true).toNat),?_,rfl,?_,?_⟩
    · rw [valid_iff]
      simp only [width,backwards,indexChild,b,Bool.false_eq_true,ite_false]
      split_ifs at u <;> omega
    · simp [signed,backwards,b,s]
    · funext o; cases o <;> simp [rises,axisI,width,backwards,b] <;> omega
  · obtain ⟨x,x'⟩ := p true
    obtain ⟨y,y'⟩ := p false
    have b : reverseChild X Y h m = true := by
      simp only [reverseChild,decide_eq_true_eq]
      split_ifs at u v <;> omega
    refine ⟨(m,Y,((h:ℤ)-i true).toNat),?_,rfl,?_,?_⟩
    · rw [valid_iff]
      simp only [width,backwards,indexChild,b,ite_true]
      split_ifs at u <;> omega
    · simp [signed,backwards,b,s]
    · funext o; cases o <;> simp [rises,axisI,width,backwards,b] <;> omega
lemma cell_inj {z y : Cell} (v : valid A h z) (w : valid A h y)
    (m : z.1=y.1) (b : z.2.1=y.2.1) (i : rises A h z=rises A h y) : z=y := by
  obtain ⟨r,B,j⟩ := z
  obtain ⟨s,C,k⟩ := y
  dsimp only at m b
  subst s C
  have l := congrFun i true
  have x := (valid_iff.mp v).2.1
  have t := (valid_iff.mp w).2.1
  simp only [rises,axisI,width,backwards,ite_true] at l x t
  have : j=k := by split_ifs at * <;> omega
  rw [this]
#print axioms child_index
end Corner.Mesh


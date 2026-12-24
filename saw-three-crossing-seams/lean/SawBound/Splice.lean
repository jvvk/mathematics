import SawBound.Wires
namespace SawBound

theorem plainSplice : PlainSplice := by
  intro k t hk ht p
  let f := Equiv.ofBijective _ (full_bij hk ht p)
  let g := Equiv.ofBijective _ (west_bij hk p)
  let h := Equiv.ofBijective _ (east_bij ht p)
  refine ⟨f.symm.trans (g.prodCongr h),?_⟩
  intro w
  obtain ⟨⟨u,v⟩,rfl⟩ := f.surjective w
  rw [Equiv.trans_apply,f.symm_apply_apply]
  rcases u with ⟨⟨a,c⟩,hu⟩
  rcases v with ⟨⟨b,d⟩,hv⟩
  change LeftOK k p a c at hu
  change RightOK t p b d at hv
  refine ⟨?_,?_,?_,?_⟩
  · intro j _ hj
    change SameCut (alt a b c d) j (alt a (rightWire p) c []) j
    use 0
    rw [rows_left hu hv hj,rows_left (t := 1) hu (right_wire p) hj]
    simp
  · intro j hj _
    change SameCut (alt a b c d) (k+j) (alt [Step.E] b (leftWire p) d) (1+j)
    use (endPt a).2
    rw [rows_right hu hv hj,rows_right (k := 1) (left_wire p) hv hj]
    simp [show (endPt [Step.E]).2 = 0 by rfl]
  · intro j _ hj
    change occupancy (alt a b c d) j = occupancy (alt a (rightWire p) c []) j
    rw [occ_left hu hv hj,occ_left (t := 1) hu (right_wire p) hj]
  · intro j hj _
    change occupancy (alt a b c d) (k+j) = occupancy (alt [Step.E] b (leftWire p) d) (1+j)
    rw [occ_right hu hv hj,occ_right (k := 1) (left_wire p) hv hj]

theorem seamCuts : TripleCuts := tripleCuts plainSplice
end SawBound

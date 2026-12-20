import LocalBox
open MeasureTheory Set
namespace Corner
def permitted (d h e m : ℤ) (i : Bounds) :=
  m < h ∧ ((e = d ∧ (∀ b, 1 ≤ i b) ∧ i true+i false = h-m) ∨
    (e = -d ∧ (∀ b, m < i b ∧ i b ≤ h) ∧ i true+i false = h+1+m))
def mark (b : Bool) (d h a r i : ℤ) := { w : Pattern |
  (walk w d b r - walk w d b a = i) ∧ ∃ c, r < c ∧ Exc (walk w d b) a c h }
def marks (d h : ℤ) (a r i : Bounds) :=
  mark true d h (a true) (r true) (i true) ∩ mark false d h (a false) (r false) (i false)
def containsAt (d h : ℤ) (a r t i : Bounds) := {w : Pattern |
  baseRise w d a r = i ∧ ∀ b, ∃ c, t b < c ∧ Exc (walk w d b) (a b) c h}
lemma mark_meas (b : Bool) (d h a r i : ℤ) : MeasurableSet (mark b d h a r i) := by
  simp only [mark,ofPred_and,ofPred_exists]
  exact (measurableSet_eq_fun ((walk_meas b d r).sub (walk_meas b d a)) measurable_const).inter
    (MeasurableSet.iUnion fun c => (MeasurableSet.const _).inter (fixed_exc_meas ..))
lemma mark_dep (b : Bool) (d h a r i : ℤ) : depends (mark b d h a r i) (band b) := by
  intro w v e
  have k (x : ℤ) : walk w d b x = walk v d b x := by
    have t (u : Bool) (n : ℕ) : trail w (b,u) n = trail v (b,u) n := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold increment
      rw [e (show line (b,u) j ∈ band b from rfl)]
    simp only [walk,altitude,t]
  simp only [mark,mem_ofPred_eq,funext k]
lemma marks_iff {w : Pattern} {d h : ℤ} {a r i : Bounds} :
    w ∈ marks d h a r i ↔ w ∈ containsAt d h a r r i := by
  simp only [marks,mark,mem_inter_iff,mem_ofPred_eq,containsAt,funext_iff,Bool.forall_bool,
    baseRise]
  tauto
variable {w : Pattern} {d h e m : ℤ} {a r t i : Bounds}
lemma Pair.splice_marks (k : Pair w e r t m) (g : permitted d h e m i)
    (l : ∀ b, a b < r b) :
    w ∈ containsAt d h a r t i ↔ eraseLines r t w ∈ marks d h a r i := by
  rw [marks_iff]
  have y : baseRise (eraseLines r t w) d a r = baseRise w d a r := by
    funext b
    unfold baseRise
    rw [k.erase_walk d b (l b).le (l b).le,show leap (r b) (t b) (r b)=r b by simp [leap]]
  simp only [containsAt,mem_ofPred_eq,y]
  refine and_congr_right fun u => forall_congr' fun b => ?_
  have C : Child w d a h e r m := by unfold Child; rw [u]; exact g
  have v := (k.2.2.2 b).1
  have S (c : ℤ) (tc : t b < c) := splice_iff (l b) (by omega : r b < t b) tc
    (fun j hj => k.erase_walk d b (l b).le hj) (k.safe C b)
  constructor
  · rintro ⟨c,j,E⟩; exact ⟨_,by omega,(S c j).mp E⟩
  · rintro ⟨c,j,E⟩
    refine ⟨c+(t b-r b),by omega,(S _ (by omega)).mpr ?_⟩
    rw [add_sub_cancel_right]; exact E
theorem marked_deletion (p q : Bias) (s : Finset Site) (g : permitted d h e m i)
    (l : ∀ b, a b < r b) :
    (law p q).real (boxEvent e m r t s ∩ containsAt d h a r t i) =
    (law p q).real (boxEvent e m r t s) *
      ((law p q).real (mark true d h (a true) (r true) (i true)) *
       (law p q).real (mark false d h (a false) (r false) (i false))) := by
  by_cases hrt : r ≤ t
  · have E : boxEvent e m r t s ∩ containsAt d h a r t i =
        boxEvent e m r t s ∩ eraseLines r t ⁻¹' marks d h a r i := by
      ext z
      exact and_congr_right fun b => Pair.splice_marks b.1 g l
    have dis : Disjoint (band true) (band false) := Set.disjoint_left.mpr
      fun j u v => (by decide : true ≠ false) ((show j.1 = true from u).symm.trans v)
    rw [E,marks,erase_independent p q hrt (box_meas ..) ((mark_meas ..).inter (mark_meas ..))
      (box_dep e m r t s)]
    rw [disjoint_factor p q (mark_meas ..) (mark_meas ..) (mark_dep true d h _ _ _)
      (mark_dep false d h _ _ _) dis]
  · have E : boxEvent e m r t s = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun z hz => hrt (fun b => ?_)
      exact le_trans (Int.le_add_one (le_refl _)) (hz.1.2.2.2 b).1.le
    simp [E]
#print axioms marked_deletion
end Corner

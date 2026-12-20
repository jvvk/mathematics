import Starts
import Average
open MeasureTheory Set Finset
open scoped ENNReal
noncomputable section
namespace Corner
lemma Loop.change_base {w : Pattern} {s : Finset Site} {x y : Site} (l : Loop w s x)
    (k : y ∈ s) : Loop w s y := by
  have sub : component w y ⊆ ↑s := by
    rintro z ⟨n,h⟩
    induction n generalizing z with
    | zero => change z=y at h; rwa [h]
    | succ n ih =>
      rcases h with p|⟨t,p,e⟩
      · exact ih p
      · exact l.hc _ (ih p) _ e
  have f := s.finite_toSet.subset sub
  have m := loop_of_finite f
  rwa [l.equal m k ((m.mem _).mpr (self ..))]
namespace Mesh
def credit (h : ℕ) (A : Phase) (x : Site) := {w : Pattern |
    ∃ c s, w ∈ boxEvent (orient A h) h (start A h) c s ∧ x ∈ s}
lemma credit_sum (h : ℕ) (A : Phase) (w : Pattern) :
    outerLen (orient A h) (start A h) h w =
      ∑' x : Site, countMark (credit h A x) 1 w := by
  by_cases g : ∃ c, Pair w (orient A h) (start A h) c h
  · obtain ⟨c,p⟩ := g
    obtain ⟨s,k⟩ := p.exists_spanning
    have e (x : Site) : w ∈ credit h A x ↔ x ∈ s := by
      refine ⟨?_,fun u => ⟨c,s,⟨p,k⟩,u⟩⟩
      rintro ⟨t,r,⟨q,v⟩,hr⟩
      obtain rfl := p.finish q.fixed
      rwa [←p.spanning.unique v k]
    rw [p.outer k,tsum_eq_sum (s:=s)]
    · simp [countMark,Set.indicator,e]
    · intro x hx; simp [countMark,e,hx]
  · rw [outer_zero g]
    symm
    apply ENNReal.tsum_eq_zero.mpr
    intro x
    apply indicator_of_notMem
    rintro ⟨c,s,hc,_⟩
    exact g ⟨c,hc.1⟩
lemma credit_unique {h m : ℕ} {A B : Phase} {x : Site} {w : Pattern}
    (p : w ∈ credit h A x) (q : w ∈ credit m B x) : h=m ∧ A=B := by
  obtain ⟨c,s,⟨u,⟨_,l⟩,f,a,b⟩,e⟩ := p
  obtain ⟨t,r,⟨v,⟨_,k⟩,g,j,z⟩,d⟩ := q
  obtain rfl := l.equal k e d
  have eq := frame_unique f g
  have lo := a.symm.trans (eq.1.trans j)
  have hi := b.symm.trans (eq.2.trans z)
  rw [lo,hi] at u
  obtain ⟨sg,ht⟩ := u.unique v
  refine ⟨by omega,?_⟩
  have r := start_phase A h
  rw [sg,lo,start_phase] at r
  exact r.symm
lemma credit_anchor {h : ℕ} {A : Phase} {x : Site} {w : Pattern} (p : w ∈ credit h A x) :
    ∃ y ∈ offsets 1, w ∈ anchored x y := by
  obtain ⟨c,s,⟨_,⟨_,l⟩,f,a,_⟩,e⟩ := p
  refine ⟨lower f,?_,(l.change_base e).anchor f⟩
  rw [offsets,Finset.mem_Icc]
  change (0 ≤ f.lo true+1 ∧ 0 ≤ f.lo false+1) ∧ f.lo true+1 ≤ (↑(1:ℕ):ℤ) ∧ f.lo false+1 ≤ (↑(1:ℕ):ℤ)
  rw [a]
  unfold start; split_ifs <;> omega
lemma credit_bound (n : ℕ) (x : Site) (w : Pattern) :
    ∑ h ∈ range n, ∑ A : Phase, countMark (credit h A x) 1 w ≤
    ∑ y ∈ offsets 1, countMark (anchored x y) 1 w := by
  by_cases e : ∃ h ∈ range n, ∃ A, w ∈ credit h A x
  · obtain ⟨h,hh,A,k⟩ := e
    obtain ⟨y,hy,v⟩ := credit_anchor k
    rw [sum_eq_single_of_mem h hh,sum_eq_single_of_mem A (mem_univ _)]
    · apply le_trans _ (single_le_sum (f := fun y => countMark (anchored x y) 1 w)
        (fun _ _ => bot_le) hy)
      simp [countMark,k,v]
    · exact fun B _ n => indicator_of_notMem (fun u => n (credit_unique u k).2) _
    · intro j _ ne
      exact sum_eq_zero fun B _ => indicator_of_notMem (fun u => ne (credit_unique u k).1) _
  · push Not at e
    exact le_trans (le_of_eq (sum_eq_zero fun h hh => sum_eq_zero fun A _ =>
      indicator_of_notMem (e h hh A) _)) bot_le
#print axioms credit_bound
end Mesh
end Corner

import ShortMacroscopic
open MeasureTheory Set
noncomputable section
namespace Corner.Duration
variable {w : Pattern} {x y : Site} {m : ℕ}
def least (w : Pattern) (x : Site) (m : ℕ) (y : Site) :=
  reach w x m y ∧ ∀ i < m, ¬reach w x i y
lemma geodesic (e : least w x m y) : ∃ f : ℕ → Site, f 0=x ∧ f m=y ∧
    (∀ j ≤ m, least w x j (f j)) ∧ (∀ j < m, edge w (f j) (f (j+1))) := by
  induction m generalizing y with
  | zero =>
    have t : y=x := e.1
    exact ⟨fun _ => y,t,rfl,fun j hj => by rwa [show j=0 by omega],fun _ hj => by omega⟩
  | succ m ih =>
    rcases e.1 with l|⟨z,k,t⟩
    · exact (e.2 m (by omega) l).elim
    have g : least w x m z := by
      refine ⟨k,?_⟩
      intro j hj v
      exact e.2 (j+1) (by omega) (Or.inr ⟨z,v,t⟩)
    obtain ⟨f,u,b,c,d⟩ := ih g
    let a (i : ℕ) := if i ≤ m then f i else y
    have r : a (m+1)=y := by simp [a]
    have s (i : ℕ) (hi : i ≤ m) : a i = f i := ite_eq_left hi
    refine ⟨a,(s 0 (by omega)).trans u,r,?_,?_⟩
    · intro j hj
      rcases hj.eq_or_lt with h|h
      · rwa [h,r]
      · rw [s j (by omega)]; exact c _ (by omega)
    · intro j hj
      rw [s j (by omega)]
      rcases (show j ≤ m by omega).eq_or_lt with h|h
      · rwa [h,b,r]
      · rw [s (j+1) (by omega)]; exact d j h
lemma short_path {s : Finset Site} (l : Loop w s x) (v : y ∈ s) :
    ∃ m < s.card, ∃ f : ℕ → Site, f 0=x ∧ f m=y ∧
      (∀ j ≤ m, f j ∈ s) ∧ (∀ j < m, edge w (f j) (f (j+1))) := by
  classical
  have u : ∃ n, reach w x n y := (l.mem y).mp v
  let m := Nat.find u
  have h : least w x m y := ⟨Nat.find_spec u,fun i hi => Nat.find_min u hi⟩
  obtain ⟨f,g,t,k,r⟩ := geodesic h
  have a (i : ℕ) (hi : i ≤ m) := (l.mem (f i)).mpr ⟨i,(k i hi).1⟩
  refine ⟨m,?_,f,g,t,a,r⟩
  have b : Set.InjOn f ↑(Finset.range (m+1)) := by
    intro i hi j hj e
    have pi := k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have pj := k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [e] at pi
    exact le_antisymm (le_of_not_gt fun z => pi.2 _ z pj.1) (le_of_not_gt fun z => pj.2 _ z pi.1)
  have z : (Finset.range (m+1)).image f ⊆ s := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact a _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have q := Finset.card_le_card z
  rw [Finset.card_image_of_injOn b,Finset.card_range] at q
  exact q
lemma edge_width (e : edge w x y) : |x.1-y.1| ≤ 1 ∧ |x.2-y.2| ≤ 1 := by
  rcases e with rfl|rfl <;> simp only [vertical,horizontal,partner,abs_le] <;> split_ifs <;> omega
lemma trace_width {f : ℕ → Site} (r : ∀ i < m, edge w (f i) (f (i+1))) (i j : ℕ)
    (u : i ≤ j) (v : j ≤ m) :
    |(f i).1-(f j).1| ≤ (j:ℤ)-i ∧ |(f i).2-(f j).2| ≤ (j:ℤ)-i := by
  induction j, u using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have := ih (by omega)
    have := edge_width (r j (by omega))
    simp only [abs_le] at *
    omega
#print axioms short_path
end Corner.Duration


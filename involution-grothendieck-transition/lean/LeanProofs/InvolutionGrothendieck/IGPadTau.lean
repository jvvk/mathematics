import LeanProofs.InvolutionGrothendieck.IGPad
namespace IG
open IGF

theorem tau_agrees {B N i j : ℕ} {x y : Inv} (hx : x ∈ allInvs B)
    (hy : y ∈ allInvs N) (h : B ≤ N) (he : Agrees B x y)
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ B) :
    Agrees B (tau x i j) (tau y i j) := by
  have hu : ∀ ps, Agrees B (upd x ps) (upd y ps) := by
    intro ps a ha hb
    rw [ev_upd ha (by rw [mem_allInvs_length hx]; omega),
      ev_upd ha (by rw [mem_allInvs_length hy]; omega), he a ha hb]
  have hr : ∀ a ∈ List.insertionSort (· ≤ ·) (List.dedup [i,j,ev x i,ev x j]), ev x a = ev y a := by
    intro a ha
    have hm := List.mem_dedup.1 ((List.perm_insertionSort _ _).mem_iff.1 ha)
    have h1 := ev_range hx hi (by omega : i ≤ B)
    have h2 := ev_range hx (by omega : 1 ≤ j) hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    exact he a (by omega) (by omega)
  unfold tau
  rw [← he i hi (by omega), ← he j (by omega) hj]
  generalize List.insertionSort (· ≤ ·) (List.dedup [i,j,ev x i,ev x j]) = L at hr ⊢
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,l⟩⟩⟩⟩⟩
  · exact he
  · exact he
  · simp only [hr a (by simp),hr b (by simp)]
    split_ifs <;> first | exact he | exact hu _
  · simp only [hr a (by simp),hr b (by simp),hr c (by simp)]
    split_ifs <;> first | exact he | exact hu _
  · simp only [hr a (by simp),hr b (by simp),hr c (by simp),hr d (by simp)]
    split_ifs <;> first | exact he | exact hu _
  · exact he

theorem free_agrees {B i j : ℕ} {x y : Inv} (he : Agrees B x y)
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ B) :
    FreeIn x i j ↔ FreeIn y i j := by
  unfold FreeIn
  rw [he i hi (by omega),he j (by omega) hj]
  constructor <;> rintro ⟨a,b,c,f⟩ <;> refine ⟨a,b,c,?_⟩ <;> rintro ⟨s,m,n,u,v⟩
  · exact f ⟨s,m,n,by rw [he s (by omega) (by omega)]; exact u,by rw [he s (by omega) (by omega)]; exact v⟩
  · rw [he s (by omega) (by omega)] at u v
    exact f ⟨s,m,n,u,v⟩

#print axioms tau_agrees
end IG

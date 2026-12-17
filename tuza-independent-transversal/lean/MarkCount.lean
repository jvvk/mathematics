import Core
import Degree
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
variable [Fintype V] [Fintype E] [Fintype C]

def Zrel (G : Net V E C) (p : Paint E C) (x : V) (e : E) : Prop :=
  D G p e ∧ ((x = G.a e ∧ Heavy G p (G.b e)) ∨ (x = G.b e ∧ Heavy G p (G.a e)))

theorem mark_count (sp : Sparse G) (hp : Best G p) (loc : Local G) :
    num (Mark G p) ≤ 3 * num (Heavy G p) := by
  have h1 : ∀ x, ind (Mark G p x) ≤ num (fun e => Zrel G p x e) := by
    intro x
    by_cases hm : Mark G p x
    · have : 0 < num (fun e => Zrel G p x e) := by
        apply num_pos.2
        obtain ⟨e, y, ⟨hx, hd⟩, hy, hne, hv⟩ := hm
        refine ⟨e, hd, ?_⟩
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact absurd (hx.trans hy.symm) hne
        · exact Or.inl ⟨hx, by rw [← hy]; exact hv⟩
        · exact Or.inr ⟨hx, by rw [← hy]; exact hv⟩
        · exact absurd (hx.trans hy.symm) hne
      unfold ind
      rw [ite_eq_left hm]
      omega
    · unfold ind
      rw [ite_eq_right hm]
      exact Nat.zero_le _
  have hpt : ∀ x e, ind (Zrel G p x e) ≤
      (if x = G.a e then ind (D G p e ∧ Heavy G p (G.b e)) else 0) +
      (if x = G.b e then ind (D G p e ∧ Heavy G p (G.a e)) else 0) := by
    intro x e
    by_cases hz : Zrel G p x e
    · have hle : ind (Zrel G p x e) ≤ 1 := by
        unfold ind
        split_ifs; omega
      obtain ⟨hd, ⟨hx, hh⟩ | ⟨hx, hh⟩⟩ := hz
      · have h' : ind (D G p e ∧ Heavy G p (G.b e)) = 1 := by
          unfold ind; rw [ite_eq_left ⟨hd, hh⟩]
        rw [ite_eq_left hx, h']
        omega
      · have h' : ind (D G p e ∧ Heavy G p (G.a e)) = 1 := by
          unfold ind; rw [ite_eq_left ⟨hd, hh⟩]
        rw [ite_eq_left hx, h']
        omega
    · have : ind (Zrel G p x e) = 0 := by
        unfold ind; rw [ite_eq_right hz]
      omega
  have h2 : ∀ e, ∑ x, ind (Zrel G p x e) ≤
      ind (D G p e ∧ Heavy G p (G.a e)) + ind (D G p e ∧ Heavy G p (G.b e)) := by
    intro e
    calc ∑ x, ind (Zrel G p x e)
        ≤ ∑ x, ((if x = G.a e then ind (D G p e ∧ Heavy G p (G.b e)) else 0) +
            (if x = G.b e then ind (D G p e ∧ Heavy G p (G.a e)) else 0)) :=
          Finset.sum_le_sum (fun x _ => hpt x e)
      _ ≤ _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          omega
  have h3 : ∑ e, (ind (D G p e ∧ Heavy G p (G.a e)) + ind (D G p e ∧ Heavy G p (G.b e)))
      = ∑ x, if Heavy G p x then num (fun e => Inc G x e ∧ D G p e) else 0 :=
    sum_ends G (fun e => D G p e) (Heavy G p)
  have h4 : ∀ x, (if Heavy G p x then num (fun e => Inc G x e ∧ D G p e) else 0)
      ≤ 3 * ind (Heavy G p x) := by
    intro x
    by_cases hx : Heavy G p x
    · rw [ite_eq_left hx]
      have hx' : 2 ≤ degD G p x := hx
      have hb := db_sum sp hp loc x (by omega)
      have hd : num (fun e => Inc G x e ∧ D G p e) ≤ degD G p x :=
        num_mono (fun e h => h)
      have : ind (Heavy G p x) = 1 := by
        unfold ind; rw [ite_eq_left hx]
      omega
    · rw [ite_eq_right hx]
      exact Nat.zero_le _
  calc num (Mark G p) = ∑ x, ind (Mark G p x) := num_sum _
    _ ≤ ∑ x, num (fun e => Zrel G p x e) := Finset.sum_le_sum (fun x _ => h1 x)
    _ = ∑ x, ∑ e, ind (Zrel G p x e) := by
        apply Finset.sum_congr rfl
        intro x _
        exact num_sum _
    _ = ∑ e, ∑ x, ind (Zrel G p x e) := Finset.sum_comm
    _ ≤ ∑ e, (ind (D G p e ∧ Heavy G p (G.a e)) + ind (D G p e ∧ Heavy G p (G.b e))) :=
        Finset.sum_le_sum (fun e _ => h2 e)
    _ = ∑ x, if Heavy G p x then num (fun e => Inc G x e ∧ D G p e) else 0 := h3
    _ ≤ ∑ x, 3 * ind (Heavy G p x) := Finset.sum_le_sum (fun x _ => h4 x)
    _ = 3 * num (Heavy G p) := by
        rw [num_sum, Finset.mul_sum]

end TC

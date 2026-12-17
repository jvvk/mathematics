import Core
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
theorem num_mono {α : Type} [Fintype α] {P Q : α → Prop} (h : ∀ x, P x → Q x) : num P ≤ num Q := by
  unfold num
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact h x hx

theorem num_pos {α : Type} [Fintype α] {P : α → Prop} : 0 < num P ↔ ∃ x, P x := by
  unfold num
  rw [Finset.card_pos]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by simpa using hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by simpa using hx⟩

theorem num_one {α : Type} [Fintype α] {P : α → Prop} (h : num P ≤ 1) {x y} (hx : P x) (hy : P y) : x = y := by
  unfold num at h
  exact Finset.card_le_one.mp h x (by simpa using hx) y (by simpa using hy)

theorem num_sum {α : Type} [Fintype α] (P : α → Prop) : num P = ∑ x, ind (P x) := by
  unfold num ind
  exact Finset.card_filter _ _

theorem ind_add (P Q : Prop) (h : ¬ (P ∧ Q)) : ind (P ∨ Q) = ind P + ind Q := by
  unfold ind
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

variable [Fintype V] [Fintype E]

theorem sum_ends (G : Net V E C) (P : E → Prop) (T : V → Prop) :
 (∑ e, (ind (P e ∧ T (G.a e)) + ind (P e ∧ T (G.b e)))) =
 (∑ x, if T x then num (fun e => Inc G x e ∧ P e) else 0) := by
  have key : ∀ e, ∑ x, (if T x then ind (Inc G x e ∧ P e) else 0)
      = ind (P e ∧ T (G.a e)) + ind (P e ∧ T (G.b e)) := by
    intro e
    have this : ∀ x, (if T x then ind (Inc G x e ∧ P e) else 0)
        = (if x = G.a e then ind (P e ∧ T (G.a e)) else 0)
          + (if x = G.b e then ind (P e ∧ T (G.b e)) else 0) := by
      intro x
      unfold Inc ind
      by_cases h1 : x = G.a e
      · subst h1
        have h2 : G.a e ≠ G.b e := G.loop e
        by_cases hT : T (G.a e) <;> by_cases hP : P e <;> simp [hT, hP, h2]
      · by_cases h2 : x = G.b e
        · subst h2
          by_cases hT : T (G.b e) <;> by_cases hP : P e <;> simp [hT, hP, h1]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_add_distrib]
    simp
  have h2 : ∀ x, (if T x then num (fun e => Inc G x e ∧ P e) else 0)
      = ∑ e, (if T x then ind (Inc G x e ∧ P e) else 0) := by
    intro x
    by_cases hT : T x
    · simp [hT, num_sum]
    · simp [hT]
  rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun e _ => (key e).symm)

theorem double (G : Net V E C) (P : E → Prop) :
 (∑ x, num (fun e => Inc G x e ∧ P e)) = 2 * num P := by
  calc (∑ x, num (fun e => Inc G x e ∧ P e))
      = ∑ x, (if (fun _ => True) x then num (fun e => Inc G x e ∧ P e) else 0) :=
        Finset.sum_congr rfl (fun x _ => by simp)
    _ = ∑ e, (ind (P e ∧ True) + ind (P e ∧ True)) := by simpa using (sum_ends G P (fun _ => True)).symm
    _ = 2 * num P := by
        rw [num_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun e _ => by by_cases h : P e <;> simp [ind,h])

end TC

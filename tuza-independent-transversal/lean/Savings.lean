import Core
import Pay
import Reach
import Optimal
import Count
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
variable [Fintype E] [Fintype C]

theorem num_congr' {α : Type} [Fintype α] {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    num P = num Q := by
  rw [show P = Q from funext fun x => propext (h x)]

theorem num_or' {α : Type} [Fintype α] (P Q : α → Prop) (h : ∀ x, ¬ (P x ∧ Q x)) :
    num (fun x => P x ∨ Q x) = num P + num Q := by
  rw [num_sum (fun x => P x ∨ Q x), num_sum P, num_sum Q, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => ind_add _ _ (h x))

theorem local_save (hp : OK G p) (T : V → Bool) (x : V) :
    num (slot G p T x) + num (save G p T x) = num (fun e => Inc G x e ∧ On p e) := by
  have h1 : num (slot G p T x) = num (fun e => Inc G x e ∧ ∃ i, p e = some i ∧
      ¬ (T x = true ∧ R G p x i)) :=
    slots_num hp x (fun i => ¬ (T x = true ∧ R G p x i))
  have h3 : num (save G p T x) = num (fun e => Inc G x e ∧ ∃ i, p e = some i ∧
      (T x = true ∧ R G p x i)) := by
    apply num_congr'
    intro e
    unfold save A
    constructor
    · rintro ⟨hT, hI, i, hi, hr⟩
      exact ⟨hI, i, hi, hT, hr⟩
    · rintro ⟨hI, i, hi, hT, hr⟩
      exact ⟨hT, hI, i, hi, hr⟩
  have hdis : ∀ e, ¬ ((Inc G x e ∧ ∃ i, p e = some i ∧ ¬ (T x = true ∧ R G p x i)) ∧
      (Inc G x e ∧ ∃ i, p e = some i ∧ (T x = true ∧ R G p x i))) := by
    rintro e ⟨⟨_, i, hi, hn⟩, ⟨_, j, hj, hy⟩⟩
    have : i = j := Option.some.inj (hi.symm.trans hj)
    subst this
    exact hn hy
  rw [h1, h3]
  refine (num_or' _ _ hdis).symm.trans (num_congr' ?_)
  intro e
  constructor
  · rintro (⟨h, i, hi, _⟩ | ⟨h, i, hi, _⟩) <;> exact ⟨h, by simp [On, hi]⟩
  · rintro ⟨h, hn⟩
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hn
    by_cases hc : T x = true ∧ R G p x i
    · exact Or.inr ⟨h, i, hi, hc⟩
    · exact Or.inl ⟨h, i, hi, hc⟩

omit [Fintype C] in
theorem local_split (sp : Sparse G) (hp : Best G p) (T : V → Bool) (x : V) :
    num (save G p T x) = num (outstanding G p T x) + (if T x = true then degD G p x else 0) := by
  by_cases hT : T x = true
  · rw [ite_eq_left hT]
    unfold degD
    have hdis : ∀ e, ¬ (outstanding G p T x e ∧ Hit G p x e) := by
      rintro e ⟨⟨_, hd⟩, ⟨_, hd'⟩⟩
      exact hd hd'
    refine Eq.trans (num_congr' (Q := fun e => outstanding G p T x e ∨ Hit G p x e) ?_)
      (num_or' _ _ hdis)
    intro e
    constructor
    · intro h
      by_cases hd : D G p e
      · exact Or.inr ⟨h.2.1, hd⟩
      · exact Or.inl ⟨h, hd⟩
    · rintro (h | h)
      · exact h.1
      · exact ⟨hT, hit_a sp hp h⟩
  · rw [ite_eq_right hT, add_zero]
    exact num_congr' (fun e => ⟨fun h => absurd h.1 hT, fun h => h.1⟩)

variable [Fintype V]

omit [Fintype C] in
theorem out_sum (G : Net V E C) (p : Paint E C) (T : V → Bool) :
    (∑ x, num (outstanding G p T x)) =
    (∑ e, (ind (outstanding G p T (G.a e) e) + ind (outstanding G p T (G.b e) e))) := by
  have key : ∀ e x, ind (outstanding G p T x e) =
      (if x = G.a e then ind (outstanding G p T (G.a e) e) else 0) +
      (if x = G.b e then ind (outstanding G p T (G.b e) e) else 0) := by
    intro e x
    by_cases ha : x = G.a e
    · subst ha
      have := G.loop e
      simp [this]
    · by_cases hb : x = G.b e
      · subst hb
        simp [ha]
      · have h0 : ind (outstanding G p T x e) = 0 := by
          unfold ind
          rw [ite_eq_right]
          intro h
          have hi : Inc G x e := h.1.2.1
          rcases hi with h1 | h1
          · exact ha h1
          · exact hb h1
        simp [ha, hb, h0]
  calc (∑ x, num (outstanding G p T x)) = ∑ x, ∑ e, ind (outstanding G p T x e) :=
        Finset.sum_congr rfl fun x _ => by rw [num_sum]
    _ = ∑ e, ∑ x, ind (outstanding G p T x e) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_congr rfl (fun x _ => key e x), Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp

end TC

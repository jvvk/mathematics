import Orbit84
import Act84
open Classical Finset
noncomputable section
namespace Long
open Equiv Equiv.Perm
variable {n : ℕ}
theorem trans_sub {A B : Sub n} (h : A.card = B.card) : ∃ u : G n, act u A = B := by
  let e : {x // x ∈ A} ≃ {x // x ∈ B} := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hy
    exact Equiv.extendSubtype_mem e a ha
  · simp [h]

theorem trans_swap {A B : Sub n} (h : A.card = B.card) {a b x y : Fin n} (ha : a ∈ A) (hb : b ∉ A) (hx : x ∈ B) (hy : y ∉ B) :
    ∃ u : G n, act u A = B ∧ u a = x ∧ u b = y := by
  obtain ⟨u0, hu0⟩ := trans_sub h
  have ha' : u0 a ∈ B := by rw [← hu0]; exact (act_mem u0 A a).2 ha
  have hb' : u0 b ∉ B := by rw [← hu0]; rw [act_mem]; exact hb
  have sw : ∀ p q : Fin n, (p ∈ B ↔ q ∈ B) → Stable B (Equiv.swap p q) := by
    intro p q hpq
    rw [stable_iff]
    intro z
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2 <;> subst_vars <;> tauto
  have s1 : Stable B (Equiv.swap (u0 a) x) := sw _ _ (by tauto)
  have s2 : Stable B (Equiv.swap (u0 b) y) := sw _ _ (by tauto)
  have s : Stable B (Equiv.swap (u0 b) y * Equiv.swap (u0 a) x) := (stab_mul s2).2 s1
  have n1 : x ≠ u0 b := fun e => hb' (e ▸ hx)
  have n2 : x ≠ y := fun e => hy (e ▸ hx)
  have n3 : u0 b ≠ u0 a := fun e => hb' (e ▸ ha')
  refine ⟨(Equiv.swap (u0 b) y * Equiv.swap (u0 a) x) * u0, ?_, ?_, ?_⟩
  · rw [act_mul, hu0]; exact s
  · simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne n1 n2]
  · have : Equiv.swap (u0 a) x (u0 b) = u0 b :=
      Equiv.swap_apply_of_ne_of_ne n3 (fun e => hb' (e ▸ hx))
    simp [this]

theorem trans_adj {A B C D : Sub n} (h : A.card = C.card) (h1 : (A \ B).card = 1) (h2 : (B \ A).card = 1) (h3 : (C \ D).card = 1) (h4 : (D \ C).card = 1) :
    ∃ u : G n, act u A = C ∧ act u B = D := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h2
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h3
  obtain ⟨d, hd⟩ := Finset.card_eq_one.1 h4
  have haA : a ∈ A := (Finset.mem_sdiff.1 (by rw [ha]; simp : a ∈ A \ B)).1
  have hbA : b ∉ A := (Finset.mem_sdiff.1 (by rw [hb]; simp : b ∈ B \ A)).2
  have hcC : c ∈ C := (Finset.mem_sdiff.1 (by rw [hc]; simp : c ∈ C \ D)).1
  have hdC : d ∉ C := (Finset.mem_sdiff.1 (by rw [hd]; simp : d ∈ D \ C)).2
  have hdD : d ∈ D := (Finset.mem_sdiff.1 (by rw [hd]; simp : d ∈ D \ C)).1
  obtain ⟨u, hu, hua, hub⟩ := trans_swap h haA hbA hcC hdC
  exact ⟨u, hu, by
    ext y
    obtain ⟨z, rfl⟩ := u.surjective y
    rw [act_mem]
    have f1 : z ∈ A ∧ z ∉ B ↔ z = a := by simpa using Finset.ext_iff.1 ha z
    have f2 : z ∈ B ∧ z ∉ A ↔ z = b := by simpa using Finset.ext_iff.1 hb z
    have f3 : u z ∈ C ∧ u z ∉ D ↔ u z = c := by simpa using Finset.ext_iff.1 hc (u z)
    have f4 : u z ∈ D ∧ u z ∉ C ↔ u z = d := by simpa using Finset.ext_iff.1 hd (u z)
    have f5 : u z ∈ C ↔ z ∈ A := by rw [← hu, act_mem]
    have f6 : u z = c ↔ z = a := by rw [← hua]; exact u.injective.eq_iff
    have f7 : u z = d ↔ z = b := by rw [← hub]; exact u.injective.eq_iff
    tauto⟩

end Long

import Mathlib

/-! # Two-colouring lemma for pairs of edges

A clause is a pair of edges `{x,y}`, `{z,w}`; it is satisfied by a two-colouring in which one of
its edges is bichromatic. If every vertex lies in at most two clauses, and the vertices of a
clause whose two edges coincide lie in no other clause, then all clauses can be satisfied. -/

namespace WeakOdd

structure Clause (V : Type*) where
  x : V
  y : V
  z : V
  w : V

namespace Clause
variable {V : Type*}

def Mem (v : V) (C : Clause V) : Prop := v = C.x ∨ v = C.y ∨ v = C.z ∨ v = C.w
def Sat (c : V → Bool) (C : Clause V) : Prop := c C.x ≠ c C.y ∨ c C.z ≠ c C.w
def Proper (C : Clause V) : Prop := C.x ≠ C.y ∧ C.z ≠ C.w
/-- The two edges coincide. -/
def Degen (C : Clause V) : Prop := (C.x = C.z ∧ C.y = C.w) ∨ (C.x = C.w ∧ C.y = C.z)

/-- Any vertex of a proper clause can be recoloured to satisfy it. -/
lemma recolour [DecidableEq V] {C : Clause V} (hC : C.Proper) {v : V} (hv : C.Mem v)
    (c : V → Bool) : ∃ b, C.Sat (Function.update c v b) := by
  obtain ⟨h1, h2⟩ := hC
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨!c C.y, Or.inl (by simp [Function.update_of_ne h1.symm])⟩
  · exact ⟨!c C.x, Or.inl (by simp [Function.update_of_ne h1])⟩
  · exact ⟨!c C.w, Or.inr (by simp [Function.update_of_ne h2.symm])⟩
  · exact ⟨!c C.z, Or.inr (by simp [Function.update_of_ne h2])⟩

/-- The residual edge of a clause at a vertex `v`: it avoids `v`, and if it is bichromatic the
clause holds whatever the colour of `v`. -/
lemma residual [DecidableEq V] {C : Clause V} (hC : C.Proper) (hD : ¬ C.Degen) (v : V) :
    ∃ p q, p ≠ q ∧ C.Mem p ∧ C.Mem q ∧ p ≠ v ∧ q ≠ v ∧
      ∀ c : V → Bool, c p ≠ c q → C.Sat c := by
  obtain ⟨h1, h2⟩ := hC
  by_cases ha : v = C.x ∨ v = C.y
  · by_cases hb : v = C.z ∨ v = C.w
    · unfold Degen at hD
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · refine ⟨C.y, C.w, by grind, by simp [Mem], by simp [Mem], by grind, by grind, ?_⟩
        intro c hc; unfold Sat; rw [← ha, ← hb]; grind
      · refine ⟨C.y, C.z, by grind, by simp [Mem], by simp [Mem], by grind, by grind, ?_⟩
        intro c hc; unfold Sat; rw [← ha, ← hb]; grind
      · refine ⟨C.x, C.w, by grind, by simp [Mem], by simp [Mem], by grind, by grind, ?_⟩
        intro c hc; unfold Sat; rw [← ha, ← hb]; grind
      · refine ⟨C.x, C.z, by grind, by simp [Mem], by simp [Mem], by grind, by grind, ?_⟩
        intro c hc; unfold Sat; rw [← ha, ← hb]; grind
    · exact ⟨C.z, C.w, h2, by simp [Mem], by simp [Mem], by grind, by grind, fun c h ↦ Or.inr h⟩
  · exact ⟨C.x, C.y, h1, by simp [Mem], by simp [Mem], by grind, by grind, fun c h ↦ Or.inl h⟩

lemma sat_congr {C : Clause V} {c c' : V → Bool} (h : ∀ v, C.Mem v → c v = c' v)
    (hs : C.Sat c) : C.Sat c' := by
  unfold Sat at *
  rwa [← h C.x (by simp [Mem]), ← h C.y (by simp [Mem]), ← h C.z (by simp [Mem]),
    ← h C.w (by simp [Mem])]

end Clause

open Clause

/-- Clauses at `v`. -/
noncomputable def occ {V : Type*} (L : List (Clause V)) (v : V) : ℕ := by
  classical exact L.countP (fun C ↦ C.Mem v)

theorem exists_colouring {V : Type*} (n : ℕ) : ∀ L : List (Clause V), L.length = n →
    (∀ C ∈ L, C.Proper) → (∀ v, occ L v ≤ 2) →
    (∀ C ∈ L, C.Degen → ∀ v, C.Mem v → occ L v ≤ 1) →
    ∃ c : V → Bool, ∀ C ∈ L, C.Sat c := by
  classical
  induction n with
  | zero => intro L hL; simp [List.length_eq_zero_iff.mp hL]
  | succ n ih =>
    intro L hL hP h2 hD
    obtain ⟨C, L', rfl⟩ := List.exists_cons_of_length_eq_add_one hL
    have hocc : ∀ v, occ (C :: L') v = occ L' v + if C.Mem v then 1 else 0 := by
      intro v; simp [occ, List.countP_cons]
    by_cases hpriv : occ L' C.x = 0
    · obtain ⟨c, hc⟩ := ih L' (by simpa using hL) (fun D hD ↦ hP D (by simp [hD]))
        (fun v ↦ by have := h2 v; rw [hocc] at this; omega)
        (fun D hDL hDd v hv ↦ by
          have := hD D (by simp [hDL]) hDd v hv; rw [hocc] at this; omega)
      obtain ⟨b, hb⟩ := recolour (hP C (by simp)) (v := C.x) (by simp [Mem]) c
      refine ⟨Function.update c C.x b, fun D hDL ↦ ?_⟩
      rcases List.mem_cons.mp hDL with rfl | hDL
      · exact hb
      · refine sat_congr (fun v hv ↦ ?_) (hc D hDL)
        have : v ≠ C.x := by
          rintro rfl
          have := List.countP_eq_zero.mp hpriv D hDL
          simp [hv] at this
        rw [Function.update_of_ne this]
    · obtain ⟨D, hDL, hDx⟩ : ∃ D ∈ L', D.Mem C.x := by
        by_contra hcon
        exact hpriv (List.countP_eq_zero.mpr fun D hD ↦ by simpa using fun h ↦ hcon ⟨D, hD, h⟩)
      obtain ⟨L'', hperm⟩ : ∃ L'', L'.Perm (D :: L'') := ⟨_, List.perm_cons_erase hDL⟩
      have hocc' : ∀ v, occ L' v = occ L'' v + if D.Mem v then 1 else 0 := by
        intro v; simp only [occ, hperm.countP_eq, List.countP_cons, decide_eq_true_eq]
      have hCx : C.Mem C.x := by simp [Mem]
      have hx2 := h2 C.x
      rw [hocc, hocc', ite_eq_left hCx, ite_eq_left hDx] at hx2
      have hCn : ¬ C.Degen := fun h ↦ by
        have := hD C (by simp) h C.x hCx
        rw [hocc, hocc', ite_eq_left hCx, ite_eq_left hDx] at this; omega
      have hDn : ¬ D.Degen := fun h ↦ by
        have := hD D (by simp [hDL]) h C.x hDx
        rw [hocc, hocc', ite_eq_left hCx, ite_eq_left hDx] at this; omega
      obtain ⟨p, q, hpq, hp, hq, hpx, hqx, hC⟩ := residual (hP C (by simp)) hCn C.x
      obtain ⟨p', q', hpq', hp', hq', hpx', hqx', hD'⟩ :=
        residual (hP D (by simp [hDL])) hDn C.x
      let E : Clause V := ⟨p, q, p', q'⟩
      have hE : ∀ v, E.Mem v → C.Mem v ∨ D.Mem v := by
        rintro v (rfl | rfl | rfl | rfl) <;> simp [*]
      have hoE : ∀ v, occ (E :: L'') v = occ L'' v + if E.Mem v then 1 else 0 := by
        intro v; simp [occ, List.countP_cons]
      have hlen : (E :: L'').length = n := by
        have := hperm.length_eq; simp at this hL ⊢; omega
      obtain ⟨c, hc⟩ := ih (E :: L'') hlen
        (by
          intro F hF
          rcases List.mem_cons.mp hF with rfl | hF
          · exact ⟨hpq, hpq'⟩
          · exact hP F (by simp [hperm.mem_iff, hF]))
        (by
          intro v
          have := h2 v
          rw [hocc, hocc'] at this; rw [hoE]
          by_cases h : E.Mem v
          · rcases hE v h with h' | h' <;> simp only [h, h', ite_true] at this ⊢ <;>
              split_ifs at this <;> omega
          · simp only [h, ite_false]; omega)
        (by
          intro F hF hFd v hv
          rcases List.mem_cons.mp hF with rfl | hF
          · have hb : C.Mem v ∧ D.Mem v := by
              rcases hFd with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> simp only [E] at h1 h3 <;>
                rcases hv with rfl | rfl | rfl | rfl <;> grind
            have := h2 v
            rw [hocc, hocc', ite_eq_left hb.1, ite_eq_left hb.2] at this
            rw [hoE]; split_ifs <;> omega
          · have := hD F (by simp [hperm.mem_iff, hF]) hFd v hv
            rw [hocc, hocc'] at this; rw [hoE]
            by_cases h : E.Mem v
            · rcases hE v h with h' | h' <;> simp only [h, h', ite_true] at this ⊢ <;>
                split_ifs at this <;> omega
            · simp only [h, ite_false]; omega)
      have hL'' : ∀ F ∈ L'', ∀ v, F.Mem v → v ≠ C.x := by
        rintro F hF v hv rfl
        have h0 : occ L'' C.x = 0 := by omega
        have := List.countP_eq_zero.mp h0 F hF
        simp [hv] at this
      have key : ∃ b, C.Sat (Function.update c C.x b) ∧ D.Sat (Function.update c C.x b) := by
        rcases hc E (by simp) with h | h
        · obtain ⟨b, hb⟩ := recolour (hP D (by simp [hDL])) hDx c
          exact ⟨b, hC _ (by simpa [Function.update_of_ne, hpx, hqx, E] using h), hb⟩
        · obtain ⟨b, hb⟩ := recolour (hP C (by simp)) hCx c
          exact ⟨b, hb, hD' _ (by simpa [Function.update_of_ne, hpx', hqx', E] using h)⟩
      obtain ⟨b, hb1, hb2⟩ := key
      refine ⟨Function.update c C.x b, fun F hF ↦ ?_⟩
      rcases List.mem_cons.mp hF with rfl | hF
      · exact hb1
      · rcases List.mem_cons.mp (hperm.mem_iff.mp hF) with rfl | hF
        · exact hb2
        · exact sat_congr (fun v hv ↦ by rw [Function.update_of_ne (hL'' F hF v hv)])
            (hc F (by simp [hF]))

end WeakOdd

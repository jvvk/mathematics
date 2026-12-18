import Mathlib
import LeanProofs.InvolutionGrothendieck.IGTop

set_option maxHeartbeats 8000000

open IGF

namespace IG

theorem arc_ev_form {n N c j k : ℕ} {y z : Inv} (h : WForm n N c y)
    (hz : ∀ i, 1 ≤ i → i ≤ N → i ≠ j → i ≠ n + 1 → i ≠ k → ev z i = ev y i)
    (hzj : ev z j = n + 1) (hzn : ev z (n + 1) = j) (hzk : ev z k = k) :
    ∀ i, 1 ≤ i → i ≤ N → ev z i =
      if i = j then n + 1 else if i = n + 1 then j else if i = k then k else
        (if i ≤ n then (if i ≤ c ∨ n - c < i then n + 1 - i else i) else i) := by
  intro i h1 h2
  by_cases a : i = j
  · rw [if_pos a, a]; exact hzj
  by_cases b : i = n + 1
  · rw [if_neg a, if_pos b, b]; exact hzn
  by_cases e : i = k
  · rw [if_neg a, if_neg b, if_pos e, e]; exact hzk
  rw [if_neg a, if_neg b, if_neg e, hz i h1 h2 a b e]
  exact h.2.2.2 i h1 h2

theorem arc_dominant {n N c j k : ℕ} {y z : Inv} (h : WForm n N c y)
    (hj1 : 1 ≤ j) (hjc : j ≤ c) (hk : k = n + 1 - j)
    (hz : ∀ i, 1 ≤ i → i ≤ N → i ≠ j → i ≠ n + 1 → i ≠ k → ev z i = ev y i)
    (hzj : ev z j = n + 1) (hzn : ev z (n + 1) = j) (hzk : ev z k = k) :
    Dominant N z := by
  have ezf := arc_ev_form h hz hzj hzn hzk
  have hn := h.2.1
  have h2c := h.2.2.1
  intro a b e ha hab hbe heN hh
  obtain ⟨h1, h2⟩ := hh
  have ea := ezf a ha (by omega)
  have eb := ezf b (by omega) (by omega)
  have ee := ezf e (by omega) heN
  clear ezf hz h
  split_ifs at ea eb ee <;> omega

theorem arc_not_mem {n N c j k : ℕ} {y : Inv} (h : WForm n N c y)
    (hj1 : 1 ≤ j) (hjc : j ≤ c) (hk : k = n + 1 - j) :
    (k, j) ∉ invDiag N y := by
  rw [h.mem_invDiag]
  have h2c := h.2.2.1
  omega

theorem arc_invDiag {n N c j k : ℕ} {y z : Inv} (h : WForm n N c y)
    (hj1 : 1 ≤ j) (hjc : j ≤ c) (hk : k = n + 1 - j)
    (hz : ∀ i, 1 ≤ i → i ≤ N → i ≠ j → i ≠ n + 1 → i ≠ k → ev z i = ev y i)
    (hzj : ev z j = n + 1) (hzn : ev z (n + 1) = j) (hzk : ev z k = k) :
    invDiag N z = insert (k, j) (invDiag N y) := by
  have ezf := arc_ev_form h hz hzj hzn hzk
  have hn := h.2.1
  have h2c := h.2.2.1
  ext ⟨p, q⟩
  rw [Finset.mem_insert, h.mem_invDiag]
  simp only [invDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨h1, h3⟩, h4, h5⟩, h6, h7, h8⟩
    have e1 := ezf p h1 h3
    have e2 := ezf q h4 h5
    clear ezf hz h
    split_ifs at e1 e2 <;> omega
  · intro hh
    have hb : 1 ≤ p ∧ p ≤ N ∧ 1 ≤ q ∧ q ≤ N := by omega
    obtain ⟨b1, b2, b3, b4⟩ := hb
    have e1 := ezf p b1 b2
    have e2 := ezf q b3 b4
    clear ezf hz h
    split_ifs at e1 e2 <;>
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

#print axioms arc_dominant
#print axioms arc_not_mem
#print axioms arc_invDiag

end IG

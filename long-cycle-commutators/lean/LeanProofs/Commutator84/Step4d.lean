import LeanProofs.Commutator84.Step4c

/-!
# Section 4, Step 4 (second half): the exchange, class `K` and class `L`

* `exchange`: in the case with both a `P`-point `p` and a `Q`-point `q`, exchange the `B`-indicators of `p` and `q`
  (`B ↦ (swap p q) B`). The sizes of `A` and `B`, the weight and the word count on the other points do not change, and
  the factor `(-1)^{B_p + A_q}` becomes `(-1)^{A_q + B_q}`, the factor of `q` as an extra `R`-point; `p` becomes an
  extra `S`-point (factor `1`).
* `cancel`: with the extra `S`- and `R`-points, class `K` cancels (`T_split`, `TV_split`) and class `L` leaves the
  extra points `z` with both marks, four colours each (`colour_sum`):
  the four cases add up to `4 ∑_{z ∈ A ∩ B} T(U - z)`.
-/

namespace Commutator84.Step4

open Finset Commutator84

variable {n : ℕ}

lemma T_congr {f g : Fin n → ℤ} {X : Finset (Fin n)} (h : ∀ y ∈ X, f y = g y) : T f X = T g X := by
  unfold T
  refine Finset.sum_congr rfl fun Y hY => ?_
  rw [Finset.prod_congr rfl fun y hy => h y (mem_powerset.1 hY hy)]

/-- **Class `K` and class `L`.** For fixed `A`, `B` (and `n ≥ 1`), after the exchange the four cases add up to
`4 ∑_{z ∈ A ∩ B} T(U - z)`. -/
theorem cancel (hn : 0 < n) (A B : Finset (Fin n)) :
    T (fR A B) univ - ∑ p, ms (decide (p ∈ B)) * T (fR A B) (univ.erase p)
        - ∑ q, ms (decide (q ∈ A)) * T (fR A B) (univ.erase q)
        + ∑ p, ∑ q ∈ univ.erase p, fR A B q * T (fR A B) ((univ.erase p).erase q) =
      4 * ∑ z ∈ A ∩ B, T (fR A B) (univ.erase z) := by
  set f := fR A B
  have hswap : ∑ p, ∑ q ∈ univ.erase p, f q * T f ((univ.erase p).erase q) =
      ∑ q, f q * ∑ p ∈ univ.erase q, T f ((univ.erase q).erase p) := by
    rw [Finset.sum_comm' (t' := univ) (s' := fun q => univ.erase q)]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [erase_right_comm]
    · intro p q; simp [and_comm, eq_comm]
  have hTq : ∀ q, ∑ p ∈ univ.erase q, T f ((univ.erase q).erase p) = T f (univ.erase q) - TV f (univ.erase q) :=
    fun q => by rw [T_split f (univ.erase q)]; ring
  have hU : (univ : Finset (Fin n)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩
  rw [hswap]
  simp only [hTq]
  rw [T_split f univ, TV_split f hU]
  have hL : ∀ z, (1 + f z - ms (decide (z ∈ B)) - ms (decide (z ∈ A))) = if z ∈ A ∩ B then 4 else 0 := by
    intro z
    have := colour_sum (decide (z ∈ A)) (decide (z ∈ B))
    simp only [f, fR, mem_inter] at this ⊢
    rw [show (decide (z ∈ A) && decide (z ∈ B)) = decide (z ∈ A ∧ z ∈ B) by simp] at this
    simp only [decide_eq_true_eq] at this
    exact this
  have key : ∑ z, (1 + f z - ms (decide (z ∈ B)) - ms (decide (z ∈ A))) * T f (univ.erase z) =
      4 * ∑ z ∈ A ∩ B, T f (univ.erase z) := by
    simp only [hL, ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.mul_sum]
    congr 1; ext z; simp
  rw [← key]
  simp only [add_mul, sub_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub]
  ring

/-- The exchange of the `B`-indicators of `p` and `q`. -/
def exch (p q : Fin n) : Finset (Fin n) ≃ Finset (Fin n) where
  toFun B := B.map (Equiv.swap p q).toEmbedding
  invFun B := B.map (Equiv.swap p q).toEmbedding
  left_inv B := by ext y; simp [mem_map_equiv]
  right_inv B := by ext y; simp [mem_map_equiv]

lemma mem_exch {p q y : Fin n} {B : Finset (Fin n)} : y ∈ exch p q B ↔ Equiv.swap p q y ∈ B := by
  simp only [exch, Equiv.coe_fn_mk, mem_map_equiv, Equiv.symm_swap]

/-- **The exchange.** For fixed `A`, `p`, `q`, summing over `B`: `(-1)^{B_p}` becomes `(-1)^{B_q}`. -/
theorem exchange (A : Finset (Fin n)) (p q : Fin n) (w : ℕ → ℤ) :
    ∑ B : Finset (Fin n), w B.card * (ms (decide (p ∈ B)) * ms (decide (q ∈ A)) *
        T (fR A B) ((univ.erase p).erase q)) =
      ∑ B : Finset (Fin n), w B.card * (fR A B q * T (fR A B) ((univ.erase p).erase q)) := by
  refine Fintype.sum_equiv (exch p q) _ _ fun B => ?_
  have hcard : (exch p q B).card = B.card := card_map _
  have hT : T (fR A (exch p q B)) ((univ.erase p).erase q) = T (fR A B) ((univ.erase p).erase q) := by
    refine T_congr fun y hy => ?_
    have hyp : y ≠ p := ne_of_mem_erase (mem_of_mem_erase hy)
    have hyq : y ≠ q := ne_of_mem_erase hy
    simp only [fR, mem_exch, Equiv.swap_apply_of_ne_of_ne hyp hyq]
  have hq : (q ∈ exch p q B) ↔ (p ∈ B) := by rw [mem_exch, Equiv.swap_apply_right]
  rw [hcard, hT]
  simp only [fR, hq]
  ring

end Commutator84.Step4

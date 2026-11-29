import LeanProofs.Prism.Winding

/-!
# Stanley EC1 supplement 4.7(b): acyclic orientations of the prism

* `acyclic_iff` (**Lemma 1**): an orientation is acyclic iff it is square-free and has no forward and no backward
  winding cycle. A directed square or a winding route is a directed cycle; conversely a directed closed walk in a
  square-free orientation winds (`fwd_or_bwd_of_cycle`).
* `card_acyclic`: **`α(L_n) = 7^n - 2·4^n - 2^(n+1) + 5`**, by inclusion-exclusion from
  `#SF = 7^n + 1`, `W_F = W_B = 2^n + 4^n` and `W_FB = 4`.
-/

namespace Prism

open Relation Finset

variable {n : ℕ} {hn : 0 < n} {r : Fin n → Bool} {g : Fin n → Bool × Bool}

lemma parc_rev (x y : Fin n × Bool) : parc hn (revR r) (revG g) x y ↔ parc hn r g y x := by
  unfold parc revR revG
  simp only [lev_rev, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · left; refine ⟨h1.symm, ?_⟩; rw [← h1]; tauto
    · right; right; exact ⟨h1, h2.symm, h3⟩
    · right; left; exact ⟨h1, h2.symm, h3⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · left; refine ⟨h1.symm, ?_⟩; rw [h1] at h2; tauto
    · right; right; exact ⟨h1, h2.symm, h3⟩
    · right; left; exact ⟨h1, h2.symm, h3⟩

/-- A directed square is a directed cycle. -/
lemma cycle_of_square {i : Fin n} (h : dirSquare hn r g i) : ∃ v, TransGen (parc hn r g) v v := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨(i, true), ?_⟩
    have a1 : parc hn r g (i, true) (i, false) := Or.inl ⟨rfl, Or.inl ⟨h1, rfl, rfl⟩⟩
    have a2 : parc hn r g (i, false) (nxt hn i, false) := Or.inr (Or.inl ⟨rfl, rfl, h2⟩)
    have a3 : parc hn r g (nxt hn i, false) (nxt hn i, true) := Or.inl ⟨rfl, Or.inr ⟨h3, rfl, rfl⟩⟩
    have a4 : parc hn r g (nxt hn i, true) (i, true) := Or.inr (Or.inr ⟨rfl, rfl, h4⟩)
    exact ((((TransGen.single a1).tail a2).tail a3).tail a4)
  · refine ⟨(i, false), ?_⟩
    have a1 : parc hn r g (i, false) (i, true) := Or.inl ⟨rfl, Or.inr ⟨h1, rfl, rfl⟩⟩
    have a2 : parc hn r g (i, true) (nxt hn i, true) := Or.inr (Or.inl ⟨rfl, rfl, h2⟩)
    have a3 : parc hn r g (nxt hn i, true) (nxt hn i, false) := Or.inl ⟨rfl, Or.inl ⟨h3, rfl, rfl⟩⟩
    have a4 : parc hn r g (nxt hn i, false) (i, false) := Or.inr (Or.inr ⟨rfl, rfl, h4⟩)
    exact ((((TransGen.single a1).tail a2).tail a3).tail a4)

/-- A forward winding route is a directed cycle. -/
lemma cycle_of_fwd (h : fwd hn r g) : ∃ v, TransGen (parc hn r g) v v := by
  obtain ⟨ρ, hρ⟩ := h
  have step : ∀ i, TransGen (parc hn r g) (i, ρ i) (nxt hn i, ρ (nxt hn i)) := by
    intro i
    have hlev : lev (g i) (ρ i) = true := by
      cases e : ρ i
      · exact (hρ i).1 e
      · exact (hρ i).2.1 e
    have a1 : parc hn r g (i, ρ i) (nxt hn i, ρ i) := Or.inr (Or.inl ⟨rfl, rfl, hlev⟩)
    by_cases e : ρ (nxt hn i) = ρ i
    · rw [e]; exact TransGen.single a1
    · refine (TransGen.single a1).tail (Or.inl ⟨rfl, ?_⟩)
      simp only
      cases e1 : ρ i <;> cases e2 : ρ (nxt hn i) <;> rw [e1, e2] at e
      · exact absurd rfl e
      · right; exact ⟨(hρ i).2.2.1 e1 e2, rfl, rfl⟩
      · left; exact ⟨(hρ i).2.2.2 e1 e2, rfl, rfl⟩
      · exact absurd rfl e
  have iter : ∀ k (i : Fin n), TransGen (parc hn r g) (i, ρ i)
      ((nxt hn)^[k + 1] i, ρ ((nxt hn)^[k + 1] i)) := by
    intro k i
    induction k with
    | zero => exact step i
    | succ k ih =>
      rw [Function.iterate_succ_apply' (nxt hn) (k + 1)]
      exact ih.trans (step _)
  refine ⟨(⟨0, hn⟩, ρ ⟨0, hn⟩), ?_⟩
  have := iter (n - 1) ⟨0, hn⟩
  rw [show n - 1 + 1 = n by omega, iterate_nxt_n] at this
  exact this

/-- A backward winding route is a directed cycle. -/
lemma cycle_of_bwd (h : bwd hn r g) : ∃ v, TransGen (parc hn r g) v v := by
  obtain ⟨v, hv⟩ := cycle_of_fwd h
  have : parc hn (revR r) (revG g) = Function.swap (parc hn r g) := by
    funext a b; exact propext (parc_rev a b)
  rw [this, transGen_swap] at hv
  exact ⟨v, hv⟩

/-- **Lemma 1.** An orientation of the prism is acyclic iff it is square-free and has no winding cycle. -/
theorem acyclic_iff : Acyclic hn r g ↔ (∀ i, ¬ dirSquare hn r g i) ∧ ¬ fwd hn r g ∧ ¬ bwd hn r g := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun hf => ?_, fun hb => ?_⟩
    · obtain ⟨v, hv⟩ := cycle_of_square hi; exact h v hv
    · obtain ⟨v, hv⟩ := cycle_of_fwd hf; exact h v hv
    · obtain ⟨v, hv⟩ := cycle_of_bwd hb; exact h v hv
  · rintro ⟨hsf, hf, hb⟩ v hv
    rcases fwd_or_bwd_of_cycle hsf hv with h | h
    · exact hf h
    · exact hb h

open Classical in
/-- **The number of acyclic orientations of the prism `C_n × K_2`.** -/
theorem card_acyclic (hn : 0 < n) :
    ((univ.filter fun p : (Fin n → Bool) × (Fin n → Bool × Bool) => Acyclic hn p.1 p.2).card : ℤ) =
      7 ^ n - 2 * 4 ^ n - 2 ^ (n + 1) + 5 := by
  set SF := squareFree hn
  set A := SF.filter fun p => fwd hn p.1 p.2
  set B := SF.filter fun p => bwd hn p.1 p.2
  have hacyc : (univ.filter fun p : (Fin n → Bool) × (Fin n → Bool × Bool) => Acyclic hn p.1 p.2) =
      SF.filter fun p => ¬ (fwd hn p.1 p.2 ∨ bwd hn p.1 p.2) := by
    ext p
    simp only [SF, squareFree, Finset.mem_filter, Finset.mem_univ, true_and, acyclic_iff, not_or]
  have hsplit := Finset.card_filter_add_card_filter_not (s := SF) (fun p => fwd hn p.1 p.2 ∨ bwd hn p.1 p.2)
  have hunion : SF.filter (fun p => fwd hn p.1 p.2 ∨ bwd hn p.1 p.2) = A ∪ B := Finset.filter_or _ _ _
  have hinter : A ∩ B = SF.filter fun p => fwd hn p.1 p.2 ∧ bwd hn p.1 p.2 := (Finset.filter_and _ _ _).symm
  have hie := Finset.card_union_add_card_inter A B
  have hA : A.card = 2 ^ n + 4 ^ n := by
    simp only [A, SF]; convert card_Wf_closed hn using 2
  have hB : B.card = A.card := by
    simp only [A, B, SF]; convert card_Wb hn using 2
  have hAB : (A ∩ B).card = 4 := by
    rw [hinter]; simp only [SF]; convert card_Wfb hn using 2
  have hSF : SF.card = 7 ^ n + 1 := card_squareFree hn
  rw [hacyc]
  rw [hunion] at hsplit
  have : ((SF.filter fun p => ¬ (fwd hn p.1 p.2 ∨ bwd hn p.1 p.2)).card : ℤ) =
      (SF.card : ℤ) - (A.card + B.card - (A ∩ B).card) := by
    have h1 : ((A ∪ B).card : ℤ) + (A ∩ B).card = A.card + B.card := by exact_mod_cast hie
    have h2 : ((SF.filter fun p => ¬ (fwd hn p.1 p.2 ∨ bwd hn p.1 p.2)).card : ℤ) + (A ∪ B).card = SF.card := by
      rw [add_comm]; exact_mod_cast hsplit
    linarith
  rw [this, hB, hA, hAB, hSF]
  push_cast
  ring

end Prism

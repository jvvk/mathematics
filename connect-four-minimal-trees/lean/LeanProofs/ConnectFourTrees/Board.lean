import LeanProofs.ConnectFourTrees.Quick
import LeanProofs.ConnectFourTrees.Defence

/-!
# Boards: connected sets of vertices of a tree

Facts about a connected board `U` of a tree used by the lemmas on marked positions: no
triangles, the neighbour towards a vertex of the board lies in the board, a part of the board
closed under neighbours in the board is all of it, and the targets of a sub-board.
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma no_triangle (hG : G.IsTree) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hca : G.Adj c a) : False := by
  have h1 : c ∈ side G a b := (side_adj hbc (by
    intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab.ne h1.symm
    · exact hca.ne h2)).1 (self_mem_side a b)
  have h2 : a ∈ side G a b := (side_adj hca (by
    intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hca.ne h1
    · exact hbc.ne h1.symm)).1 h1
  exact not_mem_side hG.isAcyclic hab h2

lemma no_square (hG : G.IsTree) {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have h1 : c ∈ side G a b := (side_adj hbc (by
    intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab.ne h1.symm
    · exact hac h2.symm)).1 (self_mem_side a b)
  have h2 : d ∈ side G a b := (side_adj hcd (by
    intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hac h1.symm
    · exact hbc.ne h1.symm)).1 h1
  have h3 : a ∈ side G a b := (side_adj hda (by
    intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hda.ne h1
    · exact hbd h1.symm)).1 h2
  exact not_mem_side hG.isAcyclic hab h3

lemma res_res {H : Finset (Finset V)} {U P : Finset V} (hP : P ⊆ U) :
    res (res H U) P = res H P := by
  ext t; simp only [mem_res]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hP⟩, h.2⟩⟩

/-- In a connected board, the neighbour of `s` towards `v` is in the board. -/
lemma Conn.toward_mem {U : Finset V} (hU : Conn G U) (hG : G.IsTree) {s v p : V} (hs : s ∈ U)
    (hv : v ∈ U) (hsp : G.Adj s p) (hvp : v ∈ side G s p) : p ∈ U :=
  (hU s p hsp ⟨v, hv, hvp⟩ ⟨s, hs, self_mem_side p s⟩).2

/-- A nonempty part of a connected board closed under neighbours in the board is the board. -/
lemma Conn.closed {U S : Finset V} (hU : Conn G U) (hG : G.IsTree) {s0 : V} (hs0 : s0 ∈ S)
    (hSU : S ⊆ U) (hcl : ∀ s ∈ S, ∀ v ∈ U, G.Adj s v → v ∈ S) : U ⊆ S := by
  intro v hv
  by_contra hvS
  have key : ∀ n, ∀ s p, s ∈ S → G.Adj s p → v ∈ side G s p → (side G s p).card = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro s p hs hsp hvp hn
    have hpU := hU.toward_mem hG (hSU hs) hv hsp hvp
    have hpS := hcl s hs p hpU hsp
    have hpv : v ≠ p := fun e => hvS (e ▸ hpS)
    obtain ⟨q, hpq, hvq⟩ := exists_toward hG hpv
    have hqs : q ≠ s := by
      rintro rfl
      exact disjoint_left.1 (side_disjoint hG.isAcyclic hsp) hvp hvq
    have hsub := side_nest hG.isAcyclic hsp hpq hqs
    have hlt : (side G p q).card < (side G s p).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hsub]
      exact ⟨p, self_mem_side s p, not_mem_side hG.isAcyclic hpq⟩
    exact ih _ (hn ▸ hlt) p q hpS hpq hvq rfl
  have hne : v ≠ s0 := fun e => hvS (e ▸ hs0)
  obtain ⟨p, hsp, hvp⟩ := exists_toward hG hne
  exact key _ s0 p hs0 hsp hvp rfl

/-- A target given by a path inside the board. -/
lemma P4_mem {a b c d : V} (hG : G.IsTree) (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (hac : a ≠ c) (hbd : b ≠ d) : ({a, b, c, d} : Finset V) ∈ P4 G :=
  mem_P4.2 ⟨a, b, c, d, h1, h2, h3, hac, hbd, fun had => by
    subst had; exact no_triangle hG h1 h2 h3, rfl⟩

lemma complete_of {U S : Finset V} {t : Finset V} (ht : t ∈ P4 G) (htU : t ⊆ U) (htS : t ⊆ S) :
    Complete (res (P4 G) U) S := ⟨t, mem_res.2 ⟨ht, htU⟩, htS⟩

end ConnectFourTrees

import LeanProofs.ConnectFourTrees.Main

/-!
# Minimal winning subtrees

A subtree of the tree `G` is a connected vertex set `U`, played with the targets inside `U` and the
other cells dead (given to Bob). `AliceWins` is the strong game with Alice first; `MakerWins` is
the Maker-Breaker game with Maker first.

Main result: a subtree is a minimal strong-game win exactly when it is a minimal Maker-Breaker
win.
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Alice, moving first, wins the strong Connect Four game on the subtree `U`. -/
def AliceWins (G : SimpleGraph V) (U : Finset V) : Prop := SW (res (P4 G) U) ∅ (univ \ U)

/-- Maker, moving first, wins the Maker-Breaker Connect Four game on the subtree `U`. -/
def MakerWins (G : SimpleGraph V) (U : Finset V) : Prop := MB (res (P4 G) U) ∅ (univ \ U)

/-- `U` is a subtree on which Alice wins and no proper subtree of `U` is. -/
def MinS (G : SimpleGraph V) (U : Finset V) : Prop :=
  Conn G U ∧ AliceWins G U ∧ ∀ S ⊆ U, S ≠ U → Conn G S → ¬ AliceWins G S

/-- `U` is a subtree on which Maker wins and no proper subtree of `U` is. -/
def MinW (G : SimpleGraph V) (U : Finset V) : Prop :=
  Conn G U ∧ MakerWins G U ∧ ∀ S ⊆ U, S ≠ U → Conn G S → ¬ MakerWins G S

lemma AliceWins.maker {U : Finset V} (h : AliceWins G U) : MakerWins G U := SW.toMB h

/-- A minimal Maker-Breaker win is a strong win (the induction theorem with no marks). -/
theorem MinW.alice (hG : G.IsTree) {U : Finset V} (h : MinW G U) : AliceWins G U :=
  good_of_min hG U h.1 h.2.2 ∅ (empty_subset _) h.2.1

/-- Every strong-game winning subtree contains a minimal Maker-Breaker winning subtree. -/
theorem exists_minW {U : Finset V} (hU : Conn G U) (hW : MakerWins G U) :
    ∃ S ⊆ U, MinW G S := by
  obtain ⟨S, hSU, hS, hSW, hmin⟩ := exists_min_sub (M := ∅) hU (by simpa [MakerWins] using hW)
  exact ⟨S, hSU, hS, by simpa [MakerWins] using hSW,
    fun S' h1 h2 h3 => by simpa [MakerWins] using hmin S' h1 h2 h3⟩

/-- **Minimal strong wins and minimal Maker-Breaker wins coincide** on trees. -/
theorem minS_iff_minW (hG : G.IsTree) {U : Finset V} : MinS G U ↔ MinW G U := by
  constructor
  · rintro ⟨hU, hA, hmin⟩
    obtain ⟨S, hSU, hS⟩ := exists_minW hU hA.maker
    by_cases hSe : S = U
    · exact hSe ▸ hS
    · exact absurd (hS.alice hG) (hmin S hSU hSe hS.1)
  · intro h
    exact ⟨h.1, h.alice hG, fun S h1 h2 h3 hS => h.2.2 S h1 h2 h3 hS.maker⟩

end ConnectFourTrees

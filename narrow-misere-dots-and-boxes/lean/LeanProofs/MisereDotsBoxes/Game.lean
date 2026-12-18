import Mathlib

/-!
# Narrow misère Dots-and-Boxes: the game

The `1 × n` board of Collette, Demaine, Demaine and Langerman (Games of No Chance 4, 2015), as in
Section 2 of the note "Narrow misère Dots-and-Boxes: the first player completes at most ⌊(n-1)/4⌋
boxes". Boxes are `0, …, n-1`; box `b` has the vertical sides `vert b`, `vert (b+1)` and the
horizontal edges `top b`, `bot b`. A turn is a sequence of edges in which every edge but the last
completes a box; each box counts for the player who completes it.

`Guar n goal st` says that from position `st` the first player (P1) can make sure, whatever the
second player (P2) does, that the game ends in a position satisfying `goal`. It is the usual
inductive definition over the finite game tree: at P1's nodes one legal edge suffices, at P2's
nodes every legal edge must be answered.
-/

namespace MisereDotsBoxes

/-- An edge of the board: `vert j` is the vertical edge at abscissa `j` (`j ≤ n`), `top b` and
`bot b` are the horizontal edges of box `b` (`b < n`). -/
inductive Edge
  | vert (j : ℕ)
  | top (b : ℕ)
  | bot (b : ℕ)
  deriving DecidableEq

open Edge Finset

/-- All `3n + 1` edges of the `1 × n` board. -/
def allEdges (n : ℕ) : Finset Edge :=
  (range (n + 1)).image vert ∪ (range n).image top ∪ (range n).image bot

/-- Box `b` is complete when its four edges are drawn. -/
def Complete (D : Finset Edge) (b : ℕ) : Prop :=
  vert b ∈ D ∧ vert (b + 1) ∈ D ∧ top b ∈ D ∧ bot b ∈ D

instance (D : Finset Edge) (b : ℕ) : Decidable (Complete D b) := by
  unfold Complete; infer_instance

/-- The number of boxes that drawing `e` completes (boxes complete after `e` but not before). -/
def newBoxes (n : ℕ) (D : Finset Edge) (e : Edge) : ℕ :=
  ((range n).filter (fun b => Complete (insert e D) b ∧ ¬ Complete D b)).card

/-- A position: the drawn edges, whether P1 is to move, and the boxes each player has completed. -/
structure St where
  D : Finset Edge
  p1 : Bool
  s1 : ℕ
  s2 : ℕ

/-- Drawing `e`: the mover scores the boxes it completes and moves again if there are any;
otherwise the turn passes. -/
def play (n : ℕ) (st : St) (e : Edge) : St :=
  let c := newBoxes n st.D e
  { D := insert e st.D
    p1 := if c = 0 then !st.p1 else st.p1
    s1 := if st.p1 then st.s1 + c else st.s1
    s2 := if st.p1 then st.s2 else st.s2 + c }

/-- P1 can force the game from `st` to end in a position satisfying `goal`. -/
inductive Guar (n : ℕ) (goal : St → Prop) : St → Prop
  | done (st : St) : allEdges n ⊆ st.D → goal st → Guar n goal st
  | p1 (st : St) (e : Edge) : st.p1 = true → e ∈ allEdges n → e ∉ st.D →
      Guar n goal (play n st e) → Guar n goal st
  | p2 (st : St) : st.p1 = false → ¬ allEdges n ⊆ st.D →
      (∀ e ∈ allEdges n, e ∉ st.D → Guar n goal (play n st e)) → Guar n goal st

/-- The start of the game: nothing drawn, P1 to move. -/
def start : St := ⟨∅, true, 0, 0⟩

end MisereDotsBoxes

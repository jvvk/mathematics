import LeanProofs.ConnectFourTrees.Degree

/-!
# Beeler and Keaton, Conjecture 5.1

R. A. Beeler and R. Keaton, "Connect four on trees", Art Discrete Appl. Math. 9 (2026) #P3.05,
Conjecture 5.1: if a tree `T` has maximum degree five and Alice wins Connect Four on `T`, then
`T` is not minimal, where minimal means that Alice wins on no proper subgraph of `T`.

Connect Four on `T`: Alice and Bob alternately claim vertices, Alice first; the first player to
own the vertex set of a path on four vertices wins. `SW (P4 G) ∅ ∅` says that Alice wins.

`conjecture_5_1` proves more: if Alice wins on the tree and on none of its proper subtrees, every
vertex has degree at most four. A proper subtree is a proper subgraph, so the conjecture follows
for subgraphs (`conjecture_5_1_subgraph`), and with "at least five" in place of "five".
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma res_univ (H : Finset (Finset V)) : res H univ = H := by
  ext t; simp [mem_res]

/-- **Minimal winning trees have maximum degree at most four.** If Alice wins Connect Four on
the tree and on no proper subtree, every vertex has degree at most four. -/
theorem conjecture_5_1 [DecidableRel G.Adj] (hG : G.IsTree) (hwin : SW (P4 G) ∅ ∅)
    (hmin : ∀ S : Finset V, S ≠ univ → Conn G S → ¬ AliceWins G S) (v : V) :
    G.degree v ≤ 4 := by
  have hS : MinS G univ := ⟨conn_univ, by simpa [AliceWins, res_univ] using hwin,
    fun S _ hne hc => hmin S hne hc⟩
  have h := (minS_iff_minW hG).1 hS
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  exact h.deg_le hG (mem_univ v)

/-- **Conjecture 5.1**, with minimality over all subgraphs: a subgraph is a graph `G' ≤ G`
played on a vertex set `S`, and it is proper unless it is all of `G`. A tree with a vertex of
degree at least five on which Alice wins has a proper subgraph on which Alice wins. -/
theorem conjecture_5_1_subgraph [DecidableRel G.Adj] (hG : G.IsTree) (hwin : SW (P4 G) ∅ ∅)
    {v : V} (hv : 5 ≤ G.degree v) :
    ∃ (G' : SimpleGraph V) (S : Finset V), G' ≤ G ∧ (S ≠ univ ∨ G' ≠ G) ∧
      SW (res (P4 G') S) ∅ (univ \ S) := by
  by_contra hno
  push Not at hno
  have h4 := conjecture_5_1 hG hwin
    (fun S hne _ hS => hno G S le_rfl (.inl hne) hS) v
  omega

end ConnectFourTrees

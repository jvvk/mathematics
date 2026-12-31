import LeanProofs.ConnectFourTrees.Conjecture

/-!
# Connect Four on trees (Beeler and Keaton, Conjecture 5.1)

Headline results:
* `ConnectFourTrees.good_of_min`: on a tree, a connected board with no proper connected
  sub-board winning the Maker-Breaker game from scratch turns every Maker-Breaker win (with any
  Alice marks) into a strong first-player win.
* `ConnectFourTrees.minS_iff_minW`: minimal strong-game winning subtrees are exactly the
  minimal Maker-Breaker winning subtrees.
* `ConnectFourTrees.MinW.deg_le`: in a minimal Maker-Breaker winning subtree every vertex has at
  most four neighbours.
* `ConnectFourTrees.conjecture_5_1`, `ConnectFourTrees.conjecture_5_1_subgraph`: Conjecture 5.1.
-/

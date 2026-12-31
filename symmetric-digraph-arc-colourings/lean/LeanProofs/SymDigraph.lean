import Mathlib

/-!
# Type-(2,3) arc colourings of symmetric digraphs

Kalinowski, Pilśniak and Prorok (Art Discrete Appl. Math. 6 (2023) #P2.04, Conjecture 4.6) conjecture
`χ'_{2,3}(G↔) = χ'(G)`. An arc colouring `c u v` (the colour of the arc `u → v`) is proper of type (2,3)
when no two arcs leaving a vertex share a colour and no 2-path `u → v → w` with `u ≠ w` is monochromatic.

This file formalises the elementary layer of the paper "Arc colourings of symmetric digraphs without
monochromatic sources or 2-paths":

* `SymDigraph.proper23_of_properEdge`, `SymDigraph.degree_le_card`: the two bounds
  `Δ ≤ χ'_{2,3} ≤ χ'` of the source's Proposition 4.5.
* `SymDigraph.in_ne_out`: on a disagreeing edge the incoming colour is missing among the outgoing colours.
* `SymDigraph.properEdge_of_regular`: with `k` colours on a graph of minimum degree `k` every edge agrees,
  so the arc colouring is a proper edge colouring (the source's claim for regular Class 2 graphs).
* `SymDigraph.lift`: block palettes. Agreeing edges keep their colour; if every disagreeing edge gets a
  colour from the palette of both of its blocks, properly inside each block, the result is a proper edge
  colouring (Lemma 2.4 of the paper, list form).
* `SymDigraph.properEdge_of_orientation`: the head-label colouring. If the disagreeing edges can be oriented
  with at most one incoming edge in each block, giving every disagreeing edge the colour of its forward arc
  is a proper edge colouring with the same colours (Lemma 2.6).
* `SymDigraph.reduce_single`, `SymDigraph.reduce_triangle`: the two reductions of Lemma 2.5 (`reduce_single`
  needs only that no other arc into `v` has colour `c u v`).

The fan argument (Theorem 1.2, at most six labels) and the complete bipartite theorem (4.2) use Kempe-chain
switches in multigraphs and are proved in the paper only.
-/

namespace SymDigraph

variable {V C : Type*} {G : SimpleGraph V}

/-- Proper of type (2,3): no monochromatic source and no monochromatic 2-path. -/
def Proper23 (G : SimpleGraph V) (c : V → V → C) : Prop :=
  (∀ ⦃u v w⦄, G.Adj u v → G.Adj u w → v ≠ w → c u v ≠ c u w) ∧
  (∀ ⦃u v w⦄, G.Adj u v → G.Adj v w → u ≠ w → c u v ≠ c v w)

/-- A proper edge colouring, as a function on ordered adjacent pairs that is symmetric. -/
def ProperEdge (G : SimpleGraph V) (f : V → V → C) : Prop :=
  (∀ ⦃u v⦄, G.Adj u v → f u v = f v u) ∧
  (∀ ⦃u v w⦄, G.Adj u v → G.Adj u w → v ≠ w → f u v ≠ f u w)

/-- Proposition 4.5, upper bound: copying an edge colouring to both arcs gives a type-(2,3) colouring. -/
theorem proper23_of_properEdge {f : V → V → C} (hf : ProperEdge G f) : Proper23 G f :=
  ⟨hf.2, fun _ _ _ huv hvw huw h => hf.2 huv.symm hvw huw ((hf.1 huv).symm.trans h)⟩

/-- Proposition 4.5, lower bound: the out-colours at a vertex are distinct. -/
theorem degree_le_card [Fintype C] {c : V → V → C} (hc : Proper23 G c) (v : V)
    [Fintype (G.neighborSet v)] : G.degree v ≤ Fintype.card C := by
  rw [← G.card_neighborSet_eq_degree]
  refine Fintype.card_le_of_injective (fun w : G.neighborSet v => c v w) ?_
  intro a b hab
  by_contra hne
  exact hc.1 a.2 b.2 (fun h => hne (Subtype.ext h)) hab

/-- On a disagreeing edge `u v` the colour of `u → v` differs from every arc leaving `v`. -/
theorem in_ne_out {c : V → V → C} (hc : Proper23 G c) {u v w : V} (huv : G.Adj u v)
    (hd : c u v ≠ c v u) (hvw : G.Adj v w) : c u v ≠ c v w := by
  by_cases h : u = w
  · subst h; exact hd
  · exact hc.2 huv hvw h

/-- At a vertex of degree at least the number of colours, every edge agrees. -/
theorem agree_of_full [Fintype C] {c : V → V → C} (hc : Proper23 G c) {v : V}
    [Fintype (G.neighborSet v)] (hfull : Fintype.card C ≤ G.degree v) {u : V} (huv : G.Adj u v) :
    c u v = c v u := by
  have hinj : Function.Injective (fun w : G.neighborSet v => c v w) := by
    intro a b hab
    by_contra hne
    exact hc.1 a.2 b.2 (fun h => hne (Subtype.ext h)) hab
  have hcard : Fintype.card (G.neighborSet v) = Fintype.card C := by
    rw [G.card_neighborSet_eq_degree]; exact le_antisymm (degree_le_card hc v) hfull
  obtain ⟨w, hw⟩ := ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩).2 (c u v)
  by_contra hne
  by_cases huw : u = w.1
  · simp only at hw; rw [huw] at hw hne; exact hne hw.symm
  · exact hc.2 huv w.2 huw hw.symm

/-- The source's claim for regular graphs: `k` colours on a graph of minimum degree `k` give a proper
edge colouring, so a regular Class 2 graph has `χ'_{2,3} = Δ + 1`. -/
theorem properEdge_of_regular [Fintype C] [∀ v, Fintype (G.neighborSet v)] {c : V → V → C}
    (hc : Proper23 G c) (hreg : ∀ v, Fintype.card C ≤ G.degree v) : ProperEdge G c :=
  ⟨fun _ v huv => agree_of_full hc (hreg v) huv, hc.1⟩

/-! ## Block palettes -/

/-- `b` lies in the palette of the block `(v, a)`: it is the label `a`, or the colour of an arc from `v`
along a disagreeing edge whose incoming colour at `v` is `a`. -/
def InPal (G : SimpleGraph V) (c : V → V → C) (v : V) (a b : C) : Prop :=
  b = a ∨ ∃ w, G.Adj w v ∧ c w v = a ∧ c w v ≠ c v w ∧ b = c v w

/-- Agreeing edges keep their colour; disagreeing ones take the colour given by `g`. -/
noncomputable def merge (c g : V → V → C) (u v : V) : C := by
  classical exact if c u v = c v u then c u v else g u v

/-- A palette colour of a block at `x` differs from the colour of every agreeing edge at `x`. -/
theorem pal_ne_agree {c : V → V → C} (hc : Proper23 G c) {u x w : V} {b : C} (hux : G.Adj u x)
    (hd : c u x ≠ c x u) (hb : InPal G c x (c u x) b) (hxw : G.Adj x w) (hag : c x w = c w x) :
    b ≠ c x w := by
  rcases hb with rfl | ⟨y, hyx, -, hdy, rfl⟩
  · exact in_ne_out hc hux hd hxw
  · by_cases hyw : y = w
    · subst hyw; exact absurd hag.symm hdy
    · exact hc.1 hyx.symm hxw hyw

/-- Palettes of different blocks at one vertex are disjoint. -/
theorem pal_disj {c : V → V → C} (hc : Proper23 G c) {u w x : V} {b b' : C} (hux : G.Adj u x)
    (hwx : G.Adj w x) (hdu : c u x ≠ c x u) (hdw : c w x ≠ c x w) (hne : c u x ≠ c w x)
    (hb : InPal G c x (c u x) b) (hb' : InPal G c x (c w x) b') : b ≠ b' := by
  rcases hb with rfl | ⟨y, hyx, hya, -, rfl⟩ <;> rcases hb' with rfl | ⟨y', hyx', hya', -, rfl⟩
  · exact hne
  · exact in_ne_out hc hux hdu hyx'.symm
  · exact fun h => in_ne_out hc hwx hdw hyx.symm h.symm
  · refine hc.1 hyx.symm hyx'.symm ?_
    rintro rfl; exact hne (hya.symm.trans hya')

/-- Lemma 2.4 (list form): colouring the block graph from the palettes gives a proper edge colouring. -/
theorem lift {c g : V → V → C} (hc : Proper23 G c) (hgs : ∀ ⦃u v⦄, G.Adj u v → g u v = g v u)
    (hgp : ∀ ⦃u v⦄, G.Adj u v → c u v ≠ c v u → InPal G c v (c u v) (g u v))
    (hgb : ∀ ⦃u w v⦄, G.Adj u v → G.Adj w v → c u v ≠ c v u → c w v ≠ c v w → c u v = c w v →
      u ≠ w → g u v ≠ g w v) :
    ProperEdge G (merge c g) := by
  classical
  refine ⟨fun u v huv => ?_, fun x u w hxu hxw huw => ?_⟩
  · unfold merge
    by_cases h : c u v = c v u
    · rw [ite_eq_left h, ite_eq_left h.symm, h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hgs huv]
  · unfold merge
    by_cases hu : c x u = c u x <;> by_cases hw : c x w = c w x
    · rw [ite_eq_left hu, ite_eq_left hw]; exact hc.1 hxu hxw huw
    · rw [ite_eq_left hu, ite_eq_right hw, hgs hxw]
      exact fun h => pal_ne_agree hc hxw.symm (Ne.symm hw) (hgp hxw.symm (Ne.symm hw)) hxu hu h.symm
    · rw [ite_eq_right hu, ite_eq_left hw, hgs hxu]
      exact pal_ne_agree hc hxu.symm (Ne.symm hu) (hgp hxu.symm (Ne.symm hu)) hxw hw
    · rw [ite_eq_right hu, ite_eq_right hw, hgs hxu, hgs hxw]
      by_cases hl : c u x = c w x
      · exact hgb hxu.symm hxw.symm (Ne.symm hu) (Ne.symm hw) hl huw
      · exact pal_disj hc hxu.symm hxw.symm (Ne.symm hu) (Ne.symm hw) hl
          (hgp hxu.symm (Ne.symm hu)) (hgp hxw.symm (Ne.symm hw))

/-! ## Head labels -/

/-- The forward-arc colouring of an orientation `o` of the disagreeing edges. -/
noncomputable def fwd (c : V → V → C) (o : V → V → Prop) (u v : V) : C := by
  classical exact if o v u then c v u else c u v

/-- Lemma 2.6: if the disagreeing edges are oriented with at most one incoming edge in each block
(`hin`: two arcs into `v` with the same colour come from the same vertex), the forward-arc colouring
is a proper edge colouring. Such an orientation exists exactly when the block graph is a pseudoforest. -/
theorem properEdge_of_orientation {c : V → V → C} {o : V → V → Prop} (hc : Proper23 G c)
    (hsupp : ∀ ⦃u v⦄, o u v → G.Adj u v ∧ c u v ≠ c v u)
    (hor : ∀ ⦃u v⦄, G.Adj u v → c u v ≠ c v u → o u v ∨ o v u)
    (hanti : ∀ ⦃u v⦄, o u v → ¬ o v u)
    (hin : ∀ ⦃u w v⦄, o u v → o w v → c u v = c w v → u = w) :
    ProperEdge G (fwd c o) := by
  classical
  refine ⟨fun u v huv => ?_, fun x u w hxu hxw huw => ?_⟩
  · unfold fwd
    by_cases h : c u v = c v u
    · have h1 : ¬ o v u := fun h' => (hsupp h').2 h.symm
      have h2 : ¬ o u v := fun h' => (hsupp h').2 h
      rw [ite_eq_right h1, ite_eq_right h2, h]
    · rcases hor huv h with h' | h'
      · rw [ite_eq_right (hanti h'), ite_eq_left h']
      · rw [ite_eq_left h', ite_eq_right (hanti h')]
  · unfold fwd
    by_cases hu : o u x <;> by_cases hw : o w x
    · rw [ite_eq_left hu, ite_eq_left hw]; exact fun h => huw (hin hu hw h)
    · rw [ite_eq_left hu, ite_eq_right hw]; exact in_ne_out hc hxu.symm (hsupp hu).2 hxw
    · rw [ite_eq_right hu, ite_eq_left hw]; exact fun h => in_ne_out hc hxw.symm (hsupp hw).2 hxu h.symm
    · rw [ite_eq_right hu, ite_eq_right hw]; exact hc.1 hxu hxw huw

/-! ## Reductions -/

/-- Lemma 2.5(a): a block with one edge `u v` (no other arc into `v` has colour `c u v`) is removed by
recolouring `v → u` with `c u v`; the colouring stays proper and the edge now agrees. -/
theorem reduce_single [DecidableEq V] {c : V → V → C} (hc : Proper23 G c) {u v : V} (huv : G.Adj u v)
    (hsing : ∀ ⦃x⦄, G.Adj x v → c x v = c u v → x = u) :
    Proper23 G (fun x y => if x = v ∧ y = u then c u v else c x y) ∧
      (fun x y => if x = v ∧ y = u then c u v else c x y) v u =
        (fun x y => if x = v ∧ y = u then c u v else c x y) u v := by
  have hne : u ≠ v := huv.ne
  refine ⟨⟨fun x y z hxy hxz hyz => ?_, fun x y z hxy hyz hxz => ?_⟩, ?_⟩
  · simp only
    by_cases hx : x = v
    · subst hx
      by_cases hy : y = u <;> by_cases hz : z = u
      · exact absurd (hy.trans hz.symm) hyz
      · rw [ite_eq_left ⟨rfl, hy⟩, ite_eq_right (fun h => hz h.2)]; subst hy; exact hc.2 huv hxz (fun h => hz h.symm)
      · rw [ite_eq_right (fun h => hy h.2), ite_eq_left ⟨rfl, hz⟩]; subst hz
        exact fun h => hc.2 huv hxy (fun h' => hy h'.symm) h.symm
      · rw [ite_eq_right (fun h => hy h.2), ite_eq_right (fun h => hz h.2)]; exact hc.1 hxy hxz hyz
    · rw [ite_eq_right (fun h => hx h.1), ite_eq_right (fun h => hx h.1)]; exact hc.1 hxy hxz hyz
  · simp only
    by_cases h1 : x = v ∧ y = u
    · obtain ⟨rfl, rfl⟩ := h1
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h => hne h.1)]; exact hc.1 hxy.symm hyz hxz
    · by_cases h2 : y = v ∧ z = u
      · obtain ⟨rfl, rfl⟩ := h2
        rw [ite_eq_right h1, ite_eq_left ⟨rfl, rfl⟩]; exact fun h => hxz (hsing hxy h)
      · rw [ite_eq_right h1, ite_eq_right h2]; exact hc.2 hxy hyz hxz
  · simp [hne]

/-- Lemma 2.5(b): a triangle `p q r` of blocks (the two arcs into each corner from the other corners
share a colour) is removed by swapping, at each corner, the colours of its two arcs into the triangle.
The colouring stays proper and the three edges now agree. -/
theorem reduce_triangle [DecidableEq V] {c : V → V → C} (hc : Proper23 G c) {p q r : V}
    (hpq : G.Adj p q) (hqr : G.Adj q r) (hpr : G.Adj p r)
    (hp : c q p = c r p) (hq : c p q = c r q) (hr : c p r = c q r) :
    let s : V → V → V := fun x =>
      if x = p then Equiv.swap q r else if x = q then Equiv.swap p r else
        if x = r then Equiv.swap p q else id
    Proper23 G (fun x y => c x (s x y)) ∧ c p (s p q) = c q (s q p) ∧ c q (s q r) = c r (s r q) ∧
      c p (s p r) = c r (s r p) := by
  intro s
  have npq : p ≠ q := hpq.ne
  have nqr : q ≠ r := hqr.ne
  have npr : p ≠ r := hpr.ne
  -- s x y explicitly
  have sp : ∀ y, s p y = Equiv.swap q r y := fun y => by simp [s]
  have sq : ∀ y, s q y = Equiv.swap p r y := fun y => by simp [s, npq.symm]
  have sr : ∀ y, s r y = Equiv.swap p q y := fun y => by simp [s, npr.symm, nqr.symm]
  have so : ∀ x y, x ≠ p → x ≠ q → x ≠ r → s x y = y := fun x y h1 h2 h3 => by simp [s, h1, h2, h3]
  -- the new colour of an arc inside the triangle is the label of the third corner
  have tpq : c p (s p q) = c p r := by rw [sp, Equiv.swap_apply_left]
  have tpr : c p (s p r) = c p q := by rw [sp, Equiv.swap_apply_right]
  have tqp : c q (s q p) = c q r := by rw [sq, Equiv.swap_apply_left]
  have tqr : c q (s q r) = c q p := by rw [sq, Equiv.swap_apply_right]
  have trp : c r (s r p) = c r q := by rw [sr, Equiv.swap_apply_left]
  have trq : c r (s r q) = c r p := by rw [sr, Equiv.swap_apply_right]
  -- outside the triangle nothing moves
  have sfix : ∀ x y, y ≠ p → y ≠ q → y ≠ r → s x y = y := by
    intro x y h1 h2 h3
    by_cases hxp : x = p
    · subst hxp; rw [sp, Equiv.swap_apply_of_ne_of_ne h2 h3]
    by_cases hxq : x = q
    · subst hxq; rw [sq, Equiv.swap_apply_of_ne_of_ne h1 h3]
    by_cases hxr : x = r
    · subst hxr; rw [sr, Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact so x y hxp hxq hxr
  -- s x is injective and maps neighbours of x to neighbours of x
  have sinj : ∀ x, Function.Injective (s x) := by
    intro x
    by_cases hxp : x = p
    · subst hxp; intro a b h; rw [sp, sp] at h; exact (Equiv.swap q r).injective h
    by_cases hxq : x = q
    · subst hxq; intro a b h; rw [sq, sq] at h; exact (Equiv.swap p r).injective h
    by_cases hxr : x = r
    · subst hxr; intro a b h; rw [sr, sr] at h; exact (Equiv.swap p q).injective h
    intro a b h; rwa [so x a hxp hxq hxr, so x b hxp hxq hxr] at h
  have sinv : ∀ x y, s x (s x y) = y := by
    intro x y
    by_cases hxp : x = p
    · subst hxp; rw [sp, sp, Equiv.swap_apply_self]
    by_cases hxq : x = q
    · subst hxq; rw [sq, sq, Equiv.swap_apply_self]
    by_cases hxr : x = r
    · subst hxr; rw [sr, sr, Equiv.swap_apply_self]
    rw [so x _ hxp hxq hxr, so x y hxp hxq hxr]
  have sadj : ∀ x y, G.Adj x y → G.Adj x (s x y) := by
    intro x y hxy
    by_cases hxp : x = p
    · subst hxp; rw [sp, Equiv.swap_apply_def]
      split_ifs <;> first | exact hxy | exact hpq | exact hpr
    by_cases hxq : x = q
    · subst hxq; rw [sq, Equiv.swap_apply_def]
      split_ifs <;> first | exact hxy | exact hpq.symm | exact hqr
    by_cases hxr : x = r
    · subst hxr; rw [sr, Equiv.swap_apply_def]
      split_ifs <;> first | exact hxy | exact hqr.symm | exact hpr.symm
    rwa [so x y hxp hxq hxr]
  -- an arc of the triangle into y gets the colour of the other swapped arc at y
  have key : ∀ x y, (x = p ∨ x = q ∨ x = r) → (y = p ∨ y = q ∨ y = r) → x ≠ y →
      c x (s x y) = c y (s y x) := by
    intro x y hx hy hxy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | (rw [tpq, tqp]; exact hr) | (rw [tqp, tpq]; exact hr.symm)
      | (rw [tqr, trq]; exact hp) | (rw [trq, tqr]; exact hp.symm)
      | (rw [tpr, trp]; exact hq) | (rw [trp, tpr]; exact hq.symm)
  refine ⟨⟨fun x y z hxy hxz hyz => ?_, fun x y z hxy hyz hxz => ?_⟩, ?_, ?_, ?_⟩
  · exact hc.1 (sadj x y hxy) (sadj x z hxz) (fun h => hyz (sinj x h))
  · simp only
    by_cases hyT : y = p ∨ y = q ∨ y = r
    · by_cases hxT : x = p ∨ x = q ∨ x = r
      · rw [key x y hxT hyT hxy.ne]
        exact hc.1 (sadj y x hxy.symm) (sadj y z hyz) (fun h => hxz (sinj y h))
      · simp only [not_or] at hxT
        rw [so x y hxT.1 hxT.2.1 hxT.2.2]
        refine hc.2 hxy (sadj y z hyz) (fun h => hxz ?_)
        have h2 := congrArg (s y) h
        rw [sinv, sfix y x hxT.1 hxT.2.1 hxT.2.2] at h2
        exact h2
    · simp only [not_or] at hyT
      rw [sfix x y hyT.1 hyT.2.1 hyT.2.2, so y z hyT.1 hyT.2.1 hyT.2.2]
      exact hc.2 hxy hyz hxz
  · rw [tpq, tqp]; exact hr
  · rw [tqr, trq]; exact hp
  · rw [tpr, trp]; exact hq

end SymDigraph

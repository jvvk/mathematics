import LeanProofs.AlphaOverlap.Glue

/-!
# The 19-vertex graph `F⁺`

The graph `F` of `Graph.lean` with one more vertex `c = 17`, joined to the four corners `0 1 2 3`. Same labels and same
argument; a set of size 7 that contains `c` contains both links.
-/

open Finset

namespace AlphaOverlap.Plus

/-- Edges of `Fplus` away from `u`. -/
def edges : List (Fin 18 × Fin 18) :=
  [(0, 1), (2, 3), (4, 5), (4, 6), (5, 6), (0, 5), (2, 6), (7, 8), (7, 9), (8, 9), (1, 8), (3, 9), (10, 11), (10, 12), (11, 12), (0, 11), (3, 12), (13, 14), (13, 15), (14, 15), (1, 14), (2, 15), (10, 16), (13, 16), (0, 17), (1, 17), (2, 17), (3, 17)]

/-- Adjacency of `Fplus` as a Boolean. -/
def adjB : Option (Fin 18) → Option (Fin 18) → Bool
  | none, none => false
  | none, some q => q = 4 || q = 7
  | some p, none => p = 4 || p = 7
  | some p, some q => edges.contains (p, q) || edges.contains (q, p)

/-- The graph `Fplus`. -/
def Fplus : SimpleGraph (Option (Fin 18)) where
  Adj p q := adjB p q = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel Fplus.Adj := fun p q => inferInstanceAs (Decidable (adjB p q = true))

/-- For each edge, eight vertices inducing that edge only. -/
def witness : List ((Option (Fin 18) × Option (Fin 18)) × Finset (Option (Fin 18))) :=
  [((some 0, some 1), {some 0, some 1, some 6, some 9, some 12, some 15, some 16, none}),
   ((some 2, some 3), {some 2, some 3, some 5, some 8, some 11, some 14, some 16, none}),
   ((some 4, some 5), {some 1, some 3, some 4, some 5, some 7, some 11, some 15, some 16}),
   ((some 4, some 6), {some 1, some 3, some 4, some 6, some 7, some 11, some 15, some 16}),
   ((some 5, some 6), {some 1, some 3, some 5, some 6, some 7, some 11, some 15, some 16}),
   ((some 0, some 5), {some 0, some 2, some 5, some 8, some 12, some 14, some 16, none}),
   ((some 2, some 6), {some 0, some 2, some 6, some 8, some 12, some 14, some 16, none}),
   ((some 7, some 8), {some 0, some 2, some 4, some 7, some 8, some 12, some 14, some 16}),
   ((some 7, some 9), {some 0, some 2, some 4, some 7, some 9, some 12, some 14, some 16}),
   ((some 8, some 9), {some 0, some 2, some 4, some 8, some 9, some 12, some 14, some 16}),
   ((some 1, some 8), {some 1, some 3, some 5, some 8, some 11, some 15, some 16, none}),
   ((some 3, some 9), {some 1, some 3, some 5, some 9, some 11, some 15, some 16, none}),
   ((some 10, some 11), {some 1, some 2, some 5, some 9, some 10, some 11, some 13, none}),
   ((some 10, some 12), {some 1, some 2, some 5, some 9, some 10, some 12, some 13, none}),
   ((some 11, some 12), {some 1, some 2, some 5, some 9, some 11, some 12, some 13, none}),
   ((some 0, some 11), {some 0, some 3, some 6, some 8, some 11, some 14, some 16, none}),
   ((some 3, some 12), {some 0, some 3, some 6, some 8, some 12, some 14, some 16, none}),
   ((some 13, some 14), {some 0, some 3, some 6, some 8, some 10, some 13, some 14, none}),
   ((some 13, some 15), {some 0, some 3, some 6, some 8, some 10, some 13, some 15, none}),
   ((some 14, some 15), {some 0, some 3, some 6, some 8, some 10, some 14, some 15, none}),
   ((some 1, some 14), {some 1, some 2, some 5, some 9, some 11, some 14, some 16, none}),
   ((some 2, some 15), {some 1, some 2, some 5, some 9, some 11, some 15, some 16, none}),
   ((some 10, some 16), {some 0, some 3, some 6, some 8, some 10, some 14, some 16, none}),
   ((some 13, some 16), {some 1, some 2, some 5, some 9, some 11, some 13, some 16, none}),
   ((some 0, some 17), {some 0, some 6, some 8, some 12, some 14, some 16, some 17, none}),
   ((some 1, some 17), {some 1, some 5, some 9, some 11, some 15, some 16, some 17, none}),
   ((some 2, some 17), {some 2, some 5, some 8, some 11, some 14, some 16, some 17, none}),
   ((some 3, some 17), {some 3, some 5, some 8, some 11, some 14, some 16, some 17, none}),
   ((some 4, none), {some 0, some 2, some 4, some 8, some 12, some 14, some 16, none}),
   ((some 7, none), {some 1, some 3, some 5, some 7, some 11, some 15, some 16, none})]

lemma witness_ok : ∀ t ∈ witness, #t.2 = 8 ∧ t.1.1 ∈ t.2 ∧ t.1.2 ∈ t.2 ∧
    ∀ p ∈ t.2, ∀ q ∈ t.2, adjB p q = true → (p = t.1.1 ∧ q = t.1.2) ∨ (p = t.1.2 ∧ q = t.1.1) := by
  decide +kernel

lemma witness_all : ∀ p q, adjB p q = true → (p, q) ∈ witness.map Prod.fst ∨ (q, p) ∈ witness.map Prod.fst := by
  decide +kernel

lemma Fplus_crit (x y) (h : Fplus.Adj x y) : ∃ U, #U = 7 + 1 ∧ OnlyEdge Fplus U x y := by
  have key : ∀ x y, (x, y) ∈ witness.map Prod.fst → ∃ U, #U = 7 + 1 ∧ OnlyEdge Fplus U x y := by
    intro x y h
    obtain ⟨⟨e, U⟩, ht, rfl⟩ := List.mem_map.1 h
    exact ⟨U, witness_ok _ ht⟩
  rcases witness_all x y h with h | h
  · exact key x y h
  · obtain ⟨U, hU, o⟩ := key y x h
    exact ⟨U, hU, o.symm⟩

/-- Indicator of membership. -/
def ch (S : Finset (Option (Fin 18))) (v : Option (Fin 18)) : ℕ := if v ∈ S then 1 else 0

lemma ch_le (S v) : ch S v ≤ 1 := by unfold ch; split_ifs <;> omega

lemma ch_adj {S} (h : Ind Fplus S) {p q} (e : adjB p q = true) : ch S p + ch S q ≤ 1 := by
  unfold ch
  split_ifs with a b
  · exact absurd e (h p a q b)
  all_goals omega

lemma card_ch (S : Finset (Option (Fin 18))) : #S = ch S none + ∑ i, ch S (some i) := by
  rw [← Fintype.sum_option]; simp [ch]

/-- What independence says about the pieces of `Fplus`: corners, one bound per triangle, blocked base vertices and tips. -/
structure Pieces (S : Finset (Option (Fin 18))) (u w c a a' b b' t₁ x₁ y₁ t₂ x₂ y₂ t₃ x₃ y₃ t₄ x₄ y₄ : ℕ) : Prop where
  sum : #S = u + w + c + (a + a' + b + b') + (t₁ + x₁ + y₁) + (t₂ + x₂ + y₂) + (t₃ + x₃ + y₃) + (t₄ + x₄ + y₄)
  links : u ≤ 1 ∧ w ≤ 1
  corners : a + a' ≤ 1 ∧ b + b' ≤ 1
  centre : a + c ≤ 1 ∧ a' + c ≤ 1 ∧ b + c ≤ 1 ∧ b' + c ≤ 1
  tri : t₁ + x₁ + y₁ ≤ 1 ∧ t₂ + x₂ + y₂ ≤ 1 ∧ t₃ + x₃ + y₃ ≤ 1 ∧ t₄ + x₄ + y₄ ≤ 1
  base : a + x₁ ≤ 1 ∧ b + y₁ ≤ 1 ∧ a' + x₂ ≤ 1 ∧ b' + y₂ ≤ 1 ∧ a + x₃ ≤ 1 ∧ b' + y₃ ≤ 1 ∧ a' + x₄ ≤ 1 ∧ b + y₄ ≤ 1
  tips : u + t₁ ≤ 1 ∧ u + t₂ ≤ 1 ∧ w + t₃ ≤ 1 ∧ w + t₄ ≤ 1

lemma pieces {S} (h : Ind Fplus S) : Pieces S (ch S none) (ch S (some 16)) (ch S (some 17)) (ch S (some 0)) (ch S (some 1)) (ch S (some 2))
    (ch S (some 3)) (ch S (some 4)) (ch S (some 5)) (ch S (some 6)) (ch S (some 7)) (ch S (some 8)) (ch S (some 9))
    (ch S (some 10)) (ch S (some 11)) (ch S (some 12)) (ch S (some 13)) (ch S (some 14)) (ch S (some 15)) := by
  have e : ∀ p q, adjB p q = true → ch S p + ch S q ≤ 1 := fun p q e => ch_adj h e
  have tr : ∀ p q r, adjB p q = true → adjB p r = true → adjB q r = true → ch S p + ch S q + ch S r ≤ 1 := by
    intro p q r h1 h2 h3
    have := e _ _ h1; have := e _ _ h2; have := e _ _ h3; omega
  refine ⟨?_, ⟨ch_le _ _, ch_le _ _⟩, ⟨e _ _ rfl, e _ _ rfl⟩, ⟨e _ _ rfl, e _ _ rfl, e _ _ rfl, e _ _ rfl⟩, ⟨tr _ _ _ rfl rfl rfl, tr _ _ _ rfl rfl rfl,
    tr _ _ _ rfl rfl rfl, tr _ _ _ rfl rfl rfl⟩, ⟨e _ _ rfl, e _ _ rfl, e _ _ rfl, e _ _ rfl, e _ _ rfl, e _ _ rfl,
    e _ _ rfl, e _ _ rfl⟩, ⟨e _ _ rfl, e _ _ rfl, e _ _ rfl, e _ _ rfl⟩⟩
  have sm : ∀ f : Fin 18 → ℕ, ∑ i, f i = 0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11
      + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
    intro f; simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero]; rfl
  rw [card_ch, sm]
  omega

section
variable {S : Finset (Option (Fin 18))} {u w c a a' b b' t₁ x₁ y₁ t₂ x₂ y₂ t₃ x₃ y₃ t₄ x₄ y₄ : ℕ}

/-- The bound 8 is not reached: with both links present, the triangle at the two chosen corners is blocked. -/
lemma Pieces.le (p : Pieces S u w c a a' b b' t₁ x₁ y₁ t₂ x₂ y₂ t₃ x₃ y₃ t₄ x₄ y₄) : #S ≤ 7 := by
  obtain ⟨h0, h1, h2, hc, h3, h4, h5⟩ := p
  have hh : c = 0 ∨ (c = 1 ∧ a = 0 ∧ a' = 0 ∧ b = 0 ∧ b' = 0) := by clear h0 h3 h4 h5; omega
  rcases hh with rfl | ⟨rfl, rfl, rfl, rfl, rfl⟩
  swap
  · clear h4 h5; omega
  clear hc
  by_contra q
  have : a + a' = 1 ∧ b + b' = 1 := by omega
  have ha : a = 1 ∨ a' = 1 := by omega
  have hb : b = 1 ∨ b' = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

/-- A set of size 7 misses at most one link. -/
lemma Pieces.link (p : Pieces S u w c a a' b b' t₁ x₁ y₁ t₂ x₂ y₂ t₃ x₃ y₃ t₄ x₄ y₄) (h7 : #S = 7) : u = 1 ∨ w = 1 := by
  obtain ⟨h0, h1, h2, hc, h3, h4, h5⟩ := p
  have hh : c + a + a' + b + b' ≤ 2 := by clear h0 h3 h4 h5; omega
  clear hc h4 h5
  omega

/-- A set of size 7 without `u` uses the corners `a, b` or `a', b'`. -/
lemma Pieces.no_u (p : Pieces S u w c a a' b b' t₁ x₁ y₁ t₂ x₂ y₂ t₃ x₃ y₃ t₄ x₄ y₄) (h7 : #S = 7) (hu : u = 0) :
    (a = 1 ∧ b = 1) ∨ (a' = 1 ∧ b' = 1) := by
  obtain ⟨h0, h1, h2, hc, h3, h4, h5⟩ := p
  have hh : c = 0 ∨ (c = 1 ∧ a = 0 ∧ a' = 0 ∧ b = 0 ∧ b' = 0) := by clear h0 h3 h4 h5; omega
  rcases hh with rfl | ⟨rfl, rfl, rfl, rfl, rfl⟩
  swap
  · clear h4 h5; omega
  clear hc
  have ha : a = 1 ∨ a' = 1 := by omega
  have hb : b = 1 ∨ b' = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

/-- A set of size 7 without `w` uses the corners `a, b'` or `a', b`. -/
lemma Pieces.no_w (p : Pieces S u w c a a' b b' t₁ x₁ y₁ t₂ x₂ y₂ t₃ x₃ y₃ t₄ x₄ y₄) (h7 : #S = 7) (hw : w = 0) :
    (a = 1 ∧ b' = 1) ∨ (a' = 1 ∧ b = 1) := by
  obtain ⟨h0, h1, h2, hc, h3, h4, h5⟩ := p
  have hh : c = 0 ∨ (c = 1 ∧ a = 0 ∧ a' = 0 ∧ b = 0 ∧ b' = 0) := by clear h0 h3 h4 h5; omega
  rcases hh with rfl | ⟨rfl, rfl, rfl, rfl, rfl⟩
  swap
  · clear h4 h5; omega
  clear hc
  have ha : a = 1 ∨ a' = 1 := by omega
  have hb : b = 1 ∨ b' = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

end

lemma Fplus_overlap (S T) (hS : Ind Fplus S) (hT : Ind Fplus T) (cS : #S = 7) (cT : #T = 7) : 1 ≤ #(S ∩ T) := by
  by_contra c
  have dis : ∀ v, ch S v + ch T v ≤ 1 := by
    intro v
    unfold ch
    split_ifs with h h'
    · exact absurd (card_pos.2 ⟨v, mem_inter.2 ⟨h, h'⟩⟩) (by omega)
    all_goals omega
  have pS := pieces hS
  have pT := pieces hT
  have d0 := dis none
  have d16 := dis (some 16)
  have da := dis (some 0)
  have da' := dis (some 1)
  have db := dis (some 2)
  have db' := dis (some 3)
  have lS := pS.link cS
  have lT := pT.link cT
  have : (ch S none = 0 ∧ ch T (some 16) = 0) ∨ (ch T none = 0 ∧ ch S (some 16) = 0) := by omega
  rcases this with h | h
  · have := pS.no_u cS h.1
    have := pT.no_w cT h.2
    omega
  · have := pT.no_u cT h.1
    have := pS.no_w cS h.2
    omega

theorem Fplus_good : Good Fplus 7 1 := ⟨fun _ h => (pieces h).le, Fplus_crit, Fplus_overlap⟩

/-- `Fplus` without `u` is connected: every vertex steps down to the corner `a`. -/
lemma Fplus_low_connected (p q : Fin 18) : (Fplus.comap some).Reachable p q := by
  have st : ∀ p q, adjB (some p) (some q) = true → (Fplus.comap some).Reachable q 0 → (Fplus.comap some).Reachable p 0 :=
    fun p q e h => (SimpleGraph.Adj.reachable (show (Fplus.comap some).Adj p q from e)).trans h
  have h0 : (Fplus.comap some).Reachable 0 0 := .refl _
  have h1 := st 1 0 rfl h0
  have h5 := st 5 0 rfl h0
  have h11 := st 11 0 rfl h0
  have h4 := st 4 5 rfl h5
  have h6 := st 6 5 rfl h5
  have h2 := st 2 6 rfl h6
  have h3 := st 3 2 rfl h2
  have h9 := st 9 3 rfl h3
  have h8 := st 8 9 rfl h9
  have h7 := st 7 9 rfl h9
  have h12 := st 12 11 rfl h11
  have h10 := st 10 11 rfl h11
  have h16 := st 16 10 rfl h10
  have h13 := st 13 16 rfl h16
  have h17 := st 17 0 rfl h0
  have h14 := st 14 13 rfl h13
  have h15 := st 15 13 rfl h13
  have root : ∀ p, (Fplus.comap some).Reachable p 0 := by
    intro p; fin_cases p <;> assumption
  exact (root p).trans (root q).symm

end AlphaOverlap.Plus

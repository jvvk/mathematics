import LeanProofs.EternalHadamard.Strategy

/-!
# The graph, eternal domination and the clique covering number
-/

set_option linter.unusedSectionVars false

namespace EternalHadamard
open Finset

/-! ### Eternal domination, one guard moves -/

/-- `k` guards can defend `G` forever: there is a nonempty family of `k`-sets such that, for every member `S` and every
attacked vertex `v` outside `S`, one guard moves along an edge to `v` and the new set is again in the family. -/
def EternallyDefends {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Set (Finset V), F.Nonempty ∧ ∀ S ∈ F, #S = k ∧
    ∀ v ∉ S, ∃ u ∈ S, G.Adj u v ∧ insert v (S.erase u) ∈ F

/-- The eternal domination number `γ^∞(G)`. -/
noncomputable def eternalDomNum {V : Type*} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k | EternallyDefends G k}

/-- The clique covering number `θ(G)`: the chromatic number of the complement. -/
noncomputable def cliqueCoverNum {V : Type*} (G : SimpleGraph V) : ℕ∞ := Gᶜ.chromaticNumber

/-- `α ≤ γ^∞`: attack an independent set until it is fully guarded. -/
theorem EternallyDefends.card_le {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (h : EternallyDefends G k) {J : Finset V} (hJ : G.IsIndepSet (J : Set V)) : #J ≤ k := by
  obtain ⟨F, ⟨S₀, hS₀⟩, hF⟩ := h
  have : ∀ n, ∀ S ∈ F, #(J \ S) ≤ n → #J ≤ k := by
    intro n
    induction n with
    | zero =>
      intro S hS h0
      rw [Nat.le_zero, card_eq_zero, sdiff_eq_empty_iff_subset] at h0
      exact (card_le_card h0).trans (hF S hS).1.le
    | succ n ih =>
      intro S hS hn
      by_cases he : J \ S = ∅
      · exact ih S hS (by simp [he])
      · obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 he
        obtain ⟨hvJ, hvS⟩ := mem_sdiff.1 hv
        obtain ⟨u, hu, huv, hnew⟩ := (hF S hS).2 v hvS
        refine ih _ hnew ?_
        have huJ : u ∉ J := fun h => hJ h hvJ huv.ne huv
        have : J \ insert v (S.erase u) ⊆ (J \ S).erase v := by
          intro x hx
          simp only [mem_sdiff, mem_insert, mem_erase, not_or, not_and] at hx ⊢
          exact ⟨hx.2.1, hx.1, hx.2.2 fun h => huJ (h ▸ hx.1)⟩
        have := card_le_card this
        rw [card_erase_of_mem hv] at this; omega
  exact this _ S₀ hS₀ le_rfl

/-! ### The graph -/

variable {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]

/-- Disjoint edges `(i, false) - (i, true)`, and independent words `w`, with `w` joined to `(i, β w i)` for all `i`. -/
def graph (β : ω → ι → Bool) : SimpleGraph (ω ⊕ ι × Bool) where
  Adj
    | .inl _, .inl _ => False
    | .inl w, .inr y => β w y.1 = y.2
    | .inr y, .inl w => β w y.1 = y.2
    | .inr y, .inr z => y.1 = z.1 ∧ y.2 ≠ z.2
  symm := ⟨by
    rintro (w | y) (v | z) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (w | y) h; exacts [h, h.2 rfl]⟩

variable {β : ω → ι → Bool} {t : ℕ}

theorem graph_cliqueFree (β : ω → ι → Bool) : (graph β).CliqueFree 3 := by
  intro s hs
  rw [SimpleGraph.is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
  have two : ∀ (w : ω) (y z : ι × Bool), β w y.1 = y.2 → β w z.1 = z.2 → ¬ (y.1 = z.1 ∧ y.2 ≠ z.2) := by
    rintro w ⟨i, b⟩ ⟨j, c⟩ h1 h2 ⟨h3, h4⟩
    simp only at h1 h2 h3 h4; subst h3; exact h4 (h1.symm.trans h2)
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · exact hab
  · exact hab
  · exact hac
  · exact two a b c hab hac hbc
  · exact hbc
  · exact two b a c hab hbc hac
  · exact two c a b hac hbc hab
  · obtain ⟨h1, h2⟩ := hab
    obtain ⟨h3, h4⟩ := hac
    obtain ⟨h5, h6⟩ := hbc
    revert h2 h4 h6
    cases a.2 <;> cases b.2 <;> cases c.2 <;> simp

/-- The guard set of a position. -/
def guards (M : Finset ω) (Y : Finset (ι × Bool)) : Finset (ω ⊕ ι × Bool) := Mᶜ.disjSum Y

lemma guards_word {M : Finset ω} {Y : Finset (ι × Bool)} {w : ω} {y : ι × Bool} :
    insert (.inl w) ((guards M Y).erase (.inr y)) = guards (M.erase w) (Y.erase y) := by
  ext (v | z)
  · by_cases h : v = w <;> simp [guards, h]
  · simp [guards]

lemma guards_edge {M : Finset ω} {Y : Finset (ι × Bool)} {u : ω} {y : ι × Bool} :
    insert (.inr y) ((guards M Y).erase (.inl u)) = guards (insert u M) (insert y Y) := by
  ext (v | z) <;> simp [guards]

lemma guards_slide {M : Finset ω} {Y : Finset (ι × Bool)} {y z : ι × Bool} :
    insert (.inr y) ((guards M Y).erase (.inr z)) = guards M (insert y (Y.erase z)) := by
  ext (v | z) <;> simp [guards]

theorem Code.eternallyDefends (H : Code β t) (ht : 28 ≤ t) : EternallyDefends (graph β) (2 * t - 1) := by
  refine ⟨{S | ∃ M Y, Good β t M Y ∧ S = guards M Y}, ⟨_, ∅, ∅, Good.start H ht, rfl⟩, ?_⟩
  rintro _ ⟨M, Y, G, rfl⟩
  constructor
  · have h1 : #M + #Mᶜ = Fintype.card ω := card_add_card_compl M
    have h2 := H.card_ω
    have h3 := G.card
    rw [guards, card_disjSum]; omega
  · rintro (w | ⟨i, b⟩) hv
    · have hw : w ∈ M := by simpa [guards] using hv
      obtain ⟨y, hy, hwy, G'⟩ := G.word H ht hw
      exact ⟨.inr y, by simpa [guards] using hy, hwy, _, _, G', guards_word⟩
    · have hib : (i, b) ∉ Y := by simpa [guards] using hv
      rcases G.edge H ht hib with ⟨u, hu, hub, G'⟩ | ⟨hs, G'⟩
      · exact ⟨.inl u, by simpa [guards] using hu, hub, _, _, G', guards_edge⟩
      · exact ⟨.inr (i, !b), by simpa [guards] using hs, ⟨rfl, by simp⟩, _, _, G', guards_slide⟩

/-- The words form an independent set. -/
lemma words_indep (β : ω → ι → Bool) :
    (graph β).IsIndepSet ((univ : Finset ω).map Function.Embedding.inl : Finset (ω ⊕ ι × Bool)) := by
  intro a ha b hb _
  simp only [coe_map, coe_univ, Set.image_univ, Set.mem_range] at ha hb
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  exact fun h => h

lemma Code.card_words (H : Code β t) :
    #((univ : Finset ω).map (Function.Embedding.inl : ω ↪ ω ⊕ ι × Bool)) = 2 * t - 1 := by
  have := H.card_ω
  rw [card_map, card_univ]; omega

theorem Code.eternalDomNum_eq (H : Code β t) (ht : 28 ≤ t) : eternalDomNum (graph β) = 2 * t - 1 := by
  refine le_antisymm (Nat.sInf_le (H.eternallyDefends ht)) (le_csInf ⟨_, H.eternallyDefends ht⟩ fun k hk => ?_)
  exact H.card_words ▸ hk.card_le (words_indep β)

theorem Code.indepNum_eq (H : Code β t) (ht : 28 ≤ t) : (graph β).indepNum = 2 * t - 1 := by
  refine le_antisymm ?_ (H.card_words ▸ (words_indep β).card_le_indepNum)
  obtain ⟨J, hJ⟩ := (graph β).exists_isNIndepSet_indepNum
  exact hJ.card_eq ▸ (H.eternallyDefends ht).card_le hJ.isIndepSet

theorem Code.card_vertices (H : Code β t) : Fintype.card (ω ⊕ ι × Bool) + 1 = 4 * t := by
  have h1 := H.card_ω
  have h2 := H.card_ι
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]; omega

/-- The odd order forces `θ ≥ 2 t`. -/
theorem Code.not_colorable (H : Code β t) (ht : 28 ≤ t) : ¬ (graph β)ᶜ.Colorable (2 * t - 1) := by
  rintro ⟨C⟩
  have hfib : ∀ c : Fin (2 * t - 1), #{v | C v = c} ≤ 2 := by
    intro c
    by_contra h
    refine graph_cliqueFree β |>.mono (by omega : 3 ≤ #{v | C v = c}) _ ⟨?_, rfl⟩
    intro a ha b hb hab
    by_contra hn
    refine C.valid (SimpleGraph.compl_adj _ _ _ |>.2 ⟨hab, hn⟩) ?_
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha hb
    rw [ha, hb]
  have := card_le_mul_card_image_of_maps_to (s := (univ : Finset (ω ⊕ ι × Bool))) (t := univ)
    (f := C) (fun _ _ => mem_univ _) 2 (fun c _ => hfib c)
  have h2 := H.card_vertices
  rw [card_univ, card_univ, Fintype.card_fin] at this; omega

theorem Code.colorable (H : Code β t) (ht : 28 ≤ t) : (graph β)ᶜ.Colorable (2 * t) := by
  have hι : Nonempty ι := Fintype.card_pos_iff.1 (by rw [H.card_ι]; omega)
  obtain ⟨i₀⟩ := hι
  set y₀ : ι × Bool := (i₀, true)
  have h1 := H.card_ω
  have hc : #(univ : Finset ω) = #((univ : Finset (ι × Bool)).erase y₀) := by
    rw [card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_prod, H.card_ι,
      Fintype.card_bool]; omega
  have hd : (dbl ((univ : Finset (ι × Bool)).erase y₀)).Nonempty := by
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by rw [H.card_ι]; omega)
    obtain ⟨j, hj⟩ := exists_ne i₀
    exact ⟨j, (mem_dbl true).2 (by simp [y₀, hj])⟩
  obtain ⟨φ, h2, h3⟩ := H.matched ht hc (by rw [card_univ]; omega) hd (fun y _ => by
    have := H.le_cnt_univ y.1 y.2
    exact one_le_cnt.1 (by omega))
  have h4 : ∀ y : ι × Bool, y ≠ y₀ → ∃ w, φ w = y := fun y hy => by
    obtain ⟨w, -, hw⟩ := Matched.exists_partner hc h2 h3 (mem_erase.2 ⟨hy, mem_univ y⟩)
    exact ⟨w, hw⟩
  have hω : Nonempty ω := Fintype.card_pos_iff.1 (by omega)
  choose! ψ hψ using h4
  let C : (graph β)ᶜ.Coloring (Option ω) := SimpleGraph.Coloring.mk
    (fun v => match v with
      | .inl w => some w
      | .inr y => if y = y₀ then none else some (ψ y)) (by
    rintro (w | y) (v | z) h he
    · exact h.1 (by simpa using he)
    · by_cases hz : z = y₀
      · simp [hz] at he
      · simp only [hz, ite_false, Option.some.injEq] at he
        subst he
        have := (h2 (ψ z) (mem_univ _)).2
        rw [hψ z hz] at this
        exact h.2 this
    · by_cases hz : y = y₀
      · simp [hz] at he
      · simp only [hz, ite_false, Option.some.injEq] at he
        subst he
        have := (h2 (ψ y) (mem_univ _)).2
        rw [hψ y hz] at this
        exact h.2 this
    · by_cases hy : y = y₀ <;> by_cases hz : z = y₀
      · exact h.1 (by rw [hy, hz])
      · simp [hy, hz] at he
      · simp [hy, hz] at he
      · simp only [hy, hz, ite_false, Option.some.injEq] at he
        exact h.1 (by rw [← hψ y hy, ← hψ z hz, he]))
  have := C.colorable
  rwa [Fintype.card_option, H.card_ω] at this

theorem Code.cliqueCoverNum_eq (H : Code β t) (ht : 28 ≤ t) : cliqueCoverNum (graph β) = (2 * t : ℕ) := by
  refine le_antisymm (H.colorable ht).chromaticNumber_le ?_
  by_contra h
  rw [not_le, cliqueCoverNum] at h
  refine H.not_colorable ht (SimpleGraph.chromaticNumber_le_iff_colorable.1 ?_)
  refine Order.le_of_lt_add_one (h.trans_le ?_)
  exact_mod_cast (by omega : 2 * t ≤ 2 * t - 1 + 1)

end EternalHadamard

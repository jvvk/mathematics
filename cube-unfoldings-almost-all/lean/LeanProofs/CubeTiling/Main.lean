import LeanProofs.CubeTiling.AlmostAll

/-!
# Almost every unfolding of the cube tiles space (Theorems 1.1 and 1.3)

The facets of the `d`-cube are the pairs `(i, b)`; `(i, false)` and `(i, true)` are opposite. A legal
tree is a spanning tree of the facet graph. Rolling the cube along it places `2 d` unit cubes in
`ℝ ^ (d - 1)`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset RandomTree.Colour Real Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {opp : V → V}

/-! ### From a random pairing to a fixed one -/

/-- Pull a parent map back along a permutation. -/
def pull (σ : Equiv.Perm V) (q : V → Option V) (v : V) : Option V := (q (σ v)).map σ.symm

theorem pull_some {σ : Equiv.Perm V} {q : V → Option V} {v u : V} :
    pull σ q v = some u ↔ q (σ v) = some (σ u) := by
  unfold pull
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨w, h, rfl⟩; rw [h, Equiv.apply_symm_apply]
  · exact fun h => ⟨_, h, Equiv.symm_apply_apply _ _⟩

theorem pull_none {σ : Equiv.Perm V} {q : V → Option V} {v : V} : pull σ q v = none ↔ q (σ v) = none := by
  unfold pull; exact Option.map_eq_none_iff

theorem pull_rt {σ : Equiv.Perm V} {q : V → Option V} {o : V} (H : RT q o) : RT (pull σ q) (σ.symm o) where
  acyc := Subrelation.wf (fun {a b} h => pull_some.1 h) (InvImage.wf σ H.acyc)
  root := by rw [pull_none, Equiv.apply_symm_apply]; exact H.root
  uniq v hv := by rw [Equiv.eq_symm_apply]; exact H.uniq _ (pull_none.1 hv)

theorem pull_pull (σ : Equiv.Perm V) (q : V → Option V) : pull σ.symm (pull σ q) = q := by
  funext v
  cases h : q v with
  | none => rw [pull_none, pull_none, Equiv.apply_symm_apply, h]
  | some u => rw [pull_some, pull_some, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]

theorem pull_adj {σ : Equiv.Perm V} {q : V → Option V} {o : V} (H : RT q o) {u v : V} :
    (gr (pull σ q)).Adj u v ↔ (gr q).Adj (σ u) (σ v) := by
  rw [(pull_rt H).adj, H.adj, pull_some, pull_some]

theorem cj_apply (σ : Equiv.Perm V) (v : V) : cj opp σ (σ v) = σ (opp v) := by
  rw [cj, Equiv.symm_apply_apply]

theorem pull_legal {σ : Equiv.Perm V} {q : V → Option V} {o : V} (H : RT q o)
    (h : Legal opp (gr (pull σ q))) : Legal (cj opp σ) (gr q) := by
  refine ⟨H.isTree, fun v hv => ?_⟩
  obtain ⟨u, rfl⟩ := σ.surjective v
  rw [cj_apply] at hv
  exact h.noOpp u ((pull_adj H).2 hv)

theorem pull_frame {ι : Type} [DecidableEq ι] {σ : Equiv.Perm V} {u : V} {f : V → ι → ℤ}
    (h : IsFrame (cj opp σ) (σ u) f) : IsFrame opp u fun v => f (σ v) where
  self := h.self
  neg v := by rw [← cj_apply]; exact h.neg _
  axis v h1 h2 := h.axis _ (fun e => h1 (σ.injective e)) fun e => h2 (σ.injective (by rw [e, cj_apply]))
  inj v w h1 h2 e := σ.injective (h.inj _ _ (fun e => h1 (σ.injective e))
    (fun e => h2 (σ.injective (by rw [e, cj_apply]))) e)

theorem pull_good {ι : Type} [DecidableEq ι] {M : ℕ} {σ : Equiv.Perm V} {q : V → Option V} {o : V} (H : RT q o)
    (h : Good ι M q (cj opp σ)) : Good ι M (pull σ q) opp := by
  obtain ⟨R, c, φ, h⟩ := h
  refine ⟨⟨fun v => R.pos (σ v), fun u v => R.face (σ u) (σ v), fun u => pull_frame (R.frame _),
    fun u v e => R.step _ _ ((pull_adj H).1 e), fun u v e => ?_⟩, c, φ, fun z => ?_⟩
  · funext w
    rw [R.roll _ _ ((pull_adj H).1 e)]
    unfold turn
    simp only [cj_apply, σ.injective.eq_iff]
  · obtain ⟨v, h1, h2⟩ := h z
    refine ⟨σ.symm v, by simpa using h1, fun w hw => ?_⟩
    rw [Equiv.eq_symm_apply]; exact h2 _ hw

theorem fixed_pairing [Nonempty V] (P : (V → Option V) → (V → V) → Prop)
    (hP : ∀ q o (σ : Equiv.Perm V), RT q o → P (pull σ q) opp → P q (cj opp σ)) :
    (#((rootedTrees V).filter fun q => P q opp) : ℝ) ≤
      Pr opp P * (Fintype.card V : ℝ) ^ (Fintype.card V - 1) := by
  have h1 : ∀ σ : Equiv.Perm V, #((rootedTrees V).filter fun q => P q opp) ≤
      #((rootedTrees V).filter fun q => P q (cj opp σ)) := by
    intro σ
    refine Finset.card_le_card_of_injOn (pull σ.symm) ?_ ?_
    · intro q hq
      obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hq)
      obtain ⟨o, H⟩ := mem_rooted.1 a
      have H' := pull_rt (σ := σ.symm) H
      refine mem_coe.2 (mem_filter.2 ⟨mem_rooted.2 ⟨_, H'⟩, hP _ _ σ H' ?_⟩)
      have := pull_pull σ.symm q
      rw [Equiv.symm_symm] at this
      rw [this]; exact b
    · intro q _ q' _ e
      have h := congrArg (pull σ) e
      have := pull_pull σ.symm q
      have h' := pull_pull σ.symm q'
      rw [Equiv.symm_symm] at this h'
      rwa [this, h'] at h
  unfold Pr Ex
  rw [div_mul_cancel₀ _ total_pos.ne']
  have h2 : ∑ q ∈ rootedTrees V, mean (unif (Equiv.Perm V)) (fun σ => if P q (cj opp σ) then (1 : ℝ) else 0) =
      mean (unif (Equiv.Perm V)) fun σ => (#((rootedTrees V).filter fun q => P q (cj opp σ)) : ℝ) := by
    unfold mean
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum, Finset.sum_boole]
  rw [h2, ← mean_const' (unif (Equiv.Perm V)) (#((rootedTrees V).filter fun q => P q opp) : ℝ)]
  exact mean_mono' _ fun σ => Nat.cast_le.2 (h1 σ)

/-! ### Rooted trees and trees -/

theorem gr_inj {q q' : V → Option V} {o : V} (H : RT q o) (H' : RT q' o) (h : gr q = gr q') : q = q' := by
  funext v
  refine H.induct (P := fun v => q v = q' v) (by rw [H.root, H'.root]) (fun v u hv ih => ?_) v
  have h1 : (gr q').Adj v u := h ▸ H.adj.2 (Or.inl hv)
  rcases H'.adj.1 h1 with h2 | h2
  · rw [hv, h2]
  · rw [← ih] at h2
    exact absurd (Le.parent h2) (H.not_le_parent hv)

/-- Every tree can be rooted at every vertex. -/
theorem exists_root {T : SimpleGraph V} (hT : T.IsTree) (o : V) : ∃ q, RT q o ∧ gr q = T := by
  have hc := hT.connected
  have hstep : ∀ v, v ≠ o → ∃ u, T.Adj v u ∧ T.dist u o < T.dist v o := by
    intro v hv
    obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist v o
    cases w with
    | nil => exact absurd rfl hv
    | @cons _ u _ h w =>
      refine ⟨u, h, ?_⟩
      have := SimpleGraph.dist_le w
      rw [SimpleGraph.Walk.length_cons] at hw; omega
  let q : V → Option V := fun v => if h : v ≠ o then some (hstep v h).choose else none
  have hq : ∀ v u, q v = some u → T.Adj v u ∧ T.dist u o < T.dist v o := by
    intro v u h
    by_cases hv : v ≠ o
    · simp only [q, dif_pos hv] at h
      cases h; exact (hstep v hv).choose_spec
    · simp only [q, dif_neg hv] at h; cases h
  have H : RT q o := by
    refine ⟨Subrelation.wf (fun {a b} h => (hq b a h).2) (measure fun v => T.dist v o).wf, by simp [q],
      fun v hv => ?_⟩
    by_contra hne
    simp only [q, dif_pos (show v ≠ o from hne)] at hv; cases hv
  refine ⟨q, H, ?_⟩
  have hle : gr q ≤ T := fun u v h => by
    rcases H.adj.1 h with h | h
    · exact (hq _ _ h).1
    · exact (hq _ _ h).1.symm
  have e1 := H.isTree.card_edgeFinset
  have e2 := hT.card_edgeFinset
  have hsub : (gr q).edgeFinset ⊆ T.edgeFinset := SimpleGraph.edgeFinset_mono hle
  exact SimpleGraph.edgeFinset_inj.1 (Finset.eq_of_subset_of_card_le hsub (by omega))

theorem trees_le_rooted (P : SimpleGraph V → Prop) :
    #((univ : Finset (SimpleGraph V)).filter fun T => T.IsTree ∧ P T) * Fintype.card V ≤
      #((rootedTrees V).filter fun q => P (gr q)) := by
  have hex : ∀ z : SimpleGraph V × V, ∃ q, z.1.IsTree → RT q z.2 ∧ gr q = z.1 := fun z => by
    by_cases h : z.1.IsTree
    · obtain ⟨q, hq⟩ := exists_root h z.2; exact ⟨q, fun _ => hq⟩
    · exact ⟨fun _ => none, fun h' => absurd h' h⟩
  choose f hf using hex
  rw [← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro z hz
    obtain ⟨-, a, b⟩ := mem_filter.1 (mem_product.1 (mem_coe.1 hz)).1
    obtain ⟨h1, h2⟩ := hf z a
    exact mem_coe.2 (mem_filter.2 ⟨mem_rooted.2 ⟨_, h1⟩, by rw [h2]; exact b⟩)
  · intro z hz z' hz' e
    obtain ⟨-, a, -⟩ := mem_filter.1 (mem_product.1 (mem_coe.1 hz)).1
    obtain ⟨-, a', -⟩ := mem_filter.1 (mem_product.1 (mem_coe.1 hz')).1
    obtain ⟨h1, h2⟩ := hf z a
    obtain ⟨h1', h2'⟩ := hf z' a'
    refine Prod.ext (by rw [← h2, ← h2', e]) (h1'.uniq _ ?_)
    rw [← e]; exact h1.root

theorem rooted_le_trees [Nonempty V] (P : SimpleGraph V → Prop) :
    #((rootedTrees V).filter fun q => P (gr q)) ≤
      #((univ : Finset (SimpleGraph V)).filter fun T => T.IsTree ∧ P T) * Fintype.card V := by
  have hex : ∀ q : V → Option V, ∃ o, q ∈ rootedTrees V → RT q o := fun q => by
    by_cases h : q ∈ rootedTrees V
    · obtain ⟨o, ho⟩ := mem_rooted.1 h; exact ⟨o, fun _ => ho⟩
    · exact ⟨Classical.arbitrary V, fun h' => absurd h' h⟩
  choose f hf using hex
  rw [← Finset.card_univ (α := V), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun q => (gr q, f q)) ?_ ?_
  · intro q hq
    obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hq)
    exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (hf q a).isTree, b⟩, mem_univ _⟩)
  · intro q hq q' hq' e
    obtain ⟨a, -⟩ := mem_filter.1 (mem_coe.1 hq)
    obtain ⟨a', -⟩ := mem_filter.1 (mem_coe.1 hq')
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact gr_inj (hf q a) (e2 ▸ hf q' a') e1

/-! ### The theorems -/

/-- Every way to roll the cube along `T` has an affine labelling modulo `M` that meets each slot once. -/
def HasLabelling (ι : Type) [DecidableEq ι] (M : ℕ) (opp : V → V) (T : SimpleGraph V) : Prop :=
  ∀ R : Rolling opp T ι, ∃ (c : ZMod M) (φ : (ι → ℤ) →+ ZMod M), SlotOnce fun v => c + φ (R.pos v)

/-- The trees that never join opposite facets: the spanning trees of the facet graph. -/
def legalTrees (opp : V → V) : Finset (SimpleGraph V) := univ.filter (Legal opp)

theorem legal_gr {q : V → Option V} {o : V} (H : RT q o) (hopp : IsPairing opp) (h : NoOpp opp q) :
    Legal opp (gr q) := by
  refine ⟨H.isTree, fun v hv => ?_⟩
  rcases H.adj.1 hv with h1 | h1
  · exact h v h1
  · exact h (opp v) (by rw [h1, hopp.invol])

theorem labelling_eps {ε : ℝ} (hε : 0 < ε) : ∃ d0 : ℕ, ∀ d ≥ d0, ∀ {V : Type} [Fintype V] {opp : V → V},
    Fintype.card V = 2 * d → IsPairing opp →
      (#((legalTrees opp).filter fun T => ¬ HasLabelling (Fin (d - 1)) (4 * d) opp T) : ℝ) ≤
        ε * #(legalTrees opp) := by
  obtain ⟨ε', h1, h2, h3⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ 1 ∧ 12 * ε' * 9 ≤ ε :=
    ⟨min 1 (ε / 108), by positivity, min_le_left _ _, by linarith [min_le_right 1 (ε / 108)]⟩
  obtain ⟨N0, hN0⟩ := almost_all h1 h2
  refine ⟨max N0 2, fun d hd V _ opp hV hopp => ?_⟩
  have hd1 : N0 ≤ d := (le_max_left _ _).trans hd
  have hd2 : 2 ≤ d := (le_max_right _ _).trans hd
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hp := hN0 (2 * d) (by omega) (opp := opp) (ι := Fin (d - 1)) hV (by rw [Fintype.card_fin]; omega) hopp
  rw [show 2 * (2 * d) = 4 * d by ring] at hp
  have hT := total_pos (V := V)
  have hNp : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have a1 := fixed_pairing (opp := opp) (fun q μ => Legal μ (gr q) ∧ ¬ Good (Fin (d - 1)) (4 * d) q μ)
    fun q o σ H h => ⟨pull_legal H h.1, fun hg => h.2 (pull_good H hg)⟩
  -- bad trees
  have a2 : (#((legalTrees opp).filter fun T => ¬ HasLabelling (Fin (d - 1)) (4 * d) opp T) : ℝ) *
      Fintype.card V ≤ #((rootedTrees V).filter fun q => Legal opp (gr q) ∧
        ¬ Good (Fin (d - 1)) (4 * d) q opp) := by
    have h := trees_le_rooted (V := V) fun T => Legal opp T ∧ ¬ HasLabelling (Fin (d - 1)) (4 * d) opp T
    refine le_trans (le_trans (le_of_eq ?_) (Nat.cast_le.2 h)) (Nat.cast_le.2 (Finset.card_le_card ?_))
    · push_cast
      congr 2
      refine congrArg _ ?_
      ext T
      simp only [legalTrees, mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.1.tree, h⟩, fun h => h.2⟩
    · intro q hq
      simp only [mem_filter] at hq ⊢
      obtain ⟨b1, b2, b3⟩ := hq
      obtain ⟨o, H⟩ := mem_rooted.1 b1
      exact ⟨b1, b2, fun ⟨R, hg⟩ => b3 fun R' => slotOnce_transfer H R R' hg⟩
  -- legal trees
  have a3 : exp (-2) * (Fintype.card V : ℝ) ^ (Fintype.card V - 1) ≤ #(legalTrees opp) * Fintype.card V := by
    refine (legal_many hopp (by omega)).trans ?_
    have h := rooted_le_trees (V := V) (Legal opp)
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun q hq => ?_)) (le_trans (Nat.cast_le.2 h) (le_of_eq ?_))
    · obtain ⟨b1, b2⟩ := mem_filter.1 hq
      obtain ⟨o, H⟩ := mem_rooted.1 b1
      exact mem_filter.2 ⟨b1, legal_gr H hopp b2⟩
    · push_cast
      congr 2
      refine congrArg _ ?_
      ext T
      simp only [legalTrees, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.tree, h⟩⟩
  have a4 : (1 : ℝ) / 9 ≤ exp (-2) := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (exp_pos _) ?_
    calc exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 2 := by gcongr; exact Real.exp_one_lt_d9.le
      _ ≤ 9 := by norm_num
  refine le_of_mul_le_mul_right ?_ hNp
  calc _ ≤ 12 * ε' * (Fintype.card V : ℝ) ^ (Fintype.card V - 1) := a2.trans (le_trans (by convert a1) (mul_le_mul_of_nonneg_right hp hT.le))
    _ = 12 * ε' * 9 * (1 / 9 * (Fintype.card V : ℝ) ^ (Fintype.card V - 1)) := by ring
    _ ≤ ε * (exp (-2) * (Fintype.card V : ℝ) ^ (Fintype.card V - 1)) := by gcongr
    _ ≤ ε * (#(legalTrees opp) * Fintype.card V) := by gcongr
    _ = _ := by ring

/-- The facets of the `d`-cube: for each coordinate two opposite ones. -/
def Facet (d : ℕ) : Type := Fin d × Bool

instance (d : ℕ) : Fintype (Facet d) := inferInstanceAs (Fintype (Fin d × Bool))

theorem card_facet (d : ℕ) : Fintype.card (Facet d) = 2 * d := by
  change Fintype.card (Fin d × Bool) = _
  simp [mul_comm]

/-- The facet opposite to a facet of the `d`-cube. -/
def facetOpp {d : ℕ} (v : Facet d) : Facet d := (v.1, !v.2)

theorem facetOpp_pairing {d : ℕ} : IsPairing (facetOpp (d := d)) where
  invol v := Prod.ext rfl (Bool.not_not v.2)
  ne v h := by
    have : (!v.2) = v.2 := congrArg Prod.snd h
    simp at this

/-- The spanning trees of the facet graph of the `d`-cube. -/
def facetTrees (d : ℕ) : Finset (SimpleGraph (Facet d)) := legalTrees facetOpp

theorem tendsto_ratio {A : (d : ℕ) → SimpleGraph (Facet d) → Prop}
    (h : ∀ ε > (0 : ℝ), ∃ d0 : ℕ, ∀ d ≥ d0,
      (#((facetTrees d).filter fun T => ¬ A d T) : ℝ) ≤ ε * #(facetTrees d))
    (hpos : ∀ᶠ d in atTop, 0 < #(facetTrees d)) :
    Tendsto (fun d => (#((facetTrees d).filter (A d)) : ℝ) / #(facetTrees d)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨d0, h0⟩ := h (ε / 2) (by positivity)
  obtain ⟨d1, h1⟩ := eventually_atTop.1 hpos
  refine ⟨max d0 d1, fun d hd => ?_⟩
  have h2 := h0 d ((le_max_left _ _).trans hd.le)
  have h3 : (0 : ℝ) < #(facetTrees d) := by exact_mod_cast h1 d ((le_max_right _ _).trans hd.le)
  have h4 : (#((facetTrees d).filter (A d)) : ℝ) + #((facetTrees d).filter fun T => ¬ A d T) = #(facetTrees d) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := facetTrees d) (A d)
  rw [Real.dist_eq, abs_lt]
  have h5 : (#((facetTrees d).filter (A d)) : ℝ) / #(facetTrees d) - 1 =
      -(#((facetTrees d).filter fun T => ¬ A d T) : ℝ) / #(facetTrees d) := by
    rw [div_sub_one h3.ne']; congr 1; linarith
  have h6 : (#((facetTrees d).filter fun T => ¬ A d T) : ℝ) / #(facetTrees d) ≤ ε / 2 := by
    rw [div_le_iff₀ h3]; exact h2
  have h7 : 0 ≤ (#((facetTrees d).filter fun T => ¬ A d T) : ℝ) / #(facetTrees d) := by positivity
  rw [h5, neg_div]
  constructor <;> linarith

theorem facetTrees_pos : ∀ᶠ d in atTop, 0 < #(facetTrees d) := by
  filter_upwards [eventually_ge_atTop 2] with d hd
  haveI : Nonempty (Facet d) := ⟨(⟨0, by omega⟩, false)⟩
  have hV : Fintype.card (Facet d) = 2 * d := card_facet d
  have h1 := legal_many (V := Facet d) (μ := facetOpp) facetOpp_pairing (by omega)
  have h2 : (0 : ℝ) < #((rootedTrees (Facet d)).filter (NoOpp facetOpp)) :=
    lt_of_lt_of_le (mul_pos (exp_pos _) total_pos) h1
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (by exact_mod_cast h2 : 0 < #((rootedTrees (Facet d)).filter (NoOpp facetOpp)))
  obtain ⟨b1, b2⟩ := mem_filter.1 hq
  obtain ⟨o, H⟩ := mem_rooted.1 b1
  exact Finset.card_pos.2 ⟨gr q, mem_filter.2 ⟨mem_univ _, legal_gr H facetOpp_pairing b2⟩⟩

/-- **Theorem 1.3.** For all but a vanishing proportion of the spanning trees of the facet graph of the
`d`-cube, the unfolding has an affine labelling modulo `4 d` that meets every slot exactly once. -/
theorem almost_every_unfolding_has_labelling :
    Tendsto (fun d => (#((facetTrees d).filter fun T => HasLabelling (Fin (d - 1)) (4 * d) facetOpp T) : ℝ) /
      #(facetTrees d)) atTop (𝓝 1) := by
  refine tendsto_ratio (fun ε hε => ?_) facetTrees_pos
  obtain ⟨d0, h⟩ := labelling_eps hε
  exact ⟨d0, fun d hd => h d hd (card_facet d) facetOpp_pairing⟩

/-- **Theorem 1.1.** For all but a vanishing proportion of the spanning trees of the facet graph of the
`d`-cube, `ℝ ^ (d - 1)` is tiled by translates of the unfolding `P` and of `-P`. -/
theorem almost_every_unfolding_tiles :
    Tendsto (fun d => (#((facetTrees d).filter fun T => ∀ R : Rolling facetOpp T (Fin (d - 1)), Tiles R.pos) : ℝ) /
      #(facetTrees d)) atTop (𝓝 1) := by
  refine tendsto_ratio (fun ε hε => ?_) facetTrees_pos
  obtain ⟨d0, h⟩ := labelling_eps hε
  refine ⟨d0, fun d hd => le_trans (Nat.cast_le.2 (Finset.card_le_card fun T hT => ?_))
    (h d hd (card_facet d) facetOpp_pairing)⟩
  obtain ⟨a, b⟩ := mem_filter.1 hT
  refine mem_filter.2 ⟨a, fun hL => b fun R => ?_⟩
  obtain ⟨c, φ, hs⟩ := hL R
  exact tiles_of_slotOnce ⟨2 * d, by ring⟩ R.pos c φ hs

end CubeTiling

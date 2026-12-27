import LeanProofs.CubeTiling.Orbits

/-!
# Trees preserved by a permutation with a fixed point (Section 12)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {opp : V → V} {γ : Equiv.Perm V}

/-- The fixed points. -/
def fxd (γ : Equiv.Perm V) : Finset V := univ.filter fun v => γ v = v

theorem mem_fxd {v : V} : v ∈ fxd γ ↔ γ v = v := by simp [fxd]

/-- Opposite facets among the fixed ones. -/
def oppD (hγ : γ ∈ syms opp) : fxd γ → fxd γ := fun v =>
  ⟨opp v, mem_fxd.2 (by rw [mem_syms.1 hγ, mem_fxd.1 v.2])⟩

theorem oppD_pairing (hopp : IsPairing opp) (hγ : γ ∈ syms opp) : IsPairing (oppD hγ) where
  invol v := Subtype.ext (hopp.invol v)
  ne v h := hopp.ne v (congrArg Subtype.val h)

theorem eqv_of_pull {q : V → Option V} (h : pull γ q = q) (v : V) : q (γ v) = (q v).map γ := by
  have := congrFun h v
  rw [← this, pull, Option.map_map]
  simp

theorem fix_structure {T : SimpleGraph V} (hT : T.IsTree) (h : act γ T = T) {r : V} (hr : r ∈ fxd γ) :
    ∃ q, RT q r ∧ gr q = T ∧ (∀ v, q (γ v) = (q v).map γ) ∧ RT (rs q (fxd γ)) ⟨r, hr⟩ := by
  obtain ⟨q, H, rfl⟩ := exists_root hT r
  have H' : RT (pull γ q) r := by
    have := pull_rt (σ := γ) H
    rwa [show γ.symm r = r by rw [Equiv.symm_apply_eq, mem_fxd.1 hr]] at this
  have he := eqv_of_pull (gr_inj H' H (gr_pull H h))
  refine ⟨q, H, rfl, he, rs_rooted H.acyc hr (fun x hx hne => ?_) fun u hu => ?_⟩
  · obtain ⟨u, hu⟩ := H.exists_parent hne
    refine ⟨u, mem_fxd.2 ?_, hu⟩
    have h1 := he x
    rw [mem_fxd.1 hx, hu] at h1
    exact (Option.some.inj h1).symm
  · rw [H.root] at hu; cases hu

/-- The code of a preserved tree: the tree on the fixed points and the parents of the representatives. -/
theorem exists_code (r : V) (hr : r ∈ fxd γ) : ∃ Φ : SimpleGraph V → SimpleGraph (fxd γ) × (reps γ → V),
    Set.InjOn Φ {T | T.IsTree ∧ act γ T = T} ∧ ∀ T, T.IsTree → act γ T = T → (Φ T).1.IsTree ∧
      (∀ hγ : γ ∈ syms opp, Legal opp T → Legal (oppD hγ) (Φ T).1) := by
  have hex : ∀ T : SimpleGraph V, ∃ q, T.IsTree ∧ act γ T = T → RT q r ∧ gr q = T ∧
      (∀ v, q (γ v) = (q v).map γ) ∧ RT (rs q (fxd γ)) ⟨r, hr⟩ := fun T => by
    by_cases h : T.IsTree ∧ act γ T = T
    · obtain ⟨q, hq⟩ := fix_structure h.1 h.2 hr; exact ⟨q, fun _ => hq⟩
    · exact ⟨fun _ => none, fun h' => absurd h' h⟩
  choose q hq using hex
  refine ⟨fun T => (gr (rs (q T) (fxd γ)), fun s => (q T s).getD r), ?_, ?_⟩
  · intro T hT T' hT' e
    obtain ⟨h1, h2, h3, h4⟩ := hq T hT
    obtain ⟨h1', h2', h3', h4'⟩ := hq T' hT'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e3 := gr_inj h4 h4' e1
    rw [← h2, ← h2']
    congr 1
    funext v
    by_cases hv : γ v = v
    · by_cases hvr : v = r
      · rw [hvr, h1.root, h1'.root]
      · obtain ⟨u, hu⟩ := h1.exists_parent hvr
        have hu' : u ∈ fxd γ := by
          have h5 := h3 v
          rw [hv, hu] at h5; exact mem_fxd.2 (Option.some.inj h5).symm
        have h6 : rs (q T) (fxd γ) ⟨v, mem_fxd.2 hv⟩ = some ⟨u, hu'⟩ := rs_some.2 hu
        rw [e3] at h6
        rw [hu]; exact (rs_some.1 h6).symm
    · refine eqv_ext h3 h3' (fun s hs => ?_) hv
      have hsr : s ≠ r := fun e => (mem_filter.1 hs).2.1 (by rw [e]; exact mem_fxd.1 hr)
      obtain ⟨u, hu⟩ := h1.exists_parent hsr
      obtain ⟨u', hu'⟩ := h1'.exists_parent hsr
      have h5 := congrFun e2 ⟨s, hs⟩
      simp only [hu, hu', Option.getD_some] at h5
      rw [hu, hu', h5]
  · intro T h1 h2
    obtain ⟨a1, a2, a3, a4⟩ := hq T ⟨h1, h2⟩
    refine ⟨a4.isTree, fun hγ hL => ⟨a4.isTree, fun v hv => hL.noOpp v ?_⟩⟩
    rw [← a2, a1.adj]
    rcases a4.adj.1 hv with h | h
    · exact Or.inl (rs_some.1 h)
    · exact Or.inr (rs_some.1 h)

theorem mem_trees {W : Type} [Fintype W] {T : SimpleGraph W} : T ∈ trees W ↔ T.IsTree := by simp [trees]

theorem mem_legal {W : Type} [Fintype W] {μ : W → W} {T : SimpleGraph W} : T ∈ legalTrees μ ↔ Legal μ T := by
  simp [legalTrees]

/-- An injection into a product of two finite sets. -/
theorem card_code {A X Y : Type} {s : Finset A} {t : Finset X} {u : Finset Y} (Φ : A → X × Y)
    (h1 : ∀ a ∈ s, (Φ a).1 ∈ t) (h2 : ∀ a ∈ s, (Φ a).2 ∈ u) (h : ∀ a ∈ s, ∀ b ∈ s, Φ a = Φ b → a = b) :
    #s ≤ #t * #u := by
  rw [← Finset.card_product]
  exact Finset.card_le_card_of_injOn Φ (fun a ha => mem_coe.2 (mem_product.2 ⟨h1 a ha, h2 a ha⟩))
    fun a ha b hb e => h a ha b hb e

/-- Few trees are preserved. -/
theorem fixed_upper {r : V} (hr : r ∈ fxd γ) :
    #((trees V).filter fun T => act γ T = T) ≤ #(trees (fxd γ)) * Fintype.card V ^ #(reps γ) := by
  obtain ⟨Φ, h1, h2⟩ := exists_code (opp := id) r hr
  have hu : #(univ : Finset (reps γ → V)) = Fintype.card V ^ #(reps γ) := by simp
  have hm : ∀ T ∈ (trees V).filter fun T => act γ T = T, T.IsTree ∧ act γ T = T := fun T hT => by
    rw [mem_filter, mem_trees] at hT; exact hT
  rw [← hu]
  refine card_code Φ (fun T hT => ?_) (fun T _ => mem_univ _) fun T hT T' hT' e => h1 (hm T hT) (hm T' hT') e
  rw [mem_trees]; exact (h2 T (hm T hT).1 (hm T hT).2).1

/-- Most preserved legal trees hang all moved points from fixed ones. -/
theorem legal_upper (hγ : γ ∈ syms opp) {r : V} (hr : r ∈ fxd γ) :
    #((legalTrees opp).filter fun T => act γ T = T) ≤ #(legalTrees (oppD hγ)) * #(fxd γ) ^ #(reps γ) +
      #(trees (fxd γ)) * (Fintype.card V ^ #(reps γ) - #(fxd γ) ^ #(reps γ)) := by
  obtain ⟨Φ, h1, h2⟩ := exists_code (opp := opp) r hr
  obtain ⟨G, hGm⟩ : ∃ G : Finset (reps γ → V), G = Fintype.piFinset fun _ => fxd γ := ⟨_, rfl⟩
  have hG : #G = #(fxd γ) ^ #(reps γ) := by rw [hGm]; simp [Fintype.card_piFinset]
  have hG' : #(univ \ G) = Fintype.card V ^ #(reps γ) - #(fxd γ) ^ #(reps γ) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hG]; simp
  have hm : ∀ T ∈ (legalTrees opp).filter fun T => act γ T = T, Legal opp T ∧ act γ T = T := fun T hT => by
    rw [mem_filter, mem_legal] at hT; exact hT
  obtain ⟨S, hS⟩ : ∃ S, S = (legalTrees opp).filter fun T => act γ T = T := ⟨_, rfl⟩
  rw [← hS] at hm ⊢
  rw [← hG', ← hG, ← Finset.card_filter_add_card_filter_not (s := S) (fun T => (Φ T).2 ∈ G)]
  have hinj : ∀ T ∈ S, ∀ T' ∈ S, Φ T = Φ T' → T = T' := fun T hT T' hT' e =>
    h1 ⟨(hm T hT).1.tree, (hm T hT).2⟩ ⟨(hm T' hT').1.tree, (hm T' hT').2⟩ e
  refine Nat.add_le_add ?_ ?_
  · refine card_code Φ (fun T hT => ?_) (fun T hT => (mem_filter.1 hT).2) fun T hT T' hT' e =>
      hinj T (mem_filter.1 hT).1 T' (mem_filter.1 hT').1 e
    have := hm T (mem_filter.1 hT).1
    rw [mem_legal]; exact (h2 T this.1.tree this.2).2 hγ this.1
  · refine card_code Φ (fun T hT => ?_) (fun T hT => mem_sdiff.2 ⟨mem_univ _, (mem_filter.1 hT).2⟩)
      fun T hT T' hT' e => hinj T (mem_filter.1 hT).1 T' (mem_filter.1 hT').1 e
    have := hm T (mem_filter.1 hT).1
    rw [mem_trees]; exact (h2 T this.1.tree this.2).1

/-- Hang the moved points from fixed ones. -/
def hang (p : fxd γ → Option (fxd γ)) (g : reps γ → fxd γ) (v : V) : Option V :=
  if h : γ v = v then (p ⟨v, mem_fxd.2 h⟩).map Subtype.val else some (g ⟨crep γ v, crep_mem h⟩)

theorem hang_fix {p : fxd γ → Option (fxd γ)} {g : reps γ → fxd γ} (v : fxd γ) :
    hang p g v = (p v).map Subtype.val := by
  rw [hang, dif_pos (mem_fxd.1 v.2)]

theorem hang_mv {p : fxd γ → Option (fxd γ)} {g : reps γ → fxd γ} {v : V} (h : γ v ≠ v) :
    hang p g v = some (g ⟨crep γ v, crep_mem h⟩ : V) := by rw [hang, dif_neg h]

theorem hang_rt {p : fxd γ → Option (fxd γ)} {g : reps γ → fxd γ} {r : fxd γ} (H : RT p r) :
    RT (hang p g) (r : V) := by
  have h1 : ∀ v : fxd γ, Acc (fun a b => hang p g b = some a) (v : V) := by
    intro v
    induction v using H.acyc.induction with
    | _ v ih =>
      refine ⟨_, fun a ha => ?_⟩
      rw [hang_fix] at ha
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ha
      exact ih u hu
  refine ⟨⟨fun v => ?_⟩, by rw [hang_fix, H.root]; rfl, fun v hv => ?_⟩
  · by_cases h : γ v = v
    · exact h1 ⟨v, mem_fxd.2 h⟩
    · refine ⟨_, fun a ha => ?_⟩
      rw [hang_mv h] at ha
      cases ha; exact h1 _
  · by_cases h : γ v = v
    · have := hang_fix (p := p) (g := g) ⟨v, mem_fxd.2 h⟩
      rw [hv] at this
      exact congrArg Subtype.val (H.uniq _ (Option.map_eq_none_iff.1 this.symm))
    · rw [hang_mv h] at hv; cases hv

theorem hang_eqv {p : fxd γ → Option (fxd γ)} {g : reps γ → fxd γ} (v : V) :
    hang p g (γ v) = (hang p g v).map γ := by
  by_cases h : γ v = v
  · rw [h, hang_fix (p := p) (g := g) ⟨v, mem_fxd.2 h⟩]
    cases p ⟨v, mem_fxd.2 h⟩ with
    | none => rfl
    | some u => exact congrArg some (mem_fxd.1 u.2).symm
  · have h' : γ (γ v) ≠ γ v := fun e => h (γ.injective e)
    rw [hang_mv h, hang_mv h']
    simp only [crep_map, Option.map_some]
    exact congrArg some (mem_fxd.1 (g _).2).symm

theorem act_of_eqv {q : V → Option V} {o : V} (H : RT q o) (h : ∀ v, q (γ v) = (q v).map γ) :
    act γ (gr q) = gr q := by
  have hs : ∀ u v, q (γ u) = some (γ v) ↔ q u = some v := fun u v => by
    rw [h, Option.map_eq_some_iff]
    exact ⟨fun ⟨a, h1, h2⟩ => by rw [h1, γ.injective h2], fun h => ⟨v, h, rfl⟩⟩
  ext u v
  obtain ⟨u, rfl⟩ := γ.surjective u
  obtain ⟨v, rfl⟩ := γ.surjective v
  rw [act_adj, H.adj, H.adj, hs, hs]

theorem legal_lower (hopp : IsPairing opp) (hγ : γ ∈ syms opp) {r : V} (hr : r ∈ fxd γ) :
    #(legalTrees (oppD hγ)) * #(fxd γ) ^ #(reps γ) ≤ #((legalTrees opp).filter fun T => act γ T = T) := by
  have hex : ∀ T : SimpleGraph (fxd γ), ∃ p, T.IsTree → RT p ⟨r, hr⟩ ∧ gr p = T := fun T => by
    by_cases h : T.IsTree
    · obtain ⟨p, hp⟩ := exists_root h ⟨r, hr⟩; exact ⟨p, fun _ => hp⟩
    · exact ⟨fun _ => none, fun h' => absurd h' h⟩
  choose p hp using hex
  have : #(legalTrees (oppD hγ)) * #(fxd γ) ^ #(reps γ) =
      #(legalTrees (oppD hγ) ×ˢ (univ : Finset (reps γ → fxd γ))) := by rw [Finset.card_product]; simp
  rw [this]
  refine Finset.card_le_card_of_injOn (fun z => gr (hang (p z.1) z.2)) ?_ ?_
  · intro z hz
    have hL := mem_legal.1 (mem_product.1 (mem_coe.1 hz)).1
    obtain ⟨h1, h2⟩ := hp z.1 hL.tree
    have H := hang_rt (g := z.2) h1
    refine mem_coe.2 (mem_filter.2 ⟨mem_legal.2 (legal_gr H hopp fun v hv => ?_), act_of_eqv H hang_eqv⟩)
    by_cases h : γ v = v
    · rw [hang_fix (g := z.2) ⟨v, mem_fxd.2 h⟩] at hv
      obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.1 hv
      refine hL.noOpp ⟨v, mem_fxd.2 h⟩ ?_
      rw [← h2, h1.adj]
      left; rw [hu]; exact congrArg some (Subtype.ext e)
    · rw [hang_mv h] at hv
      have h3 := mem_fxd.1 (z.2 ⟨crep γ v, crep_mem h⟩).2
      rw [Option.some.inj hv, mem_syms.1 hγ] at h3
      exact h (by rw [← hopp.invol (γ v), h3, hopp.invol])
  · intro z hz z' hz' e
    have hL := mem_legal.1 (mem_product.1 (mem_coe.1 hz)).1
    have hL' := mem_legal.1 (mem_product.1 (mem_coe.1 hz')).1
    obtain ⟨h1, h2⟩ := hp z.1 hL.tree
    obtain ⟨h1', h2'⟩ := hp z'.1 hL'.tree
    have e1 := gr_inj (hang_rt (g := z.2) h1) (hang_rt (g := z'.2) h1') e
    refine Prod.ext ?_ (funext fun s => ?_)
    · rw [← h2, ← h2']
      congr 1
      funext v
      have := congrFun e1 v
      rw [hang_fix, hang_fix] at this
      exact Option.map_injective Subtype.val_injective this
    · obtain ⟨s, hs⟩ := s
      obtain ⟨-, a, b⟩ := mem_filter.1 hs
      have := congrFun e1 s
      rw [hang_mv a, hang_mv a] at this
      simp only [b] at this
      exact Subtype.ext (Option.some.inj this)

/-- Cayley's formula. -/
theorem card_trees [Nonempty V] : #(trees V) * Fintype.card V = Fintype.card V ^ (Fintype.card V - 1) := by
  rw [← card_rooted (V := V)]
  have h1 := trees_le_rooted (V := V) fun _ => True
  have h2 := rooted_le_trees (V := V) fun _ => True
  simp only [and_true, Finset.filter_true] at h1 h2
  exact le_antisymm h1 h2

end CubeTiling

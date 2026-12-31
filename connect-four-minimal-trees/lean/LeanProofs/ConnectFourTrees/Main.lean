import LeanProofs.ConnectFourTrees.Case2d

/-!
# The induction theorem

On a tree, a connected board `U` none of whose proper connected sub-boards wins W from scratch
is good: for every set of Alice marks, a Maker-Breaker win is a strong first-player win.

The step: a quick position wins at once; if every target meets the marks the two games agree;
adjacent marks are `adj_case`. Otherwise a free target exists. Pairing across its middle edge
chooses a root `r` with a live neighbour, and `x` is a live vertex of least `mu`. Case 1 (marked
parent) and Case 2 (free parent) finish.
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A free neighbour `v` of the root whose side wins W with `v` given is live. -/
lemma live_of_side (hG : G.IsTree) {U A : Finset V} (hAU : A ⊆ U) {r v : V} (hvU : v ∈ U)
    (hvA : v ∉ A) (hrA : r ∉ A) (hrv : G.Adj v r)
    (h : MB (res (P4 G) (U ∩ side G r v)) (insert v (A ∩ side G r v))
      (univ \ (U ∩ side G r v))) : Live hG U A r v := by
  have hpar : par hG r v = r := par_eq hG hrv (self_mem_side v r)
  have hB : Bv hG U A r v = U ∩ side G r v := by
    rw [Bv_free (by rw [hpar]; exact hrA), T_eq hG hrv.ne.symm, hpar]
  have hA : A ∩ (U ∩ side G r v) = A ∩ side G r v := by
    rw [← inter_assoc, inter_eq_left.2 hAU]
  refine ⟨hvU, hvA, hrv.ne, ?_⟩
  rw [hB, hA]; exact h

/-- **The induction step.** -/
theorem step (hG : G.IsTree) {U : Finset V} (hU : Conn G U) (hmin : Min G U)
    (IH : ∀ S ⊆ U, S ≠ U → Conn G S → Good G S) : Good G U := by
  classical
  intro A hAU hW
  by_cases hq : Quick (res (P4 G) U) A (univ \ U)
  · exact quick_sw hq (by simp)
  by_cases hmeet : ∀ t ∈ res (P4 G) U, ¬ Disjoint t A
  · exact hW.toSW_of_meet (Finset.disjoint_left.2 fun v hv h => (mem_sdiff.1 h).2 (hAU hv))
      hmeet
  by_cases hadj : ∃ a ∈ A, ∃ b ∈ A, G.Adj a b
  · obtain ⟨a, ha, b, hb, hab⟩ := hadj
    exact adj_case hG hU hmin IH hAU hW hq ha hb hab
  have hind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b := fun a ha b hb h => hadj ⟨a, ha, b, hb, h⟩
  push Not at hmeet
  obtain ⟨t, ht, htA⟩ := hmeet
  obtain ⟨htP, htU⟩ := mem_res.1 ht
  obtain ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, had, rfl⟩ := mem_P4.1 htP
  have hfree : ∀ v ∈ ({a, b, c, d} : Finset V), v ∉ A ∧ v ∈ U := fun v hv =>
    ⟨Finset.disjoint_left.1 htA hv, htU hv⟩
  obtain ⟨hbA, hbU⟩ := hfree b (by simp)
  obtain ⟨hcA, hcU⟩ := hfree c (by simp)
  have haU := (hfree a (by simp)).2
  have hdU := (hfree d (by simp)).2
  -- the root `r`, a live neighbour `x0`, and the root's second neighbour
  obtain ⟨r, x0, hrU, hrA, hlive, hr2⟩ : ∃ r x0, r ∈ U ∧ r ∉ A ∧ Live hG U A r x0 ∧
      ∀ z, ∃ u ∈ U, G.Adj r u ∧ u ≠ z := by
    rcases edge_pairing hG hAU hW hbU hcU hbA hcA hbc with h | h
    · refine ⟨c, b, hcU, hcA, live_of_side hG hAU hbU hbA hcA hbc h, fun z => ?_⟩
      by_cases hz : z = b
      · exact ⟨d, hdU, hcd, fun e => hbd (hz ▸ e).symm⟩
      · exact ⟨b, hbU, hbc.symm, Ne.symm hz⟩
    · refine ⟨b, c, hbU, hbA, live_of_side hG hAU hcU hcA hbA hbc.symm h, fun z => ?_⟩
      by_cases hz : z = c
      · exact ⟨a, haU, hab.symm, fun e => hac (hz ▸ e)⟩
      · exact ⟨c, hcU, hbc, Ne.symm hz⟩
  obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image (univ.filter fun v => Live hG U A r v)
    (mu hG U A r) ⟨x0, by simpa using hlive⟩
  have c : Ctx hG U A r x :=
    { hU, hmin, IH, hAU, hW, hind, hrU, hrA, hr2, hx := by simpa using hx,
      hxmin := fun w hw => hxmin w (by simpa using hw) }
  by_cases hp : par hG r x ∈ A
  · exact case1 c hp
  · exact case2 c hp

/-- **Induction theorem.** On a tree, every connected board none of whose proper connected
sub-boards wins W from scratch is good. -/
theorem good_of_min (hG : G.IsTree) (U : Finset V) (hU : Conn G U) (hmin : Min G U) :
    Good G U := by
  induction U using Finset.strongInduction with
  | H U ih =>
    exact step hG hU hmin fun S hS hne hSc =>
      ih S (Finset.ssubset_iff_subset_ne.2 ⟨hS, hne⟩) hSc (hmin.sub hS)

end ConnectFourTrees

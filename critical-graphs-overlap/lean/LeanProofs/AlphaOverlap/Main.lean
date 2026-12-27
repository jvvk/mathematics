import LeanProofs.AlphaOverlap.Graph
import LeanProofs.AlphaOverlap.GraphPlus

/-!
# Main theorems

For every `k ≥ 1` a connected edge alpha-critical graph on `17 k + 1` vertices with independence number `7 k` in which any two
maximum independent sets share at least `k` vertices; and for every order `n ≥ 18` a connected edge alpha-critical
graph without two disjoint maximum independent sets.
-/

open Finset

namespace AlphaOverlap

/-- Every edge is critical: deleting it raises the independence number. -/
def EdgeCritical {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ e ∈ G.edgeSet, G.indepNum < (G.deleteEdges {e}).indepNum

lemma isIndepSet_iff_ind {V : Type} {G : SimpleGraph V} {S : Finset V} :
    G.IsIndepSet (S : Set V) ↔ Ind G S := by
  constructor
  · intro h p hp q hq e
    exact h hp hq e.ne e
  · intro h p hp q hq _ e
    exact h p hp q hq e

section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a k : ℕ}

lemma Good.indepNum_eq (g : Good G a k) {x y : V} (h : G.Adj x y) : G.indepNum = a := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    exact g.le S (isIndepSet_iff_ind.1 hS.isIndepSet)
  · obtain ⟨U, hU, o⟩ := g.crit _ _ h
    have c := card_erase_of_mem o.1
    have := SimpleGraph.IsIndepSet.card_le_indepNum (isIndepSet_iff_ind.2 o.erase)
    omega

lemma Good.edgeCritical (g : Good G a k) : EdgeCritical G := by
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro h
    have h : G.Adj x y := h
    obtain ⟨U, hU, o⟩ := g.crit _ _ h
    have ind : Ind (G.deleteEdges {s(x, y)}) U := by
      intro p hp q hq e
      rw [SimpleGraph.deleteEdges_adj] at e
      apply e.2
      rcases o.2.2 p hp q hq e.1 with h | h
      · rw [h.1, h.2]; exact rfl
      · rw [h.1, h.2]; exact Sym2.eq_swap
    have := SimpleGraph.IsIndepSet.card_le_indepNum (isIndepSet_iff_ind.2 ind)
    rw [g.indepNum_eq h]
    omega

lemma Good.overlap_max (g : Good G a k) {x y : V} (h : G.Adj x y) (S T : Finset V)
    (hS : G.IsMaximumIndepSet S) (hT : G.IsMaximumIndepSet T) : k ≤ #(S ∩ T) := by
  have cS := G.maximumIndepSet_card_eq_indepNum S hS
  have cT := G.maximumIndepSet_card_eq_indepNum T hT
  rw [g.indepNum_eq h] at cS cT
  convert g.overlap S T (isIndepSet_iff_ind.1 hS.isIndepSet) (isIndepSet_iff_ind.1 hT.isIndepSet) cS cT

end

/-- What the induction carries: a connected good graph with a path on three vertices. -/
def Has (n a k : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V), Fintype.card V = n ∧ G.Connected ∧ Good G a k ∧
    ∃ x y v, G.Adj x y ∧ G.Adj x v ∧ v ≠ y

/-- Glue one more graph on `m + 1` vertices. -/
lemma Has.glue {n a k m a₂ k₂ : ℕ} (h : Has n a k) {G₂ : SimpleGraph (Option (Fin m))}
    (g₂ : Good G₂ a₂ k₂) (c₂ : ∀ p q : Fin m, (G₂.comap some).Reachable p q) {w₁ w₂ t : Fin m}
    (h₁ : G₂.Adj none (some w₁)) (h₂ : G₂.Adj none (some w₂)) (ne : w₂ ≠ w₁)
    (ht : G₂.Adj (some w₁) (some t)) : Has (n + m) (a + a₂) (k + k₂) := by
  obtain ⟨V, _, _, G, cV, cG, g, x, y, v, hxy, hxv, hvy⟩ := h
  refine ⟨V ⊕ Fin m, inferInstance, inferInstance, AlphaOverlap.glue G x y G₂ (· = w₁), ?_,
    glue_connected cG c₂ h₁ rfl h₂ ne, glue_good g g₂ hxy hxv hvy h₁ rfl h₂ ne,
    .inr w₁, .inl x, .inr t, ⟨h₁, .inl ⟨rfl, rfl⟩⟩, ht, Sum.inr_ne_inl⟩
  rw [Fintype.card_sum, cV, Fintype.card_fin]

lemma has_F : Has 18 7 1 := by
  have root : ∀ p, F.Reachable p (some 0) := by
    have low : ∀ p : Fin 17, F.Reachable (some p) (some 0) := fun p =>
      (F_low_connected p 0).map (⟨some, fun h => h⟩ : F.comap some →g F)
    rintro (_ | p)
    · exact (SimpleGraph.Adj.reachable (show F.Adj none (some 4) from rfl)).trans (low 4)
    · exact low p
  refine ⟨Option (Fin 17), inferInstance, inferInstance, F, by simp, ?_, F_good,
    some 0, some 1, some 5, rfl, rfl, by decide⟩
  have : Nonempty (Option (Fin 17)) := ⟨none⟩
  exact ⟨fun p q => (root p).trans (root q).symm⟩

lemma has_Fplus : Has 19 7 1 := by
  have root : ∀ p, Plus.Fplus.Reachable p (some 0) := by
    have low : ∀ p : Fin 18, Plus.Fplus.Reachable (some p) (some 0) := fun p =>
      (Plus.Fplus_low_connected p 0).map (⟨some, fun h => h⟩ : Plus.Fplus.comap some →g Plus.Fplus)
    rintro (_ | p)
    · exact (SimpleGraph.Adj.reachable (show Plus.Fplus.Adj none (some 4) from rfl)).trans (low 4)
    · exact low p
  refine ⟨Option (Fin 18), inferInstance, inferInstance, Plus.Fplus, by simp, ?_, Plus.Fplus_good,
    some 0, some 1, some 5, rfl, rfl, by decide⟩
  have : Nonempty (Option (Fin 18)) := ⟨none⟩
  exact ⟨fun p q => (root p).trans (root q).symm⟩

lemma has_overlap (k : ℕ) (hk : 1 ≤ k) : Has (17 * k + 1) (7 * k) k := by
  induction k, hk using Nat.le_induction with
  | base => exact has_F
  | succ k _ ih =>
    have := ih.glue F_good F_low_connected (w₁ := 4) (w₂ := 7) (t := 5) rfl rfl (by decide) rfl
    convert this using 1

/-- Complete graphs are critical with independence number 1. -/
lemma complete_good (m : ℕ) : Good (⊤ : SimpleGraph (Option (Fin m))) 1 0 := by
  refine ⟨fun S h => card_le_one.2 fun p hp q hq => ?_, fun x y h => ⟨{x, y}, ?_, ?_, ?_, ?_⟩,
    fun _ _ _ _ _ _ => Nat.zero_le _⟩
  · by_contra c; exact h p hp q hq c
  · exact card_pair h
  · simp
  · simp
  · intro p hp q hq e
    have e : p ≠ q := e
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp_all

lemma complete_low (m : ℕ) (p q : Fin m) :
    ((⊤ : SimpleGraph (Option (Fin m))).comap some).Reachable p q := by
  by_cases h : p = q
  · rw [h]
  · exact SimpleGraph.Adj.reachable (fun e => h (Option.some.inj e))

/-- Gluing a triangle: two more vertices. -/
lemma Has.add_two {n a k : ℕ} (h : Has n a k) : Has (n + 2) (a + 1) k :=
  h.glue (complete_good 2) (complete_low 2) (w₁ := 0) (w₂ := 1) (t := 1)
    (by simp) (by simp) (by decide) (by simp)

lemma has_order (n : ℕ) (h : 18 ≤ n) : ∃ a, Has n a 1 := by
  have step : ∀ j n, (∃ a, Has n a 1) → ∃ a, Has (n + 2 * j) a 1 := by
    intro j n h
    induction j with
    | zero => exact h
    | succ j ih => obtain ⟨a, ha⟩ := ih; exact ⟨_, ha.add_two⟩
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · have := step (r - 9) 18 ⟨_, has_F⟩
    rwa [show 18 + 2 * (r - 9) = n by omega] at this
  · have := step (r - 9) 19 ⟨_, has_Fplus⟩
    rwa [show 19 + 2 * (r - 9) = n by omega] at this

/-- **Forced overlap.** For every `k ≥ 1` there is a connected edge alpha-critical graph on `17 k + 1` vertices with
independence number `7 k` in which any two maximum independent sets share at least `k` vertices. -/
theorem forced_overlap (k : ℕ) (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      Fintype.card V = 17 * k + 1 ∧ G.Connected ∧ EdgeCritical G ∧ G.indepNum = 7 * k ∧
      ∀ S T : Finset V, G.IsMaximumIndepSet S → G.IsMaximumIndepSet T → k ≤ #(S ∩ T) := by
  obtain ⟨V, i, j, G, c, cG, g, x, y, _, h, _⟩ := has_overlap k hk
  exact ⟨V, i, j, G, c, cG, g.edgeCritical, g.indepNum_eq h, g.overlap_max h⟩

/-- **The conjecture fails for every order `n ≥ 18`**: a connected edge alpha-critical graph on `n` vertices
without two disjoint maximum independent sets. -/
theorem no_disjoint_pair (n : ℕ) (hn : 18 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = n ∧ G.Connected ∧ EdgeCritical G ∧
      ∀ S T : Finset V, G.IsMaximumIndepSet S → G.IsMaximumIndepSet T → ¬ Disjoint S T := by
  obtain ⟨a, V, i, j, G, c, cG, g, x, y, _, h, _⟩ := has_order n hn
  refine ⟨V, i, G, c, cG, g.edgeCritical, fun S T hS hT d => ?_⟩
  have := g.overlap_max h S T hS hT
  rw [disjoint_iff_inter_eq_empty.1 d] at this
  simp at this

end AlphaOverlap

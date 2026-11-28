import LeanProofs.FactorialTree.Walks
import LeanProofs.FactorialTree.Cycles

/-!
# The bijection `Θ` of the note (Theorem 3)

`theta m j w` is the graph on the vertices `1, …, m` (here `Fin m`) of the pair `(j, w)`, a vertex `j` at height `m`
and a down-walk `w` for it. The new vertex `m` is `Fin.last`.

* Case S, `w` starts with a step: insert the new vertex into `theta (m-1) j.init w'` after `x = j_m` (a loop when
  `j_m = 0`), as `insS`.
* Case J, `w` starts with a jump to `k = j_m`: the new vertex starts a path, built by `psi`. `psi m j k w'` reads the
  unread values `j_m, j_{m-1}, …, j_{k+1}` one at a time: the first names the successor `y` of the new vertex, by rank
  among the remaining vertices, and the rest of the path and the graph below are named on the other vertices,
  renamed in increasing order (`finSuccEquiv' y`, by `Fin.succAbove y`). When no unread value is left (`k = m`) the
  path ends, and `theta k j w'` is the graph on the other vertices. This is the note's decoding of the ordered list
  `x_1, …, x_r`, one value at a time.

`theta_counts`: jumps of the walk are paths of the graph, and steps from a vertex `m` with `j_m = 0` are cycles.
-/

set_option linter.unusedSectionVars false

namespace FactorialTree

open Finset

/-- The graph with no arcs. -/
def PInj.empty (α : Type*) : PInj α := ⟨fun _ => none, by simp⟩

/-- Move a graph on `Option (Fin m)` to `Fin (m + 1)`, the vertex `none` becoming the top vertex. -/
def toTop {m : ℕ} (G : PInj (Option (Fin m))) : PInj (Fin (m + 1)) := G.map (finSuccEquiv' (Fin.last m)).symm

/-- Moving `none` to `y` keeps it a start. -/
lemma isStart_map_succAbove {m : ℕ} (y : Fin (m + 1)) (F : PInj (Option (Fin m))) (hF : IsStart F none) :
    IsStart (F.map (finSuccEquiv' y).symm) y := by
  have := (isStart_map (finSuccEquiv' y).symm F none).2 hF
  rwa [finSuccEquiv'_symm_none] at this

mutual
/-- The note's map `Θ`. -/
def theta : (m : ℕ) → Seq m → List Bool → PInj (Fin m)
  | m + 1, j, false :: w => toTop (insS (finSuccEquiv m j.top) (theta m j.init w))
  | m + 1, j, true :: w => toTop (psi m j.init j.top w).1
  | _, _, _ => PInj.empty _
  termination_by m _ _ => (m, 0)

/-- Case J: the graph on the old vertices and the new vertex `none`, which starts a path. -/
def psi : (m : ℕ) → Seq m → ℕ → List Bool → {f : PInj (Option (Fin m)) // IsStart f none}
  | 0, j, _, w => ⟨insJ ⟨(none, theta 0 j w), by simp⟩, insJ_isStart _⟩
  | m + 1, j, k, w =>
      if m + 1 ≤ k then ⟨insJ ⟨(none, theta (m + 1) j w), by simp⟩, insJ_isStart _⟩
      else
        ⟨insJ ⟨(some j.top, (psi m j.init k w).1.map (finSuccEquiv' j.top).symm), fun b hb => by
          obtain rfl : j.top = b := Option.some_injective _ hb
          exact isStart_map_succAbove _ _ (psi m j.init k w).2⟩, insJ_isStart _⟩
  termination_by m _ _ _ => (m, 1)
end

lemma mem_walks_succ {m : ℕ} {j : Seq (m + 1)} {w : List Bool} :
    w ∈ walks (m + 1) j ↔
      (∃ w0 ∈ walks m j.init, w = false :: w0) ∨ (∃ w0 ∈ walksFrom m j.init j.top, w = true :: w0) := by
  rw [walks]
  simp only [mem_union, mem_map, Function.Embedding.coeFn_mk]
  constructor <;> rintro (⟨w0, h, rfl⟩ | ⟨w0, h, rfl⟩)
  exacts [Or.inl ⟨w0, h, rfl⟩, Or.inr ⟨w0, h, rfl⟩, Or.inl ⟨w0, h, rfl⟩, Or.inr ⟨w0, h, rfl⟩]

lemma nStarts_toTop {m : ℕ} (G : PInj (Option (Fin m))) : nStarts (toTop G) = nStarts G := nStarts_map _ _
lemma nCycles_toTop {m : ℕ} (G : PInj (Option (Fin m))) : nCycles (toTop G) = nCycles G := nCycles_map _ _

/-- **Theorem 3 (weights) and the first sentence of Corollary 4.** Jumps of the walk are the paths of the graph, and the
steps from a vertex `m` with `j_m = 0` are its cycles. In Case J the new vertex adds one path. -/
theorem theta_counts : ∀ m : ℕ,
    (∀ j w, w ∈ walks m j → nStarts (theta m j w) = w.count true ∧ nCycles (theta m j w) = zs m j w) ∧
    (∀ j k w, w ∈ walksFrom m j k →
      nStarts (psi m j k w).1 = w.count true + 1 ∧ nCycles (psi m j k w).1 = zsFrom m j k w)
  | 0 => by
      have h0 : ∀ (j : Seq 0) w, w ∈ walks 0 j →
          nStarts (theta 0 j w) = w.count true ∧ nCycles (theta 0 j w) = zs 0 j w := by
        intro j w hw
        simp only [walks, mem_singleton] at hw
        subst hw
        simp [nStarts, nCycles, zs]
      refine ⟨h0, fun j k w hw => ?_⟩
      rw [walksFrom] at hw
      rw [psi]
      simp only [nStarts_insJ, nCycles_insJ, ↓reduceIte, zsFrom]
      obtain ⟨h1, h2⟩ := h0 j w hw
      exact ⟨by rw [h1], h2⟩
  | m + 1 => by
      obtain ⟨ih1, ih2⟩ := theta_counts m
      have h1 : ∀ (j : Seq (m + 1)) w, w ∈ walks (m + 1) j →
          nStarts (theta (m + 1) j w) = w.count true ∧ nCycles (theta (m + 1) j w) = zs (m + 1) j w := by
        intro j w hw
        rcases mem_walks_succ.1 hw with ⟨w0, h, rfl⟩ | ⟨w0, h, rfl⟩
        · obtain ⟨a1, a2⟩ := ih1 _ _ h
          rw [theta, nStarts_toTop, nCycles_toTop, nStarts_insS, nCycles_insS, a1, a2, zs]
          refine ⟨by simp, ?_⟩
          have : (finSuccEquiv m j.top = none) ↔ j.top = 0 := by
            rw [← Equiv.eq_symm_apply, finSuccEquiv_symm_none]
          by_cases h0 : j.top = 0
          · simp [h0, add_comm]
          · simp [mt this.1 h0, h0]
        · obtain ⟨a1, a2⟩ := ih2 _ _ _ h
          rw [theta, nStarts_toTop, nCycles_toTop, a1, a2, zs]
          simp
      refine ⟨h1, fun j k w hw => ?_⟩
      rw [walksFrom] at hw
      rw [psi]
      split_ifs at hw ⊢ with hk
      · obtain ⟨a1, a2⟩ := h1 j w hw
        simp only [nStarts_insJ, nCycles_insJ, ↓reduceIte, a1, a2, zsFrom, hk]
        exact ⟨trivial, trivial⟩
      · obtain ⟨a1, a2⟩ := ih2 _ _ _ hw
        simp only [nStarts_insJ, nCycles_insJ, nStarts_map, nCycles_map, reduceCtorEq, ↓reduceIte, add_zero,
          a1, a2, zsFrom, hk]
        exact ⟨trivial, trivial⟩

/-! ## `Θ` is injective -/

lemma map_inj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β) {f g : PInj α}
    (h : f.map e = g.map e) : f = g := (PInj.congr e).injective h

lemma insS_inj {α : Type*} [Fintype α] [DecidableEq α] {x x' : Option α} {H H' : PInj α}
    (h : insS x H = insS x' H') : x = x' ∧ H = H' := by
  have := @insS_bijective α _ _
  have e : (x, H) = (x', H') := this.1 (Subtype.ext h)
  exact Prod.ext_iff.1 e

lemma insJ_inj {α : Type*} [Fintype α] [DecidableEq α] {p p' : JData α} (h : insJ p = insJ p') : p = p' :=
  insJ_bijective.1 (Subtype.ext h : (⟨insJ p, insJ_isStart p⟩ : {f : PInj (Option α) // IsStart f none}) =
    ⟨insJ p', insJ_isStart p'⟩)

lemma isStart_toTop {m : ℕ} (G : PInj (Option (Fin m))) : IsStart (toTop G) (Fin.last m) ↔ IsStart G none := by
  have := isStart_map (finSuccEquiv' (Fin.last m)).symm G none
  rwa [finSuccEquiv'_symm_none] at this

lemma seq_zero_eq (j j' : Seq 0) : j = j' := funext fun i => i.elim0

/-- **Theorem 3, injectivity.** Different pairs `(j, w)` give different graphs. -/
theorem theta_inj : ∀ m : ℕ,
    (∀ j j' w w', w ∈ walks m j → w' ∈ walks m j' → theta m j w = theta m j' w' → j = j' ∧ w = w') ∧
    (∀ j j' k k' w w', k ≤ m → k' ≤ m → w ∈ walksFrom m j k → w' ∈ walksFrom m j' k' →
      (psi m j k w).1 = (psi m j' k' w').1 → j = j' ∧ k = k' ∧ w = w')
  | 0 => by
      have h0 : ∀ (j j' : Seq 0) w w', w ∈ walks 0 j → w' ∈ walks 0 j' → theta 0 j w = theta 0 j' w' →
          j = j' ∧ w = w' := by
        intro j j' w w' hw hw' _
        simp only [walks, mem_singleton] at hw hw'
        exact ⟨seq_zero_eq j j', hw.trans hw'.symm⟩
      refine ⟨h0, fun j j' k k' w w' hk hk' hw hw' h => ?_⟩
      rw [walksFrom] at hw hw'
      rw [psi, psi] at h
      have hp := congrArg (fun p : JData (Fin 0) => p.1.2) (insJ_inj h)
      obtain ⟨hj, hw⟩ := h0 j j' w w' hw hw' hp
      exact ⟨hj, by omega, hw⟩
  | m + 1 => by
      obtain ⟨ih1, ih2⟩ := theta_inj m
      have h1 : ∀ (j j' : Seq (m + 1)) w w', w ∈ walks (m + 1) j → w' ∈ walks (m + 1) j' →
          theta (m + 1) j w = theta (m + 1) j' w' → j = j' ∧ w = w' := by
        intro j j' w w' hw hw' h
        rcases mem_walks_succ.1 hw with ⟨w0, h0, rfl⟩ | ⟨w0, h0, rfl⟩ <;>
          rcases mem_walks_succ.1 hw' with ⟨w0', h0', rfl⟩ | ⟨w0', h0', rfl⟩ <;> rw [theta, theta] at h
        · obtain ⟨hx, hH⟩ := insS_inj (map_inj _ h)
          obtain ⟨hj, rfl⟩ := ih1 _ _ _ _ h0 h0' hH
          exact ⟨Seq.ext_iff'.2 ⟨hj, (finSuccEquiv m).injective hx⟩, rfl⟩
        · have hs := (isStart_toTop _).2 (psi m j'.init j'.top w0').2
          rw [← h, isStart_toTop] at hs
          exact absurd hs (insS_notStart _ _)
        · have hs := (isStart_toTop _).2 (psi m j.init j.top w0).2
          rw [h, isStart_toTop] at hs
          exact absurd hs (insS_notStart _ _)
        · obtain ⟨hj, hk, rfl⟩ := ih2 _ _ _ _ _ _ (Nat.lt_succ_iff.1 j.top.2) (Nat.lt_succ_iff.1 j'.top.2)
            h0 h0' (map_inj _ h)
          exact ⟨Seq.ext_iff'.2 ⟨hj, Fin.ext hk⟩, rfl⟩
      refine ⟨h1, fun j j' k k' w w' hk hk' hw hw' h => ?_⟩
      rw [walksFrom] at hw hw'
      rw [psi, psi] at h
      split_ifs at hw hw' h with c c' c'
      · have hp := congrArg (fun p : JData (Fin (m + 1)) => p.1.2) (insJ_inj h)
        obtain ⟨hj, hw⟩ := h1 j j' w w' hw hw' hp
        exact ⟨hj, by omega, hw⟩
      · have := congrArg (fun p : JData (Fin (m + 1)) => p.1.1) (insJ_inj h)
        simp at this
      · have := congrArg (fun p : JData (Fin (m + 1)) => p.1.1) (insJ_inj h)
        simp at this
      · have hp := insJ_inj h
        have ht : j.top = j'.top := Option.some_injective _ (congrArg (fun p : JData (Fin (m + 1)) => p.1.1) hp)
        have hm := congrArg (fun p : JData (Fin (m + 1)) => p.1.2) hp
        simp only at hm
        rw [ht] at hm
        obtain ⟨hj, hk, hw⟩ := ih2 _ _ _ _ _ _ (by omega) (by omega) hw hw' (map_inj _ hm)
        exact ⟨Seq.ext_iff'.2 ⟨hj, ht⟩, hk, hw⟩

/-! ## `Θ` is onto -/

lemma map_symm_map {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (f : PInj α) : (f.map e).map e.symm = f := (PInj.congr e).left_inv f

lemma pinj_zero_eq (G G' : PInj (Fin 0)) : G = G' := Subtype.ext (funext fun i => i.elim0)

/-- **Theorem 3, surjectivity.** Every graph comes from a pair `(j, w)`. -/
theorem theta_surj : ∀ m : ℕ,
    (∀ G : PInj (Fin m), ∃ j w, w ∈ walks m j ∧ theta m j w = G) ∧
    (∀ F : PInj (Option (Fin m)), IsStart F none →
      ∃ j k w, k ≤ m ∧ w ∈ walksFrom m j k ∧ (psi m j k w).1 = F)
  | 0 => by
      have h0 : ∀ G : PInj (Fin 0), ∃ j w, w ∈ walks 0 j ∧ theta 0 j w = G :=
        fun G => ⟨fun i => i.elim0, [], by simp [walks], pinj_zero_eq _ _⟩
      refine ⟨h0, fun F hF => ?_⟩
      obtain ⟨⟨⟨y, H⟩, hy⟩, hp⟩ := insJ_bijective.2 ⟨F, hF⟩
      have hp : insJ ⟨(y, H), hy⟩ = F := congrArg Subtype.val hp
      rcases y with _ | y
      · obtain ⟨j, w, hw, -⟩ := h0 H
        refine ⟨j, 0, w, le_refl 0, by rw [walksFrom]; exact hw, ?_⟩
        rw [psi, ← hp]
        show insJ _ = insJ _
        exact congrArg insJ (Subtype.ext (Prod.ext rfl (pinj_zero_eq _ _)))
      · exact y.elim0
  | m + 1 => by
      obtain ⟨ih1, ih2⟩ := theta_surj m
      have h1 : ∀ G : PInj (Fin (m + 1)), ∃ j w, w ∈ walks (m + 1) j ∧ theta (m + 1) j w = G := by
        intro G
        set e := finSuccEquiv' (Fin.last m)
        have hG : toTop (G.map e) = G := map_symm_map e G
        by_cases hs : IsStart (G.map e) none
        · obtain ⟨j0, k, w0, hk, hw0, hpsi⟩ := ih2 _ hs
          refine ⟨Seq.snoc j0 ⟨k, Nat.lt_succ_of_le hk⟩, true :: w0, ?_, ?_⟩
          · exact mem_walks_succ.2 (Or.inr ⟨w0, by simpa using hw0, rfl⟩)
          · rw [theta]; simp only [Seq.init_snoc, Seq.top_snoc]; rw [hpsi, hG]
        · obtain ⟨⟨x, H⟩, hxH⟩ := insS_bijective.2 ⟨G.map e, hs⟩
          have hxH : insS x H = G.map e := congrArg Subtype.val hxH
          obtain ⟨j0, w0, hw0, hth⟩ := ih1 H
          refine ⟨Seq.snoc j0 ((finSuccEquiv m).symm x), false :: w0, ?_, ?_⟩
          · exact mem_walks_succ.2 (Or.inl ⟨w0, by simpa using hw0, rfl⟩)
          · rw [theta]; simp only [Seq.init_snoc, Seq.top_snoc, Equiv.apply_symm_apply]; rw [hth, hxH, hG]
      refine ⟨h1, fun F hF => ?_⟩
      obtain ⟨⟨⟨y, H⟩, hy⟩, hp⟩ := insJ_bijective.2 ⟨F, hF⟩
      have hp : insJ ⟨(y, H), hy⟩ = F := congrArg Subtype.val hp
      rcases y with _ | b
      · obtain ⟨j, w, hw, hth⟩ := h1 H
        refine ⟨j, m + 1, w, le_refl _, by simpa [walksFrom] using hw, ?_⟩
        rw [psi, ← hp]
        simp only [le_refl, ↓reduceIte]
        exact congrArg insJ (Subtype.ext (Prod.ext rfl hth))
      · have hb : IsStart (H.map (finSuccEquiv' b)) none := by
          have := (isStart_map (finSuccEquiv' b) H b).2 (hy b rfl)
          rwa [finSuccEquiv'_at] at this
        obtain ⟨j0, k, w0, hk, hw0, hpsi⟩ := ih2 _ hb
        have hk' : ¬ m + 1 ≤ k := by omega
        refine ⟨Seq.snoc j0 b, k, w0, by omega, ?_, ?_⟩
        · simpa [walksFrom, hk'] using hw0
        · rw [psi, ← hp]
          simp only [hk', ↓reduceIte]
          refine congrArg insJ (Subtype.ext (Prod.ext (by simp) ?_))
          simp only [Seq.init_snoc, Seq.top_snoc]
          rw [hpsi, map_symm_map]

end FactorialTree

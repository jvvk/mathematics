import LeanProofs.TTone.Overlap
import LeanProofs.TTone.Defs

/-!
# Long cycles need no more colours than long paths

`cycle_eq_path`: for every `t ≥ 2` and all large `n`, `τ_t(C_n) = τ_t(P_n)`. This is Conjecture 4.5
of D. W. Cranston and H. LaFayette, *The t-tone chromatic number of classes of sparse graphs*,
Australas. J. Combin. 86 (2023).
-/

open Finset SimpleGraph

namespace TTone

/-! ### The lower bound, on paths -/

lemma edist_path_le {n : ℕ} (i : Fin n) (k : ℕ) : ∀ j : Fin n, (j : ℕ) = i + k →
    (pathGraph n).edist i j ≤ k := by
  induction k with
  | zero => intro j hj; rw [show j = i from Fin.ext (by omega)]; simp
  | succ k ih =>
    intro j hj
    have hj2 := j.2
    let j' : Fin n := ⟨i + k, by omega⟩
    have h1 : (pathGraph n).Adj j' j := by
      rw [pathGraph_adj]; left; simp only [j']; omega
    calc (pathGraph n).edist i j ≤ (pathGraph n).edist i j' + (pathGraph n).edist j' j :=
          SimpleGraph.edist_triangle
      _ ≤ k + 1 := add_le_add (ih j' rfl) (edist_eq_one_iff_adj.2 h1).le
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- Colouring a path greedily from one end, vertex `i` needs at least `t - C(i, 2)` new colours. -/
lemma path_lower {n t l : ℕ} (h : IsTToneColorable (pathGraph n) t l) :
    ∑ i ∈ range n, (t - i.choose 2) ≤ l := by
  obtain ⟨f, h1, h2⟩ := h
  let g : ℕ → Finset (Fin l) := fun i ↦ if h : i < n then f ⟨i, h⟩ else ∅
  have key : ∀ j ≤ n, ∑ i ∈ range j, (t - i.choose 2) ≤ ((range j).biUnion g).card := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hgj : g j = f ⟨j, hj⟩ := dif_pos _
      have hsmall : (g j ∩ (range j).biUnion g).card ≤ j.choose 2 := by
        rw [inter_biUnion]
        refine card_biUnion_le.trans ?_
        have hj' : ∀ i ∈ range j, (g j ∩ g i).card ≤ j - 1 - i := by
          intro i hi
          have hi := mem_range.1 hi
          have hgi : g i = f ⟨i, by omega⟩ := dif_pos _
          have h3 := h2 (u := ⟨i, by omega⟩) (v := ⟨j, hj⟩) (by
            intro e; have := congrArg Fin.val e; simp only at this; omega)
          have h4 := lt_of_lt_of_le h3 (edist_path_le ⟨i, by omega⟩ (j - i) ⟨j, hj⟩
            (by simp only; omega))
          rw [hgj, hgi, inter_comm]
          have : (f ⟨i, by omega⟩ ∩ f ⟨j, hj⟩).card < j - i := by exact_mod_cast h4
          omega
        refine (sum_le_sum hj').trans ?_
        rw [sum_range_reflect (fun i ↦ i) j, sum_range_id, Nat.choose_two_right]
      have hcard : (g j).card = t := by rw [hgj, h1]
      have h5 := card_sdiff_add_card_inter (g j) ((range j).biUnion g)
      have h6 : ((range (j + 1)).biUnion g).card =
          (g j \ (range j).biUnion g).card + ((range j).biUnion g).card := by
        rw [range_add_one, biUnion_insert, card_sdiff_add_card]
      rw [sum_range_succ, h6]
      have := ih (by omega)
      omega
  refine (key n le_rfl).trans ((card_le_univ _).trans (by simp))

/-! ### Distances in a cycle -/

/-- A walk of length `ℓ` in the cycle moves by at most `ℓ` around it. -/
lemma cycle_walk {n : ℕ} {u v : Fin n} (p : (cycleGraph n).Walk u v) :
    ∃ k : ℤ, |(v : ℤ) - u + k * n| ≤ p.length := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @cons u v w h p ih =>
    obtain ⟨k, hk⟩ := ih
    have h1 : ∃ k' : ℤ, |(v : ℤ) - u + k' * n| ≤ 1 := by
      have hu := u.2
      have hv := v.2
      have step : ∀ a b : Fin n, (a - b).val = 1 → ∃ k' : ℤ, (a : ℤ) - b + k' * n = 1 := by
        intro a b hab
        rw [Fin.sub_def] at hab
        simp only at hab
        have h2 := Nat.div_add_mod (n - b + a) n
        rw [hab] at h2
        have hb := b.2
        refine ⟨1 - ((n - b + a) / n : ℕ), ?_⟩
        have h3 : ((n * ((n - b + a) / n) + 1 : ℕ) : ℤ) = ((n - b + a : ℕ) : ℤ) := by rw [h2]
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hb.le, Nat.cast_mul] at h3
        push_cast at h3 ⊢
        linarith
      rcases cycleGraph_adj'.1 h with h | h
      · obtain ⟨k', hk'⟩ := step u v h
        refine ⟨-k', ?_⟩
        rw [show (v : ℤ) - u + -k' * n = -((u : ℤ) - v + k' * n) by ring, hk']; simp
      · obtain ⟨k', hk'⟩ := step v u h
        exact ⟨k', by rw [hk']; simp⟩
    obtain ⟨k', hk'⟩ := h1
    refine ⟨k + k', ?_⟩
    rw [show (w : ℤ) - u + (k + k') * n = ((w : ℤ) - v + k * n) + ((v : ℤ) - u + k' * n) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [Walk.length_cons]; push_cast; linarith

lemma lt_edist_cycle {n c : ℕ} {u v : Fin n} (huv : u < v) (h1 : (c : ℤ) < (v : ℤ) - u)
    (h2 : (c : ℤ) < n - ((v : ℤ) - u)) : (c : ℕ∞) < (cycleGraph n).edist u v := by
  refine lt_of_lt_of_le (b := ((c + 1 : ℕ) : ℕ∞)) (by exact_mod_cast Nat.lt_succ_self c) ?_
  refine le_iInf fun p ↦ ?_
  obtain ⟨k, hk⟩ := cycle_walk p
  have hv := v.2
  have : (c : ℤ) + 1 ≤ p.length := by
    refine le_trans ?_ hk
    rcases lt_trichotomy k (-1) with hk1 | rfl | hk1
    · have : k * n ≤ -2 * n := mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [le_abs]; right; omega
    · rw [le_abs]; right; omega
    · have : 0 * (n : ℤ) ≤ k * n := mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [le_abs]; left; omega
  exact_mod_cast this

/-! ### The theorem -/

/-- For every `t ≥ 2` and all large `n`, the `t`-tone chromatic numbers of `C_n` and `P_n` are both
`∑ max(0, t - C(i, 2))`. -/
theorem cycle_and_path {t : ℕ} (ht : 2 ≤ t) : ∃ N, ∀ n ≥ N,
    tToneChromaticNumber (cycleGraph n) t = ∑ i ∈ range n, (t - i.choose 2) ∧
    tToneChromaticNumber (pathGraph n) t = ∑ i ∈ range n, (t - i.choose 2) := by
  obtain ⟨m, r, hm, hr, h3, rfl⟩ := exists_repr ht
  obtain ⟨N, hN⟩ := (pat_good hm hr h3).eventually_cyclic
  refine ⟨max N (m + 1), fun n hn ↦ ?_⟩
  obtain ⟨f, hf1, hf2⟩ := hN n (le_trans (le_max_left _ _) hn)
  have hK : Fintype.card (pat m r).Colour =
      ∑ i ∈ range n, (m.choose 2 + r - i.choose 2) := by
    rw [card_colour]
    refine sum_subset (range_subset_range.2 (le_trans (le_max_right _ _) hn)) fun i _ hi ↦ ?_
    have : (m + 1).choose 2 ≤ i.choose 2 := Nat.choose_le_choose 2 (by simpa using hi)
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, one_add_one_eq_two] at this
    omega
  have hC : IsTToneColorable (cycleGraph n) (m.choose 2 + r)
      (∑ i ∈ range n, (m.choose 2 + r - i.choose 2)) := by
    rw [← hK]
    refine IsTToneColoring.colorable (f := fun v : Fin n ↦ f v)
      ⟨fun v ↦ by rw [hf1, card_slot], fun u v huv ↦ ?_⟩
    rcases lt_or_gt_of_ne huv with h | h
    · obtain ⟨h1, h2⟩ := hf2 u v h v.2
      exact lt_edist_cycle h h1 h2
    · obtain ⟨h1, h2⟩ := hf2 v u h u.2
      rw [inter_comm, SimpleGraph.edist_comm]
      exact lt_edist_cycle h h1 h2
  have hP : ∀ l, IsTToneColorable (cycleGraph n) (m.choose 2 + r) l →
      IsTToneColorable (pathGraph n) (m.choose 2 + r) l := fun l h ↦
    h.of_hom (Hom.ofLE pathGraph_le_cycleGraph) fun _ _ h ↦ h
  exact ⟨tToneChromaticNumber_eq hC fun l h ↦ path_lower (hP l h),
    tToneChromaticNumber_eq (hP _ hC) fun l h ↦ path_lower h⟩

/-- **Cranston and LaFayette, Conjecture 4.5.** For every `t ≥ 2` there is an `N` such that
`τ_t(C_n) = τ_t(P_n)` for all `n ≥ N`. -/
theorem cycle_eq_path : ∀ t, 2 ≤ t → ∃ N, ∀ n, N ≤ n →
    tToneChromaticNumber (cycleGraph n) t = tToneChromaticNumber (pathGraph n) t := by
  intro t ht
  obtain ⟨N, hN⟩ := cycle_and_path ht
  exact ⟨N, fun n hn ↦ (hN n hn).1.trans (hN n hn).2.symm⟩

end TTone

#print axioms TTone.cycle_eq_path

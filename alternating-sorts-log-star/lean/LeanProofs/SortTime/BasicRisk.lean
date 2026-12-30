import LeanProofs.SortTime.Suffix

/-! The finite bound on failure of the basic rectangular event. -/
namespace SortTime
noncomputable section
open Finset
open scoped Classical
variable {n m h r l z N : ℕ}

def lateCost (m r l : ℕ) : ℝ :=
  (((m - r : ℕ) : ℝ) ^ 2 + (m - r : ℕ)) * (1 / 2) ^ l

theorem late_risk (hh : h ≤ n) (hr : r < m)
    (had : ∀ b, l ≤ b → b ≤ z → Admissible b (m - r)) :
    prob (fun M : Mat m n => Function.Injective (initial hh M) ∧
      (l ≤ (surviving r h (rowSort M)).card ∧ (surviving r h (rowSort M)).card ≤ z) ∧
      ¬ Wide (tr (rowSort M)) (sqMap (surviving r h (rowSort M))) r) ≤
      lateCost m r l := by
  let a := fun _ : Mat m h => m - r
  let P := fun (t : Fibres n a r) (B : Mat t.val.2.card (m - r)) =>
    l ≤ t.val.2.card ∧ ¬ ColumnsOK B
  have hp (t) : prob (P t) ≤ lateCost m r l := by
    by_cases h : l ≤ t.val.2.card
    · refine (prob_mono (Q := fun B => ¬ ColumnsOK B) (fun _ hx => hx.2)).trans
        ((bad_columns _ _).trans ?_)
      unfold lateCost
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by positivity)
    · have hz : prob (P t) = 0 := by simp [P, prob, avg, h]
      rw [hz]; unfold lateCost; positivity
  refine le_trans (prob_mono ?_) (retained_risk hh P (lateCost m r l)
    (by unfold lateCost; positivity) hp)
  rintro M ⟨hd, ⟨hl, hu⟩, hw⟩
  let B := surviving r h (rowSort M)
  let t : Fibres n a r := ⟨(initial hh M, B), by change 0 < m - r; omega,
    by change r + (m - r) ≤ m; omega, had _ hl hu, fun _ hj => (mem_filter.mp hj).2.1⟩
  have he : exposed hh r M = t.val := true_exposure hh hd r
  refine ⟨t, he, hl,?_⟩
  rw [child_eq hh hd t he]
  intro hc
  apply hw
  intro i j hi hj h
  have hg : Shift (picked t) r := picked_shift t
  obtain ⟨u, rfl⟩ := hg.cover hi (by change i.val < r + (m - r); omega)
  obtain ⟨v, rfl⟩ := hg.cover hj (by change j.val < r + (m - r); omega)
  exact congrArg (picked t) (hc.1 (show tr (slice (tr (rowSort M)) (sqMap B) (picked t)) u =
      tr (slice (tr (rowSort M)) (sqMap B) (picked t)) v from funext h))

def basicCost (N m r h l z : ℕ) : ℝ :=
  (m : ℝ) ^ 2 * (1 / 2) ^ h + suffixCost N m r l z + lateCost m r l

theorem basic_failure (hh : h ≤ n) (hn : n = h + N) (hr : r < m)
    (had : ∀ b, l ≤ b → b ≤ z → Admissible b (m - r)) :
    prob (fun M : Mat m n => ¬ Basic hh r z M) ≤ basicCost N m r h l z := by
  let g : Fin N → Fin n := fun i => ⟨h + i.val, by omega⟩
  have hg : Shift g h := fun _ => rfl
  let X := fun M : Mat m n => ¬ Function.Injective (initial hh M)
  let Y := fun M : Mat m n => ¬ SuffixOK r l z (tr (slice M (perm (initial hh M)) g))
  let Z := fun M : Mat m n => Function.Injective (initial hh M) ∧
      (l ≤ (surviving r h (rowSort M)).card ∧ (surviving r h (rowSort M)).card ≤ z) ∧
      ¬ Wide (tr (rowSort M)) (sqMap (surviving r h (rowSort M))) r
  have hx : prob X ≤ (m : ℝ) ^ 2 * (1 / 2) ^ h :=
    duplicate_keys (Fin.castLE hh) (Fin.castLE_injective hh)
  have hy : prob Y ≤ suffixCost N m r l z :=
    (suffix_risk hh hg (fun Y => ¬ SuffixOK r l z Y)).trans (suffix_bound hr)
  refine le_trans (prob_mono (Q := fun M => (X M ∨ Y M) ∨ Z M) ?_) ((union_two _ _).trans
    (add_le_add ((union_two _ _).trans (add_le_add hx hy)) (late_risk hh hr had)))
  intro M h
  by_cases hd : Function.Injective (initial hh M)
  · by_cases hs : SuffixOK r l z (tr (slice M (perm (initial hh M)) g))
    · obtain ⟨hB, hW⟩ := suffix_transfer hh M hg hn hd hs
      exact Or.inr ⟨hd, hB, fun hw => h ⟨hd, hB.2, hW, hw⟩⟩
    · exact Or.inl (Or.inr hs)
  · exact Or.inl (Or.inl hd)

end
end SortTime

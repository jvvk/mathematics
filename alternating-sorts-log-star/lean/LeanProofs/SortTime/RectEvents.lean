import LeanProofs.SortTime.RectExpose

/-! Rectangular recurrence from explicit exceptional-event budgets. -/
namespace SortTime
noncomputable section
open Finset
open scoped Classical
variable {m n h r q p z k : ℕ}

def Basic (hh : h ≤ n) (r z : ℕ) (M : Mat m n) :=
  Function.Injective (initial hh M) ∧
  (surviving r h (rowSort M)).card ≤ z ∧ Witness (rowSort M) r ∧
  Wide (tr (rowSort M)) (sqMap (surviving r h (rowSort M))) r

def Extra (hh : h ≤ n) (a : Mat m h → ℕ) (r q p : ℕ) (M : Mat m n) :=
  let x := a (initial hh M)
  let B := surviving r h (rowSort M)
  0 < x ∧ r + x ≤ m ∧ m ≤ x ^ 4 ∧ Admissible B.card x ∧ r + width x ≤ p ∧
  Detect M q p ∧
  ∃ k, k < h ∧ pop M k = r + x ∧ pop M (k + 1) < r ∧
    (∀ i j : Fin n, i < j → i.val ≤ k → j.val < h →
      ∃ l, ZeroOn (M l) (i.val + 1) ∧ M l j = true) ∧
    ∀ g : Fin x → Fin m, Shift g r →
      let F := slice (tr (rowSort M)) (sqMap B) g
      Function.Injective F ∧ ∀ i, ∃ j, F i j = true

theorem packed_exists (M : Mat m n) (r : ℕ) (hk : k ≤ h) :
    ∃ u : Fin (surviving r h M).card → Fin n, Shift u k := by
  let S := surviving r h M
  have h1 (i) : h ≤ (sqMap S i).val := ((surviving_map M r h) _ |>.mp ⟨i, rfl⟩).1
  have h2 (i) : h + i.val ≤ (sqMap S i).val := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : i.val = 0
      · have := h1 i; omega
      let j : Fin S.card := ⟨i.val - 1, by omega⟩
      have hj : j.val = i.val - 1 := rfl
      have he : j < i := by omega
      have ht : sqMap S j < sqMap S i := (S.orderEmbOfFin rfl).strictMono he
      have := ih _ he
      omega
  exact ⟨fun i => ⟨k + i.val, by have := h2 i; omega⟩, fun _ => rfl⟩

theorem good_child (hh : h ≤ n) (a : Mat m h → ℕ)
    (hlarge : 65536 ≤ Nat.log 2 n) (hm : Nat.log 2 n ≤ m)
    (hm' : m ≤ 4096 * (Nat.log 2 n + 1)) (hq : q ≤ r)
    {M : Mat m n} (hb : Basic hh r z M) (he : Extra hh a r q p M) :
    ∃ t : Fibres n a r, fibreWeight hh t M = 1 ∧
      D M ≤ D (tr (slice M (pickedRows t) (sqMap t.val.2))) := by
  obtain ⟨hd, _, hP, hw⟩ := hb
  obtain ⟨ha, hr, hx, had, hp, hdet, k, hk, hc, hn, hwit, hF⟩ := he
  let B := surviving r h (rowSort M)
  let t : Fibres n a r :=
    ⟨(initial hh M, B), ha, hr, had, fun _ hj => (mem_filter.mp hj).2.1⟩
  have ht : exposed hh r M = t.val := true_exposure hh hd r
  refine ⟨t, ite_eq_left ht,?_⟩
  rw [child_eq hh hd t ht]
  obtain ⟨u, hu⟩ := packed_exists (rowSort M) r hk.le
  obtain ⟨hinj, hz⟩ := hF (picked t) (picked_shift t)
  have hf := frame_from_counts M (B.orderEmbOfFin rfl).strictMono hu (picked_shift t)
    hk hc hn (by omega) hwit (surviving_map _ r h) hP hw hinj hz
  exact D_good hf hw hdet hq hp hlarge hm hm' (by
    exact Nat.le_trans (Nat.le_add_left _ r) hr) hx

def rectCost (h z : ℕ) : ℝ := 2 * ((h : ℝ) + z) + 5

theorem rect_data (hh : h ≤ n) (a : Mat m h → ℕ)
    (hlarge : 65536 ≤ Nat.log 2 n) (hm : Nat.log 2 n ≤ m)
    (hm' : m ≤ 4096 * (Nat.log 2 n + 1)) (hq : q ≤ r) (hr : r ≤ m)
    {c : ℝ}
    (herr : prob (fun M : Mat m n => ¬ Basic hh r z M) * (2 * m + 2 + 2 * (logStar (n ^ 8) : ℝ)) +
      prob (fun M : Mat m n => Basic hh r z M ∧ ¬ Extra hh a r q p M) *
        (rectCost h z + 2 * (logStar (n ^ 8) : ℝ)) ≤ penalty c m) :
    Nonempty (RectData m n c) := by
  classical
  let e := (Fintype.equivFin (Fibres n a r)).symm
  refine ⟨⟨_, fun M => ¬ Basic hh r z M, fun M => Basic hh r z M ∧ ¬ Extra hh a r q p M,
    fun i => fibreWeight hh (e i), fun i => a (e i).val.1, fun i => (e i).val.2.card,
    fun i => pickedRows (e i), fun i => sqMap (e i).val.2, h, fun i => topRows r (e i).val.1,
    fun i => (perm _).injective.comp (picked_shift (e i)).mono.injective,
    fun i => ((e i).val.2.orderEmbOfFin rfl).injective, fun i => picked_outside (e i),
    fun i j => (e i).property.2.2.2 _ (orderEmbOfFin_mem _ rfl j),
    fun i => fibre_measurable hh (e i), fun i A => by unfold fibreWeight; split <;> norm_num,
    fibre_sum hh e, fun i => ⟨(e i).property.1,
      (Nat.le_add_left _ r).trans (e i).property.2.1, (e i).property.2.2.1⟩,
    rectCost h z, by unfold rectCost; positivity,?_,?_, herr⟩⟩
  · intro M hb
    have hb' := not_not.mp hb
    have ht := basic_time hr hh hb'.2.2.1 hb'.2.2.2
    have hcard := hb'.2.1
    unfold rectCost
    exact_mod_cast (show T M ≤ 2 * (h + z) + 5 by omega)
  · intro M hb he
    have hb' := not_not.mp hb
    have he' : Extra hh a r q p M := Classical.byContradiction fun h => he ⟨hb', h⟩
    obtain ⟨t, ht⟩ := good_child hh a hlarge hm hm' hq hb' he'
    obtain ⟨i, rfl⟩ := e.surjective t
    exact ⟨i, ht⟩

end
end SortTime

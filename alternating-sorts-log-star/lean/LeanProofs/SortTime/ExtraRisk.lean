import LeanProofs.SortTime.Gap
import LeanProofs.SortTime.BasicCost

/-! The remaining exceptional events after the basic test. -/
namespace SortTime
noncomputable section
open Finset Real
open scoped Classical
variable {m n r h l z L p q N : ℕ}

def InitialW (M : Mat m n) (h : ℕ) :=
  ∀ i j : Fin n, i < j → i.val ≤ 14 → j.val < h →
    ∃ t, ZeroOn (M t) (i.val + 1) ∧ M t j = true

theorem initialW_risk (hh : h ≤ n) (hn : 15 < n) :
    prob (fun M : Mat m n => ¬ InitialW M h) ≤ h * exp (-(m : ℝ) * (1 / 2) ^ 16) := by
  let P := fun j : Fin h => fun M : Mat m n =>
    ¬ ∃ t, (∀ x : Fin n, x < Fin.castLE hh j → x.val < 15 → M t x = false) ∧
      M t (Fin.castLE hh j) = true
  refine le_trans (prob_mono (Q := fun A => ∃ j, P j A) ?_) ((union_bound P).trans ?_)
  · intro M h
    by_contra! he
    apply h
    intro i j hij hi hj
    obtain ⟨t, h0, h1⟩ := not_not.mp (he ⟨j.val, hj⟩)
    exact ⟨t, fun x hx => h0 x (show x < j by omega) (by omega), h1⟩
  · refine (sum_le_sum (fun j _ => missing_witness (N := m) hn (Fin.castLE hh j))).trans ?_
    simp

theorem bad_child {x b : ℕ} (hx : L ≤ x) (hb : b ≤ z) :
    prob (fun F : Mat b x => ¬ ColumnsOK (tr F)) ≤
      ((z : ℝ) ^ 2 + z) * (1 / 2 : ℝ) ^ L := by
  let e : Mat b x ≃ Mat x b := ⟨tr, tr, fun _ => rfl, fun _ => rfl⟩
  have he : prob (fun F : Mat b x => ¬ ColumnsOK (tr F)) =
      prob (fun M : Mat x b => ¬ ColumnsOK M) := by
    unfold prob avg
    rw [Fintype.card_congr e]
    exact congrArg (fun t : ℝ => t / Fintype.card (Mat x b)) (Fintype.sum_equiv e _ _ (fun _ => rfl))
  rw [he]
  refine (bad_columns _ _).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · gcongr
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hx

def childBad (L z : ℕ) (hh : h ≤ n) (r : ℕ) (M : Mat m n) : Prop :=
  ∃ t : Fibres n (childSize (m := m) (h := h) r) r, exposed hh r M = t.val ∧
    L ≤ childSize r t.val.1 ∧ t.val.2.card ≤ z ∧
    ¬ ColumnsOK (slice M (pickedRows t) (sqMap t.val.2))

theorem child_risk (hh : h ≤ n) :
    prob (fun M : Mat m n => childBad L z hh r M) ≤ ((z : ℝ) ^ 2 + z) * (1 / 2 : ℝ) ^ L := by
  let P := fun (t : Fibres n (childSize (m := m) (h := h) r) r)
      (F : Mat t.val.2.card (childSize r t.val.1)) =>
    L ≤ childSize r t.val.1 ∧ t.val.2.card ≤ z ∧ ¬ ColumnsOK (tr F)
  apply retained_risk hh P _ (by positivity)
  intro t
  by_cases hx : L ≤ childSize r t.val.1
  · by_cases hb : t.val.2.card ≤ z
    · exact (prob_mono (fun _ h => h.2.2)).trans (bad_child hx hb)
    · rw [show prob (P t) = 0 by simp [P, prob, avg, hb]]; positivity
  · rw [show prob (P t) = 0 by simp [P, prob, avg, hx]]; positivity

theorem extra_of_pass (hh : h ≤ n) (hh' : 15 ≤ h) (hr : r + L ≤ m)
    (hL : 0 < L) (hL' : m ≤ L ^ 4)
    (had : ∀ x b, L ≤ x → x ≤ m → l ≤ b → b ≤ z → Admissible b x)
    (hp : ∀ x, x ≤ m → r + width x ≤ p)
    {M : Mat m n} (hb : Basic hh r z M) (hl : l ≤ (surviving r h (rowSort M)).card)
    (hd : Detect M q p) (hw : InitialW M h) (hg : Gap M r L)
    (hf : ¬ childBad L z hh r M) : Extra hh (childSize r) r q p M := by
  obtain ⟨hx, hm, k, hk, hc, hn⟩ := cutoff_spec M hh hh' hr hg
  let x := childSize r (initial hh M)
  let B := surviving r h (rowSort M)
  have hA : Admissible B.card x := had _ _ hx (by omega) hl hb.2.1
  refine ⟨hL.trans_le hx, hm, hL'.trans (Nat.pow_le_pow_left hx _), hA, hp _ (by omega),
    hd, k, by omega, hc, hn, fun i j hij hi hj => hw i j hij (by omega) hj,?_⟩
  let t : Fibres n (childSize (m := m) (h := h) r) r :=
    ⟨(initial hh M, B), hL.trans_le hx, hm, hA, fun _ hj => (mem_filter.mp hj).2.1⟩
  have he : exposed hh r M = t.val := true_exposure hh hb.1 r
  have hOK : ColumnsOK (slice M (pickedRows t) (sqMap B)) :=
    Classical.byContradiction fun h => hf ⟨t, he, hx, hb.2.1, h⟩
  have hF := child_eq hh hb.1 t he
  intro g hg'
  have eq : g = picked t := funext fun i => Fin.ext (hg' i)
  rw [eq]
  change ColumnsOK (tr (slice (tr (rowSort M)) (sqMap t.val.2) (picked t)))
  rw [← hF]
  exact hOK

def extraCost (N m r h l z L : ℕ) (v : ℝ) : ℝ :=
  v + (exp (m * (1 / 2 : ℝ) ^ 15 - log 2 * r) + 14 * L * (32768 / √(m : ℝ))) +
  h * exp (-(m : ℝ) * (1 / 2) ^ 16) + suffixCost N m r l z + ((z : ℝ) ^ 2 + z) * (1 / 2 : ℝ) ^ L

theorem extra_failure [NeZero m] (hh : h ≤ n) (hh' : 15 ≤ h) (hn : n = h + N)
    (hn' : 15 < n) (hr : r + L ≤ m) (hL : 0 < L) (hL' : m ≤ L ^ 4)
    (had : ∀ x b, L ≤ x → x ≤ m → l ≤ b → b ≤ z → Admissible b x)
    (hp : ∀ x, x ≤ m → r + width x ≤ p)
    {v : ℝ} (hd : prob (fun M : Mat m n => ¬ Detect M q p) ≤ v) :
    prob (fun M : Mat m n => Basic hh r z M ∧ ¬ Extra hh (childSize r) r q p M) ≤
      extraCost N m r h l z L v := by
  let g : Fin N → Fin n := fun i => ⟨h + i.val, by omega⟩
  have hg : Shift g h := fun _ => rfl
  let A := fun M : Mat m n => ¬ Detect M q p
  let B := fun M : Mat m n => ¬ Gap M r L
  let C' := fun M : Mat m n => ¬ InitialW M h
  let Y := fun M : Mat m n => ¬ SuffixOK r l z (tr (slice M (perm (initial hh M)) g))
  let F := fun M : Mat m n => childBad L z hh r M
  have hy : prob Y ≤ suffixCost N m r l z :=
    (suffix_risk hh hg (fun Y => ¬ SuffixOK r l z Y)).trans (suffix_bound (by omega))
  have h1 := (union_two A B).trans (add_le_add hd (gap_risk hn'.le r L))
  have h2 := (union_two (fun M => A M ∨ B M) C').trans (add_le_add h1 (initialW_risk hh hn'))
  have h3 := (union_two (fun M => (A M ∨ B M) ∨ C' M) Y).trans (add_le_add h2 hy)
  have h4 := (union_two (fun M => ((A M ∨ B M) ∨ C' M) ∨ Y M) F).trans
    (add_le_add h3 (child_risk hh))
  refine le_trans (prob_mono ?_) h4
  rintro M ⟨hb, he⟩
  by_contra! hx
  have hsy := suffix_transfer hh M hg hn hb.1 (not_not.mp hx.1.2)
  exact he (extra_of_pass hh hh' hr hL hL' had hp hb hsy.1.1 (not_not.mp hx.1.1.1.1)
    (not_not.mp hx.1.1.2) (not_not.mp hx.1.1.1.2) hx.2)

end
end SortTime

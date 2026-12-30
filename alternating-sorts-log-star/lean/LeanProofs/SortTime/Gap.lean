import LeanProofs.SortTime.Suffix

/-! Selecting k using only the initial columns. -/
namespace SortTime
noncomputable section
open Real Finset
open scoped Classical
variable {m n h r L : ℕ}

def cutoff (X : Mat m h) (r : ℕ) :=
  Nat.findGreatest (fun k => r ≤ pop X k) 14

def childSize (r : ℕ) (X : Mat m h) := pop X (cutoff X r) - r

def Gap (M : Mat m n) (r L : ℕ) : Prop :=
  pop M 15 < r ∧ ∀ i : Fin 14, ∀ j : Fin L, pop M (i.val + 1) ≠ r + j.val

theorem pop_initial (M : Mat m n) (hh : h ≤ n) {k : ℕ} (hk : k ≤ h) :
    pop (initial hh M) k = pop M k := by
  unfold pop
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hi j hj
    exact hi ⟨j.val, by omega⟩ hj
  · intro hi j hj
    exact hi (Fin.castLE hh j) hj

theorem cutoff_spec (M : Mat m n) (hh : h ≤ n) (hh' : 15 ≤ h) (hr : r + L ≤ m)
    (hg : Gap M r L) :
    let x := childSize r (initial hh M)
    L ≤ x ∧ r + x ≤ m ∧ ∃ k, k ≤ 14 ∧ pop M k = r + x ∧ pop M (k + 1) < r := by
  let X := initial hh M
  let k := cutoff X r
  have h0 : pop X 0 = m := by
    simp [pop, ZeroOn]
  have hk : k ≤ 14 := Nat.findGreatest_le _
  have hp : r ≤ pop X k := Nat.findGreatest_spec (P := fun i => r ≤ pop X i) (show 0 ≤ 14 by omega)
    (show r ≤ pop X 0 by omega)
  have he : pop X k = pop M k := pop_initial M hh (by omega)
  have hm : pop X k ≤ m :=
    (card_filter_le _ _).trans (by simp)
  have hnext : pop M (k + 1) < r := by
    by_cases h : k = 14
    · rw [h]; exact hg.1
    rw [← pop_initial M hh (by omega : k + 1 ≤ _)]
    exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun t => r ≤ pop X t)
      (n := 14) (k := k + 1) (show k < k + 1 by omega) (by omega))
  have hl : r + L ≤ pop X k := by
    by_cases h : k = 0
    · rw [h]; omega
    by_contra! hlt
    have hn := hg.2 ⟨k - 1, by omega⟩ ⟨pop X k - r, by omega⟩
    change pop M (k - 1 + 1) ≠ r + (pop X k - r) at hn
    rw [show k - 1 + 1=k by omega] at hn
    omega
  change L ≤ pop X k - r ∧ r + (pop X k - r) ≤ m ∧ _
  exact ⟨by omega, by omega, k, hk, (show pop M k = r + (pop X k - r) by omega), hnext⟩

theorem pop_hits (M : Mat m n) {k : ℕ} (hk : k ≤ n) :
    pop M k = hits (fun x : Fin n → Bool => x ∘ Fin.castLE hk = fun _ => false) M := by
  unfold pop hits
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => funext fun j => h (Fin.castLE hk j) j.isLt,
    fun h j hj => congrFun h ⟨j.val, hj⟩⟩

theorem pop_atom [NeZero m] {k : ℕ} (hk : k ≤ n) (hk' : 1 ≤ k) (hk'' : k ≤ 14) (u : ℕ) :
    prob (fun M : Mat m n => pop M k = u) ≤ 32768 / √(m : ℝ) := by
  let P := fun x : Fin n → Bool => x ∘ Fin.castLE hk = fun _ => false
  have hp : prob P = (1 / 2 : ℝ) ^ k := pattern_prob _ (Fin.castLE_injective hk) _
  have h1 : 0 < prob P := by rw [hp]; positivity
  have h2 : prob P ≤ 1 / 2 := by
    rw [hp]
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hk'
  have h3 : (1 / 2 : ℝ) ^ 14 ≤ prob P := by
    rw [hp]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk''
  have ha := atom_bound (ι := Fin m) P u h1 h2
  rw [Fintype.card_fin] at ha
  simp_rw [fun M => pop_hits M hk]
  refine le_trans (prob_change_instance ha) ?_
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h3 (sqrt_nonneg (m : ℝ))]

theorem gap_risk [NeZero m] (hn : 15 ≤ n) (r L : ℕ) :
    prob (fun M : Mat m n => ¬ Gap M r L) ≤
    exp (m * (1 / 2 : ℝ) ^ 15 - log 2 * r) + 14 * L * (32768 / √(m : ℝ)) := by
  let P := fun x : Fin n → Bool => x ∘ Fin.castLE hn = fun _ => false
  have hp : prob P = (1 / 2 : ℝ) ^ 15 := pattern_prob _ (Fin.castLE_injective hn) _
  let A := fun M : Mat m n => (r : ℝ) ≤ hits P M
  let B := fun ij : Fin 14 × Fin L => fun M : Mat m n =>
    pop M (ij.1.val + 1) = r + ij.2.val
  refine le_trans (prob_mono (Q := fun M => A M ∨ ∃ ij, B ij M) ?_) ((union_two _ _).trans
    (add_le_add ?_ ((union_bound B).trans ?_)))
  · intro M h
    by_cases he : pop M 15 < r
    · right
      have hh : ¬ ∀ i : Fin 14, ∀ j : Fin L, pop M (i.val + 1) ≠ r + j.val := fun hb => h ⟨he, hb⟩
      push Not at hh
      obtain ⟨i, j, hij⟩ := hh
      exact ⟨(i, j), hij⟩
    · left
      rw [pop_hits M hn] at he
      exact Nat.cast_le.mpr (le_of_not_gt he)
  · have ht := upper_tail (ι := Fin m) P r
    rw [hp, Fintype.card_fin] at ht
    exact prob_change_instance ht
  · have hb (ij) : prob (B ij) ≤ 32768 / √(m : ℝ) :=
      pop_atom (k := ij.1.val + 1) (by omega) (by omega) (by omega) _
    exact (sum_le_sum (fun i _ => hb i)).trans (by simp)

end
end SortTime

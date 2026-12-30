import LeanProofs.SortTime.FibreRisk

/-! Finite risk bounds in the unexposed columns, in provisional row order. -/
namespace SortTime
noncomputable section
open Real Finset
open scoped Classical
variable {m N r l z : ℕ}

theorem missing_witness (hr : r < m) (j : Fin m) :
    prob (fun Y : Mat N m => ¬ ∃ i, (∀ t : Fin m, t < j → t.val < r → Y i t = false) ∧
      Y i j = true) ≤ exp (-(N : ℝ) * (1 / 2) ^ (r + 1)) := by
  let u : Fin (r + 1) := ⟨min j.val r, by omega⟩
  let c := Fin.castLE (show r + 1 ≤ m by omega)
  let f := (Equiv.swap (c u) j) ∘ c
  have hf : Function.Injective f := (Equiv.swap _ _).injective.comp (Fin.castLE_injective _)
  let v := fun t => decide (t = u)
  apply le_trans _ (missing_pattern (m := N) f hf v)
  apply prob_mono
  intro Y h i hi
  apply h
  refine ⟨i,?_,?_⟩
  · intro t ht ht'
    let w : Fin (r + 1) := ⟨t.val, by omega⟩
    have hw : w < u := by change t.val < min j.val r; omega
    have hw' : c w ≠ c u := (Fin.castLE_injective _).ne hw.ne
    have he : f w = t := Equiv.swap_apply_of_ne_of_ne hw' (show c w ≠ j from ht.ne)
    have hh : Y i (f w) = v w := congrFun hi w
    rw [he] at hh
    exact hh.trans (by simp [v, hw.ne])
  · have he : f u = j := Equiv.swap_apply_left _ _
    have hh : Y i (f u) = v u := congrFun hi u
    rw [he] at hh
    exact hh.trans (by simp [v])

theorem witness_risk (hr : r < m) :
    prob (fun Y : Mat N m => ¬ Witness (tr Y) r) ≤
      m * exp (-(N : ℝ) * (1 / 2) ^ (r + 1)) := by
  let P := fun j (Y : Mat N m) => ¬ ∃ i, (∀ t : Fin m, t < j → t.val < r → Y i t = false) ∧
      Y i j = true
  refine le_trans (prob_mono (Q := fun Y => ∃ j, P j Y) ?_) ((union_bound P).trans ?_)
  · intro Y h
    by_contra! hn
    apply h
    intro i j hi hij
    obtain ⟨l, h0, h1⟩ := not_not.mp (hn j)
    exact ⟨l, fun t ht => h0 t (ht.trans_lt hij) (by omega), h1⟩
  · exact le_trans (sum_le_sum (fun j _ => missing_witness (N := N) hr j)) (by simp)

def suffixCost (N m r l z : ℕ) : ℝ :=
  exp (log 2 * l - N * (1 / 2 : ℝ) ^ r / 2) + exp (N * (1 / 2 : ℝ) ^ r - log 2 * z) +
    m * exp (-(N : ℝ) * (1 / 2) ^ (r + 1))

def SuffixOK (r l z : ℕ) (Y : Mat N m) :=
  (l ≤ pop Y r ∧ pop Y r ≤ z) ∧ Witness (tr Y) r

theorem suffix_bound (hr : r < m) :
    prob (fun Y : Mat N m => ¬ SuffixOK r l z Y) ≤ suffixCost N m r l z := by
  let f := Fin.castLE hr.le
  let P := fun x : Fin m → Bool => x ∘ f = fun _ => false
  have hp : prob P = (1 / 2 : ℝ) ^ r := pattern_prob f (Fin.castLE_injective hr.le) _
  have he (A : Mat N m) : pop A r = hits P A := by
    unfold pop hits
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hz
      exact funext (fun j => hz (f j) j.isLt)
    · intro hx j hj
      exact congrFun hx ⟨j.val, hj⟩
  let L := fun Y : Mat N m => (hits P Y : ℝ) ≤ l
  let H := fun Y : Mat N m => (z : ℝ) ≤ hits P Y
  let W := fun Y : Mat N m => ¬ Witness (tr Y) r
  refine le_trans (prob_mono (Q := fun Y => (L Y ∨ H Y) ∨ W Y) ?_)
    ((union_two _ _).trans (add_le_add ((union_two _ _).trans ?_) (witness_risk hr)))
  · intro Y h
    by_contra! hn
    apply h
    unfold SuffixOK
    rw [he]
    have hl := le_of_not_ge (hn.1.1 : ¬ L Y)
    have hu := le_of_not_ge (hn.1.2 : ¬ H Y)
    exact ⟨⟨Nat.cast_le.mp hl, Nat.cast_le.mp hu⟩, not_not.mp hn.2⟩
  · have hl := lower_tail (ι := Fin N) P l
    have hu := upper_tail (ι := Fin N) P z
    rw [hp, Fintype.card_fin] at hl hu
    exact add_le_add (prob_change_instance hl) (prob_change_instance hu)

theorem suffix_card {n h : ℕ} (M : Mat m n) {g : Fin N → Fin n}
    (hg : Shift g h) (hn : n = h + N) (r : ℕ) :
    pop (tr (slice M id g)) r = (surviving r h M).card := by
  unfold pop surviving
  apply card_bij (fun j _ => g j)
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, by have := hg j; omega, (mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ he => hg.mono.injective he
  · intro i hi
    obtain ⟨j, rfl⟩ := hg.cover (mem_filter.mp hi).2.1 (by omega)
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.2⟩, rfl⟩

theorem suffix_transfer {n h : ℕ} (hh : h ≤ n) (M : Mat m n) {g : Fin N → Fin n}
    (hg : Shift g h) (hn : n = h + N) (hd : Function.Injective (initial hh M))
    (hy : SuffixOK r l z (tr (slice M (perm (initial hh M)) g))) :
    (l ≤ (surviving r h (rowSort M)).card ∧ (surviving r h (rowSort M)).card ≤ z) ∧
      Witness (rowSort M) r := by
  have he : perm (initial hh M) = perm M :=
    first_order M (x := Fin.castLE hh) (fun i => (Nat.zero_add _).symm) hd
  rw [he] at hy
  change SuffixOK r l z (tr (slice (rowSort M) id g)) at hy
  unfold SuffixOK at hy
  rw [suffix_card _ hg hn] at hy
  refine ⟨hy.1,?_⟩
  intro i j hi hij
  obtain ⟨k, h0, h1⟩ := hy.2 i j hi hij
  exact ⟨g k, h0, h1⟩

end
end SortTime

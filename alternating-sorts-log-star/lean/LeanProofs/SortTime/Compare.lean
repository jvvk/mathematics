import LeanProofs.SortTime.Frame

/-! Comparing the last changes in a projected process. -/
namespace SortTime
noncomputable section
variable {m n b a d k : ℕ} {A : Mat m n} {f u : Fin b → Fin m} {g : Fin a → Fin n}

/-- All columns after the permanent prefix are distinguished by the selected rows. -/
def Wide (A : Mat m n) (f : Fin b → Fin m) (k : ℕ) :=
  ∀ i j : Fin n, k ≤ i.val → k ≤ j.val → (∀ l, A (f l) i = A (f l) j) → i = j

theorem Frame.wide_step (h : Frame A f u g d k) (hw : Wide A f k) :
    Wide (colSort (rowSort A)) u k := by
  intro i j hi hj he
  apply (perm (tr (rowSort A))).injective
  apply hw _ _ (h.step.front.tail hi) (h.step.front.tail hj)
  intro l
  obtain ⟨t, rfl⟩ := (perm (slice A f g)).surjective l
  rw [← h.perms]
  exact he t

theorem Frame.wide_even (h : Frame A f u g d k) (hw : Wide A f k) (l : ℕ) :
    Wide (E A (l + 1)) u k := by
  induction l with
  | zero => rw [E_next, C_eq, R_eq]; exact h.wide_step hw
  | succ l ih => rw [E_next, C_eq, R_eq]; exact (h.even l).1.wide_step ih

theorem Frame.quiet (h : Frame A u u g d k) (hw : Wide A u k)
    (hs : Monotone (fun i => toLex (tr A i))) (he : rowSort (slice A u g) = slice A u g) :
    colSort (rowSort A) = rowSort A := by
  have hp : Holds A (d + b) := by
    intro i hi
    by_cases hl : i.val < d
    · exact h.front i hl
    obtain ⟨j, rfl⟩ := h.packed.cover (i := i) (by omega) hi
    rw [h.perms, (row_unchanged.mp he) j j.isLt]
  rw [col_unchanged]
  apply front_holds
  intro i j _ hij
  by_cases hl : i.val < k
  · obtain ⟨a, h0, h1⟩ := (witness_move _ h.wc) i j hl hij
    exact (witness_pair h0 h1 (sorted A)).le
  have hlt : toLex (tr A i) < toLex (tr A j) := by
    apply lt_of_le_of_ne (hs hij.le)
    intro e
    exact hij.ne (hw i j (by omega) (by omega) (fun l => congrFun (congrArg ofLex e) _))
  obtain ⟨l, hl', hlt⟩ := hlt
  have hsmall : l.val < d + b := by
    by_contra! hx
    exact hij.ne (hw i j (by omega) (by omega) (fun t => hl' (u t) (by
      have := h.packed t; omega)))
  apply le_of_lt
  refine ⟨l, ?_, ?_⟩
  · intro t ht
    change A (perm A t) i = A (perm A t) j
    rw [hp _ (by omega)]
    exact hl' t ht
  · change A (perm A l) i < A (perm A l) j
    rw [hp _ hsmall]
    exact hlt

theorem transpose_even (M : Mat n m) (l : ℕ) : E (tr (rowSort M)) l = tr (R M l) := by
  induction l with
  | zero => rw [R_eq]; rfl
  | succ l ih =>
    rw [E_next, C_eq, R_eq, R_next, C_eq]
    change colSort (rowSort (E (tr (rowSort M)) l)) = _
    rw [ih]; rfl

theorem transpose_odd (M : Mat n m) (l : ℕ) : R (tr (rowSort M)) l = tr (C M l) := by
  rw [R_eq, C_eq]
  exact congrArg rowSort (transpose_even M l)

theorem transpose_seq (M : Mat n m) (s : ℕ) :
    seq (tr (rowSort M)) s = tr (seq M (s + 1)) := by
  by_cases e : s % 2 = 1
  · obtain ⟨l, rfl⟩ : ∃ l, s = 2 * l + 1 := ⟨s / 2, by omega⟩
    exact transpose_odd M l
  · obtain ⟨l, rfl⟩ : ∃ l, s = 2 * l := ⟨s / 2, by omega⟩
    exact transpose_even M l

variable {M : Mat n m}

theorem rectangle_projection (h : Frame (tr (rowSort M)) f u g d k) {s : ℕ} (hs : 1 ≤ s) :
    slice (tr (seq M (s + 1))) u g = seq (slice (tr (rowSort M)) f g) s := by
  rw [← transpose_seq]
  exact h.restrict hs

theorem rectangle_U (h : Frame (tr (rowSort M)) f u g d k)
    (hw : Wide (tr (rowSort M)) f k) :
    U M ≤ U (slice (tr (rowSort M)) f g) + 2 := by
  let F := slice (tr (rowSort M)) f g
  have h1 : 1 ≤ U F := le_U (Or.inl rfl)
  rcases U_mem M with e|⟨l, e, hch⟩
  · omega
  change U M ≤ U F + 2
  by_contra! hlt
  obtain ⟨t, rfl⟩ : ∃ t, l = (t + 1) + 1 := ⟨l - 2, by omega⟩
  have he : rowSort (E F (t + 1)) = E F (t + 1) := by
    by_contra hn
    have := le_U (A := F) (t := 2 * (t + 1) + 1) (Or.inr ⟨t + 1, rfl, hn⟩)
    omega
  obtain ⟨hf, hp⟩ := h.even t
  have hq := hf.quiet (h.wide_even hw t) (by
    rw [transpose_even, R_eq]; exact sorted _) (by rw [hp]; exact he)
  rw [transpose_even] at hq
  apply hch
  rw [Nat.mul_add 2 (t + 1), Nat.mul_one]
  change rowSort (C M (t + 1)) = C M (t + 1)
  rw [C_eq]
  exact congrArg tr hq

/-- Old column labels are in sorted order. Replacing the row order by
a permutation fixing q but moving the p-prefix forces a new leading list. -/
def Detect (M : Mat n m) (q p : ℕ) : Prop :=
  ¬ Holds (tr (R M 0)) (width m) ∧
  ∀ (ρ : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)),
    let B := slice M ρ σ
    colSort B = B → (∀ i : Fin n, i.val < q → π i = i) →
    (¬ ∀ i : Fin n, i.val < p → π i = i) → ¬ Holds (tr (B ∘ π)) (width m)

theorem reorder (M : Mat n m) (s : ℕ) :
    ∃ (ρ : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)), seq M s = slice M ρ σ := by
  induction s with
  | zero => exact ⟨Equiv.refl _, Equiv.refl _, rfl⟩
  | succ s ih =>
    obtain ⟨ρ, σ, h⟩ := ih
    rw [seq, h]
    split
    · exact ⟨(perm (slice M ρ σ)).trans ρ, σ, rfl⟩
    · exact ⟨ρ, (perm (tr (slice M ρ σ))).trans σ, rfl⟩

theorem rectangle_V {q p : ℕ} (h : Frame (tr (rowSort M)) f u g d k)
    (hd : Detect M q p) (hq : q ≤ k) (hp : k + width a ≤ p) :
    V (slice (tr (rowSort M)) f g) + 2 ≤ V M := by
  let F := slice (tr (rowSort M)) f g
  rcases V_mem F with e|⟨l, e, hch⟩
  · change V F + 2 ≤ V M
    rw [e]
    exact le_V (Or.inr ⟨0, rfl, hd.1⟩)
  obtain ⟨hf, he⟩ := h.odd l
  rw [transpose_odd] at hf he
  have hh : Holds (C M l) q := fun i hi => hf.front i (by omega)
  have hn : ¬ Holds (C M l) p := by
    intro hw
    apply hch
    intro i hi
    have eq : g (perm (tr (slice (tr (C M l)) u g)) i) = g i :=
      (hf.perms i).symm.trans (hw _ (by have := h.cols i; omega))
    rw [he] at eq
    exact h.cols.mono.injective eq
  obtain ⟨ρ, σ, hs⟩ := reorder M (2 * l + 2)
  change C M l = _ at hs
  have hc : colSort (C M l) = C M l := by rw [C_eq]; exact col_idem _
  have hnew : ¬ Holds (tr (R M (l + 1))) (width m) := by
    rw [R_next]
    rw [hs] at hc hh hn ⊢
    exact hd.2 ρ σ (perm (slice M ρ σ)) hc hh hn
  change V F + 2 ≤ V M
  rw [e, show 2 * l + 2 + 2 = 2 * (l + 1) + 2 by omega]
  exact le_V (Or.inr ⟨l + 1, rfl, hnew⟩)

theorem rectangle_frame (hK : Witness (tr (rowSort M)) d)
    (hP : Witness (rowSort M) k) (hf : StrictMono f) (hu : Shift u d)
    (hg : Shift g k) (hB : Selects (tr (rowSort M)) f d k)
    (hA : Selects (rowSort M) g k d) (hw : Wide (tr (rowSort M)) f k)
    (hd : Function.Injective (slice (tr (rowSort M)) f g)) :
    Frame (tr (rowSort M)) f u g d k := by
  refine ⟨front_holds ?_, hK, hP, hf, hu, hg, hB, hA,?_,?_⟩
  · intro i j hi hij
    obtain ⟨l, h0, h1⟩ := hK i j hi hij
    exact (witness_pair h0 h1 (sorted M)).le
  · intro i j he; rw [hd he]
  · intro i j he
    have eq := hw (g i) (g j) (by have := hg i; omega) (by have := hg j; omega)
      (fun l => congrFun he l)
    rw [eq]

theorem basic_bound (hP : Witness (rowSort M) k) (hf : StrictMono f) (hu : Shift u 0)
    (hg : Shift g k) (hall : n = k + a) (hJ : Selects (tr (rowSort M)) f 0 k)
    (hw : Wide (tr (rowSort M)) f k) : T M ≤ 2 * b + 5 := by
  have h : Frame (tr (rowSort M)) f u g 0 k := by
    refine ⟨fun i hi => by omega, fun i j hi => by omega, hP, hf, hu, hg, hJ,?_,?_,?_⟩
    · intro i
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨by have := hg j; omega, fun l hl => by omega⟩
      · rintro ⟨hi, _⟩; exact hg.cover hi (by omega)
    · intro i j he
      funext l
      by_cases hl : l.val < k
      · exact (((hJ _).mp ⟨i, rfl⟩).2 _ hl).trans (((hJ _).mp ⟨j, rfl⟩).2 _ hl).symm
      obtain ⟨t, rfl⟩ := hg.cover (i := l) (by omega) (by omega)
      exact congrFun he t
    · intro i j he
      have eq := hw (g i) (g j) (by have := hg i; omega) (by have := hg j; omega)
        (fun l => congrFun he l)
      rw [eq]
  let F := slice (tr (rowSort M)) f g
  have ht := (V_le_T_le_U M).2
  have hu' : U M ≤ U F + 2 := rectangle_U h hw
  have ht' : U F ≤ T F := rows_bound F (U_mem F)
  have hb := T_bound F
  omega

/-- Extend witnesses internal to K using P for columns outside J and
the nonzero rows of F for B. -/
theorem extend_K (hB : Selects A f d k) (hA : Selects (tr A) g k d)
    (hfirst : ∀ i j : Fin m, i < j → j.val < d →
      ∃ l, (∀ t ≤ i, A t l = false) ∧ A j l = true)
    (hz : ∀ i : Fin m, i.val < d → ZeroOn (A i) k)
    (hn : ∀ i, ∃ j, slice A f g i j = true) : Witness A d := by
  intro i j hi hij
  by_cases hj : j.val < d
  · exact hfirst _ _ hij hj
  by_cases he : ZeroOn (A j) k
  · obtain ⟨l, rfl⟩ := (hB _).mpr ⟨by omega, he⟩
    obtain ⟨t, ht⟩ := hn l
    exact ⟨g t, fun x hx => ((hA _).mp ⟨t, rfl⟩).2 _ (by omega), ht⟩
  unfold ZeroOn at he
  push Not at he
  obtain ⟨l, hl, he⟩ := he
  exact ⟨l, fun x hx => hz x (by omega) _ hl, Bool.eq_true_of_not_eq_false he⟩

theorem extend_square (hz : ∀ i, (∃ j, f j = i) ↔ ZeroOn (A i) k)
    (hg : Shift g k) (hall : n = k + a)
    (hfirst : ∀ i j : Fin n, i < j → j.val < k →
      ∃ l, (∀ t ≤ i, A l t = false) ∧ A l j = true)
    (hn : ∀ j, ∃ i, slice A f g i j = true) : Witness (tr A) k := by
  intro i j hi hij
  by_cases hj : j.val < k
  · exact hfirst _ _ hij hj
  obtain ⟨l, rfl⟩ := hg.cover (i := j) (by omega) (by omega)
  obtain ⟨t, ht⟩ := hn l
  exact ⟨f t, fun x hx => (hz _).mp ⟨t, rfl⟩ _ (by omega), ht⟩

end
end SortTime

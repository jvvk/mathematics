import LeanProofs.WilfInvolution.Diamond

/-!
# Wilf's identity for even `k`: sorting the up/down word (Section 6 of the note)

`cnt α w γ` counts the walks of signatures (weakly decreasing `Fin k → ℤ`) from `α` to `γ` whose sequence of up
(`true`) and down (`false`) steps is the word `w`, every intermediate signature being legal. The local swap
(`card_DU_eq_card_UD`) gives `cnt α (u ++ D :: U :: v) γ = cnt α (u ++ U :: D :: v) γ`.
-/

namespace WilfInvolution

open Finset

variable {k : ℕ}

/-- One step: up (`true`) adds `e i`, down subtracts it. -/
def stepS (a : Fin k → ℤ) (b : Bool) (i : Fin k) : Fin k → ℤ := if b then a + e i else a - e i

/-- Walks with sign word `w` from `α` to `γ` through signatures. -/
noncomputable def cnt : (Fin k → ℤ) → List Bool → (Fin k → ℤ) → ℕ
  | α, [], γ => if α = γ then 1 else 0
  | α, b :: w, γ => ∑ i : Fin k, if Antitone (stepS α b i) then cnt (stepS α b i) w γ else 0

lemma cnt_nil (α γ : Fin k → ℤ) : cnt α [] γ = if α = γ then 1 else 0 := by rw [cnt]
lemma cnt_cons (α : Fin k → ℤ) (b : Bool) (w : List Bool) (γ : Fin k → ℤ) :
    cnt α (b :: w) γ = ∑ i : Fin k, if Antitone (stepS α b i) then cnt (stepS α b i) w γ else 0 := by
  rw [cnt]

/-- Grouping a sum over pairs by the value of `g`. -/
lemma sum_group [DecidableEq (Fin k → ℤ)] [hA : ∀ γ : Fin k → ℤ, Decidable (Antitone γ)]
    (g : Fin k × Fin k → (Fin k → ℤ)) (C : Fin k × Fin k → Prop) [DecidablePred C] (f : (Fin k → ℤ) → ℕ) :
    (∑ p : Fin k × Fin k, if C p ∧ Antitone (g p) then f (g p) else 0) =
      ∑ γ ∈ univ.image g, if Antitone γ then (univ.filter fun p => C p ∧ g p = γ).card * f γ else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := univ.image g)
    (fun p _ => Finset.mem_image_of_mem g (mem_univ p))]
  refine Finset.sum_congr rfl fun γ _ => ?_
  split_ifs with hγ
  · rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : g p = γ
    · subst hp; simp [hγ]
    · simp [hp]
  · rw [Finset.sum_filter]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : g p = γ
    · subst hp; simp [hγ]
    · simp [hp]

open Classical in
/-- Two-step sums over `DU` and `UD` pairs agree, for any weight `f` on signatures. -/
lemma sum_DU_eq_sum_UD {α : Fin k → ℤ} (hα : Antitone α) (f : (Fin k → ℤ) → ℕ) :
    (∑ i : Fin k, if Antitone (α - e i) then
        ∑ j : Fin k, (if Antitone (α - e i + e j) then f (α - e i + e j) else 0) else 0) =
    ∑ j : Fin k, if Antitone (α + e j) then
        ∑ i : Fin k, (if Antitone (α + e j - e i) then f (α + e j - e i) else 0) else 0 := by
  set g : Fin k × Fin k → (Fin k → ℤ) := fun p => α - e p.1 + e p.2 with hgdef
  have hg : ∀ p : Fin k × Fin k, α + e p.2 - e p.1 = g p := fun p => by simp only [g]; abel
  have lhs : (∑ i : Fin k, if Antitone (α - e i) then
        ∑ j : Fin k, (if Antitone (α - e i + e j) then f (α - e i + e j) else 0) else 0) =
      ∑ p : Fin k × Fin k, (if Antitone (α - e p.1) ∧ Antitone (g p) then f (g p) else 0) := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : Antitone (α - e i) <;> simp [h1, g]
  have rhs : (∑ j : Fin k, if Antitone (α + e j) then
        ∑ i : Fin k, (if Antitone (α + e j - e i) then f (α + e j - e i) else 0) else 0) =
      ∑ p : Fin k × Fin k, (if Antitone (α + e p.2) ∧ Antitone (g p) then f (g p) else 0) := by
    rw [Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : Antitone (α + e j) <;> simp [h1, ← hg]
  rw [lhs, rhs, sum_group g (fun p => Antitone (α - e p.1)) f, sum_group g (fun p => Antitone (α + e p.2)) f]
  refine Finset.sum_congr rfl fun γ _ => ?_
  by_cases hγ : Antitone γ
  · rw [if_pos hγ, if_pos hγ]
    congr 1
    have h := card_DU_eq_card_UD hα hγ
    have e1 : (univ.filter fun p : Fin k × Fin k => Antitone (α - e p.1) ∧ g p = γ).card = (DU α γ).card := by
      unfold DU; congr 1
    have e2 : (univ.filter fun p : Fin k × Fin k => Antitone (α + e p.2) ∧ g p = γ).card = (UD α γ).card := by
      unfold UD; congr 1; ext p; simp only [hg]
    rw [e1, e2, h]
  · rw [if_neg hγ, if_neg hγ]

/-- **Swapping an adjacent `DU` for `UD` does not change the count.** -/
theorem cnt_swap : ∀ (u : List Bool) {α : Fin k → ℤ}, Antitone α → ∀ (v : List Bool) (γ : Fin k → ℤ),
    cnt α (u ++ false :: true :: v) γ = cnt α (u ++ true :: false :: v) γ
  | [], α, hα, v, γ => by
    show cnt α (false :: true :: v) γ = cnt α (true :: false :: v) γ
    have := sum_DU_eq_sum_UD hα (fun β => cnt β v γ)
    rw [cnt_cons, cnt_cons]
    simp only [stepS, Bool.false_eq_true, if_false, if_true, cnt_cons]
    convert this using 1
  | b :: u, α, hα, v, γ => by
    simp only [List.cons_append]
    rw [cnt_cons, cnt_cons]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact cnt_swap u h v γ
    · rfl

/-! ## Bubble sort -/

/-- Inversions: pairs (down before up). -/
def invCount : List Bool → ℕ
  | [] => 0
  | b :: w => (if b = false then w.count true else 0) + invCount w

/-- The sorted word with the same letters. -/
def sorted (w : List Bool) : List Bool := List.replicate (w.count true) true ++ List.replicate (w.count false) false

lemma sorted_or_DU : ∀ w : List Bool, w = sorted w ∨ ∃ u v, w = u ++ false :: true :: v
  | [] => Or.inl rfl
  | true :: w => by
    rcases sorted_or_DU w with h | ⟨u, v, h⟩
    · left; conv_lhs => rw [h]
      simp [sorted, List.replicate_succ]
    · right; exact ⟨true :: u, v, by rw [h]; rfl⟩
  | false :: w => by
    rcases sorted_or_DU w with h | ⟨u, v, h⟩
    · by_cases hc : w.count true = 0
      · left; conv_lhs => rw [h]
        simp [sorted, hc, List.replicate_succ]
      · right
        obtain ⟨c, hcc⟩ := Nat.exists_eq_succ_of_ne_zero hc
        refine ⟨[], List.replicate c true ++ List.replicate (w.count false) false, ?_⟩
        conv_lhs => rw [h]
        simp [sorted, hcc, List.replicate_succ]
    · right; exact ⟨false :: u, v, by rw [h]; rfl⟩

lemma count_swap (u v : List Bool) (b : Bool) :
    (u ++ false :: true :: v).count b = (u ++ true :: false :: v).count b := by
  simp only [List.count_append, List.count_cons]; omega

lemma invCount_swap : ∀ (u v : List Bool), invCount (u ++ true :: false :: v) < invCount (u ++ false :: true :: v)
  | [], v => by simp [invCount, List.count_cons]
  | b :: u, v => by
    simp only [List.cons_append, invCount]
    have := invCount_swap u v
    rw [count_swap u v true]; omega

lemma sorted_swap (u v : List Bool) : sorted (u ++ false :: true :: v) = sorted (u ++ true :: false :: v) := by
  simp only [sorted, count_swap]

/-- **Sorting.** The count depends only on the numbers of ups and downs. -/
theorem cnt_sorted : ∀ (w : List Bool) {α : Fin k → ℤ}, Antitone α → ∀ γ, cnt α w γ = cnt α (sorted w) γ := by
  intro w
  induction h : invCount w using Nat.strong_induction_on generalizing w with
  | _ N ih =>
    intro α hα γ
    rcases sorted_or_DU w with hs | ⟨u, v, rfl⟩
    · conv_lhs => rw [hs]
    · rw [cnt_swap u hα v γ, sorted_swap]
      exact ih _ (h ▸ invCount_swap u v) _ rfl hα γ

/-- The sum of the entries changes by one per step. -/
lemma cnt_eq_zero_of_sum : ∀ (w : List Bool) (α γ : Fin k → ℤ),
    (∑ i, γ i) - (∑ i, α i) ≠ (w.count true : ℤ) - w.count false → cnt α w γ = 0
  | [], α, γ, h => by
    rw [cnt_nil]; split_ifs with he
    · subst he; simp at h
    · rfl
  | b :: w, α, γ, h => by
    rw [cnt_cons]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · apply cnt_eq_zero_of_sum
      intro h'; apply h
      have hs : (∑ j, stepS α b i j) = (∑ j, α j) + if b then 1 else -1 := by
        cases b <;> simp [stepS, e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_pi_single']
          <;> ring
      rw [hs] at h'
      cases b <;> simp [List.count_cons] at h' ⊢ <;> omega
    · rfl

/-! ## Summing over all words -/

/-- All words of length `m`. -/
def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | m + 1 => (words m).image (List.cons true) ∪ (words m).image (List.cons false)

lemma mem_words : ∀ (m : ℕ) (w : List Bool), w ∈ words m ↔ w.length = m
  | 0, w => by simp [words, List.length_eq_zero_iff]
  | m + 1, w => by
    simp only [words, Finset.mem_union, Finset.mem_image, mem_words m]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> simp [hv]
    · intro hw
      obtain ⟨b, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
      cases b
      · exact Or.inr ⟨v, hw, rfl⟩
      · exact Or.inl ⟨v, hw, rfl⟩

lemma card_words_count : ∀ (m j : ℕ), ((words m).filter fun w => w.count true = j).card = m.choose j
  | 0, j => by
    cases j
    · rfl
    · simp [words]
  | m + 1, j => by
    have hdisj : Disjoint ((words m).image (List.cons true)) ((words m).image (List.cons false)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; simp at h
    simp only [words, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    rw [Finset.filter_image, Finset.filter_image,
      Finset.card_image_of_injective _ (List.cons_injective), Finset.card_image_of_injective _ (List.cons_injective)]
    have hf : ((words m).filter fun a => (false :: a).count true = j) = (words m).filter fun w => w.count true = j := by
      ext w; simp [List.count_cons]
    rw [hf, card_words_count m j]
    cases j with
    | zero =>
      have : ((words m).filter fun a => (true :: a).count true = 0) = ∅ := by
        ext w; simp [List.count_cons]
      rw [this]; simp
    | succ j =>
      have ht : ((words m).filter fun a => (true :: a).count true = j + 1) =
          (words m).filter fun w => w.count true = j := by
        ext w; simp [List.count_cons]
      rw [ht, card_words_count m j, Nat.choose_succ_succ]

/-- **Section 6, counting form.** Closed walks of signatures of length `2n` (summed over all up/down words) number
`C(2n, n)` times the walks with word `UⁿDⁿ`. -/
theorem closed_walks_sorted (n : ℕ) :
    ∑ w ∈ words (2 * n), cnt (0 : Fin k → ℤ) w 0 =
      (2 * n).choose n * cnt (0 : Fin k → ℤ) (List.replicate n true ++ List.replicate n false) 0 := by
  have h0 : Antitone (0 : Fin k → ℤ) := fun _ _ _ => le_rfl
  rw [← Finset.sum_filter_add_sum_filter_not (words (2 * n)) (fun w => w.count true = n)]
  have hzero : ∑ w ∈ (words (2 * n)).filter (fun w => ¬ w.count true = n), cnt (0 : Fin k → ℤ) w 0 = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    simp only [Finset.mem_filter, mem_words] at hw
    apply cnt_eq_zero_of_sum
    have hl : w.count true + w.count false = 2 * n := by
      rw [← hw.1]; exact (List.count_true_add_count_false w)
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    omega
  rw [hzero, add_zero]
  rw [Finset.sum_congr rfl (g := fun _ => cnt (0 : Fin k → ℤ) (List.replicate n true ++ List.replicate n false) 0)]
  · rw [Finset.sum_const, smul_eq_mul, card_words_count]
  · intro w hw
    simp only [Finset.mem_filter, mem_words] at hw
    rw [cnt_sorted w h0 0]
    have hl : w.count true + w.count false = 2 * n := by
      rw [← hw.1]; exact (List.count_true_add_count_false w)
    simp only [sorted, hw.2, show w.count false = n by omega]

end WilfInvolution

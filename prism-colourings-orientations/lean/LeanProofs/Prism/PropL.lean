import LeanProofs.Prism.WordCount
import LeanProofs.Prism.SingleColour

/-!
# Stanley EC1 supplement 4.7(b): Proposition L, there are `4^n` good rings

The paper's proof. Good rings with at least two colours and words with at least two colours are equally many, colouring
by colouring (`card_localW_eq_localR`, with `good_colour_iff`). The remaining words are those with no cut (`2^n` in
`w, z`, and `u…u`), those all grey (`2^n - 1`), all red (`3^n - 2^n - 1`: words in `u, w, z` with a `u` and a `w` or
`z`) and all blue (the same number, changing the first `u` of each run after a `w`/`z` into `v`). They add up to
`2(3^n - 1)`, the number of good rings of one colour. So good rings and words are equinumerous: `4^n`.
-/

namespace Prism

open Finset

variable {n : ℕ} (hn : 0 < n)

/-! ### Words of one colour -/

lemma localW_const (c : Col) (x : Fin n → Let) :
    LocalW hn (fun _ => c) x ↔ ∀ j, wRule c false false (x (prv hn j)) (x j) := by
  simp [LocalW]

lemma wRule_red_const (p l : Let) : wRule .red false false p l ↔ l ≠ .v := by cases p <;> cases l <;> decide
lemma wRule_grey_const (p l : Let) : wRule .grey false false p l ↔ isUV l = true := by
  cases p <;> cases l <;> decide
lemma wRule_blue_const (p l : Let) :
    wRule .blue false false p l ↔ (l = .u → isUV p = true) ∧ (l = .v → isUV p = false) := by
  cases p <;> cases l <;> decide

instance (x : Fin n → Let) : Decidable (HasCut x) := by unfold HasCut; infer_instance

lemma not_hasCut_iff (x : Fin n → Let) : ¬ HasCut x ↔ (∀ i, isUV (x i) = false) ∨ ∀ i, x i = .u := by
  simp only [HasCut, not_and_or, not_exists, Bool.not_eq_true, ne_eq, not_not]

include hn in
/-- The words with no cut: `2^n` in `w, z`, and `u…u`. -/
theorem card_noCut : (univ.filter fun x : Fin n → Let => ¬ HasCut x).card = 2 ^ n + 1 := by
  have hwz : (univ.filter fun x : Fin n → Let => ∀ i, isUV (x i) = false) =
      Fintype.piFinset fun _ => ({.w, .z} : Finset Let) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact forall_congr' fun i => by cases x i <;> decide
  have hu : (univ.filter fun x : Fin n → Let => ∀ i, x i = .u) = {fun _ => .u} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => funext h, fun h i => by rw [h]⟩
  have hdis : Disjoint (univ.filter fun x : Fin n → Let => ∀ i, isUV (x i) = false)
      (univ.filter fun x : Fin n → Let => ∀ i, x i = .u) := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2
    have := h1 ⟨0, hn⟩; rw [h2] at this; exact absurd this (by decide)
  rw [show (univ.filter fun x : Fin n → Let => ¬ HasCut x) =
      (univ.filter fun x : Fin n → Let => ∀ i, isUV (x i) = false) ∪
        (univ.filter fun x : Fin n → Let => ∀ i, x i = .u) by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; exact not_hasCut_iff x]
  rw [Finset.card_union_of_disjoint hdis, hwz, hu, Fintype.card_piFinset]
  simp

include hn in
/-- All-red words with a cut: `3^n - 2^n - 1`. -/
theorem card_redWords :
    (univ.filter fun x : Fin n → Let => HasCut x ∧ ∀ j, x j ≠ .v).card + (2 ^ n + 1) = 3 ^ n := by
  have hall : (univ.filter fun x : Fin n → Let => ∀ j, x j ≠ .v).card = 3 ^ n := by
    rw [show (univ.filter fun x : Fin n → Let => ∀ j, x j ≠ .v) =
        Fintype.piFinset fun _ => ({.u, .w, .z} : Finset Let) by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      exact forall_congr' fun i => by cases x i <;> decide]
    rw [Fintype.card_piFinset]; simp
  rw [← card_noCut hn, ← hall, ← Finset.card_filter_add_card_filter_not
    (s := univ.filter fun x : Fin n → Let => ∀ j, x j ≠ .v) (fun x => HasCut x), Finset.filter_filter,
    Finset.filter_filter]
  congr 1
  · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    rcases (not_hasCut_iff x).1 h with h1 | h1 <;> intro j hj
    · have := h1 j; rw [hj] at this; exact absurd this (by decide)
    · have := h1 j; rw [hj] at this; exact absurd this (by decide)

include hn in
/-- All-grey words with a cut: `2^n - 1`. -/
theorem card_greyWords :
    (univ.filter fun x : Fin n → Let => HasCut x ∧ ∀ j, isUV (x j) = true).card + 1 = 2 ^ n := by
  have hall : (univ.filter fun x : Fin n → Let => ∀ j, isUV (x j) = true).card = 2 ^ n := by
    rw [show (univ.filter fun x : Fin n → Let => ∀ j, isUV (x j) = true) =
        Fintype.piFinset fun _ => ({.u, .v} : Finset Let) by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      exact forall_congr' fun i => by cases x i <;> decide]
    rw [Fintype.card_piFinset]; simp
  rw [← hall, ← Finset.card_filter_add_card_filter_not
    (s := univ.filter fun x : Fin n → Let => ∀ j, isUV (x j) = true) (fun x => HasCut x), Finset.filter_filter,
    Finset.filter_filter]
  congr 1
  · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  · symm; rw [Finset.card_eq_one]
    refine ⟨fun _ => .u, ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (not_hasCut_iff x).1 h2 with h | h
      · have := h ⟨0, hn⟩; rw [h1] at this; exact absurd this (by decide)
      · exact funext h
    · rintro rfl; refine ⟨fun _ => rfl, ?_⟩; rw [not_hasCut_iff]; right; intro; rfl

/-- The paper's map from red words to blue ones: the first `u` after each `w`/`z` becomes `v`. -/
def toBlue (x : Fin n → Let) (j : Fin n) : Let :=
  if x j = .u ∧ isUV (x (prv hn j)) = false then .v else x j

/-- Its inverse: every `v` becomes `u`. -/
def toRed (y : Fin n → Let) (j : Fin n) : Let := if y j = .v then .u else y j

lemma isUV_toBlue (x : Fin n → Let) (j : Fin n) : isUV (toBlue hn x j) = isUV (x j) := by
  unfold toBlue; split_ifs with h
  · rw [h.1]; rfl
  · rfl

/-- All-blue words with a cut are as many as all-red ones. -/
theorem card_blueWords :
    (univ.filter fun y : Fin n → Let =>
      HasCut y ∧ ∀ j, (y j = .u → isUV (y (prv hn j)) = true) ∧ (y j = .v → isUV (y (prv hn j)) = false)).card =
    (univ.filter fun x : Fin n → Let => HasCut x ∧ ∀ j, x j ≠ .v).card := by
  symm
  refine Finset.card_nbij' (toBlue hn) toRed ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨⟨⟨i, hi⟩, ⟨i', hi'⟩⟩, hv⟩ := hx
    refine ⟨⟨⟨i, by rw [isUV_toBlue]; exact hi⟩, ⟨i', ?_⟩⟩, fun j => ⟨fun hu => ?_, fun hvj => ?_⟩⟩
    · unfold toBlue; split_ifs with h
      · decide
      · exact hi'
    · rw [isUV_toBlue]
      unfold toBlue at hu
      by_cases h : x j = .u ∧ isUV (x (prv hn j)) = false
      · rw [if_pos h] at hu; exact absurd hu (by decide)
      · rw [if_neg h] at hu
        cases hp : isUV (x (prv hn j))
        · exact absurd ⟨hu, hp⟩ h
        · rfl
    · unfold toBlue at hvj; split_ifs at hvj with h
      · rw [isUV_toBlue]; exact h.2
      · exact absurd hvj (hv j)
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨⟨⟨i, hi⟩, ⟨i', hi'⟩⟩, hb⟩ := hy
    refine ⟨⟨⟨i, ?_⟩, ?_⟩, fun j => ?_⟩
    · unfold toRed; split_ifs <;> simp_all [isUV]
    · by_cases h : y i' = .v
      · refine ⟨prv hn i', ?_⟩
        have := (hb i').2 h
        unfold toRed; cases hp : y (prv hn i') <;> simp_all [isUV]
      · exact ⟨i', by unfold toRed; rw [if_neg h]; exact hi'⟩
    · unfold toRed; split_ifs <;> simp_all
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
    funext j; unfold toRed toBlue
    split_ifs with h1 h2 <;> simp_all
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy
    funext j; unfold toRed toBlue
    have hb := hy.2 j
    cases hj : y j <;> cases hp : y (prv hn j) <;> simp_all [isUV]

/-! ### Assembly -/

lemma wRule_first_ne : ∀ (c : Col) (last : Bool) (p l : Let), wRule c true last p l → l ≠ .u := by
  intro c last p l; cases c <;> cases last <;> cases p <;> cases l <;> decide

lemma wRule_last_uv : ∀ (c : Col) (first : Bool) (p l : Let), wRule c first true p l → isUV l = true := by
  intro c first p l; cases c <;> cases first <;> cases p <;> cases l <;> decide

/-- A word coloured with at least two colours has a cut: where one arc ends and the next begins. -/
lemma hasCut_of_localW {κ : Fin n → Col} (hκ : ∃ i j, κ i ≠ κ j) {x : Fin n → Let} (h : LocalW hn κ x) :
    HasCut x := by
  obtain ⟨a, ha⟩ := exists_start (hn := hn) hκ
  have h1 := h a
  have h2 := h (prv hn a)
  rw [nxt_prv] at h2
  rw [show decide (κ (prv hn a) ≠ κ a) = true from decide_eq_true ha] at h1
  rw [show decide (κ a ≠ κ (prv hn a)) = true from decide_eq_true (Ne.symm ha)] at h2
  exact ⟨⟨prv hn a, wRule_last_uv _ _ _ _ h2⟩, ⟨a, wRule_first_ne _ _ _ _ h1⟩⟩

open Classical in
/-- **Proposition L.** There are `4^n` good rings. -/
theorem card_goodSet : (goodSet hn).card = 4 ^ n := by
  set D : (Fin n → Col) → ℕ := fun κ =>
    (univ.filter fun p : (Fin n → Bool) × (Fin n → Lab) => Good hn p.1 p.2 ∧ ∀ v, colour hn p.1 p.2 v = κ v).card
  set E : (Fin n → Col) → ℕ := fun κ => (univ.filter fun x : Fin n → Let => HasCut x ∧ LocalW hn κ x).card
  -- every good ring has one colouring
  have hD : (goodSet hn).card = ∑ κ, D κ := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => fun v => colour hn p.1 p.2 v) (t := univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun κ _ => ?_
    congr 1; ext p
    simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
  -- every word with a cut has one colouring
  have hE : (univ.filter fun x : Fin n → Let => HasCut x).card = ∑ κ, E κ := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun x => if h : HasCut x then blockCol hn h else fun _ => .red) (t := univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun κ _ => ?_
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hk⟩
      rw [dite_cond_eq_true (eq_true hx)] at hk
      exact ⟨hx, hk ▸ localW_of_rec hn (rec_blockCol hx) (blockCol_wz hx)⟩
    · rintro ⟨hx, hk⟩
      refine ⟨hx, ?_⟩
      rw [dite_cond_eq_true (eq_true hx)]
      exact (rec_unique hx (rec_of_localW hn hk) (rec_blockCol hx)).symm
  -- two or more colours: equally many
  have hDE : ∀ κ : Fin n → Col, (∃ i j, κ i ≠ κ j) → D κ = E κ := by
    intro κ hκ
    have e1 : D κ = (univ.filter fun p : (Fin n → Bool) × (Fin n → Lab) => LocalR hn p.1 p.2 κ).card := by
      simp only [D]; congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact good_colour_iff hκ
    have e2 : E κ = (univ.filter fun x : Fin n → Let => LocalW hn κ x).card := by
      simp only [E]; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hasCut_of_localW hn hκ h, h⟩⟩
    rw [e1, e2, card_localW_eq_localR hκ]
  -- one colour
  set cR : Fin n → Col := fun _ => .red with hcR
  set cG : Fin n → Col := fun _ => .grey with hcG
  set cB : Fin n → Col := fun _ => .blue with hcB
  have hDR : D cR + 1 = 3 ^ n := by
    rw [← card_allRed hn]; congr 1; simp only [D]; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact allRed_iff p.1 p.2
  have hDB : D cB + 1 = 3 ^ n := by
    rw [← card_allBlue hn]
  have hDG : D cG = 0 := by
    simp only [D, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p - ⟨hg, hc⟩; exact not_allGrey p.1 p.2 hg hc
  have hER : E cR + (2 ^ n + 1) = 3 ^ n := by
    rw [← card_redWords hn]; congr 1; simp only [E]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcR, localW_const, wRule_red_const]
  have hEB : E cB = E cR := by
    rw [show E cR = (univ.filter fun x : Fin n → Let => HasCut x ∧ ∀ j, x j ≠ .v).card by
      simp only [E]; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcR, localW_const, wRule_red_const],
      ← card_blueWords hn]
    simp only [E]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcB, localW_const, wRule_blue_const]
  have hEG : E cG + 1 = 2 ^ n := by
    rw [← card_greyWords hn]; congr 1; simp only [E]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcG, localW_const, wRule_grey_const]
  -- split the sums into the three constant colourings and the rest
  set T : Finset (Fin n → Col) := {cR, cG, cB}
  have hne : ∀ a b : Col, a ≠ b → (fun _ : Fin n => a) ≠ fun _ => b := fun a b hab h =>
    hab (congrFun h ⟨0, hn⟩)
  have hsum : ∀ F : (Fin n → Col) → ℕ, ∑ κ, F κ = F cR + F cG + F cB + ∑ κ ∈ Tᶜ, F κ := by
    intro F
    rw [← Finset.sum_add_sum_compl T]
    simp only [T]
    have h1 : cR ∉ ({cG, cB} : Finset (Fin n → Col)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ (by decide), hne _ _ (by decide)⟩
    have h2 : cG ∉ ({cB} : Finset (Fin n → Col)) := by
      simp only [Finset.mem_singleton]; exact hne _ _ (by decide)
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    ring
  have hrest : ∑ κ ∈ Tᶜ, D κ = ∑ κ ∈ Tᶜ, E κ := by
    refine Finset.sum_congr rfl fun κ hκ => hDE κ ?_
    by_contra h
    push Not at h
    have : κ = fun _ => κ ⟨0, hn⟩ := funext fun i => h i ⟨0, hn⟩
    simp only [T, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hκ
    obtain ⟨h1, h2, h3⟩ := hκ
    cases hc : κ ⟨0, hn⟩ <;> rw [hc] at this
    · exact h1 this
    · exact h2 this
    · exact h3 this
  have hwords : (univ.filter fun x : Fin n → Let => HasCut x).card + (2 ^ n + 1) = 4 ^ n := by
    rw [← card_noCut hn, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun]
    simp [Fintype.card_fin]
    rfl
  rw [hD, hsum D]
  rw [hE, hsum E] at hwords
  rw [hrest]
  omega

open Classical in
/-- **The forward winding orientations**: `W_F = 2^n + 4^n`. -/
theorem card_Wf_closed (hn : 0 < n) :
    ((squareFree hn).filter fun p : (Fin n → Bool) × (Fin n → Bool × Bool) => fwd hn p.1 p.2).card =
      2 ^ n + 4 ^ n := by
  rw [card_Wf hn, card_goodSet hn]

end Prism

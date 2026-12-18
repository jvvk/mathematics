import LeanProofs.WilfInvolution.EncBij
import LeanProofs.WilfInvolution.Signed

/-!
# Wilf's identity, Section 2: splitting a coloured history into its two colours

A coloured history interleaves a red walk and a blue walk that never interact. Hence the signed count
`∑ (-1)^(red events)` over closed coloured histories of length `L` is `∑_r (-1)^r C(L, r) W(r) W(L - r)`, where
`W(r)` counts closed one-colour walks of length `r` (`HS_split`, by recursion on the first event).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution

open Classical

variable (m : ℕ)

/-- Signed count of histories from `st` that end at the standard state, over the alphabet `evSet B`. -/
noncomputable def HS (B : ℕ) (st : State) (L : ℕ) : ℤ :=
  ∑ h ∈ (listsOf (evSet B) L).filter (fun h => Legal st h ∧ states st h L = stdStart m), (-1 : ℤ) ^ redEvents h

/-- Red walks from `ρ` back to the standard red state. -/
noncomputable def RW1 (B : ℕ) (ρ : ℕ → Bool) (L : ℕ) : ℕ :=
  ((listsOf (evSet B) L).filter (fun h => (∀ e ∈ h, e.blue = false) ∧ Legal (ρ, (stdStart m).2) h ∧
    (states (ρ, (stdStart m).2) h L).1 = (stdStart m).1)).card

/-- Blue walks from `β` back to the standard blue state. -/
noncomputable def BW1 (B : ℕ) (β : ℕ → Bool) (L : ℕ) : ℕ :=
  ((listsOf (evSet B) L).filter (fun h => (∀ e ∈ h, e.blue = true) ∧ Legal ((stdStart m).1, β) h ∧
    (states ((stdStart m).1, β) h L).2 = (stdStart m).2)).card

variable {m}

lemma states_cons (st : State) (e : Event) (t : List Event) (n : ℕ) :
    states st (e :: t) (n + 1) = states (Event.next st e) t n := by
  simp [states, List.take_succ_cons, List.foldl_cons]

lemma legal_cons (st : State) (e : Event) (t : List Event) :
    Legal st (e :: t) ↔ e.legal st ∧ Legal (Event.next st e) t := by
  constructor
  · intro h
    refine ⟨by have := h 0 (by simp); simpa [states_zero] using this, fun n hn => ?_⟩
    have := h (n + 1) (by simp; omega)
    simpa [states_cons] using this
  · rintro ⟨h1, h2⟩ n hn
    rcases n with _ | n
    · simpa [states_zero] using h1
    · have := h2 n (by simp at hn; omega)
      simpa [states_cons] using this

lemma redEvents_cons (e : Event) (t : List Event) :
    redEvents (e :: t) = (if e.blue = false then 1 else 0) + redEvents t := by
  unfold redEvents
  rw [List.length_cons, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [add_comm]

/-- Split a sum over lists of length `L + 1` by the first letter. -/
lemma sum_listsOf_succ {α : Type*} (A : Finset α) (L : ℕ) (P : List α → Prop) [DecidablePred P] (f : List α → ℤ) :
    ∑ h ∈ (listsOf A (L + 1)).filter P, f h = ∑ e ∈ A, ∑ t ∈ (listsOf A L).filter (fun t => P (e :: t)), f (e :: t) := by
  simp only [listsOf]
  rw [Finset.filter_image, Finset.sum_image (fun p _ q _ h => by
    simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2)]
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_filter]

lemma card_listsOf_succ {α : Type*} (A : Finset α) (L : ℕ) (P : List α → Prop) [DecidablePred P] :
    ((listsOf A (L + 1)).filter P).card = ∑ e ∈ A, ((listsOf A L).filter (fun t => P (e :: t))).card := by
  simp only [listsOf]
  rw [Finset.filter_image, Finset.card_image_of_injective _ (fun p q h => by
    simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2), Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.card_filter]

lemma HS_zero (B : ℕ) (st : State) : HS m B st 0 = if st = stdStart m then 1 else 0 := by
  unfold HS
  simp only [listsOf]
  by_cases h : st = stdStart m
  · rw [Finset.filter_singleton, if_pos ⟨fun t ht => absurd ht (by simp), by rw [states_zero]; exact h⟩, if_pos h]
    simp [redEvents]
  · rw [Finset.filter_singleton, if_neg (fun h1 => h (by rw [← states_zero st []]; exact h1.2)), if_neg h]; simp

lemma RW1_zero (B : ℕ) (ρ : ℕ → Bool) : RW1 m B ρ 0 = if ρ = (stdStart m).1 then 1 else 0 := by
  unfold RW1; simp only [listsOf]
  by_cases h : ρ = (stdStart m).1
  · rw [Finset.filter_singleton, if_pos ⟨by simp, fun t ht => absurd ht (by simp), by rw [states_zero]; exact h⟩, if_pos h]
    simp
  · rw [Finset.filter_singleton, if_neg (fun h1 => h (by have := h1.2.2; rw [states_zero] at this; exact this)),
      if_neg h]; simp

lemma BW1_zero (B : ℕ) (β : ℕ → Bool) : BW1 m B β 0 = if β = (stdStart m).2 then 1 else 0 := by
  unfold BW1; simp only [listsOf]
  by_cases h : β = (stdStart m).2
  · rw [Finset.filter_singleton, if_pos ⟨by simp, fun t ht => absurd ht (by simp), by rw [states_zero]; exact h⟩, if_pos h]
    simp
  · rw [Finset.filter_singleton, if_neg (fun h1 => h (by have := h1.2.2; rw [states_zero] at this; exact this)),
      if_neg h]; simp

/-- A red event only sees the red state. -/
lemma red_legal_iff (ρ β β' : ℕ → Bool) (e : Event) (hb : e.blue = false) :
    e.legal (ρ, β) ↔ e.legal (ρ, β') := by
  simp [Event.legal, mover, hb]

lemma red_next (ρ β : ℕ → Bool) (e : Event) (hb : e.blue = false) :
    Event.next (ρ, β) e = ((Event.next (ρ, (stdStart m).2) e).1, β) := by
  unfold Event.next; split_ifs <;> simp_all

lemma blue_legal_iff (ρ ρ' β : ℕ → Bool) (e : Event) (hb : e.blue = true) :
    e.legal (ρ, β) ↔ e.legal (ρ', β) := by
  simp [Event.legal, mover, hb]

lemma blue_next (ρ β : ℕ → Bool) (e : Event) (hb : e.blue = true) :
    Event.next (ρ, β) e = (ρ, (Event.next ((stdStart m).1, β) e).2) := by
  unfold Event.next; split_ifs <;> simp_all

lemma HS_succ (B : ℕ) (st : State) (L : ℕ) :
    HS m B st (L + 1) = ∑ e ∈ evSet B,
      if e.legal st then (if e.blue = false then -1 else 1) * HS m B (Event.next st e) L else 0 := by
  unfold HS
  rw [sum_listsOf_succ (evSet B) L (fun h => Legal st h ∧ states st h (L + 1) = stdStart m)
    (fun h => (-1 : ℤ) ^ redEvents h)]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [legal_cons, states_cons, redEvents_cons]
  by_cases hl : e.legal st
  · rw [if_pos hl, Finset.mul_sum]
    have hfil : (listsOf (evSet B) L).filter (fun t => (e.legal st ∧ Legal (Event.next st e) t) ∧
        states (Event.next st e) t L = stdStart m) =
        (listsOf (evSet B) L).filter (fun t => Legal (Event.next st e) t ∧ states (Event.next st e) t L = stdStart m) := by
      ext t; simp [hl]
    rw [hfil]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pow_add]; by_cases hb : e.blue = false <;> simp [hb]
  · rw [if_neg hl]
    apply Finset.sum_eq_zero; intro t ht
    simp only [Finset.mem_filter] at ht; exact absurd ht.2.1.1 hl

lemma RW1_succ (B : ℕ) (ρ : ℕ → Bool) (L : ℕ) :
    RW1 m B ρ (L + 1) = ∑ e ∈ evSet B,
      if e.blue = false ∧ e.legal (ρ, (stdStart m).2) then RW1 m B (Event.next (ρ, (stdStart m).2) e).1 L else 0 := by
  unfold RW1
  rw [card_listsOf_succ (evSet B) L (fun h => (∀ e ∈ h, e.blue = false) ∧ Legal (ρ, (stdStart m).2) h ∧
    (states (ρ, (stdStart m).2) h (L + 1)).1 = (stdStart m).1)]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with hc
  · obtain ⟨hb, hl⟩ := hc
    have hn := red_next (m := m) ρ (stdStart m).2 e hb
    congr 1; ext t
    simp only [Finset.mem_filter, List.mem_cons, forall_eq_or_imp, legal_cons, states_cons, hb, true_and, hl]
    rw [hn]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro t _ ⟨h1, h2, -⟩
    exact hc ⟨h1 e (by simp), ((legal_cons _ _ _).1 h2).1⟩

lemma BW1_succ (B : ℕ) (β : ℕ → Bool) (L : ℕ) :
    BW1 m B β (L + 1) = ∑ e ∈ evSet B,
      if e.blue = true ∧ e.legal ((stdStart m).1, β) then BW1 m B (Event.next ((stdStart m).1, β) e).2 L else 0 := by
  unfold BW1
  rw [card_listsOf_succ (evSet B) L (fun h => (∀ e ∈ h, e.blue = true) ∧ Legal ((stdStart m).1, β) h ∧
    (states ((stdStart m).1, β) h (L + 1)).2 = (stdStart m).2)]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with hc
  · obtain ⟨hb, hl⟩ := hc
    have hn := blue_next (m := m) (stdStart m).1 β e hb
    congr 1; ext t
    simp only [Finset.mem_filter, List.mem_cons, forall_eq_or_imp, legal_cons, states_cons, hb, true_and, hl]
    rw [hn]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro t _ ⟨h1, h2, -⟩
    exact hc ⟨h1 e (by simp), ((legal_cons _ _ _).1 h2).1⟩

/-- Pascal's rule, arranged for the induction. -/
lemma pascal_split (a b : ℕ → ℤ) (L : ℕ) :
    ∑ r ∈ Finset.range (L + 2), (-1 : ℤ) ^ r * ((L + 1).choose r : ℤ) * a r * b (L + 1 - r) =
      ∑ r ∈ Finset.range (L + 1), (-1 : ℤ) ^ r * (L.choose r : ℤ) * a r * b (L + 1 - r) -
      ∑ r ∈ Finset.range (L + 1), (-1 : ℤ) ^ r * (L.choose r : ℤ) * a (r + 1) * b (L - r) := by
  rw [Finset.sum_range_succ' _ (L + 1)]
  rw [Finset.sum_range_succ' (fun r => (-1 : ℤ) ^ r * (L.choose r : ℤ) * a r * b (L + 1 - r)) L]
  have hsplit : ∀ r ∈ Finset.range (L + 1),
      (-1 : ℤ) ^ (r + 1) * ((L + 1).choose (r + 1) : ℤ) * a (r + 1) * b (L + 1 - (r + 1)) =
        (-1 : ℤ) ^ (r + 1) * (L.choose (r + 1) : ℤ) * a (r + 1) * b (L + 1 - (r + 1)) -
        (-1 : ℤ) ^ r * (L.choose r : ℤ) * a (r + 1) * b (L - r) := by
    intro r hr
    rw [Nat.choose_succ_succ', show L + 1 - (r + 1) = L - r by omega]
    push_cast; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_range_succ _ L]
  rw [Nat.choose_eq_zero_of_lt (show L < L + 1 by omega)]
  simp
  ring

lemma sum_filter_eq_of_zero {s : Finset Event} {p : Event → Prop} [DecidablePred p] {G : Event → ℤ}
    (hG : ∀ e ∈ s, ¬ p e → G e = 0) : ∑ e ∈ s.filter p, G e = ∑ e ∈ s, G e := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e he => ?_
  split_ifs with h
  · rfl
  · exact (hG e he h).symm

/-- **Splitting the colours.** -/
theorem HS_split (B : ℕ) : ∀ (L : ℕ) (ρ β : ℕ → Bool),
    HS m B (ρ, β) L = ∑ r ∈ Finset.range (L + 1),
      (-1 : ℤ) ^ r * (L.choose r : ℤ) * (RW1 m B ρ r : ℤ) * (BW1 m B β (L - r) : ℤ) := by
  intro L
  induction L with
  | zero =>
    intro ρ β
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_zero_right, Nat.cast_one,
      one_mul, Nat.sub_zero]
    rw [HS_zero, RW1_zero, BW1_zero]
    by_cases h1 : ρ = (stdStart m).1 <;> by_cases h2 : β = (stdStart m).2 <;>
      simp [h1, h2, Prod.ext_iff]
  | succ L ih =>
    intro ρ β
    rw [HS_succ]
    rw [← Finset.sum_filter_add_sum_filter_not (evSet B) (fun e => e.blue = false)]
    set c : ℕ → ℤ := fun r => (-1 : ℤ) ^ r * (L.choose r : ℤ)
    -- red first moves
    let G : ℕ → Event → ℤ := fun r e =>
      ((if e.blue = false ∧ e.legal (ρ, (stdStart m).2) then RW1 m B (Event.next (ρ, (stdStart m).2) e).1 r else 0 : ℕ) : ℤ)
    have hred_e : ∀ e ∈ (evSet B).filter (fun e => e.blue = false),
        (if e.legal (ρ, β) then (if e.blue = false then -1 else 1) * HS m B (Event.next (ρ, β) e) L else 0) =
        -∑ r ∈ Finset.range (L + 1), c r * G r e * (BW1 m B β (L - r) : ℤ) := by
      intro e he
      have hb : e.blue = false := (Finset.mem_filter.1 he).2
      by_cases hl : e.legal (ρ, (stdStart m).2)
      · rw [if_pos ((red_legal_iff ρ β (stdStart m).2 e hb).2 hl), if_pos hb, red_next (m := m) ρ β e hb, ih,
          neg_one_mul]
        congr 1; refine Finset.sum_congr rfl fun r _ => ?_
        simp only [G, c, hb, hl, and_self, if_true]
      · rw [if_neg (fun h1 => hl ((red_legal_iff ρ β (stdStart m).2 e hb).1 h1))]
        simp [G, hl]
    have hRW : ∀ r, (RW1 m B ρ (r + 1) : ℤ) = ∑ e ∈ (evSet B).filter (fun e => e.blue = false), G r e := by
      intro r
      rw [sum_filter_eq_of_zero (fun e _ h => by simp [G, h]), RW1_succ]; push_cast
      simp only [G, Nat.cast_ite, Nat.cast_zero]
    have hred : ∑ e ∈ (evSet B).filter (fun e => e.blue = false),
        (if e.legal (ρ, β) then (if e.blue = false then -1 else 1) * HS m B (Event.next (ρ, β) e) L else 0) =
        -∑ r ∈ Finset.range (L + 1), c r * (RW1 m B ρ (r + 1) : ℤ) * (BW1 m B β (L - r) : ℤ) := by
      rw [Finset.sum_congr rfl hred_e, Finset.sum_neg_distrib, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      rw [hRW r, Finset.mul_sum, Finset.sum_mul]
    -- blue first moves
    let H : ℕ → Event → ℤ := fun s e =>
      ((if e.blue = true ∧ e.legal ((stdStart m).1, β) then BW1 m B (Event.next ((stdStart m).1, β) e).2 s else 0 : ℕ) : ℤ)
    have hblue_e : ∀ e ∈ (evSet B).filter (fun e => ¬ e.blue = false),
        (if e.legal (ρ, β) then (if e.blue = false then -1 else 1) * HS m B (Event.next (ρ, β) e) L else 0) =
        ∑ r ∈ Finset.range (L + 1), c r * (RW1 m B ρ r : ℤ) * H (L - r) e := by
      intro e he
      have hb : e.blue = true := by simpa using (Finset.mem_filter.1 he).2
      by_cases hl : e.legal ((stdStart m).1, β)
      · rw [if_pos ((blue_legal_iff ρ (stdStart m).1 β e hb).2 hl), if_neg (by simp [hb]), blue_next (m := m) ρ β e hb,
          ih, one_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [H, c, hb, hl, and_self, if_true]
      · rw [if_neg (fun h1 => hl ((blue_legal_iff ρ (stdStart m).1 β e hb).1 h1))]
        simp [H, hl]
    have hBW : ∀ s, (BW1 m B β (s + 1) : ℤ) = ∑ e ∈ (evSet B).filter (fun e => ¬ e.blue = false), H s e := by
      intro s
      rw [sum_filter_eq_of_zero (fun e _ h => by
        have : e.blue = false := by simpa using h
        simp [H, this]), BW1_succ]; push_cast
      simp only [H, Nat.cast_ite, Nat.cast_zero]
    have hblue : ∑ e ∈ (evSet B).filter (fun e => ¬ e.blue = false),
        (if e.legal (ρ, β) then (if e.blue = false then -1 else 1) * HS m B (Event.next (ρ, β) e) L else 0) =
        ∑ r ∈ Finset.range (L + 1), c r * (RW1 m B ρ r : ℤ) * (BW1 m B β (L + 1 - r) : ℤ) := by
      rw [Finset.sum_congr rfl hblue_e, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : L + 1 - r = (L - r) + 1 := by simp at hr; omega
      rw [hr', hBW (L - r), Finset.mul_sum]
    rw [hred, hblue, pascal_split (fun r => (RW1 m B ρ r : ℤ)) (fun s => (BW1 m B β s : ℤ)) L]
    simp only [c]
    ring

end WilfInvolution

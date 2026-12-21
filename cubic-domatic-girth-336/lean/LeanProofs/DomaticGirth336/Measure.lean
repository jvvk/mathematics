/-
Copyright (c) 2026 Vamshi Jandhyala. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import LeanProofs.DomaticGirth336.Events
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The probability of a bad event

Working text: `checks/codex-round3/result.md`, Section 1, "Window test and compatibility".

* `measureReal_offer`: the offer of a vertex is blank with probability `1/2` and each colour with
  probability `1/6` (`Window.ν`): the offer status is one coin coordinate, the colour one phase
  coordinate (`offered_eq`, `rho_eq`).
* `measureReal_fibre`: fixing the coin of `s`, the phases of `s` and `next s` and the offers read
  by the window, the probability is `(1/2)(1/3)(1/3) ∏ ν`, since the window's partners use pairwise
  disjoint coordinates away from those of `s` (`Slots.mate_win_sep`, `Slots.phaseIdx_mate_win_ne`).
* `measureReal_bad`: summing the fibres with `Window.sum_words` gives exactly
  `missTotal / (18 · 6 ^ 84)`, the kernel value of `Window.missTotal_eq`.
-/

@[expose] public section

open Finset MeasureTheory

namespace DomaticGirth336

open DomaticGirth

/-- The probability of every bad event: the kernel total over `18 · 6 ^ 84` (about `1.19e-5`). -/
noncomputable def pBad : ℝ :=
  49523452486665134363607577722400849617427959262916893229349750 / (18 * 6 ^ 84)

/-- The dependency bound of `Count.lean`: `10 + 6W + 2B + W(B + W)` at `W = 84`, `B = 252`. -/
def dBad : ℕ := 29242

/-- **The local lemma arithmetic**: `e · pBad · (dBad + 1) ≤ 1` (the left side is about
`0.9444`). -/
theorem lll_numeric : Real.exp 1 * pBad * ((dBad : ℝ) + 1) ≤ 1 := by
  have he := Real.exp_one_lt_d9
  have hp : 0 ≤ pBad := by unfold pBad; positivity
  calc Real.exp 1 * pBad * ((dBad : ℝ) + 1) ≤ 2.7182818286 * pBad * ((dBad : ℝ) + 1) := by
        gcongr
    _ ≤ 1 := by unfold pBad dBad; norm_num

theorem card_X : Fintype.card X = 6 := rfl

theorem card_coin : #(univ.filter fun x : X => x.1 = 1) = 3 := by decide

theorem card_offPred (inc side : Bool) :
    #(univ.filter fun x : X =>
      (if inc then decide (x.1 = 1) != side else decide (x.1 = 1)) = false) = 3 := by
  revert inc side; decide

theorem card_offPred_true (inc side : Bool) :
    #(univ.filter fun x : X =>
      (if inc then decide (x.1 = 1) != side else decide (x.1 = 1)) = true) = 3 := by
  revert inc side; decide

theorem card_phase (z : ZMod 3) : #(univ.filter fun x : X => (((x.2 : ℕ)) : ZMod 3) = z) = 2 := by
  revert z; decide

namespace CycleModel

namespace Slots

variable {V : Type*} {P : CycleModel V} {S : Type*} {B : ℕ} (D : Slots P S B)

/-- The coordinate deciding whether `u` offers help. -/
def offCoord (u : V) : S ⊕ S ⊕ V :=
  if D.InCand u then Sum.inr (Sum.inl (D.slot u)) else Sum.inr (Sum.inr u)

/-- The offer status as a function of the coordinate `offCoord u`. -/
def offPred (u : V) (x : X) : Bool :=
  if decide (D.InCand u) then decide (x.1 = 1) != D.candSide u else decide (x.1 = 1)

theorem offered_eq (ω : S ⊕ S ⊕ V → X) (u : V) : D.offered ω u = D.offPred u (ω (D.offCoord u)) := by
  unfold offered offPred offCoord coin pcoin
  by_cases h : D.InCand u <;> simp [h]

theorem rho_eq (θ : S → ZMod 3) (u : V) :
    D.rho θ u = θ (D.phaseIdx u) + ((D.bc u : ℤ) : ZMod 3) := by
  unfold rho phaseIdx bc
  split_ifs <;> push_cast <;> ring

theorem code_eq_iff (c : ZMod 3) (k : Fin 4) (hk : (k : ℕ) < 3) :
    code c = k ↔ c = ((k : ℕ) : ZMod 3) := by
  constructor
  · intro h; rw [← h]; simp [code]
  · intro h; subst h; ext; simp [code, ZMod.val_natCast, Nat.mod_eq_of_lt hk]

theorem code_ne_three (c : ZMod 3) : code c ≠ 3 := by
  intro h; have := ZMod.val_lt c; have h' := congrArg Fin.val h; simp [code] at h'; omega

variable [Fintype S] [Fintype V]

/-- **The law of one offer.** -/
theorem measureReal_offer (u : V) (w : Fin 4) :
    (UniformPi.μ (S ⊕ S ⊕ V) X).real {ω | D.offer ω u = w} = Window.ν w := by
  by_cases hw : (w : ℕ) = 3
  · have hw' : w = 3 := Fin.ext hw
    subst hw'
    have : {ω : S ⊕ S ⊕ V → X | D.offer ω u = 3} =
        {ω | (fun x => D.offPred u x = false) (ω (D.offCoord u))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, offer, ← offered_eq]
      cases D.offered ω u <;> simp [code_ne_three]
    rw [this]
    have hc := UniformPi.measureReal_coord (ι := S ⊕ S ⊕ V) (D.offCoord u) (fun x : X => D.offPred u x = false)
    rw [hc, card_X]
    unfold offPred
    rw [show (decide (D.InCand u)) = decide (D.InCand u) from rfl, card_offPred]
    simp [Window.ν]; norm_num
  · have hk : (w : ℕ) < 3 := by have := w.isLt; omega
    have : {ω : S ⊕ S ⊕ V → X | D.offer ω u = w} =
        {ω | (fun x => D.offPred u x = true) (ω (D.offCoord u))} ∩
          {ω | (fun x : X => (((x.2 : ℕ)) : ZMod 3) =
            ((w : ℕ) : ZMod 3) - ((D.bc u : ℤ) : ZMod 3)) (ω (Sum.inl (D.phaseIdx u)))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, offer, ← offered_eq]
      cases D.offered ω u
      · simp only [Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
        intro h; exact hw (by rw [← h]; rfl)
      · simp only [↓reduceIte, true_and]
        rw [code_eq_iff _ _ hk, rho_eq, eq_sub_iff_add_eq]
        rfl
    have hdisj : Disjoint ({D.offCoord u} : Set (S ⊕ S ⊕ V)) {Sum.inl (D.phaseIdx u)} := by
      rw [Set.disjoint_singleton]
      unfold offCoord; split_ifs <;> simp
    have hi := UniformPi.measureReal_inter_of_disjoint (ι := S ⊕ S ⊕ V) (X := X)
      (UniformPi.determined_coord (D.offCoord u) fun x : X => D.offPred u x = true)
      (UniformPi.determined_coord (Sum.inl (D.phaseIdx u)) fun x : X =>
        (((x.2 : ℕ)) : ZMod 3) = ((w : ℕ) : ZMod 3) - ((D.bc u : ℤ) : ZMod 3)) hdisj
    have h1 := UniformPi.measureReal_coord (ι := S ⊕ S ⊕ V) (D.offCoord u)
      (fun x : X => D.offPred u x = true)
    have h2 := UniformPi.measureReal_coord (ι := S ⊕ S ⊕ V) (Sum.inl (D.phaseIdx u))
      (fun x : X => (((x.2 : ℕ)) : ZMod 3) = ((w : ℕ) : ZMod 3) - ((D.bc u : ℤ) : ZMod 3))
    rw [this, hi, h1, h2, card_X, card_phase]
    unfold offPred
    rw [card_offPred_true]
    simp [Window.ν, hw]; norm_num


theorem offer_eq (ω : S ⊕ S ⊕ V → X) (u : V) : D.offer ω u =
    if D.offPred u (ω (D.offCoord u)) then
      code ((((ω (Sum.inl (D.phaseIdx u))).2 : ℕ) : ZMod 3) + ((D.bc u : ℤ) : ZMod 3))
    else 3 := by
  rw [offer, offered_eq, rho_eq]; rfl

theorem offCoord_ne_inl (u : V) (t : S) : D.offCoord u ≠ Sum.inl t := by
  unfold offCoord; split_ifs <;> simp

theorem slot_eq_of_offCoord {u u' : V} (h : D.offCoord u = D.offCoord u') :
    D.slot u = D.slot u' := by
  unfold offCoord at h; split_ifs at h <;> simp_all

theorem slot_eq_of_offCoord_inl {u : V} {t : S} (h : D.offCoord u = Sum.inr (Sum.inl t)) :
    D.slot u = t := by
  unfold offCoord at h; split_ifs at h <;> simp_all

/-- The coordinates of slot `s` read by its window event. -/
def blockF (s : S) : Set (S ⊕ S ⊕ V) :=
  {Sum.inr (Sum.inl s), Sum.inl s, Sum.inl (D.next s)}

/-- The partner read at step `k` of window `(s, side)`. -/
def partner (s : S) (side : Bool) (k : ℕ) : V := P.mate (D.win s side k)

/-- The coordinates the offer of the `k`-th partner reads. -/
def blockG (s : S) (side : Bool) (k : ℕ) : Set (S ⊕ S ⊕ V) :=
  {D.offCoord (D.partner s side k), Sum.inl (D.phaseIdx (D.partner s side k))}

/-- The values a window event reads. -/
def fib (s : S) (side : Bool) (ω : S ⊕ S ⊕ V → X) : Bool × ZMod 3 × ZMod 3 × (Fin W → Fin 4) :=
  (coin ω s, phase ω s, phase ω (D.next s), D.hw ω s side)

theorem disjoint_FG (hP : P.Far (W + B + 1)) (s : S) (side : Bool) {k : ℕ} (hk : k < W) :
    Disjoint (D.blockF s) (D.blockG s side k) := by
  have h1 := D.slot_mate_win_ne hP s side hk
  have h2 := D.phaseIdx_mate_win_ne hP s side hk
  simp only [blockF, blockG, partner, Set.disjoint_insert_left, Set.disjoint_singleton_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨⟨fun h => h1 (D.slot_eq_of_offCoord_inl h.symm), by simp⟩, ⟨fun h => ?_, ?_⟩,
    fun h => ?_, ?_⟩
  · exact D.offCoord_ne_inl _ _ h.symm
  · simpa using fun h => h2.1 h.symm
  · exact D.offCoord_ne_inl _ _ h.symm
  · simpa using fun h => h2.2 h.symm

theorem disjoint_GG (hP : P.Far (W + B + 1)) (s : S) (side : Bool) {k l : ℕ} (hk : k < W)
    (hl : l < W) (hkl : k ≠ l) : Disjoint (D.blockG s side k) (D.blockG s side l) := by
  obtain ⟨h1, h2⟩ := D.mate_win_sep hP s side hk hl hkl
  simp only [blockG, partner, Set.disjoint_insert_left, Set.disjoint_singleton_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨⟨fun h => h1 (D.slot_eq_of_offCoord h), D.offCoord_ne_inl _ _⟩,
    fun h => D.offCoord_ne_inl _ _ h.symm, by simpa using h2⟩

/-- The event that the `k`-th offer read by window `(s, side)` is `word k`. -/
def evY (s : S) (side : Bool) (word : Fin W → Fin 4) (k : ℕ) : Set (S ⊕ S ⊕ V → X) :=
  {ω | ∀ h : k < W, D.hw ω s side ⟨k, h⟩ = word ⟨k, h⟩}

theorem determined_evY (s : S) (side : Bool) (word : Fin W → Fin 4) (k : ℕ) :
    UniformPi.Determined (D.blockG s side k) (D.evY s side word k) := by
  intro ω ω' he
  have e1 := he _ (Set.mem_insert _ _)
  have e2 := he _ (Set.mem_insert_of_mem _ rfl)
  simp only [evY, Set.mem_ofPred_eq, hw]
  refine forall_congr' fun h => ?_
  rw [offer_eq, offer_eq]
  simp only [partner] at e1 e2
  rw [e1, e2]

theorem measureReal_evY (s : S) (side : Bool) (word : Fin W → Fin 4) {k : ℕ} (hk : k < W) :
    (UniformPi.μ (S ⊕ S ⊕ V) X).real (D.evY s side word k) = Window.ν (word ⟨k, hk⟩) := by
  have : D.evY s side word k = {ω | D.offer ω (D.partner s side k) = word ⟨k, hk⟩} := by
    ext ω; simp only [evY, Set.mem_ofPred_eq, hw, partner]
    exact ⟨fun h => h hk, fun h _ => h⟩
  rw [this, measureReal_offer]

/-- The event fixing the coin of `s` and the phases of `s` and `next s`. -/
def evC (s : S) (c : Bool) (a b : ZMod 3) : Set (S ⊕ S ⊕ V → X) :=
  {ω | coin ω s = c} ∩ ({ω | phase ω s = a} ∩ {ω | phase ω (D.next s) = b})

theorem determined_evC (s : S) (c : Bool) (a b : ZMod 3) :
    UniformPi.Determined (D.blockF s) (D.evC s c a b) := by
  have := (UniformPi.determined_coord (X := X) (Sum.inr (Sum.inl s) : S ⊕ S ⊕ V)
      fun x => decide (x.1 = 1) = c).inter
    ((UniformPi.determined_coord (X := X) (Sum.inl s : S ⊕ S ⊕ V)
      fun x => (((x.2 : ℕ)) : ZMod 3) = a).inter
    (UniformPi.determined_coord (X := X) (Sum.inl (D.next s) : S ⊕ S ⊕ V)
      fun x => (((x.2 : ℕ)) : ZMod 3) = b))
  refine this.mono ?_
  intro i hi
  simp only [blockF, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
  tauto

theorem card_coinEq (c : Bool) : #(univ.filter fun x : X => decide (x.1 = 1) = c) = 3 := by
  revert c; decide

theorem measureReal_evC (s : S) (c : Bool) (a b : ZMod 3) :
    (UniformPi.μ (S ⊕ S ⊕ V) X).real (D.evC s c a b) = 1 / 18 := by
  have hne : D.next s ≠ s := D.next_ne s
  have d23 : Disjoint ({Sum.inl s} : Set (S ⊕ S ⊕ V)) {Sum.inl (D.next s)} := by
    simpa using hne.symm
  have d1 : Disjoint ({Sum.inr (Sum.inl s)} : Set (S ⊕ S ⊕ V)) ({Sum.inl s} ∪ {Sum.inl (D.next s)}) := by
    simp
  have c1 := UniformPi.determined_coord (X := X) (Sum.inr (Sum.inl s) : S ⊕ S ⊕ V)
    fun x => decide (x.1 = 1) = c
  have c2 := UniformPi.determined_coord (X := X) (Sum.inl s : S ⊕ S ⊕ V)
    fun x => (((x.2 : ℕ)) : ZMod 3) = a
  have c3 := UniformPi.determined_coord (X := X) (Sum.inl (D.next s) : S ⊕ S ⊕ V)
    fun x => (((x.2 : ℕ)) : ZMod 3) = b
  have m1 := UniformPi.measureReal_coord (ι := S ⊕ S ⊕ V) (Sum.inr (Sum.inl s))
    fun x : X => decide (x.1 = 1) = c
  have m2 := UniformPi.measureReal_coord (ι := S ⊕ S ⊕ V) (Sum.inl s)
    fun x : X => (((x.2 : ℕ)) : ZMod 3) = a
  have m3 := UniformPi.measureReal_coord (ι := S ⊕ S ⊕ V) (Sum.inl (D.next s))
    fun x : X => (((x.2 : ℕ)) : ZMod 3) = b
  have e : D.evC s c a b = {ω | (fun x : X => decide (x.1 = 1) = c) (ω (Sum.inr (Sum.inl s)))} ∩
      ({ω | (fun x : X => (((x.2 : ℕ)) : ZMod 3) = a) (ω (Sum.inl s))} ∩
        {ω | (fun x : X => (((x.2 : ℕ)) : ZMod 3) = b) (ω (Sum.inl (D.next s)))}) := rfl
  rw [e, UniformPi.measureReal_inter_of_disjoint c1 (c2.inter c3) d1,
    UniformPi.measureReal_inter_of_disjoint c2 c3 d23, m1, m2, m3, card_X, card_coinEq,
    card_phase, card_phase]
  norm_num

/-- **The fibre law.** -/
theorem measureReal_fibre (hP : P.Far (W + B + 1)) (s : S) (side : Bool)
    (y : Bool × ZMod 3 × ZMod 3 × (Fin W → Fin 4)) :
    (UniformPi.μ (S ⊕ S ⊕ V) X).real (D.fib s side ⁻¹' {y}) =
      1 / 18 * ∏ i, Window.ν (y.2.2.2 i) := by
  obtain ⟨c, a, b, word⟩ := y
  have hset : D.fib s side ⁻¹' {(c, a, b, word)} =
      D.evC s c a b ∩ ⋂ k ∈ Finset.range W, D.evY s side word k := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, fib, Prod.mk.injEq, evC, evY,
      Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h3⟩, fun k _ h => congrFun h4 ⟨k, h⟩⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, h3, funext fun i => h4 i i.isLt i.isLt⟩
  have hm := UniformPi.measure_inter_biInter (D.determined_evC s c a b)
    (D.determined_evY s side word) W (fun k hk => D.disjoint_FG hP s side hk)
    (fun k hk l hl hkl => D.disjoint_GG hP s side hk hl hkl)
  rw [measureReal_def, hset, hm, ENNReal.toReal_mul, ENNReal.toReal_prod, ← measureReal_def,
    D.measureReal_evC]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun k => ((UniformPi.μ (S ⊕ S ⊕ V) X)
    (D.evY s side word k)).toReal)]
  exact Finset.prod_congr rfl fun i _ => by rw [← measureReal_def, D.measureReal_evY]

/-- The shift from the phase of `s` to the colour before the window. -/
def cA (s : S) (side : Bool) : ZMod 3 := (D.candStart s side : ZMod 3) - 1

/-- The shift from the phase of `next s` to the colour of the last window vertex. -/
def cB (s : S) (side : Bool) : ZMod 3 :=
  ((D.candStart s side + W : ℕ) : ZMod 3) - 1 - (D.len s : ZMod 3)

/-- The completion test as a function of the values the event reads. -/
def compY (s : S) (side : Bool) (a b : ZMod 3) (word : Fin W → Fin 4) : Bool :=
  (Window.reachB (Window.single (a + D.cA s side).val (a + D.cA s side + 1).val) W word).testBit
    (Window.tgt (b + D.cB s side).val)

theorem completable_iff (ω : S ⊕ S ⊕ V → X) (s : S) (side : Bool) :
    D.Completable ω s side ↔
      D.compY s side (phase ω s) (phase ω (D.next s)) (D.hw ω s side) = true := by
  have ha : D.alpha ω s side = phase ω s + D.cA s side := by unfold alpha cA; ring
  have hb : D.beta ω s side = phase ω (D.next s) + D.cB s side := by unfold beta cB; ring
  unfold Completable compY; rw [ha, hb]

/-- The values on which a window event is bad. -/
def badT (s : S) (side : Bool) : Finset (Bool × ZMod 3 × ZMod 3 × (Fin W → Fin 4)) :=
  univ.filter fun y => y.1 = side ∧ D.compY s side y.2.1 y.2.2.1 y.2.2.2 = false

theorem bad_eq (s : S) (side : Bool) : D.Bad (s, side) = D.fib s side ⁻¹' ↑(D.badT s side) := by
  ext ω; simp [Bad, badT, fib, completable_iff]

theorem sum_zmod3 (f : ZMod 3 → ℝ) : ∑ x, f x = f 0 + f 1 + f 2 := Fin.sum_univ_three f

/-- **The probability of a bad event**, exactly. -/
theorem measureReal_bad (hP : P.Far (W + B + 1)) (s : S) (side : Bool) :
    (UniformPi.μ (S ⊕ S ⊕ V) X).real (D.Bad (s, side)) =
      ((Window.missRow W 0 + Window.missRow W 1 + Window.missRow W 2 : ℕ) : ℝ) /
        (18 * 6 ^ W) := by
  rw [bad_eq, ← sum_measureReal_preimage_singleton _ (fun y _ => UniformPi.measurableSet_all _)
    (fun y _ => measure_ne_top _ _)]
  simp_rw [D.measureReal_fibre hP s side]
  rw [badT, Finset.sum_filter, Fintype.sum_prod_type,
    Fintype.sum_eq_single side (fun c hc => Finset.sum_eq_zero fun r _ => if_neg fun h => hc h.1)]
  simp only [true_and]
  simp_rw [Fintype.sum_prod_type]
  set H : ZMod 3 → ZMod 3 → ℝ := fun α β =>
    (Window.missN (Window.dp (Window.single α.val (α + 1).val) W) (Window.tgt β.val) : ℝ)
  have key : ∀ a b : ZMod 3, (∑ word : Fin W → Fin 4,
      if D.compY s side a b word = false then 1 / 18 * ∏ i, Window.ν (word i) else 0) =
        1 / 18 * (H (a + D.cA s side) (b + D.cB s side) / 6 ^ W) := by
    intro a b
    simp only [H]
    rw [← Window.lsum_miss, ← Window.sum_words, Finset.mul_sum]
    refine Finset.sum_congr rfl fun word _ => ?_
    unfold compY
    cases (Window.reachB (Window.single (a + D.cA s side).val (a + D.cA s side + 1).val) W
      word).testBit (Window.tgt (b + D.cB s side).val) <;> simp
  simp_rw [key]
  have hre : ∀ (F : ZMod 3 → ℝ) (c : ZMod 3), ∑ a, F (a + c) = ∑ a, F a :=
    fun F c => Equiv.sum_comp (Equiv.addRight c) F
  rw [hre (fun a => ∑ b, 1 / 18 * (H a (b + D.cB s side) / 6 ^ W))]
  rw [Finset.sum_congr rfl fun a _ => hre (fun b => 1 / 18 * (H a b / 6 ^ W)) (D.cB s side)]
  simp only [← Finset.mul_sum, ← Finset.sum_div]
  have hrow : ∀ α : ZMod 3, ∑ β, H α β = (Window.missRow W α.val : ℝ) := by
    intro α
    rw [sum_zmod3]
    simp only [H, Window.missRow, val_add_one]
    push_cast; rfl
  simp_rw [hrow, sum_zmod3]
  push_cast
  have v0 : (0 : ZMod 3).val = 0 := rfl
  have v1 : (1 : ZMod 3).val = 1 := rfl
  have v2 : (2 : ZMod 3).val = 2 := rfl
  rw [v0, v1, v2]
  ring

/-- **The bad-event probability at `W = 84`.** -/
theorem measureReal_bad_eq (hP : P.Far (W + B + 1)) (s : S) (side : Bool) :
    (UniformPi.μ (S ⊕ S ⊕ V) X).real (D.Bad (s, side)) = pBad := by
  rw [D.measureReal_bad hP, W_eq, Window.missTotal_eq, pBad]; push_cast; rfl

end Slots

end CycleModel

end DomaticGirth336

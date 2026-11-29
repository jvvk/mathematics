import LeanProofs.Prism.Words

/-!
# Stanley EC1 supplement 4.7(b): counting the words with a given colouring, arc by arc (paper, Lemma on blocks)

Cut into the arcs of a non-constant colouring `κ`, the local word rules hold iff every arc satisfies its own rule
(`localW_iff_arcs`), since a letter's rule looks at its left neighbour only inside its arc. Each arc is counted by
peeling off its first letter, as for rings:

* a grey arc of `m + 1` letters, a word in `u, v` starting with `v`: `2^m`;
* a red arc of `m + 2` letters, a word in `u, w, z` starting with `w` or `z` and ending with `u`: `2 · 3^m` (two
  choices for the first letter, three for each inner one, one for the last); none of one letter;
* a blue arc: also `2 · 3^m`, since after any letter exactly three letters may follow (`w`, `z` and one of `u`,
  `v`), and the last letter is then forced.

So the words with colouring `κ` are as many as the good rings with colouring `κ` (`card_localW_eq_localR`): the
paper's Lemma on blocks.
-/

namespace Prism

open Finset

/-- The letter before letter `k` of an arc (`p` before the first). -/
def prevL {m : ℕ} (p : Let) (z : Fin m → Let) (k : Fin m) : Let :=
  if h : k.val = 0 then p else z ⟨k.val - 1, by omega⟩

/-- The rule along an arc of colour `c`, the first letter starting the arc iff `first`. -/
def ArcW (c : Col) (first : Bool) (p : Let) (m : ℕ) (z : Fin m → Let) : Prop :=
  ∀ k : Fin m, wRule c (first && decide (k.val = 0)) (decide (k.val + 1 = m)) (prevL p z k) (z k)

instance (c : Col) (first : Bool) (p : Let) (m : ℕ) : DecidablePred (ArcW c first p m) := by
  intro z; unfold ArcW; infer_instance

lemma arcW_cons (c : Col) (first : Bool) (p : Let) (m : ℕ) (y : Let) (z : Fin m → Let) :
    ArcW c first p (m + 1) (Fin.cons y z) ↔ wRule c first (decide (m = 0)) p y ∧ ArcW c false y m z := by
  unfold ArcW
  rw [Fin.forall_fin_succ]
  apply and_congr
  · simp [prevL]
  · apply forall_congr'
    intro k
    have hl : prevL p (Fin.cons y z : Fin (m + 1) → Let) k.succ = prevL y z k := by
      unfold prevL
      rw [dif_neg (show ¬ (k.succ.val = 0) by simp)]
      by_cases h2 : k.val = 0
      · rw [dif_pos h2]
        have : (⟨k.succ.val - 1, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp [h2])
        rw [this, Fin.cons_zero]
      · rw [dif_neg h2]
        have : (⟨k.succ.val - 1, by omega⟩ : Fin (m + 1)) = Fin.succ ⟨k.val - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [this, Fin.cons_succ]
    rw [hl, Fin.cons_succ]
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.and_false,
      Bool.false_and, add_left_inj]

lemma card_arcW_zero (c : Col) (first : Bool) (p : Let) : (univ.filter (ArcW c first p 0)).card = 1 := by
  rw [Finset.filter_true_of_mem (fun z _ => by intro k; exact k.elim0)]; simp

lemma card_arcW_one (c : Col) (first : Bool) (p : Let) :
    (univ.filter (ArcW c first p 1)).card = (univ.filter fun y : Let => wRule c first true p y).card := by
  rw [card_cons _ (fun y => wRule c first true p y) (fun y => ArcW c false y 0) (fun y z => by rw [arcW_cons]; simp)]
  simp only [card_arcW_zero, Finset.sum_const, smul_eq_mul, mul_one]

lemma card_arcW_succ (c : Col) (first : Bool) (p : Let) (m : ℕ) :
    (univ.filter (ArcW c first p (m + 1))).card =
      ∑ y ∈ univ.filter (fun y : Let => wRule c first (decide (m = 0)) p y), (univ.filter (ArcW c false y m)).card := by
  rw [card_cons _ (fun y => wRule c first (decide (m = 0)) p y) (fun y => ArcW c false y m)
    (fun y z => by rw [arcW_cons])]

theorem card_redW_inner : ∀ (m : ℕ) (p : Let), (univ.filter (ArcW .red false p (m + 1))).card = 3 ^ m
  | 0, p => by rw [card_arcW_one]; cases p <;> decide
  | m + 1, p => by
      rw [card_arcW_succ, Finset.sum_congr rfl fun y _ => card_redW_inner m y, Finset.sum_const, smul_eq_mul]
      have : (univ.filter fun y : Let => wRule .red false (decide (m + 1 = 0)) p y).card = 3 := by
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false]; cases p <;> decide
      rw [this, pow_succ]; ring

theorem card_redW (m : ℕ) : (univ.filter (ArcW .red true .u (m + 2))).card = 2 * 3 ^ m := by
  rw [card_arcW_succ, Finset.sum_congr rfl fun y _ => card_redW_inner m y, Finset.sum_const, smul_eq_mul]
  have : (univ.filter fun y : Let => wRule .red true (decide (m + 1 = 0)) .u y).card = 2 := by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false]; decide
  rw [this]

theorem card_redW_one : (univ.filter (ArcW .red true .u 1)).card = 0 := by rw [card_arcW_one]; decide

theorem card_blueW_inner : ∀ (m : ℕ) (p : Let), (univ.filter (ArcW .blue false p (m + 1))).card = 3 ^ m
  | 0, p => by rw [card_arcW_one]; cases p <;> decide
  | m + 1, p => by
      rw [card_arcW_succ, Finset.sum_congr rfl fun y _ => card_blueW_inner m y, Finset.sum_const, smul_eq_mul]
      have : (univ.filter fun y : Let => wRule .blue false (decide (m + 1 = 0)) p y).card = 3 := by
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false]; cases p <;> decide
      rw [this, pow_succ]; ring

theorem card_blueW (m : ℕ) : (univ.filter (ArcW .blue true .u (m + 2))).card = 2 * 3 ^ m := by
  rw [card_arcW_succ, Finset.sum_congr rfl fun y _ => card_blueW_inner m y, Finset.sum_const, smul_eq_mul]
  have : (univ.filter fun y : Let => wRule .blue true (decide (m + 1 = 0)) .u y).card = 2 := by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false]; decide
  rw [this]

theorem card_blueW_one : (univ.filter (ArcW .blue true .u 1)).card = 0 := by rw [card_arcW_one]; decide

theorem card_greyW_inner : ∀ (m : ℕ) (p : Let), (univ.filter (ArcW .grey false p m)).card = 2 ^ m
  | 0, p => card_arcW_zero _ _ _
  | m + 1, p => by
      rw [card_arcW_succ, Finset.sum_congr rfl fun y _ => card_greyW_inner m y, Finset.sum_const, smul_eq_mul]
      have : (univ.filter fun y : Let => wRule .grey false (decide (m = 0)) p y).card = 2 := by
        cases p <;> rcases m with _ | m <;>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, decide_true] <;> decide
      rw [this, pow_succ]; ring

theorem card_greyW (m : ℕ) : (univ.filter (ArcW .grey true .u (m + 1))).card = 2 ^ m := by
  rw [card_arcW_succ, Finset.sum_congr rfl fun y _ => card_greyW_inner m y, Finset.sum_const, smul_eq_mul]
  have : (univ.filter fun y : Let => wRule .grey true (decide (m = 0)) .u y).card = 1 := by
    rcases m with _ | m <;>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, decide_true] <;> decide
  rw [this, one_mul]

/-- Every arc has as many words as ring configurations. -/
theorem card_arcW (c : Col) (m : ℕ) (hm : 0 < m) : (univ.filter (ArcW c true .u m)).card = arcRing c m := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  cases c
  · rcases m with _ | m
    · rw [card_redW_one]; rfl
    · rw [card_redW]; simp [arcRing]
  · rw [card_greyW]; simp [arcRing]
  · rcases m with _ | m
    · rw [card_blueW_one]; rfl
    · rw [card_blueW]; simp [arcRing]

/-! ### The word rules, arc by arc -/

/-- The first letter of an arc does not look at its left neighbour. -/
lemma wRule_first (c : Col) (last : Bool) (p p' l : Let) : wRule c true last p l ↔ wRule c true last p' l := by
  cases c <;> simp [wRule]

variable {n : ℕ} {hn : 0 < n} {κ : Fin n → Col}

lemma wRule_arc (x : Fin n → Let) (a : {a // IsStart hn κ a}) {k : ℕ} (hk : k < len a) :
    wRule (κ ((nxt hn)^[k] a.val)) (decide (κ (prv hn ((nxt hn)^[k] a.val)) ≠ κ ((nxt hn)^[k] a.val)))
        (decide (κ (nxt hn ((nxt hn)^[k] a.val)) ≠ κ ((nxt hn)^[k] a.val))) (x (prv hn ((nxt hn)^[k] a.val)))
        (x ((nxt hn)^[k] a.val)) ↔
      wRule (κ a.val) (decide (k = 0)) (decide (k + 1 = len a))
        (prevL .u (fun k : Fin (len a) => x ((nxt hn)^[k.val] a.val)) ⟨k, hk⟩) (x ((nxt hn)^[k] a.val)) := by
  rw [col_arc a k hk, decide_eq_decide.mpr (pos_prv a hk), decide_eq_decide.mpr (pos_nxt a hk)]
  unfold prevL
  split_ifs with h
  · simp only at h; subst h; simp only [decide_true]; exact wRule_first _ _ _ _ _
  · simp only at h
    have e : prv hn ((nxt hn)^[k] a.val) = (nxt hn)^[k - 1] a.val := by
      rw [show k = (k - 1) + 1 by omega, ← iter_succ', prv_nxt, Nat.add_sub_cancel]
    rw [e]

variable (hκ : ∃ i j, κ i ≠ κ j)

include hκ in
/-- **The word rules, arc by arc.** -/
theorem localW_iff_arcs (x : Fin n → Let) :
    LocalW hn κ x ↔ ∀ a : {a // IsStart hn κ a}, ArcW (κ a.val) true .u (len a)
      (fun k => x ((nxt hn)^[k.val] a.val)) := by
  constructor
  · intro h a k
    rw [Bool.true_and]
    exact (wRule_arc x a k.isLt).1 (h _)
  · intro h j
    have hk := back_lt hκ (hn := hn) j
    have h1 := h ⟨st hκ hn j, st_start hκ j⟩ ⟨back hκ hn j, hk⟩
    rw [Bool.true_and] at h1
    have h2 := (wRule_arc x ⟨st hκ hn j, st_start hκ j⟩ hk).2 h1
    simp only at h2
    rwa [nxt_back_st hκ j] at h2

open Classical in
include hκ in
/-- **The words with colouring `κ`, counted arc by arc.** -/
theorem card_localW_closed :
    (univ.filter fun x : Fin n → Let => LocalW hn κ x).card = ∏ a : {a // IsStart hn κ a}, arcRing (κ a.val) (len a) := by
  have hA := card_arcs hκ (hn := hn) (Y := Let) (fun a => ArcW (κ a.val) true .u (len a))
  refine Eq.trans ?_ (hA.trans ?_)
  · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact localW_iff_arcs hκ x
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [← card_arcW _ _ (len_pos a)]
    congr 1; ext z; simp only [Finset.mem_filter]

open Classical in
include hκ in
/-- **Lemma on blocks.** For a colouring with at least two colours, the words with that colouring are as many as the
good rings with it. -/
theorem card_localW_eq_localR :
    (univ.filter fun x : Fin n → Let => LocalW hn κ x).card =
      (univ.filter fun p : (Fin n → Bool) × (Fin n → Lab) => LocalR hn p.1 p.2 κ).card := by
  rw [card_localW_closed hκ, card_localR_closed hκ]

end Prism

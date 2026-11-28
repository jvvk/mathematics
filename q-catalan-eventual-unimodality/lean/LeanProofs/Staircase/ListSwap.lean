import Mathlib
import LeanProofs.Staircase.Swap
import LeanProofs.Staircase.QCompare
import LeanProofs.Staircase.Useful

/-!
# Lemma `lem:swap` for Dyck words as lists (CF2L)

Dyck words of semilength `n` are the lists `DL n` (`QCompare.DL`). Block `b` is the sublist of the `2L` steps from
time `2Lb`; its start height is the height at time `2Lb`. Exchanging the two halves of block `b`, when the result
stays nonnegative (`Useful.swapL`), changes the statistic `W l = ∑_{k : l_k = up} (k + 1)` by `L (u₁ - u₂)`, so
the area `J = n² - W` changes by `w_b = L (u₂ - u₁)` (`u₁, u₂` the up steps in the halves). With the abstract bound
`Swap.swap_bound`:
  `‖∑_{DL n} e^{iθJ}‖ ≤ ∑_{DL n} ∏_{b < m} |cos (θ w_b / 2)|`  for `2Lm ≤ 2n`.
-/

open Finset Complex Staircase.Reflection Staircase.QChain Staircase.QCompare Staircase.Useful

namespace Staircase.ListSwap

/-! ## Statistics of lists -/

def ups (l : List Bool) : ℕ := l.count true

/-- `W l = ∑_{k : l_k = up} (k + 1)`. -/
def W : List Bool → ℤ
  | [] => 0
  | b :: l => (if b then 1 else 0) + W l + ups l

lemma ups_append (p q : List Bool) : ups (p ++ q) = ups p + ups q := List.count_append

lemma W_append (p q : List Bool) : W (p ++ q) = W p + W q + p.length * ups q := by
  induction p with
  | nil => simp [W]
  | cons b p ih =>
    simp only [List.cons_append, W, ih, ups_append, List.length_cons]
    push_cast; ring

/-- The area. -/
def J (n : ℕ) (l : List Bool) : ℤ := (n : ℤ) ^ 2 - W l

lemma X_append (p q : List Bool) : QJump.X (p ++ q) = QJump.X p + QJump.X q := by
  unfold QJump.X; rw [endpt_append, QJump.endpt_shift]; rfl

/-! ## Blocks -/

/-- Block `b` (length `2L`) and its start height. -/
def blk (L b : ℕ) (l : List Bool) : List Bool := (l.drop (2 * L * b)).take (2 * L)
def ht (L b : ℕ) (l : List Bool) : ℤ := endpt 0 (l.take (2 * L * b))

/-- Exchange the halves of block `b`. -/
def swB (L b : ℕ) (l : List Bool) : List Bool :=
  l.take (2 * L * b) ++ swapL L (blk L b l) ++ l.drop (2 * L * b + 2 * L)

/-- The exchanged block is nonnegative from its start height. -/
def SwapOK (L b : ℕ) (l : List Bool) : Prop := nnB (ht L b l) (swapL L (blk L b l)) = true

open Classical in
noncomputable def σ (L b : ℕ) (l : List Bool) : List Bool := if SwapOK L b l then swB L b l else l

/-- Area change of a block word `c` started at `h`. -/
noncomputable def wB (L : ℕ) (h : ℤ) (c : List Bool) : ℤ :=
  open Classical in
  if nnB h (swapL L c) = true then (L : ℤ) * ((ups (c.drop L) : ℤ) - ups (c.take L)) else 0

noncomputable def w (L b : ℕ) (l : List Bool) : ℤ := wB L (ht L b l) (blk L b l)

lemma swapL_len {L : ℕ} {c : List Bool} (hc : c.length = 2 * L) : (swapL L c).length = 2 * L := by
  unfold swapL; rw [List.length_append, List.length_drop, List.length_take, hc]; omega

lemma swapL_swapL {L : ℕ} {c : List Bool} (hc : c.length = 2 * L) : swapL L (swapL L c) = c := by
  unfold swapL
  have h1 : (c.drop L).length = L := by rw [List.length_drop, hc]; omega
  rw [List.drop_left' h1, List.take_left' h1, List.take_append_drop]

lemma swapL_endpt {L : ℕ} (h : ℤ) (c : List Bool) : endpt h (swapL L c) = endpt h c := by
  unfold swapL
  rw [QJump.endpt_shift, QJump.endpt_shift h c, X_append, ← List.take_append_drop L c, X_append,
    List.take_append_drop]; ring

lemma swapL_W {L : ℕ} {c : List Bool} (hc : c.length = 2 * L) :
    W (swapL L c) = W c + L * ((ups (c.take L) : ℤ) - ups (c.drop L)) := by
  unfold swapL
  have h1 : (c.drop L).length = L := by rw [List.length_drop, hc]; omega
  have h2 : (c.take L).length = L := by rw [List.length_take, hc]; omega
  have hW : W c = W (c.take L) + W (c.drop L) + L * ups (c.drop L) := by
    conv_lhs => rw [← List.take_append_drop L c]
    rw [W_append, h2]
  rw [W_append, h1, hW]; ring

/-- Decomposition of a word around block `b`. -/
lemma decomp (L b : ℕ) (l : List Bool) :
    l = l.take (2 * L * b) ++ blk L b l ++ l.drop (2 * L * b + 2 * L) := by
  unfold blk
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

lemma len_take_of_le {l : List Bool} {k : ℕ} (h : k ≤ l.length) : (l.take k).length = k := by
  rw [List.length_take]; omega

lemma len_blk {L b : ℕ} {l : List Bool} (h : 2 * L * b + 2 * L ≤ l.length) : (blk L b l).length = 2 * L := by
  unfold blk; rw [List.length_take, List.length_drop]; omega

lemma take_drop_len_add {p q : List Bool} {N₀ : ℕ} (hp : p.length = N₀) (k : ℕ) :
    (p ++ q).take (N₀ + k) = p ++ q.take k ∧ (p ++ q).drop (N₀ + k) = q.drop k := by
  subst hp
  constructor
  · simp [List.take_append, List.take_of_length_le]
  · simp [List.drop_append]

/-- Changing block `b` to a word of the same length and displacement leaves the other blocks and their start
heights unchanged. -/
lemma outside (L b b' : ℕ) (pre c c' post : List Bool) (hpre : pre.length = 2 * L * b)
    (hc : c.length = 2 * L) (hc' : c'.length = 2 * L) (hend : ∀ h, endpt h c' = endpt h c) (hne : b' ≠ b) :
    ht L b' (pre ++ c' ++ post) = ht L b' (pre ++ c ++ post) ∧
      blk L b' (pre ++ c' ++ post) = blk L b' (pre ++ c ++ post) := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : 2 * L * b' + 2 * L ≤ 2 * L * b := by nlinarith
    have hle' : 2 * L * b' ≤ pre.length := by omega
    unfold ht blk
    simp only [List.append_assoc]
    rw [List.take_append_of_le_length hle', List.take_append_of_le_length hle',
      List.drop_append_of_le_length hle', List.drop_append_of_le_length hle']
    have hd : 2 * L ≤ (pre.drop (2 * L * b')).length := by rw [List.length_drop]; omega
    rw [List.take_append_of_le_length hd, List.take_append_of_le_length hd]
    exact ⟨rfl, rfl⟩
  · have hge : 2 * L * b + 2 * L ≤ 2 * L * b' := by nlinarith
    set N₀ := 2 * L * b + 2 * L
    obtain ⟨k, hk⟩ : ∃ k, 2 * L * b' = N₀ + k := ⟨2 * L * b' - N₀, (Nat.add_sub_cancel' hge).symm⟩
    have h1 : (pre ++ c').length = N₀ := by rw [List.length_append, hpre, hc']
    have h2 : (pre ++ c).length = N₀ := by rw [List.length_append, hpre, hc]
    obtain ⟨t1, d1⟩ := take_drop_len_add (q := post) h1 k
    obtain ⟨t2, d2⟩ := take_drop_len_add (q := post) h2 k
    unfold ht blk
    rw [hk, t1, t2, d1, d2, endpt_append, endpt_append, endpt_append, endpt_append, hend]
    exact ⟨rfl, rfl⟩

lemma blk_swB {L b : ℕ} {l : List Bool} (h : 2 * L * b + 2 * L ≤ l.length) :
    blk L b (swB L b l) = swapL L (blk L b l) ∧ ht L b (swB L b l) = ht L b l := by
  have hp : (l.take (2 * L * b)).length = 2 * L * b := len_take_of_le (by omega)
  have hs : (swapL L (blk L b l)).length = 2 * L := swapL_len (len_blk h)
  unfold swB
  constructor
  · rw [blk, List.append_assoc, List.drop_left' hp, List.take_left' hs]
  · rw [ht, List.append_assoc, List.take_left' hp]
    rfl

variable {n : ℕ}

lemma swB_mem {L b : ℕ} (hb : 2 * L * b + 2 * L ≤ 2 * n) {l : List Bool} (hl : l ∈ DL n)
    (hok : SwapOK L b l) : swB L b l ∈ DL n := by
  simp only [DL, mem_filter, mem_words] at hl ⊢
  obtain ⟨hlen, hnn, hend⟩ := hl
  have hb' : 2 * L * b + 2 * L ≤ l.length := by omega
  have hp : (l.take (2 * L * b)).length = 2 * L * b := len_take_of_le (by omega)
  have hc := len_blk hb'
  have hdec := decomp L b l
  set pre := l.take (2 * L * b)
  set c := blk L b l
  set post := l.drop (2 * L * b + 2 * L)
  have hnn' := hnn
  rw [hdec, nnB_append, nnB_append, endpt_append, Bool.and_eq_true, Bool.and_eq_true] at hnn'
  have hend' := hend
  rw [hdec, endpt_append, endpt_append] at hend'
  unfold swB
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, List.length_append, swapL_len hc]
    rw [hdec, List.length_append, List.length_append, hc] at hlen; omega
  · rw [nnB_append, nnB_append, endpt_append, swapL_endpt]
    unfold SwapOK at hok
    simp only [Bool.and_eq_true]
    exact ⟨⟨hnn'.1.1, hok⟩, hnn'.2⟩
  · rw [endpt_append, endpt_append, swapL_endpt]; exact hend'

lemma swapOK_swB {L b : ℕ} (hb : 2 * L * b + 2 * L ≤ 2 * n) {l : List Bool} (hl : l ∈ DL n) :
    SwapOK L b (swB L b l) := by
  have hlen : l.length = 2 * n := by simp only [DL, mem_filter, mem_words] at hl; exact hl.1
  have hb' : 2 * L * b + 2 * L ≤ l.length := by omega
  unfold SwapOK
  rw [(blk_swB hb').1, (blk_swB hb').2, swapL_swapL (len_blk hb')]
  have hnn : nnB 0 l = true := by simp only [DL, mem_filter] at hl; exact hl.2.1
  rw [decomp L b l, nnB_append, nnB_append, Bool.and_eq_true, Bool.and_eq_true] at hnn
  unfold ht
  exact hnn.1.2

lemma swB_swB {L b : ℕ} {l : List Bool} (h : 2 * L * b + 2 * L ≤ l.length) : swB L b (swB L b l) = l := by
  have hp : (l.take (2 * L * b)).length = 2 * L * b := len_take_of_le (by omega)
  have hc := len_blk h
  have hs : (swapL L (blk L b l)).length = 2 * L := swapL_len hc
  conv_rhs => rw [decomp L b l]
  conv_lhs => rw [swB]
  rw [(blk_swB h).1, swapL_swapL hc]
  unfold swB
  congr 1
  · rw [List.append_assoc, List.take_left' hp]
  · rw [List.append_assoc, show 2 * L * b + 2 * L = (l.take (2 * L * b) ++ swapL L (blk L b l)).length by
      rw [List.length_append, hp, hs], ← List.append_assoc, List.drop_left]

lemma σ_mem {L b : ℕ} (hb : 2 * L * b + 2 * L ≤ 2 * n) {l : List Bool} (hl : l ∈ DL n) :
    σ L b l ∈ DL n ∧ σ L b (σ L b l) = l := by
  classical
  have hlen : l.length = 2 * n := by simp only [DL, mem_filter, mem_words] at hl; exact hl.1
  unfold σ
  by_cases hok : SwapOK L b l
  · rw [if_pos hok, if_pos (swapOK_swB hb hl)]
    exact ⟨swB_mem hb hl hok, swB_swB (by omega)⟩
  · rw [if_neg hok, if_neg hok]; exact ⟨hl, rfl⟩

lemma J_σ {L b : ℕ} (hb : 2 * L * b + 2 * L ≤ 2 * n) {l : List Bool} (hl : l ∈ DL n) :
    J n (σ L b l) = J n l + w L b l := by
  classical
  have hlen : l.length = 2 * n := by simp only [DL, mem_filter, mem_words] at hl; exact hl.1
  have hb' : 2 * L * b + 2 * L ≤ l.length := by omega
  have hc := len_blk hb'
  unfold σ
  by_cases hok : SwapOK L b l
  · rw [if_pos hok]
    unfold w wB J
    rw [if_pos (show nnB (ht L b l) (swapL L (blk L b l)) = true from hok)]
    unfold swB
    have hp : (l.take (2 * L * b)).length = 2 * L * b := len_take_of_le (by omega)
    have hd := decomp L b l
    have hu : ups (swapL L (blk L b l)) = ups (blk L b l) := by
      unfold swapL; rw [ups_append]; conv_rhs => rw [← List.take_append_drop L (blk L b l), ups_append]
      ring
    have hW : W l = W (l.take (2 * L * b)) + W (blk L b l) + (l.take (2 * L * b)).length * ups (blk L b l) +
        W (l.drop (2 * L * b + 2 * L)) + ((l.take (2 * L * b)).length + 2 * L : ℕ) *
          ups (l.drop (2 * L * b + 2 * L)) := by
      conv_lhs => rw [hd]
      rw [W_append, W_append, List.length_append, hc]
    rw [W_append, W_append, List.length_append, swapL_len hc, swapL_W hc, hu, hW]; ring
  · rw [if_neg hok]
    unfold w wB J
    rw [if_neg (show ¬ (nnB (ht L b l) (swapL L (blk L b l)) = true) from hok)]; ring

lemma w_σ_other {L b b' : ℕ} (hb : 2 * L * b + 2 * L ≤ 2 * n) {l : List Bool} (hl : l ∈ DL n) (hne : b' ≠ b) :
    w L b' (σ L b l) = w L b' l := by
  classical
  have hlen : l.length = 2 * n := by simp only [DL, mem_filter, mem_words] at hl; exact hl.1
  have hb' : 2 * L * b + 2 * L ≤ l.length := by omega
  unfold σ
  split_ifs with hok
  · unfold w
    have hp : (l.take (2 * L * b)).length = 2 * L * b := len_take_of_le (by omega)
    have ho := outside L b b' (l.take (2 * L * b)) (blk L b l) (swapL L (blk L b l))
      (l.drop (2 * L * b + 2 * L)) hp (len_blk hb') (swapL_len (len_blk hb')) (fun h => swapL_endpt h _) hne
    rw [← decomp L b l] at ho
    unfold swB
    rw [ho.1, ho.2]
  · rfl

/-- **CF2L.** The swap bound for list Dyck words. -/
theorem list_swap_bound (n L m : ℕ) (hm : 2 * L * m ≤ 2 * n) (θ : ℝ) :
    ‖∑ l ∈ DL n, Complex.exp ((θ * J n l : ℝ) * I)‖ ≤
      ∑ l ∈ DL n, ∏ b ∈ range m, |Real.cos (θ * w L b l / 2)| := by
  have hle : ∀ b ∈ range m, 2 * L * b + 2 * L ≤ 2 * n := by
    intro b hb
    have : b + 1 ≤ m := mem_range.1 hb
    nlinarith
  exact Swap.swap_bound (DL n) (J n) (fun b => σ L b) (fun b => w L b) θ (range m)
    (fun b hb l hl => σ_mem (hle b hb) hl) (fun b hb l hl => J_σ (hle b hb) hl)
    (fun b hb b' _ hne l hl => w_σ_other (hle b hb) hl hne)

end Staircase.ListSwap

import Mathlib
import LeanProofs.Staircase.BlockProd
import LeanProofs.Staircase.QJump
import LeanProofs.Staircase.QCompare
import LeanProofs.Staircase.Useful

/-!
# Lemma `lem:nice` (CF7), the successive-conditioning part

Under the chain `ℚ` (`QChain.qw`), let `E b h c` be events of block `b` (word `c` of `2L` steps from height `h`)
with `ℚ_h(E b h ·) ≤ p` for every even `h ≥ 0`. Then for `t ≥ 1`
  `E_ℚ[t^{#{b < m : E b (H_b) (block_b)}}] ≤ (1 + p (t - 1))^m`,
by conditioning on the blocks one at a time (the multiplicativity `qw_append` and total mass one). Markov's
inequality then bounds `ℚ(#E ≥ s)` by `t^{-s} (1 + p(t-1))^m`.
-/

open Finset Staircase.Reflection Staircase.QChain Staircase.ListSwap Staircase.BlockProd

namespace Staircase.Nice

lemma X_parity (c : List Bool) : Even (QJump.X c + c.length) := by
  induction c with
  | nil => simp [QJump.X, endpt]
  | cons b c ih =>
    rw [QJump.X_cons, List.length_cons]
    push_cast
    cases b
    · have : step false + QJump.X c + ((c.length : ℤ) + 1) = QJump.X c + c.length := by simp [step]; ring
      rw [this]; exact ih
    · have : step true + QJump.X c + ((c.length : ℤ) + 1) = QJump.X c + c.length + 2 := by simp [step]; ring
      rw [this]; exact ih.add even_two

lemma endpt_even {h : ℤ} (hh : Even h) {c : List Bool} {L : ℕ} (hc : c.length = 2 * L) : Even (endpt h c) := by
  rw [QJump.endpt_shift]
  have := X_parity c
  rw [hc] at this
  have h2 : Even ((2 * L : ℕ) : ℤ) := ⟨L, by push_cast; ring⟩
  have : Even (QJump.X c) := by
    have := this.sub h2; simpa using this
  exact hh.add this

open Classical in
/-- **The moment bound.** -/
theorem mgf_bound (L N' : ℕ) (E : ℕ → ℤ → List Bool → Prop) (p t : ℝ) (ht : 1 ≤ t) (hp : 0 ≤ p)
    (hE : ∀ b h, 0 ≤ h → Even h → ∑ c ∈ words (2 * L), (if E b h c then qw h c else 0) ≤ p) :
    ∀ m : ℕ, ∀ (b₀ : ℕ) (h : ℤ), 0 ≤ h → Even h →
      ∑ l ∈ words (2 * L * m + N'), qw h l *
        ∏ b ∈ range m, (if E (b₀ + b) (htH h L b l) (blk L b l) then t else 1) ≤ (1 + p * (t - 1)) ^ m := by
  intro m
  induction m with
  | zero =>
    intro b₀ h h0 _
    simp only [range_zero, prod_empty, mul_one, mul_zero, zero_add, pow_zero]
    exact le_of_eq (mass N' h h0)
  | succ m ih =>
    intro b₀ h h0 hev
    rw [show 2 * L * (m + 1) + N' = 2 * L + (2 * L * m + N') by ring, sum_words_append]
    have hq : 0 ≤ 1 + p * (t - 1) := by nlinarith
    have step : ∀ c ∈ words (2 * L), ∑ l' ∈ words (2 * L * m + N'), qw h (c ++ l') *
        ∏ b ∈ range (m + 1), (if E (b₀ + b) (htH h L b (c ++ l')) (blk L b (c ++ l')) then t else 1) ≤
        qw h c * (if E b₀ h c then t else 1) * (1 + p * (t - 1)) ^ m := by
      intro c hc
      have hlen := (mem_words _ _).1 hc
      have heq : ∑ l' ∈ words (2 * L * m + N'), qw h (c ++ l') *
          ∏ b ∈ range (m + 1), (if E (b₀ + b) (htH h L b (c ++ l')) (blk L b (c ++ l')) then t else 1) =
          qw h c * (if E b₀ h c then t else 1) * ∑ l' ∈ words (2 * L * m + N'), qw (endpt h c) l' *
            ∏ b ∈ range m, (if E (b₀ + 1 + b) (htH (endpt h c) L b l') (blk L b l') then t else 1) := by
        rw [mul_sum]
        refine sum_congr rfl fun l' _ => ?_
        rw [qw_append, prod_range_succ', blk_zero L c l' hlen, htH_zero, add_zero]
        have hp : ∏ b ∈ range m, (if E (b₀ + (b + 1)) (htH h L (b + 1) (c ++ l')) (blk L (b + 1) (c ++ l'))
            then t else 1) = ∏ b ∈ range m, (if E (b₀ + 1 + b) (htH (endpt h c) L b l') (blk L b l')
            then t else 1) :=
          prod_congr rfl fun b _ => by
            rw [htH_succ h L b c l' hlen, blk_succ L b c l' hlen, show b₀ + (b + 1) = b₀ + 1 + b by ring]
        rw [hp]; ring
      rw [heq]
      by_cases hpos : qw h c = 0
      · rw [hpos]; simp
      · have hnn : nnB h c = true := by
          by_contra hn; apply hpos; unfold qw; simp [hn]
        have h1 := nnB_end hnn
        have h2 := endpt_even hev hlen
        have hfac : 0 ≤ qw h c * (if E b₀ h c then t else 1) := by
          have := qw_nonneg h c; split_ifs <;> nlinarith
        exact mul_le_mul_of_nonneg_left (ih (b₀ + 1) _ h1 h2) hfac
    refine (sum_le_sum step).trans ?_
    rw [← sum_mul]
    have hsum : ∑ c ∈ words (2 * L), qw h c * (if E b₀ h c then t else 1) ≤ 1 + p * (t - 1) := by
      have hsplit : ∀ c, qw h c * (if E b₀ h c then t else 1) =
          qw h c + (t - 1) * (if E b₀ h c then qw h c else 0) := by
        intro c; split_ifs <;> ring
      simp_rw [hsplit]
      rw [sum_add_distrib, ← mul_sum, mass _ h h0]
      have := hE b₀ h h0 hev
      nlinarith
    rw [pow_succ]
    nlinarith [pow_nonneg hq m]

open Classical in
/-- **Markov.** `ℚ_h(#E ≥ s) ≤ t^{-s} (1 + p(t-1))^m`. -/
theorem count_tail (L N' : ℕ) (E : ℕ → ℤ → List Bool → Prop) (p t : ℝ) (ht : 1 ≤ t) (hp : 0 ≤ p)
    (hE : ∀ b h, 0 ≤ h → Even h → ∑ c ∈ words (2 * L), (if E b h c then qw h c else 0) ≤ p)
    (m : ℕ) (s : ℝ) :
    ∑ l ∈ words (2 * L * m + N'),
      (if s ≤ ((range m).filter (fun b => E b (htH 0 L b l) (blk L b l))).card then qw 0 l else 0) ≤
      (1 + p * (t - 1)) ^ m / t ^ s := by
  have hmgf := mgf_bound L N' E p t ht hp hE m 0 0 le_rfl ⟨0, rfl⟩
  simp only [zero_add] at hmgf
  have htpos : 0 < t := by linarith
  rw [le_div_iff₀ (Real.rpow_pos_of_pos htpos s), sum_mul]
  refine le_trans (sum_le_sum fun l _ => ?_) hmgf
  have hprod : ∏ b ∈ range m, (if E b (htH 0 L b l) (blk L b l) then t else 1) =
      t ^ ((range m).filter (fun b => E b (htH 0 L b l) (blk L b l))).card := by
    rw [prod_ite, prod_const_one, mul_one, prod_const]
  rw [hprod]
  split_ifs with hs
  · apply mul_le_mul_of_nonneg_left _ (qw_nonneg 0 l)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht hs
  · rw [zero_mul]; exact mul_nonneg (qw_nonneg 0 l) (by positivity)

/-! ## The instance -/

open Staircase.Useful in
/-- `ℚ_h(S_{2L} < a√L) ≤ 1/32` for even `h ≥ 0` and `L ≥ 2^12`. -/
lemma low_le (L : ℕ) (hL : 2 ^ 12 ≤ L) (h : ℤ) (h0 : 0 ≤ h) (hev : Even h) :
    ∑ c ∈ words (2 * L), (if (endpt h c : ℝ) < a * Real.sqrt L then qw h c else 0) ≤ 1 / 32 := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, h = 2 * j := by
    obtain ⟨k, hk⟩ := hev; exact ⟨k.toNat, by omega⟩
  subst hj
  have hq := Q_low L (a * Real.sqrt L) (by unfold a; positivity) j
  unfold f at hq
  refine hq.trans ?_
  have hLr : (2 : ℝ) ^ 12 ≤ L := by exact_mod_cast hL
  have hs : (64 : ℝ) ≤ Real.sqrt L := by
    rw [show (64 : ℝ) = Real.sqrt (64 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num at hLr ⊢; linarith)
  have hs1 : Real.sqrt L ≤ Real.sqrt (L + 1) := Real.sqrt_le_sqrt (by linarith)
  rw [div_le_iff₀ (by positivity)]
  unfold a
  nlinarith

open Staircase.Useful in
/-- `ℚ_h(h ≥ a√L, |S_{2L} - h| > A√L) ≤ 1/32`. -/
lemma jump_le (L : ℕ) (hL : 1 ≤ L) (h : ℤ) :
    ∑ c ∈ words (2 * L), (if a * Real.sqrt L ≤ h ∧ A * Real.sqrt L < |((endpt h c - h : ℤ) : ℝ)|
      then qw h c else 0) ≤ 1 / 32 := by
  by_cases hh : a * Real.sqrt L ≤ h
  · have hj := QJump.Q_jump L hL a A (by unfold a; norm_num) (by unfold A; norm_num) h hh
    simp only [hh, true_and]
    refine hj.trans ?_
    rw [← Real.sqrt_mul (by positivity)]
    rw [Real.sqrt_le_left (by norm_num)]
    have he : Real.exp (-A ^ 2 / 4) ≤ (2 : ℝ) ^ (-(64 : ℤ)) := by
      unfold A
      rw [show (-(16 : ℝ) ^ 2 / 4) = -64 by norm_num, Real.exp_neg, zpow_neg, inv_le_inv₀ (by positivity)
        (by positivity)]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      rw [show (64 : ℝ) = (64 : ℕ) by norm_num, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ (by norm_num) h2 64
    unfold a
    have : (2 : ℝ) * Real.exp (-A ^ 2 / 4) * (2 + 4 / (1 / 64) ^ 2) ≤ 2 * (2 : ℝ) ^ (-(64 : ℤ)) * 16386 := by
      have : (2 + 4 / (1 / 64 : ℝ) ^ 2) = 16386 := by norm_num
      rw [this]; nlinarith [Real.exp_pos (-A ^ 2 / 4)]
    refine this.trans ?_
    norm_num
  · simp only [hh, false_and, if_false, sum_const_zero]; norm_num

/-- Block `b` ends where block `b + 1` starts. -/
lemma endpt_blk (L b : ℕ) (l : List Bool) (hb : 2 * L * b + 2 * L ≤ l.length) :
    endpt (htH 0 L b l) (blk L b l) = htH 0 L (b + 1) l := by
  unfold htH blk
  rw [← endpt_append, show 2 * L * (b + 1) = 2 * L * b + 2 * L by ring]
  congr 1
  rw [List.take_add]

open Staircase.Useful

/-- A block is nice if both its boundary heights are at least `a√L` and its displacement is at most `A√L`. -/
def NiceR (L : ℕ) (h h' : ℤ) : Prop := a * Real.sqrt L ≤ h ∧ a * Real.sqrt L ≤ h' ∧ |((h' - h : ℤ) : ℝ)| ≤ A * Real.sqrt L

def LowE (L : ℕ) (_b : ℕ) (h : ℤ) (c : List Bool) : Prop := (endpt h c : ℝ) < a * Real.sqrt L
def JumpE (L : ℕ) (_b : ℕ) (h : ℤ) (c : List Bool) : Prop :=
  a * Real.sqrt L ≤ h ∧ A * Real.sqrt L < |((endpt h c - h : ℤ) : ℝ)|

open Classical in
noncomputable def nNice (L m : ℕ) (l : List Bool) : ℕ :=
  ((range m).filter (fun b => NiceR L (htH 0 L b l) (htH 0 L (b + 1) l))).card
open Classical in
noncomputable def nLow (L m : ℕ) (l : List Bool) : ℕ :=
  ((range m).filter (fun b => LowE L b (htH 0 L b l) (blk L b l))).card
open Classical in
noncomputable def nJump (L m : ℕ) (l : List Bool) : ℕ :=
  ((range m).filter (fun b => JumpE L b (htH 0 L b l) (blk L b l))).card

/-- Every block that is not nice starts low, ends low, or jumps; a low start is block `0` or a low end. -/
lemma nonnice_le (L m : ℕ) (hL : 1 ≤ L) (l : List Bool) (hl : 2 * L * m ≤ l.length) :
    m ≤ nNice L m l + 1 + 2 * nLow L m l + nJump L m l := by
  classical
  have ha : 0 < a * Real.sqrt L := by unfold a; have : (0 : ℝ) < L := by exact_mod_cast hL
                                      positivity
  set S := (range m).filter (fun b => NiceR L (htH 0 L b l) (htH 0 L (b + 1) l))
  set S0 := (range m).filter (fun b => (htH 0 L b l : ℝ) < a * Real.sqrt L)
  set S1 := (range m).filter (fun b => LowE L b (htH 0 L b l) (blk L b l))
  set S2 := (range m).filter (fun b => JumpE L b (htH 0 L b l) (blk L b l))
  have hend : ∀ b ∈ range m, endpt (htH 0 L b l) (blk L b l) = htH 0 L (b + 1) l := fun b hb => by
    have := mem_range.1 hb
    exact endpt_blk L b l (by nlinarith)
  set T := (range m).filter (fun b => ¬ NiceR L (htH 0 L b l) (htH 0 L (b + 1) l))
  have hcover : T ⊆ S0 ∪ S1 ∪ S2 := by
    intro b hb
    rw [mem_filter] at hb
    obtain ⟨hbr, hn⟩ := hb
    have hE := hend b hbr
    unfold NiceR at hn
    by_cases h1 : a * Real.sqrt L ≤ (htH 0 L b l : ℝ)
    · by_cases h2 : a * Real.sqrt L ≤ (htH 0 L (b + 1) l : ℝ)
      · apply mem_union_right
        rw [mem_filter]
        refine ⟨hbr, h1, ?_⟩
        rw [hE]
        by_contra h3
        push_neg at h3
        exact hn ⟨h1, h2, h3⟩
      · apply mem_union_left; apply mem_union_right
        rw [mem_filter]
        refine ⟨hbr, ?_⟩
        unfold LowE; rw [hE]; push_neg at h2; exact h2
    · apply mem_union_left; apply mem_union_left
      rw [mem_filter]
      push_neg at h1
      exact ⟨hbr, h1⟩
  have hS0 : S0.card ≤ 1 + S1.card := by
    have hsub : S0 ⊆ insert 0 (S1.image (· + 1)) := by
      intro b hb
      rw [mem_filter, mem_range] at hb
      rcases Nat.eq_zero_or_pos b with h0 | hpos
      · rw [h0]; exact mem_insert_self _ _
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        refine mem_insert_of_mem (mem_image.2 ⟨b', ?_, rfl⟩)
        rw [mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        unfold LowE
        rw [hend b' (mem_range.2 (by omega))]; exact hb.2
    calc S0.card ≤ (insert 0 (S1.image (· + 1))).card := card_le_card hsub
      _ ≤ (S1.image (· + 1)).card + 1 := card_insert_le _ _
      _ ≤ S1.card + 1 := Nat.add_le_add_right card_image_le 1
      _ = 1 + S1.card := by ring
  have hsplit : S.card + T.card = m := by
    have := card_filter_add_card_filter_not (s := range m) (fun b => NiceR L (htH 0 L b l) (htH 0 L (b + 1) l))
    rw [card_range] at this
    convert this using 3
  have hc := card_le_card hcover
  have hu : (S0 ∪ S1 ∪ S2).card ≤ S0.card + S1.card + S2.card :=
    (card_union_le _ _).trans (by gcongr; exact card_union_le _ _)
  have hfin : m ≤ S.card + 1 + 2 * S1.card + S2.card := by omega
  unfold nNice nLow nJump
  convert hfin using 3

lemma htH_take (L b n : ℕ) (l : List Bool) (hb : 2 * L * b ≤ n) : htH 0 L b (l.take n) = htH 0 L b l := by
  unfold htH; rw [List.take_take, min_eq_left hb]

lemma blk_take (L b n : ℕ) (l : List Bool) (hb : 2 * L * b + 2 * L ≤ n) : blk L b (l.take n) = blk L b l := by
  unfold blk
  rw [List.drop_take, List.take_take, min_eq_left (by omega)]

lemma tail_bound (m : ℕ) : (1 + 1 / 32 * (4 - 1) : ℝ) ^ m / (4 : ℝ) ^ ((m : ℝ) / 8) ≤ Real.exp (-(m / 32)) := by
  rw [div_le_iff₀ (by positivity)]
  have h1 : (1 + 1 / 32 * (4 - 1) : ℝ) ^ m ≤ Real.exp (3 * m / 32) := by
    rw [show (3 * (m : ℝ) / 32) = m * (3 / 32) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp (3 / 32 : ℝ); linarith) m
  have h2 : Real.exp ((m : ℝ) / 8) ≤ (4 : ℝ) ^ ((m : ℝ) / 8) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.2
    have : (1 : ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  calc (1 + 1 / 32 * (4 - 1) : ℝ) ^ m ≤ Real.exp (3 * m / 32) := h1
    _ = Real.exp (-(m / 32)) * Real.exp ((m : ℝ) / 8) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(m / 32)) * (4 : ℝ) ^ ((m : ℝ) / 8) := by gcongr

open Classical in
/-- **Lemma `lem:nice`.** -/
theorem nice_lemma (n L m : ℕ) (hL : L₀ ≤ L) (hm : 2 * L * m ≤ n) (hm16 : 16 ≤ m) (hn : 1 ≤ n) :
    (((QCompare.DL n).filter (fun l => (nNice L m l : ℝ) < m / 2)).card : ℝ) ≤
      16 * Real.exp (-(m / 32)) * (QCompare.DL n).card := by
  have hL1 : 1 ≤ L := le_trans (by unfold L₀; norm_num) hL
  have hL12 : 2 ^ 12 ≤ L := le_trans (by unfold L₀; norm_num) hL
  -- the event depends on the first `n` steps only
  have hsame : (QCompare.DL n).filter (fun l => (nNice L m l : ℝ) < m / 2) =
      (QCompare.DL n).filter (fun l => (nNice L m (l.take n) : ℝ) < m / 2) := by
    refine filter_congr fun l _ => ?_
    have : nNice L m (l.take n) = nNice L m l := by
      unfold nNice
      congr 1
      refine filter_congr fun b hb => ?_
      have := mem_range.1 hb
      rw [htH_take L b n l (by nlinarith), htH_take L (b + 1) n l (by nlinarith)]
    rw [this]
  rw [hsame]
  refine (QCompare.Q_compare n hn (fun u => (nNice L m u : ℝ) < m / 2)).trans ?_
  -- `ℚ(#nice < m/2) ≤ ℚ(#low ≥ m/8) + ℚ(#jump ≥ m/8)`
  have hwn : words n = words (2 * L * m + (n - 2 * L * m)) := by congr 1; omega
  have hpt : ∀ u ∈ words n, (if (nNice L m u : ℝ) < m / 2 then qw 0 u else 0) ≤
      (if ((m : ℝ) / 8) ≤ nLow L m u then qw 0 u else 0) + (if ((m : ℝ) / 8) ≤ nJump L m u then qw 0 u else 0) := by
    intro u hu
    have hlen := (mem_words _ _).1 hu
    have hq := qw_nonneg 0 u
    by_cases hE : (nNice L m u : ℝ) < m / 2
    · rw [if_pos hE]
      have hc := nonnice_le L m hL1 u (by omega)
      by_cases h1 : ((m : ℝ) / 8) ≤ nLow L m u
      · rw [if_pos h1]; split_ifs <;> linarith
      · by_cases h2 : ((m : ℝ) / 8) ≤ nJump L m u
        · rw [if_pos h2]; split_ifs <;> linarith
        · exfalso
          push_neg at h1 h2
          have hc' : (m : ℝ) ≤ nNice L m u + 1 + 2 * nLow L m u + nJump L m u := by exact_mod_cast hc
          have hm' : (16 : ℝ) ≤ m := by exact_mod_cast hm16
          linarith
    · rw [if_neg hE]; split_ifs <;> linarith
  have hlow := count_tail L (n - 2 * L * m) (LowE L) (1 / 32) 4 (by norm_num) (by norm_num)
    (fun b h h0 hev => low_le L hL12 h h0 hev) m ((m : ℝ) / 8)
  have hjump := count_tail L (n - 2 * L * m) (JumpE L) (1 / 32) 4 (by norm_num) (by norm_num)
    (fun b h _ _ => by have := jump_le L hL1 h; unfold JumpE; convert this) m ((m : ℝ) / 8)
  have htail := tail_bound m
  have hsum : ∑ u ∈ words n, (if (nNice L m u : ℝ) < m / 2 then qw 0 u else 0) ≤ 2 * Real.exp (-(m / 32)) := by
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, hwn]
    unfold nLow nJump
    linarith
  have hDL : (0 : ℝ) ≤ (QCompare.DL n).card := Nat.cast_nonneg _
  nlinarith

end Staircase.Nice

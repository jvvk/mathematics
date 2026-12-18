import LeanProofs.WilfInvolution.RS
import LeanProofs.WilfInvolution.Sort

/-!
# Robinson-Schensted counting: permutations without long increasing subsequences

`card_perms_eq_cnt`: the number of permutations of `{0, …, n-1}` (as words) with no increasing subsequence of
length `k + 1` equals `cnt₀(UⁿDⁿ)`, the number of walks of signatures in `ℤᵏ` made of `n` up steps then `n` down
steps. This is the step the note quotes from Robinson-Schensted and Schensted's theorem.

A signature coordinate `j` of a tableau is the length of its column `j` (`colv`), so a tableau whose first row has at
most `k` cells is a signature in `ℤᵏ`. The proof is two fibre counts:

* (B) the words with insertion tableau `T` number `up (|T|) (colv T)`: remove the last letter, which reverse-bumps
  out of one corner of `T` (`unins`); corners of `T` are the down steps of `colv T`;
* (A) the tableaux with entries `X` and column vector `α` number `cnt α Dⁿ 0`: remove the largest entry, which sits
  at a corner (`del_row`).

Schensted's theorem (first row, `RS.schensted`) turns "no increasing subsequence of length `k+1`" into "first row
of `P w` has at most `k` cells".
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution
namespace Perms

open Classical RS Finset

variable {k : ℕ}

/-! ## Column vectors of row-length functions -/

/-- Column lengths, as a vector in `ℤᵏ`, of the row-length function `l` (rows `< N`). -/
noncomputable def colv (k : ℕ) (l : ℕ → ℕ) (N : ℕ) : Fin k → ℤ :=
  fun j => (((range N).filter fun i => j.val < l i).card : ℤ)

/-- Weakly decreasing row lengths, all zero from `N` on. -/
def Shape (l : ℕ → ℕ) (N : ℕ) : Prop := (∀ i, l (i + 1) ≤ l i) ∧ ∀ i, N ≤ i → l i = 0

lemma Shape.anti {l : ℕ → ℕ} {N : ℕ} (h : Shape l N) {a b : ℕ} (hab : a ≤ b) : l b ≤ l a := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (h.1 _) ih

/-- Rows longer than `j` form an initial segment, of length `colv j`. -/
lemma lt_iff_lt_card {l : ℕ → ℕ} {N : ℕ} (h : Shape l N) (j i : ℕ) :
    j < l i ↔ i < ((range N).filter fun i => j < l i).card := by
  constructor
  · intro hi
    have hiN : i < N := by by_contra hc; push_neg at hc; rw [h.2 i hc] at hi; omega
    have hsub : range (i + 1) ⊆ (range N).filter fun i => j < l i := by
      intro a ha; simp only [mem_range] at ha
      simp only [mem_filter, mem_range]
      exact ⟨by omega, lt_of_lt_of_le hi (h.anti (by omega))⟩
    have := card_le_card hsub; simp at this; omega
  · intro hi; by_contra hc; push_neg at hc
    have hsub : ((range N).filter fun i => j < l i) ⊆ range i := by
      intro a ha; simp only [mem_filter, mem_range] at ha ⊢
      by_contra hai; push_neg at hai
      have := h.anti hai; omega
    have := card_le_card hsub; simp at this; omega

lemma colv_apply (l : ℕ → ℕ) (N : ℕ) (j : Fin k) :
    colv k l N j = (((range N).filter fun i => j.val < l i).card : ℤ) := rfl

lemma colv_lt_iff {l : ℕ → ℕ} {N : ℕ} (h : Shape l N) (j : Fin k) (i : ℕ) :
    j.val < l i ↔ (i : ℤ) < colv k l N j := by
  rw [colv_apply, lt_iff_lt_card h]; omega

lemma colv_nonneg (l : ℕ → ℕ) (N : ℕ) (j : Fin k) : 0 ≤ colv k l N j := by
  rw [colv_apply]; positivity

lemma colv_anti {l : ℕ → ℕ} {N : ℕ} (h : Shape l N) : Antitone (colv k l N) := by
  intro a b hab
  rw [colv_apply, colv_apply]
  exact_mod_cast card_le_card fun i hi => by
    simp only [mem_filter] at hi ⊢; exact ⟨hi.1, lt_of_le_of_lt (Fin.le_def.1 hab) hi.2⟩

/-- Column vectors agree when they see the same row lengths. -/
lemma colv_congr {l l' : ℕ → ℕ} {N N' : ℕ} (h : Shape l N) (h' : Shape l' N') (he : ∀ i, l i = l' i) :
    colv k l N = colv k l' N' := by
  funext j
  have h1 : ∀ i : ℕ, (i : ℤ) < colv k l N j ↔ (i : ℤ) < colv k l' N' j := fun i => by
    rw [← colv_lt_iff h, ← colv_lt_iff h', he]
  have c1 := colv_nonneg l N j; have c2 := colv_nonneg l' N' j
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := (h1 (colv k l N j).toNat).2 (by omega); omega
  · have := (h1 (colv k l' N' j).toNat).1 (by omega); omega

/-- Removing the end of row `r` (a corner, `j + 1` cells) takes `e j` off the column vector. -/
lemma colv_remove {l l' : ℕ → ℕ} {N : ℕ} (h : Shape l N) (h' : Shape l' N) {r : ℕ} {j : Fin k}
    (hr : l r = j.val + 1) (hl' : ∀ i, l' i + (if i = r then 1 else 0) = l i) :
    colv k l' N = colv k l N - e j := by
  funext c
  simp only [Pi.sub_apply, e_apply, colv_apply]
  have hsplit : ((range N).filter fun i => c.val < l i) =
      ((range N).filter fun i => c.val < l' i) ∪ (if c = j then {r} else ∅) := by
    ext i
    have := hl' i
    have hrN : r < N := by by_contra hc; push_neg at hc; rw [h.2 r hc] at hr; omega
    by_cases hcj : c = j
    · subst hcj
      simp only [mem_filter, mem_range, if_true, mem_union, mem_singleton]
      by_cases hir : i = r
      · subst hir; simp only [if_true] at this; omega
      · simp only [hir, if_false, add_zero] at this; rw [this]; tauto
    · simp only [mem_filter, mem_range, hcj, if_false, union_empty]
      by_cases hir : i = r
      · subst hir; simp only [if_true] at this
        have : c.val ≠ j.val := fun h => hcj (Fin.ext h)
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      · simp only [hir, if_false, add_zero] at this; rw [this]
  rw [hsplit]
  by_cases hcj : c = j
  · subst hcj
    have hrn : r ∉ (range N).filter fun i => c.val < l' i := by
      have := hl' r; simp only [if_true] at this; simp only [mem_filter, not_and, not_lt]; intro _; omega
    rw [if_pos rfl, card_union_of_disjoint (disjoint_singleton_right.2 hrn), card_singleton, if_pos rfl]
    push_cast; ring
  · rw [if_neg hcj, union_empty, if_neg hcj]; ring

/-! ## Corners of a shape are the down steps of its column vector -/

section corners

variable {l : ℕ → ℕ} {N : ℕ}

/-- A corner `r` (last cell of row `r`, `j + 1 = l r` cells) gives `colv j = r + 1`. -/
lemma colv_at_corner (h : Shape l N) {r : ℕ} (hr0 : 0 < l r) (hr1 : l (r + 1) < l r) (j : Fin k)
    (hj : j.val + 1 = l r) : colv k l N j = r + 1 := by
  have key : ∀ i : ℕ, (i : ℤ) < colv k l N j ↔ i ≤ r := by
    intro i; rw [← colv_lt_iff h]
    constructor
    · intro hi; by_contra hc; push_neg at hc
      have := h.anti (show r + 1 ≤ i by omega); omega
    · intro hi; have := h.anti hi; omega
  have c0 := colv_nonneg l N j
  have h1 := (key r).2 le_rfl
  have h2 : ¬ ((r + 1 : ℕ) : ℤ) < colv k l N j := fun h' => by have := (key (r + 1)).1 h'; omega
  push_cast at h2; omega

/-- At a corner the column vector can step down at `j`. -/
lemma anti_sub_at_corner (h : Shape l N) {r : ℕ} (hr0 : 0 < l r) (hr1 : l (r + 1) < l r) (j : Fin k)
    (hj : j.val + 1 = l r) : Antitone (colv k l N - e j) := by
  rw [antitone_sub_e_iff (colv_anti h)]
  intro j' hjj'
  rw [colv_at_corner h hr0 hr1 j hj]
  have : ¬ j'.val < l r := by omega
  rw [colv_lt_iff h] at this; push_neg at this; omega

/-- A down step of the column vector at `j` comes from the corner in row `colv j - 1`. -/
lemma corner_of_step (h : Shape l N) (hk : l 0 ≤ k) (j : Fin k) (hA : Antitone (colv k l N - e j))
    (hpos : 0 < colv k l N j) :
    0 < l ((colv k l N j).toNat - 1) ∧ l ((colv k l N j).toNat - 1 + 1) < l ((colv k l N j).toNat - 1) ∧
      l ((colv k l N j).toNat - 1) = j.val + 1 := by
  set r := (colv k l N j).toNat - 1 with hr
  have hrc : (r : ℤ) + 1 = colv k l N j := by omega
  have hlt : j.val < l r := (colv_lt_iff h j r).2 (by omega)
  have hle : l r ≤ j.val + 1 := by
    by_cases hjk : j.val + 1 < k
    · have hs := (antitone_sub_e_iff (colv_anti h) j).1 hA ⟨j.val + 1, hjk⟩ rfl
      have : ¬ (j.val + 1 < l r) := by
        have := colv_lt_iff h ⟨j.val + 1, hjk⟩ r
        simp only at this; rw [this]; omega
      omega
    · have := h.anti (Nat.zero_le r); omega
  have hnext : ¬ j.val < l (r + 1) := by rw [colv_lt_iff h]; push_cast; omega
  exact ⟨by omega, by omega, by omega⟩

/-- `g (α - e t)`, zero when `t` is not a row index. -/
noncomputable def gAt (g : (Fin k → ℤ) → ℕ) (α : Fin k → ℤ) (t : ℕ) : ℕ :=
  if h : t < k then g (α - e ⟨t, h⟩) else 0

/-- **Corner sum.** Summing over the corners of a shape is summing over the down steps of its column vector. -/
theorem sum_corners (h : Shape l N) (hk : l 0 ≤ k) (g : (Fin k → ℤ) → ℕ)
    (hg : ∀ β : Fin k → ℤ, (¬ Antitone β ∨ ∃ j, β j < 0) → g β = 0) :
    ∑ r ∈ (range N).filter (fun r => 0 < l r ∧ l (r + 1) < l r), gAt g (colv k l N) (l r - 1) =
      ∑ j : Fin k, g (colv k l N - e j) := by
  set J := (univ : Finset (Fin k)).filter fun j => Antitone ((colv k l N) - e j) ∧ 0 < (colv k l N) j
  have hJ : ∑ j : Fin k, g ((colv k l N) - e j) = ∑ j ∈ J, g ((colv k l N) - e j) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hc
    · rfl
    · apply hg; push_neg at hc
      by_cases hA : Antitone ((colv k l N) - e j)
      · right; refine ⟨j, ?_⟩; have := hc hA; simp [e]; omega
      · left; exact hA
  rw [hJ]
  have hlk : ∀ r, r ∈ (range N).filter (fun r => 0 < l r ∧ l (r + 1) < l r) → l r - 1 < k := by
    intro r hr; simp only [mem_filter] at hr; have := h.anti (Nat.zero_le r); omega
  refine Finset.sum_bij' (fun r hr => (⟨l r - 1, hlk r hr⟩ : Fin k)) (fun j _ => ((colv k l N) j).toNat - 1)
    ?_ ?_ ?_ ?_ ?_
  · intro r hr
    have hr' := hr; simp only [mem_filter] at hr'
    simp only [J, mem_filter, mem_univ, true_and]
    have hj : (l r - 1) + 1 = l r := by omega
    exact ⟨anti_sub_at_corner h hr'.2.1 hr'.2.2 _ hj, by rw [colv_at_corner h hr'.2.1 hr'.2.2 _ hj]; omega⟩
  · intro j hj
    simp only [J, mem_filter, mem_univ, true_and] at hj
    obtain ⟨h1, h2, -⟩ := corner_of_step h hk j hj.1 hj.2
    simp only [mem_filter, mem_range]
    refine ⟨?_, h1, h2⟩
    by_contra hc; push_neg at hc; rw [h.2 _ hc] at h1; omega
  · intro r hr
    have hr' := hr; simp only [mem_filter] at hr'
    have hj : (l r - 1) + 1 = l r := by omega
    show ((colv k l N ⟨l r - 1, _⟩).toNat - 1) = r
    rw [colv_at_corner h hr'.2.1 hr'.2.2 _ hj]; omega
  · intro j hj
    simp only [J, mem_filter, mem_univ, true_and] at hj
    obtain ⟨-, -, h3⟩ := corner_of_step h hk j hj.1 hj.2
    ext; show l ((colv k l N j).toNat - 1) - 1 = j.val; omega
  · intro r hr
    simp only [gAt, dif_pos (hlk r hr)]

end corners

/-! ## Walk counts -/

section walks

/-- Appending one up step. -/
lemma cnt_snoc_true : ∀ (w : List Bool) (α γ : Fin k → ℤ),
    cnt α (w ++ [true]) γ = if Antitone γ then ∑ i : Fin k, cnt α w (γ - e i) else 0
  | [], α, γ => by
    rw [List.nil_append, cnt_cons]
    simp only [stepS, if_true, cnt_nil]
    split_ifs with hγ
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : α + e i = γ
      · rw [if_pos (h ▸ hγ), if_pos h, if_pos (by rw [← h]; abel)]
      · rw [if_neg (show ¬ α = γ - e i by intro h'; apply h; rw [h']; abel)]; split_ifs <;> rfl
    · refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h1 h2
      · exact absurd (h2 ▸ h1) hγ
      · rfl
      · rfl
  | b :: w, α, γ => by
    rw [List.cons_append, cnt_cons]
    simp only [cnt_snoc_true w]
    split_ifs with hγ
    · conv_rhs => arg 2; ext i; rw [cnt_cons]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    · simp

/-- Walks only pass through signatures. -/
lemma anti_of_cnt_ne : ∀ (w : List Bool) {α : Fin k → ℤ}, Antitone α → ∀ {γ : Fin k → ℤ}, cnt α w γ ≠ 0 →
    Antitone γ
  | [], α, hα, γ, h => by
    rw [cnt_nil] at h; split_ifs at h with he
    · exact he ▸ hα
    · exact absurd rfl h
  | b :: w, α, hα, γ, h => by
    rw [cnt_cons] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at hi with hA
    · exact anti_of_cnt_ne w hA hi
    · exact absurd rfl hi

/-- Up steps never decrease a coordinate. -/
lemma le_of_cnt_up : ∀ (n : ℕ) {α γ : Fin k → ℤ}, cnt α (List.replicate n true) γ ≠ 0 → ∀ j, α j ≤ γ j
  | 0, α, γ, h, j => by
    rw [List.replicate_zero, cnt_nil] at h; split_ifs at h with he
    · rw [he]
    · exact absurd rfl h
  | n + 1, α, γ, h, j => by
    rw [List.replicate_succ, cnt_cons] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at hi with hA
    swap; · exact absurd rfl hi
    have := le_of_cnt_up n hi j
    simp only [stepS, if_true, Pi.add_apply, e_apply] at this
    split_ifs at this <;> omega

/-- Down steps never increase a coordinate. -/
lemma le_of_cnt_down : ∀ (n : ℕ) {α γ : Fin k → ℤ}, cnt α (List.replicate n false) γ ≠ 0 → ∀ j, γ j ≤ α j
  | 0, α, γ, h, j => by
    rw [List.replicate_zero, cnt_nil] at h; split_ifs at h with he
    · rw [he]
    · exact absurd rfl h
  | n + 1, α, γ, h, j => by
    rw [List.replicate_succ, cnt_cons] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at hi with hA
    swap; · exact absurd rfl hi
    have := le_of_cnt_down n hi j
    simp only [stepS, Bool.false_eq_true, if_false, Pi.sub_apply, e_apply] at this
    split_ifs at this <;> omega

/-- Up walks from the empty signature. -/
noncomputable def up (n : ℕ) (α : Fin k → ℤ) : ℕ := cnt (0 : Fin k → ℤ) (List.replicate n true) α

/-- Down walks to the empty signature. -/
noncomputable def dn (n : ℕ) (α : Fin k → ℤ) : ℕ := cnt α (List.replicate n false) (0 : Fin k → ℤ)

lemma up_succ (n : ℕ) (α : Fin k → ℤ) : up (n + 1) α = if Antitone α then ∑ i : Fin k, up n (α - e i) else 0 := by
  unfold up; rw [List.replicate_succ', cnt_snoc_true]

lemma up_zero_of (n : ℕ) (β : Fin k → ℤ) (h : ¬ Antitone β ∨ ∃ j, β j < 0) : up n β = 0 := by
  by_contra hne
  rcases h with h | ⟨j, hj⟩
  · exact h (anti_of_cnt_ne _ (fun _ _ _ => le_rfl) hne)
  · have := le_of_cnt_up n hne j; simp at this; omega

lemma dn_succ (n : ℕ) (α : Fin k → ℤ) :
    dn (n + 1) α = ∑ i : Fin k, if Antitone (α - e i) then dn n (α - e i) else 0 := by
  unfold dn; rw [List.replicate_succ, cnt_cons]; simp [stepS]

lemma dn_zero_of_neg (n : ℕ) (β : Fin k → ℤ) (j : Fin k) (h : β j < 0) : dn n β = 0 := by
  by_contra hne; have := le_of_cnt_down n hne j; simp at this; omega

/-- Signatures reachable from `α` along `w`. -/
noncomputable def reach : (Fin k → ℤ) → List Bool → Finset (Fin k → ℤ)
  | α, [] => {α}
  | α, b :: w => univ.biUnion fun i => reach (stepS α b i) w

lemma mem_reach : ∀ (w : List Bool) (α β : Fin k → ℤ), cnt α w β ≠ 0 → β ∈ reach α w
  | [], α, β, h => by
    rw [cnt_nil] at h; split_ifs at h with he
    · simp [reach, he]
    · exact absurd rfl h
  | b :: w, α, β, h => by
    rw [cnt_cons] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at hi
    swap; · exact absurd rfl hi
    simp only [reach, mem_biUnion, mem_univ, true_and]
    exact ⟨i, mem_reach w _ β hi⟩

/-- **Splitting a walk.** -/
lemma cnt_append_sum : ∀ (u v : List Bool) (α γ : Fin k → ℤ) (S : Finset (Fin k → ℤ)),
    (∀ β, cnt α u β ≠ 0 → β ∈ S) → cnt α (u ++ v) γ = ∑ β ∈ S, cnt α u β * cnt β v γ
  | [], v, α, γ, S, hS => by
    have hα : α ∈ S := hS α (by rw [cnt_nil]; simp)
    rw [List.nil_append, Finset.sum_eq_single_of_mem α hα]
    · rw [cnt_nil, if_pos rfl, one_mul]
    · intro β _ hβ; rw [cnt_nil, if_neg (Ne.symm hβ), zero_mul]
  | b :: u, v, α, γ, S, hS => by
    rw [List.cons_append, cnt_cons]
    have : ∀ β, cnt α (b :: u) β * cnt β v γ =
        ∑ i : Fin k, (if Antitone (stepS α b i) then cnt (stepS α b i) u β else 0) * cnt β v γ := by
      intro β; rw [cnt_cons, Finset.sum_mul]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hA
    · refine cnt_append_sum u v _ γ S fun β hβ => hS β ?_
      rw [cnt_cons]; intro h0
      have := (Finset.sum_eq_zero_iff.1 h0) i (mem_univ _)
      rw [if_pos hA] at this; exact hβ this
    · simp

/-- **Closed walks `UⁿDⁿ` split at the top.** -/
lemma cnt_UD (n : ℕ) (S : Finset (Fin k → ℤ)) (hS : ∀ β, up n β ≠ 0 → β ∈ S) :
    cnt (0 : Fin k → ℤ) (List.replicate n true ++ List.replicate n false) 0 = ∑ β ∈ S, up n β * dn n β :=
  cnt_append_sum _ _ _ _ S hS

end walks

/-! ## Tableaux: shapes, finite sets of words and of tableaux -/

section tabs

lemma rlen_ge (T : Tab) {i : ℕ} (hi : T.length ≤ i) : rlen T i = 0 := by
  unfold rlen; rw [List.getD_eq_default _ _ hi]; rfl

lemma shapeT {T : Tab} (hw : WF T) : Shape (rlen T) T.length := ⟨rlen_mono T hw, fun _ hi => rlen_ge T hi⟩

lemma corner_iff {T : Tab} (hw : WF T) (r : ℕ) :
    Corner T r ↔ r ∈ range T.length ∧ 0 < rlen T r ∧ rlen T (r + 1) < rlen T r := by
  constructor
  · intro hc
    have h0 := rlen_pos_of_lt hw hc.1
    refine ⟨mem_range.2 hc.1, h0, ?_⟩
    rcases hc.2 with h | h
    · rw [rlen_ge T (by omega)]; exact h0
    · exact h
  · rintro ⟨-, h0, h1⟩; exact corner_of_rlen h0 h1

/-- Column vector of a tableau. -/
noncomputable def tcolv (k : ℕ) (T : Tab) : Fin k → ℤ := colv k (rlen T) T.length

lemma len_le_card : ∀ (T : Tab), WF T → Disj T → T.length ≤ (ent T).card
  | [], _, _ => by simp
  | A :: rest, hw, hd => by
    obtain ⟨hA, -, hw'⟩ := WF_cons hw
    have := len_le_card rest hw' hd.2
    rw [ent_cons, card_union_of_disjoint hd.1, List.length_cons]
    have := hA.card_pos; omega

lemma row_sub_ent : ∀ (T : Tab), ∀ A ∈ T, A ⊆ ent T
  | [], A, h => by simp at h
  | B :: rest, A, h => by
    rcases List.mem_cons.1 h with rfl | h
    · rw [ent_cons]; exact subset_union_left
    · rw [ent_cons]; exact (row_sub_ent rest A h).trans subset_union_right

/-- Lists of length `n` over a finite alphabet. -/
noncomputable def lists {α : Type*} (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => (A ×ˢ lists A n).image fun p => p.1 :: p.2

lemma mem_lists {α : Type*} (A : Finset α) : ∀ (n : ℕ) (l : List α),
    l ∈ lists A n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ A
  | 0, l => by cases l <;> simp [lists]
  | n + 1, [] => by simp [lists]
  | n + 1, a :: l => by
    simp only [lists, mem_image, mem_product, Prod.exists, List.cons.injEq, List.length_cons,
      List.mem_cons, forall_eq_or_imp, add_left_inj]
    constructor
    · rintro ⟨b, l', ⟨hb, hl'⟩, rfl, rfl⟩
      exact ⟨((mem_lists A n l').1 hl').1, hb, ((mem_lists A n l').1 hl').2⟩
    · rintro ⟨hlen, ha, hl⟩
      exact ⟨a, l, ⟨ha, (mem_lists A n l).2 ⟨hlen, hl⟩⟩, rfl, rfl⟩

/-- Valid tableaux with entry set `X`. -/
noncomputable def Tabs (X : Finset ℕ) : Finset Tab :=
  ((range (X.card + 1)).biUnion fun L => lists X.powerset L).filter fun T => WF T ∧ Disj T ∧ ent T = X

lemma mem_Tabs (X : Finset ℕ) (T : Tab) : T ∈ Tabs X ↔ WF T ∧ Disj T ∧ ent T = X := by
  simp only [Tabs, mem_filter, mem_biUnion, mem_range, mem_lists, mem_powerset]
  constructor
  · exact fun h => h.2
  · rintro ⟨hw, hd, he⟩
    refine ⟨⟨T.length, ?_, rfl, fun A hA => he ▸ row_sub_ent T A hA⟩, hw, hd, he⟩
    have := len_le_card T hw hd; rw [he] at this; omega

/-- Arrangements of `X`: the words listing each element of `X` once. -/
noncomputable def arr (X : Finset ℕ) : Finset (List ℕ) := ((X.sort (· ≤ ·)).permutations).toFinset

lemma mem_arr (X : Finset ℕ) (w : List ℕ) : w ∈ arr X ↔ w.Nodup ∧ ∀ z, z ∈ w ↔ z ∈ X := by
  simp only [arr, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 (X.sort_nodup _), fun z => by rw [h.mem_iff, Finset.mem_sort]⟩
  · rintro ⟨hn, hm⟩
    exact (List.perm_ext_iff_of_nodup hn (X.sort_nodup _)).2 fun z => by rw [hm, Finset.mem_sort]

lemma P_mem_Tabs {X : Finset ℕ} {w : List ℕ} (hw : w ∈ arr X) : P w ∈ Tabs X := by
  rw [mem_arr] at hw
  obtain ⟨h1, h2, h3⟩ := P_props w hw.1
  rw [mem_Tabs]; refine ⟨h1, h2, ?_⟩; ext z; rw [h3, hw.2]

end tabs

/-! ## (B) Words with a given insertion tableau -/

section fibB

lemma Tabs_empty {T : Tab} (hT : T ∈ Tabs ∅) : T = [] := by
  rw [mem_Tabs] at hT
  cases T with
  | nil => rfl
  | cons A rest =>
    obtain ⟨hA, -, -⟩ := WF_cons hT.1
    obtain ⟨a, ha⟩ := hA
    have : a ∈ ent (A :: rest) := by rw [ent_cons]; exact mem_union_left _ ha
    rw [hT.2.2] at this; simp at this

lemma arr_empty : arr ∅ = {[]} := by
  ext w; rw [mem_arr, mem_singleton]
  constructor
  · rintro ⟨-, h⟩; exact List.eq_nil_iff_forall_not_mem.2 fun z hz => by simpa using (h z).1 hz
  · rintro rfl; simp

lemma tcolv_nil : tcolv k [] = 0 := by funext j; simp [tcolv, colv]

/-- Removing a cell at a corner, on column vectors. -/
lemma tcolv_remove {T T' : Tab} (hw : WF T) (hw' : WF T') {r : ℕ}
    (hl : ∀ i, rlen T' i + (if i = r then 1 else 0) = rlen T i) (j : Fin k) (hj : j.val + 1 = rlen T r) :
    tcolv k T' = tcolv k T - e j := by
  have hsh : Shape (rlen T') T.length := ⟨rlen_mono T' hw', fun i hi => by
    have := hl i; rw [rlen_ge T hi] at this; omega⟩
  unfold tcolv
  rw [colv_congr (shapeT hw') hsh (fun _ => rfl)]
  exact colv_remove (shapeT hw) hsh (by omega) hl

/-- Reverse bumping at a corner: the smaller tableau, its entries and shape. -/
lemma unins_spec {X : Finset ℕ} {T : Tab} (hT : T ∈ Tabs X) {r : ℕ} (hc : Corner T r) :
    (unins T r).1 ∈ Tabs (X.erase (unins T r).2) ∧ (unins T r).2 ∈ X ∧
      ∀ i, rlen (unins T r).1 i + (if i = r then 1 else 0) = rlen T i := by
  rw [mem_Tabs] at hT
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := ins_unins T r hT.1 hT.2.1 hc
  set T' := (unins T r).1; set x := (unins T r).2
  have hent : ∀ z, z ∈ ent T ↔ z = x ∨ z ∈ ent T' := by rw [← h4]; exact mem_ent_ins T' x
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [mem_Tabs]; refine ⟨h1, h2, ?_⟩
    ext z; rw [mem_erase, ← hT.2.2, hent]
    constructor
    · intro hz; exact ⟨fun h => h3 (h ▸ hz), Or.inr hz⟩
    · rintro ⟨hne, h | h⟩; · exact absurd h hne
      · exact h
  · rw [← hT.2.2, hent]; exact Or.inl rfl
  · have := rlen_ins T' x h2 h3 i; rw [h4, h5] at this; omega

lemma card_fib_zero (T : Tab) (hT : T ∈ Tabs ∅) :
    ((arr ∅).filter fun w => P w = T).card = up 0 (tcolv k T) := by
  rw [Tabs_empty hT, arr_empty, tcolv_nil, up, List.replicate_zero, cnt_nil, if_pos rfl,
    Finset.filter_singleton, if_pos (show P [] = [] from rfl), card_singleton]

/-- **(B)** The words with insertion tableau `T` number `up |X| (colv T)`. -/
theorem card_fib : ∀ (n : ℕ) (X : Finset ℕ) (T : Tab), X.card = n → T ∈ Tabs X → rlen T 0 ≤ k →
    ((arr X).filter fun w => P w = T).card = up n (tcolv k T)
  | 0, X, T, hX, hT, _ => by
    rw [card_eq_zero.1 hX] at hT ⊢; exact card_fib_zero T hT
  | n + 1, X, T, hX, hT, hk => by
    have hT' := (mem_Tabs X T).1 hT
    set C := (range T.length).filter fun r => 0 < rlen T r ∧ rlen T (r + 1) < rlen T r with hC
    have hcC : ∀ r ∈ C, Corner T r := fun r hr => (corner_iff hT'.1 r).2 (by simpa [C] using hr)
    -- the last letter reverse-bumps out of a corner
    let f : List ℕ → ℕ := fun w => insRow (P w.dropLast) (w.getLastD 0)
    have hsplit : ∀ w ∈ arr X, w = w.dropLast ++ [w.getLastD 0] := by
      intro w hw
      have hne : w ≠ [] := by
        rintro rfl; rw [mem_arr] at hw
        have : X.Nonempty := card_pos.1 (by omega)
        obtain ⟨z, hz⟩ := this; simpa using ((hw.2 z).2 hz)
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast hne, Option.getD_some]
      exact (List.dropLast_append_getLast hne).symm
    have hdec : ∀ w ∈ arr X, (w.dropLast).Nodup ∧ w.getLastD 0 ∉ ent (P w.dropLast) ∧
        P w = ins (P w.dropLast) (w.getLastD 0) := by
      intro w hw
      have hw2 := hsplit w hw
      have hn := ((mem_arr X w).1 hw).1
      rw [hw2] at hn
      rw [List.nodup_append] at hn
      refine ⟨hn.1, fun h => ?_, by conv_lhs => rw [hw2]; rw [P_snoc]⟩
      rw [(P_props _ hn.1).2.2] at h
      exact hn.2.2 _ h _ (by simp) rfl
    have hfC : ∀ w ∈ (arr X).filter (fun w => P w = T), f w ∈ C := by
      intro w hw; rw [mem_filter] at hw
      obtain ⟨hn, hx, hP⟩ := hdec w hw.1
      obtain ⟨hW, hD, -⟩ := P_props _ hn
      have := corner_ins _ _ hW hD hx
      rw [← hP, hw.2] at this
      exact mem_filter.2 ((corner_iff hT'.1 _).1 this)
    rw [card_eq_sum_card_fiberwise hfC]
    have hfib : ∀ r ∈ C, ((arr X).filter (fun w => P w = T)).filter (fun w => f w = r) =
        ((arr (X.erase (unins T r).2)).filter fun w => P w = (unins T r).1).image
          (fun w => w ++ [(unins T r).2]) := by
      intro r hr
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := ins_unins T r hT'.1 hT'.2.1 (hcC r hr)
      obtain ⟨hU, hxX, -⟩ := unins_spec hT (hcC r hr)
      ext w
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨hw, hP⟩, hf⟩
        obtain ⟨hn, hx, hPw⟩ := hdec w hw
        obtain ⟨hW, hD, hE⟩ := P_props _ hn
        have hu := unins_ins _ _ hW hD hx
        rw [← hPw, hP, show insRow (P w.dropLast) (w.getLastD 0) = r from hf] at hu
        refine ⟨w.dropLast, ⟨?_, by rw [hu]⟩, ?_⟩
        · rw [mem_arr]; refine ⟨hn, fun z => ?_⟩
          rw [mem_erase, hu]
          show z ∈ w.dropLast ↔ z ≠ w.getLastD 0 ∧ z ∈ X
          have hwz := ((mem_arr X w).1 hw).2 z
          constructor
          · intro hz; refine ⟨fun h => hx (h ▸ (hE z).2 hz), hwz.1 ?_⟩
            rw [hsplit w hw]; exact List.mem_append_left _ hz
          · rintro ⟨hne, hzX⟩
            have := hwz.2 hzX; rw [hsplit w hw, List.mem_append] at this
            rcases this with h | h; · exact h
            · rw [List.mem_singleton] at h; exact absurd h hne
        · rw [hu]; exact (hsplit w hw).symm
      · rintro ⟨v, ⟨hv, hPv⟩, rfl⟩
        have hv' := (mem_arr _ v).1 hv
        have hxv : (unins T r).2 ∉ v := fun h => by have := (hv'.2 _).1 h; simp at this
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [mem_arr]; refine ⟨List.nodup_append.2 ⟨hv'.1, List.nodup_singleton _, ?_⟩, fun z => ?_⟩
          · intro a ha b hb; simp at hb; subst hb; exact fun h => hxv (h ▸ ha)
          · rw [List.mem_append, hv'.2, mem_erase, List.mem_singleton]
            constructor
            · rintro (⟨-, h⟩ | rfl); exacts [h, hxX]
            · intro hz; by_cases h : z = (unins T r).2; · exact Or.inr h
              · exact Or.inl ⟨h, hz⟩
        · rw [P_snoc, hPv, h4]
        · show insRow (P (v ++ [(unins T r).2]).dropLast) ((v ++ [(unins T r).2]).getLastD 0) = r
          rw [List.dropLast_concat, List.getLastD_concat, hPv, h5]
    rw [Finset.sum_congr rfl fun r hr => by rw [hfib r hr, card_image_of_injective _ (List.append_left_injective _)]]
    -- induction
    have hstep : ∀ r ∈ C, ((arr (X.erase (unins T r).2)).filter fun w => P w = (unins T r).1).card =
        gAt (up n) (tcolv k T) (rlen T r - 1) := by
      intro r hr
      obtain ⟨hU, hxX, hl⟩ := unins_spec hT (hcC r hr)
      have hrk : rlen T r - 1 < k := by
        have := rlen_mono T hT'.1; have := (shapeT hT'.1).anti (Nat.zero_le r)
        simp only [C, mem_filter] at hr; omega
      rw [card_fib n _ _ (by rw [card_erase_of_mem hxX]; omega) hU (by have := hl 0; omega)]
      unfold gAt; rw [dif_pos hrk]
      congr 1
      simp only [C, mem_filter] at hr
      exact tcolv_remove hT'.1 ((mem_Tabs _ _).1 hU).1 hl _ (by simp only; omega)
    rw [Finset.sum_congr rfl hstep]
    unfold tcolv
    rw [sum_corners (shapeT hT'.1) hk (up n) (fun β hβ => up_zero_of n β hβ), up_succ,
      if_pos (colv_anti (shapeT hT'.1))]
end fibB

/-! ## (A) Tableaux with a given shape -/

section fibA

/-- The row whose corner holds the largest entry `a`. -/
noncomputable def crow (T : Tab) (a : ℕ) : ℕ :=
  if h : ∃ r, Corner T r ∧ (∀ i, rlen (del a T) i + (if i = r then 1 else 0) = rlen T i) ∧ addAt (del a T) r a = T
  then h.choose else 0

lemma crow_spec {T : Tab} {a : ℕ} (hw : WF T) (hd : Disj T) (ha : a ∈ ent T) (hmax : ∀ z ∈ ent T, z ≤ a) :
    Corner T (crow T a) ∧ (∀ i, rlen (del a T) i + (if i = crow T a then 1 else 0) = rlen T i) ∧
      addAt (del a T) (crow T a) a = T := by
  have h := del_row T a hw hd ha hmax
  unfold crow; rw [dif_pos h]; exact h.choose_spec

/-- Column index of the cell of `a` (clamped into `Fin k`). -/
noncomputable def jT (hk : 0 < k) (T : Tab) (a : ℕ) : Fin k := ⟨min (rlen T (crow T a) - 1) (k - 1), by omega⟩

/-- The tableaux with entries `X`, first row at most `k`, column vector `α`. -/
noncomputable def cntT (k : ℕ) (X : Finset ℕ) (α : Fin k → ℤ) : ℕ :=
  ((Tabs X).filter fun T => rlen T 0 ≤ k ∧ tcolv k T = α).card

lemma Tabs_empty_eq : Tabs ∅ = {[]} := by
  ext T; rw [mem_singleton]
  constructor
  · exact Tabs_empty
  · rintro rfl; rw [mem_Tabs]; simp [WF, Disj, ent]

lemma cntT_zero_of_neg (X : Finset ℕ) (β : Fin k → ℤ) (j : Fin k) (h : β j < 0) : cntT k X β = 0 := by
  unfold cntT; rw [card_eq_zero, filter_eq_empty_iff]
  rintro T - ⟨-, hT⟩; have := colv_nonneg (k := k) (rlen T) T.length j
  unfold tcolv at hT; rw [hT] at this; omega

/-- A down step of a column vector can be undone by adding a cell at the end of row `α j - 1`. -/
lemma addable_of_step {T' : Tab} (hw' : WF T') {α : Fin k → ℤ} (hα : Antitone α) (j : Fin k)
    (hpos : 0 < α j) (hβ : tcolv k T' = α - e j) :
    rlen T' ((α j).toNat - 1) = j.val ∧ Addable T' ((α j).toNat - 1) := by
  set r := (α j).toNat - 1 with hr
  have hsh := shapeT hw'
  have hβj : tcolv k T' j = r := by rw [hβ]; simp [e]; omega
  have h1 : rlen T' r ≤ j.val := by
    by_contra hc; push_neg at hc
    have := (colv_lt_iff hsh j r).1 hc; unfold tcolv at hβj; omega
  have h2 : j.val ≤ rlen T' r := by
    by_cases hj0 : j.val = 0
    · omega
    · let j' : Fin k := ⟨j.val - 1, by omega⟩
      have hle : j' ≤ j := by rw [Fin.le_def]; simp [j']
      have ha := hα hle
      have hne : j' ≠ j := by intro h; rw [Fin.ext_iff] at h; simp [j'] at h; omega
      have hβj' : tcolv k T' j' = α j' := by rw [hβ, Pi.sub_apply, e_apply, if_neg hne, sub_zero]
      have := (colv_lt_iff hsh j' r).2 (by unfold tcolv at hβj'; rw [hβj']; omega)
      simp [j'] at this; omega
  refine ⟨by omega, ?_⟩
  by_cases hr0 : r = 0
  · exact ⟨by omega, Or.inl hr0⟩
  · have hlt : j.val < rlen T' (r - 1) := (colv_lt_iff hsh j (r - 1)).2 (by unfold tcolv at hβj; rw [hβj]; omega)
    exact ⟨by have := lt_length_of_rlen_pos (show 0 < rlen T' (r - 1) by omega); omega, Or.inr (by omega)⟩

/-- **(A), one step.** -/
theorem cntT_succ (hk : 0 < k) (X : Finset ℕ) (hX : X.Nonempty) (α : Fin k → ℤ) (hα : Antitone α) :
    cntT k X α = ∑ j : Fin k, if Antitone (α - e j) then cntT k (X.erase (X.max' hX)) (α - e j) else 0 := by
  set a := X.max' hX with ha_def
  set X' := X.erase a
  have haX : a ∈ X := X.max'_mem hX
  have hmaxX : ∀ z ∈ X, z ≤ a := fun z hz => X.le_max' z hz
  set J := (univ : Finset (Fin k)).filter fun j => Antitone (α - e j) ∧ 0 < α j
  have hR : (∑ j : Fin k, if Antitone (α - e j) then cntT k X' (α - e j) else 0) = ∑ j ∈ J, cntT k X' (α - e j) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hA : Antitone (α - e j)
    · by_cases hp : 0 < α j
      · rw [if_pos hA, if_pos ⟨hA, hp⟩]
      · rw [if_pos hA, if_neg (fun h => hp h.2)]
        exact cntT_zero_of_neg X' _ j (by simp [e]; omega)
    · rw [if_neg hA, if_neg (fun h => hA h.1)]
  rw [hR]
  set S := (Tabs X).filter fun T => rlen T 0 ≤ k ∧ tcolv k T = α
  -- facts about a tableau of `S`
  have hS : ∀ T ∈ S, WF T ∧ Disj T ∧ ent T = X ∧ rlen T 0 ≤ k ∧ tcolv k T = α := by
    intro T hT; simp only [S, mem_filter, mem_Tabs] at hT; exact ⟨hT.1.1, hT.1.2.1, hT.1.2.2, hT.2⟩
  have hcr : ∀ T ∈ S, Corner T (crow T a) ∧ (∀ i, rlen (del a T) i + (if i = crow T a then 1 else 0) = rlen T i) ∧
      addAt (del a T) (crow T a) a = T ∧ (jT hk T a).val + 1 = rlen T (crow T a) := by
    intro T hT
    obtain ⟨hw, hd, he, h0, -⟩ := hS T hT
    obtain ⟨hc, hl, hadd⟩ := crow_spec hw hd (he ▸ haX) (fun z hz => hmaxX z (he ▸ hz))
    refine ⟨hc, hl, hadd, ?_⟩
    have := ((corner_iff hw _).1 hc).2.1
    have := (shapeT hw).anti (Nat.zero_le (crow T a))
    simp only [jT]; omega
  have hfJ : ∀ T ∈ S, jT hk T a ∈ J := by
    intro T hT
    obtain ⟨hw, -, -, -, hα'⟩ := hS T hT
    obtain ⟨hc, -, -, hj⟩ := hcr T hT
    have hc' := (corner_iff hw _).1 hc
    simp only [J, mem_filter, mem_univ, true_and]
    rw [← hα']; unfold tcolv
    exact ⟨anti_sub_at_corner (shapeT hw) hc'.2.1 hc'.2.2 _ hj,
      by rw [colv_at_corner (shapeT hw) hc'.2.1 hc'.2.2 _ hj]; omega⟩
  unfold cntT; rw [card_eq_sum_card_fiberwise hfJ]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [J, mem_filter, mem_univ, true_and] at hj
  obtain ⟨hAj, hpos⟩ := hj
  set r := (α j).toNat - 1 with hr
  refine Finset.card_nbij' (fun T => del a T) (fun T' => addAt T' r a) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_filter, coe_filter] at hT ⊢
    have hTS : T ∈ S := hT.1
    obtain ⟨hw, hd, he, h0, hα'⟩ := hS T hTS
    obtain ⟨hc, hl, -, hjv⟩ := hcr T hTS
    obtain ⟨dw, dd, de⟩ := del_WF T a hw hd (fun z hz => hmaxX z (he ▸ hz))
    refine ⟨(mem_Tabs _ _).2 ⟨dw, dd, ?_⟩, by have := hl 0; omega, ?_⟩
    · ext z; rw [de, he, mem_erase]; tauto
    · rw [← hT.2, ← hα']; exact tcolv_remove hw dw hl _ hjv
  · intro T' hT'
    simp only [mem_filter, coe_filter, mem_Tabs] at hT' ⊢
    obtain ⟨⟨hw', hd', he'⟩, h0', hβ⟩ := hT'
    obtain ⟨hμr0, hadd⟩ := addable_of_step hw' hα j hpos hβ
    have hμr : rlen T' r = j.val := hμr0
    have hlt : ∀ z ∈ ent T', z < a := by
      intro z hz; rw [he', mem_erase] at hz; exact lt_of_le_of_ne (hmaxX z hz.2) hz.1
    obtain ⟨aw, ad, ae, al, adel⟩ := addAt_spec T' r a hw' hd' hlt hadd
    have hent : ent (addAt T' r a) = X := by
      ext z; rw [ae, he', mem_erase]
      constructor
      · rintro (rfl | ⟨-, h⟩); exacts [haX, h]
      · intro hz; by_cases h : z = a; · exact Or.inl h
        · exact Or.inr ⟨h, hz⟩
    have hl : ∀ i, rlen T' i + (if i = r then 1 else 0) = rlen (addAt T' r a) i := fun i => (al i).symm
    have hcol : tcolv k (addAt T' r a) = α := by
      have := tcolv_remove aw hw' hl j (by rw [← hl r, if_pos rfl, hμr])
      rw [hβ] at this
      funext c; have := congrFun this c; simp only [Pi.sub_apply] at this; linarith
    have hmem : addAt T' r a ∈ S := by
      simp only [S, mem_filter, mem_Tabs]
      refine ⟨⟨aw, ad, hent⟩, ?_, hcol⟩
      rw [← hl 0]; split_ifs with h0r
      · rw [← h0r] at hμr; omega
      · omega
    refine ⟨hmem, ?_⟩
    obtain ⟨-, hl2, -, hjv⟩ := hcr _ hmem
    have hcr_eq : crow (addAt T' r a) a = r := by
      have h1 := hl2 r; have h2 := al r; rw [adel] at h1
      split_ifs at h1 with h; · exact h.symm
      · rw [if_pos rfl] at h2; omega
    ext; simp only [jT]; rw [hcr_eq, ← hl r, if_pos rfl]; have := j.isLt; omega
  · intro T hT
    simp only [mem_filter, coe_filter] at hT
    obtain ⟨hw, -, -, -, hα'⟩ := hS T hT.1
    obtain ⟨hc, -, hadd, hj⟩ := hcr T hT.1
    have hc' := (corner_iff hw _).1 hc
    have : r = crow T a := by
      rw [hr, ← hT.2, ← hα']; unfold tcolv
      rw [colv_at_corner (shapeT hw) hc'.2.1 hc'.2.2 _ hj]; omega
    simp only; rw [this, hadd]
  · intro T' hT'
    simp only [mem_filter, coe_filter, mem_Tabs] at hT'
    obtain ⟨⟨hw', hd', he'⟩, -, hβ⟩ := hT'
    obtain ⟨-, hadd⟩ := addable_of_step hw' hα j hpos hβ
    have hlt : ∀ z ∈ ent T', z < a := by
      intro z hz; rw [he', mem_erase] at hz; exact lt_of_le_of_ne (hmaxX z hz.2) hz.1
    exact (addAt_spec T' r a hw' hd' hlt hadd).2.2.2.2

/-- **(A)** Tableaux with entries `X` and column vector `α` number `dn |X| α`. -/
theorem cntT_eq (hk : 0 < k) : ∀ (n : ℕ) (X : Finset ℕ) (α : Fin k → ℤ), X.card = n → Antitone α →
    cntT k X α = dn n α
  | 0, X, α, hX, _ => by
    rw [card_eq_zero.1 hX]; unfold cntT dn
    rw [Tabs_empty_eq, List.replicate_zero, cnt_nil, Finset.filter_singleton]
    rw [tcolv_nil, rlen_nil]
    by_cases h : α = 0
    · subst h; simp
    · rw [if_neg (by rintro ⟨-, h'⟩; exact h h'.symm), if_neg h]; rfl
  | n + 1, X, α, hX, hα => by
    have hne : X.Nonempty := card_pos.1 (by omega)
    rw [cntT_succ hk X hne α hα, dn_succ]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hA
    · exact cntT_eq hk n _ _ (by rw [card_erase_of_mem (X.max'_mem hne)]; omega) hA
    · rfl

end fibA

/-! ## Assembly -/

section assembly

/-- Schensted: a permutation of `{0, …, n-1}` has no increasing subsequence of length `k + 1` exactly when the
first row of its insertion tableau has at most `k` cells. -/
lemma noIS_iff {n : ℕ} {w : List ℕ} (hw : w ∈ arr (range n)) : ¬ IS w n (k + 1) ↔ rlen (P w) 0 ≤ k := by
  have hw' := (mem_arr _ w).1 hw
  rw [schensted w hw'.1 n (k + 1)]
  have hrow : ((P w).headD ∅).filter (· < n) = (P w).getD 0 ∅ := by
    have hsub : ∀ z ∈ (P w).headD ∅, z < n := by
      intro z hz
      have : z ∈ ent (P w) := by
        cases hP : P w with
        | nil => rw [hP] at hz; simp at hz
        | cons A rest => rw [hP] at hz; rw [ent_cons]; exact mem_union_left _ hz
      rw [(P_props w hw'.1).2.2, hw'.2, mem_range] at this; exact this
    rw [filter_true_of_mem hsub]; cases P w <;> rfl
  rw [hrow]; unfold rlen; omega

/-- **Robinson-Schensted count.** The permutations of `{0, …, n-1}` (as words) with no increasing subsequence of
length `k + 1` number `cnt₀(UⁿDⁿ)`, the walks of signatures in `ℤᵏ` with `n` up steps then `n` down steps. -/
theorem card_perms_eq_cnt (hk : 0 < k) (n : ℕ) :
    ((arr (range n)).filter fun w => ¬ IS w n (k + 1)).card =
      cnt (0 : Fin k → ℤ) (List.replicate n true ++ List.replicate n false) 0 := by
  set X := range n
  have hXc : X.card = n := card_range n
  set TK := (Tabs X).filter fun T => rlen T 0 ≤ k
  have hF : ((arr X).filter fun w => ¬ IS w n (k + 1)) = (arr X).filter fun w => rlen (P w) 0 ≤ k :=
    filter_congr fun w hw => noIS_iff hw
  rw [hF]
  have hPK : ∀ w ∈ (arr X).filter (fun w => rlen (P w) 0 ≤ k), P w ∈ TK := by
    intro w hw; rw [mem_filter] at hw; exact mem_filter.2 ⟨P_mem_Tabs hw.1, hw.2⟩
  rw [card_eq_sum_card_fiberwise hPK]
  have h3 : ∀ T ∈ TK, (((arr X).filter fun w => rlen (P w) 0 ≤ k).filter fun w => P w = T).card =
      up n (tcolv k T) := by
    intro T hT; rw [mem_filter] at hT
    rw [filter_filter, ← card_fib n X T hXc hT.1 hT.2]
    congr 1; refine filter_congr fun w _ => ?_
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hT.2, h⟩
  rw [Finset.sum_congr rfl h3, Finset.sum_comp (fun β => up n β) (tcolv k)]
  set B := TK.image (tcolv k)
  set S := B ∪ reach (0 : Fin k → ℤ) (List.replicate n true)
  have hcnt : ∀ β, (TK.filter fun T => tcolv k T = β).card = cntT k X β := by
    intro β; unfold cntT; rw [filter_filter]
  have hB0 : ∀ β ∉ B, cntT k X β = 0 := by
    intro β hβ; rw [← hcnt, card_eq_zero, filter_eq_empty_iff]
    intro T hT h; exact hβ (mem_image.2 ⟨T, hT, h⟩)
  have hS : ∀ β, up n β ≠ 0 → β ∈ S := fun β h => mem_union_right _ (mem_reach _ _ _ h)
  rw [cnt_UD n S hS]
  simp only [hcnt, smul_eq_mul]
  rw [Finset.sum_subset (subset_union_left (s₂ := reach (0 : Fin k → ℤ) (List.replicate n true)))
    (fun β _ hβ => by rw [hB0 β hβ, zero_mul])]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [mul_comm]
  by_cases hu : up n β = 0
  · rw [hu, zero_mul, zero_mul]
  · rw [cntT_eq hk n X β hXc (anti_of_cnt_ne _ (fun _ _ _ => le_rfl) hu)]

end assembly

end Perms
end WilfInvolution

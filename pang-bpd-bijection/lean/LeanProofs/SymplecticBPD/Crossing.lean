import LeanProofs.SymplecticBPD.Perm

/-!
# The crossing-count fact

For a BPD of size `n` and pipes `c ≠ d`, the number of cells where `c` and `d` cross is even exactly when their
relative order is the same at entry (columns) and at exit (rows). This is the "standard fact" used without citation
in `PROOF_P1.md`; here it is proved.

Proof: sweep the cells row by row from the bottom, left to right in each row. The *frontier* after processing row
`i` up to column `j` is the list of edge labels along the staircase cut: top edges of `(i, 1..j)`, the right edge of
`(i, j)`, the bottom edges of `(i, j+1..n)`, and the right boundary edges of rows `i+1..n`. Processing cell
`(i, j+1)` changes two adjacent slots of the frontier, and the non-zero labels keep their order unless the cell is a
cross, which swaps two adjacent pipes.
-/

namespace SymplecticBPD

open List

/-! ## Lists: an adjacent swap -/

/-- `c` comes before `d` in `L`. -/
def Before (L : List ℕ) (c d : ℕ) : Prop := L.idxOf c < L.idxOf d

theorem idxOf_mid {A B : List ℕ} {x y z : ℕ} (hnd : (A ++ x :: y :: B).Nodup)
    (hz : z ∈ A ++ x :: y :: B) :
    ((A ++ x :: y :: B).idxOf z = A.length ∧ z = x) ∨
    ((A ++ x :: y :: B).idxOf z = A.length + 1 ∧ z = y) ∨
    ((A ++ x :: y :: B).idxOf z < A.length ∧ (A ++ y :: x :: B).idxOf z = (A ++ x :: y :: B).idxOf z ∧
      z ≠ x ∧ z ≠ y) ∨
    (A.length + 2 ≤ (A ++ x :: y :: B).idxOf z ∧
      (A ++ y :: x :: B).idxOf z = (A ++ x :: y :: B).idxOf z ∧ z ≠ x ∧ z ≠ y) := by
  rw [nodup_append] at hnd
  obtain ⟨-, hxyB, hdisj⟩ := hnd
  have hxy : x ≠ y := by
    intro h; subst h; simp at hxyB
  by_cases hzA : z ∈ A
  · have hzx : z ≠ x := fun h => hdisj z hzA x (by simp) h
    have hzy : z ≠ y := fun h => hdisj z hzA y (by simp) h
    right; right; left
    refine ⟨?_, ?_, hzx, hzy⟩
    · rw [idxOf_append_of_mem hzA]; exact (idxOf_lt_length_iff.mpr hzA)
    · rw [idxOf_append_of_mem hzA, idxOf_append_of_mem hzA]
  · rw [idxOf_append_of_notMem hzA]
    by_cases hzx : z = x
    · subst hzx; left; simp
    by_cases hzy : z = y
    · subst hzy; right; left; simp [idxOf_cons_ne _ (Ne.symm hzx)]
    right; right; right
    refine ⟨?_, ?_, hzx, hzy⟩
    · rw [idxOf_cons_ne _ (Ne.symm hzx), idxOf_cons_ne _ (Ne.symm hzy)]; omega
    · rw [idxOf_append_of_notMem hzA, idxOf_cons_ne _ (Ne.symm hzx), idxOf_cons_ne _ (Ne.symm hzy),
        idxOf_cons_ne _ (Ne.symm hzy), idxOf_cons_ne _ (Ne.symm hzx)]

theorem idxOf_swap_x {A B : List ℕ} {x y : ℕ} (hnd : (A ++ x :: y :: B).Nodup) :
    (A ++ y :: x :: B).idxOf x = A.length + 1 := by
  rw [nodup_append] at hnd
  obtain ⟨-, hxyB, hdisj⟩ := hnd
  have hxy : x ≠ y := by intro h; subst h; simp at hxyB
  have hxA : x ∉ A := fun h => hdisj x h x (by simp) rfl
  rw [idxOf_append_of_notMem hxA, idxOf_cons_ne _ hxy.symm]; simp

theorem idxOf_swap_y {A B : List ℕ} {x y : ℕ} (hnd : (A ++ x :: y :: B).Nodup) :
    (A ++ y :: x :: B).idxOf y = A.length := by
  rw [nodup_append] at hnd
  obtain ⟨-, -, hdisj⟩ := hnd
  have hyA : y ∉ A := fun h => hdisj y h y (by simp) rfl
  rw [idxOf_append_of_notMem hyA]; simp

/-- Swapping two adjacent entries flips the order of `c, d` exactly when `{c, d}` is the swapped pair. -/
theorem before_swap {A B : List ℕ} {x y c d : ℕ} (hnd : (A ++ x :: y :: B).Nodup) (hcd : c ≠ d)
    (hc : c ∈ A ++ x :: y :: B) (hd : d ∈ A ++ x :: y :: B) :
    (Before (A ++ y :: x :: B) c d ↔ Before (A ++ x :: y :: B) c d) ↔
      ¬ ((c = x ∧ d = y) ∨ (c = y ∧ d = x)) := by
  unfold Before
  have hx := idxOf_swap_x hnd
  have hy := idxOf_swap_y hnd
  rcases idxOf_mid hnd hc with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
  rcases idxOf_mid hnd hd with ⟨h5, rfl⟩ | ⟨h5, rfl⟩ | ⟨h5, h6, h7, h8⟩ | ⟨h5, h6, h7, h8⟩ <;>
  first
    | exact absurd rfl hcd
    | (simp_all; omega)
    | (constructor <;> intro <;> simp_all)

/-! ## Unoccupied edges carry label 0 -/

theorem labH_eq_zero {n : ℕ} (g : Grid) {i j : ℕ} (h : (g i j).rgt = false) : labH n g i j = 0 := by
  cases j with
  | zero => exact labH_zero n g i
  | succ j =>
    rw [labH_succ]
    rcases ht : g i (j + 1) with _ | _ | _ | _ | _ | _ <;> rw [ht] at h <;> simp_all [Tile.rgt]

theorem labV_eq_zero {n : ℕ} (g : Grid) {i j : ℕ} (hi : i < n) (h : (g (i + 1) j).top = false) :
    labV n g i j = 0 := by
  rw [labV_of_lt g j hi]
  rcases ht : g (i + 1) j with _ | _ | _ | _ | _ | _ <;> rw [ht] at h <;> simp_all [Tile.top]

/-! ## The frontier -/

/-- Non-zero entries of a list. -/
def nz (L : List ℕ) : List ℕ := L.filter (fun a => a != 0)

/-- The frontier after processing rows `n, …, i+1` and cells `(i, 1..j)`. -/
def front (n : ℕ) (g : Grid) (i j : ℕ) : List ℕ :=
  (List.range' 1 j).map (fun k => labV n g (i - 1) k) ++ labH n g i j ::
    ((List.range' (j + 1) (n - j)).map (fun k => labV n g i k) ++ (List.range' (i + 1) (n - i)).map (w n g))

theorem front_split (n : ℕ) (g : Grid) (i j : ℕ) (hj : j < n) :
    front n g i j = (List.range' 1 j).map (fun k => labV n g (i - 1) k) ++ labH n g i j :: labV n g i (j + 1) ::
      ((List.range' (j + 2) (n - (j + 1))).map (fun k => labV n g i k) ++ (List.range' (i + 1) (n - i)).map (w n g)) ∧
    front n g i (j + 1) = (List.range' 1 j).map (fun k => labV n g (i - 1) k) ++ labV n g (i - 1) (j + 1) ::
      labH n g i (j + 1) ::
      ((List.range' (j + 2) (n - (j + 1))).map (fun k => labV n g i k) ++ (List.range' (i + 1) (n - i)).map (w n g)) := by
  constructor
  · simp only [front]; rw [show n - j = (n - (j + 1)) + 1 by omega, List.range'_succ]; simp
  · simp only [front]; rw [List.range'_concat]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append,
      show 1 + 1 * j = j + 1 by omega]

/-- Processing one cell: a cross swaps its two pipes; any other tile leaves the non-zero labels unchanged. -/
theorem cell_step {n : ℕ} {g : Grid} (hg : IsBPD n g) {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hj : j < n) :
    (g i (j + 1) = .cross ∧ labV n g (i - 1) (j + 1) = labV n g i (j + 1) ∧ labH n g i (j + 1) = labH n g i j) ∨
    (g i (j + 1) ≠ .cross ∧
      nz [labV n g (i - 1) (j + 1), labH n g i (j + 1)] = nz [labH n g i j, labV n g i (j + 1)]) := by
  have hx : (g i (j + 1)).lft = false → labH n g i j = 0 := by
    intro h
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact labH_zero n g i
    · exact labH_eq_zero g (by rw [hg.hmatch i j hi hin hj0 hj]; exact h)
  have hy : (g i (j + 1)).bot = false → labV n g i (j + 1) = 0 := by
    intro h
    rcases Nat.lt_or_ge i n with hlt | hge
    · exact labV_eq_zero g hlt (by rw [← hg.vmatch i (j + 1) hi hlt (by omega) (by omega)]; exact h)
    · have := hg.botn (j + 1) (by omega) (by omega)
      rw [show i = n by omega] at h; rw [h] at this; exact absurd this (by decide)
  have hx' : labV n g (i - 1) (j + 1) = match g i (j + 1) with
      | .vert | .cross => labV n g i (j + 1)
      | .j => labH n g i j
      | _ => 0 := by
    rw [labV_of_lt g _ (by omega), show i - 1 + 1 = i by omega]; rfl
  have hy' := labH_succ n g i j
  rcases ht : g i (j + 1) with _ | _ | _ | _ | _ | _ <;> rw [ht] at hx' hy' <;>
    simp only at hx' hy' <;> rw [ht] at hx hy <;> simp [Tile.lft, Tile.bot] at hx hy
  · right; refine ⟨by decide, ?_⟩; simp [nz, hx', hy', hx, hy]
  · right; refine ⟨by decide, ?_⟩; simp [nz, List.filter_cons, hx', hy', hx]
  · right; refine ⟨by decide, ?_⟩; simp [nz, List.filter_cons, hx', hy', hy]
  · left; exact ⟨rfl, hx', hy'⟩
  · right; refine ⟨by decide, ?_⟩; simp [nz, List.filter_cons, hx', hy', hx]
  · right; refine ⟨by decide, ?_⟩; simp [nz, List.filter_cons, hx', hy', hy]

theorem nz_append (A B : List ℕ) : nz (A ++ B) = nz A ++ nz B := List.filter_append ..

theorem nz_cons_of_ne {x : ℕ} (L : List ℕ) (hx : x ≠ 0) : nz (x :: L) = x :: nz L := by
  simp [nz, hx]

theorem nz_mid (A B : List ℕ) (x y : ℕ) : nz (A ++ x :: y :: B) = nz A ++ nz [x, y] ++ nz B := by
  rw [show A ++ x :: y :: B = A ++ [x, y] ++ B by simp, nz_append, nz_append]

theorem nz_eq_self {L : List ℕ} (h : ∀ a ∈ L, a ≠ 0) : nz L = L := by
  unfold nz; rw [List.filter_eq_self]; intro a ha; simpa using h a ha

theorem idxOf_range' {n c : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) : (List.range' 1 n).idxOf c = c - 1 := by
  have hlt : c - 1 < (List.range' 1 n).length := by simp; omega
  have := (List.nodup_range' (s := 1) (n := n)).idxOf_getElem (c - 1) hlt
  rwa [List.getElem_range', show 1 + 1 * (c - 1) = c by omega] at this

/-! ## Crossings of a pair of pipes -/

/-- Cell `(i, k)` is a cross of pipes `c` and `d`. -/
def cdc (n : ℕ) (g : Grid) (c d i k : ℕ) : Bool :=
  decide (g i k = .cross) &&
    ((labV n g i k == c && labH n g i (k - 1) == d) || (labV n g i k == d && labH n g i (k - 1) == c))

/-- Crosses of `c` and `d` among cells `(i, 1..j)`. -/
def rowCnt (n : ℕ) (g : Grid) (c d i j : ℕ) : ℕ := (List.range j).countP (fun k => cdc n g c d i (k + 1))

/-- Crosses of `c` and `d` in rows `i+1..n`. -/
def below (n : ℕ) (g : Grid) (c d i : ℕ) : ℕ :=
  ((List.range (n - i)).map (fun m => rowCnt n g c d (n - m) n)).sum

/-- The number of cells where pipes `c` and `d` cross. -/
def crossCount (n : ℕ) (g : Grid) (c d : ℕ) : ℕ := below n g c d 0

theorem rowCnt_succ (n : ℕ) (g : Grid) (c d i j : ℕ) :
    rowCnt n g c d i (j + 1) = rowCnt n g c d i j + if cdc n g c d i (j + 1) then 1 else 0 := by
  unfold rowCnt; rw [List.range_succ, List.countP_append]; simp

theorem below_pred (n : ℕ) (g : Grid) (c d : ℕ) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    below n g c d (i - 1) = below n g c d i + rowCnt n g c d i n := by
  unfold below
  rw [show n - (i - 1) = (n - i) + 1 by omega, List.range_succ, List.map_append, List.sum_append]
  simp [show n - (n - i) = i by omega]

theorem parity_flip {B B' Q : Prop} {S : ℕ} (h : (B ↔ Q) ↔ S % 2 = 0) (hB : B' ↔ ¬ B) :
    (B' ↔ Q) ↔ (S + 1) % 2 = 0 := by
  by_cases hb : B <;> by_cases hq : Q <;> simp_all <;> omega

/-- The invariant of the sweep at `(i, j)`. -/
def Inv (n : ℕ) (g : Grid) (c d i j : ℕ) : Prop :=
  (nz (front n g i j)).Perm (List.range' 1 n) ∧
  ((Before (nz (front n g i j)) c d ↔ c < d) ↔ (below n g c d i + rowCnt n g c d i j) % 2 = 0)

theorem inv_step {n : ℕ} {g : Grid} (hg : IsBPD n g) {c d : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) (hd : 1 ≤ d)
    (hdn : d ≤ n) (hcd : c ≠ d) {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hj : j < n) (h : Inv n g c d i j) :
    Inv n g c d i (j + 1) := by
  obtain ⟨hP, hB⟩ := h
  obtain ⟨h1, h2⟩ := front_split n g i j hj
  set A := (List.range' 1 j).map (fun k => labV n g (i - 1) k)
  set B := (List.range' (j + 2) (n - (j + 1))).map (fun k => labV n g i k) ++
    (List.range' (i + 1) (n - i)).map (w n g)
  rw [h1, nz_mid] at hP hB
  unfold Inv
  rw [h2, nz_mid, rowCnt_succ]
  rcases cell_step hg hi hin hj with ⟨ht, hx', hy'⟩ | ⟨ht, heq⟩
  · -- a cross: both labels are pipes, and they swap
    have hj1 : 1 ≤ j := by
      by_contra hj0
      have := hg.left1 i hi hin
      obtain rfl : j = 0 := by omega
      rw [ht] at this; exact absurd this (by decide)
    have hyr := labV_range hg hi hin (by omega) (by omega) (show (g i (j + 1)).bot = true by rw [ht]; rfl)
    have hxr := labH_range hg hi hin hj1 (by omega)
      (show (g i j).rgt = true by rw [hg.hmatch i j hi hin hj1 hj, ht]; rfl)
    set x := labH n g i j
    set y := labV n g i (j + 1)
    rw [hx', hy']
    have hnx : nz [x, y] = [x, y] := nz_eq_self (by intro a ha; simp at ha; omega)
    have hny : nz [y, x] = [y, x] := nz_eq_self (by intro a ha; simp at ha; omega)
    rw [hnx] at hP hB; rw [hny]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hP hB ⊢
    have hnd : (nz A ++ x :: y :: nz B).Nodup := hP.nodup_iff.mpr List.nodup_range'
    have hcm : c ∈ nz A ++ x :: y :: nz B := hP.mem_iff.mpr (by simp; omega)
    have hdm : d ∈ nz A ++ x :: y :: nz B := hP.mem_iff.mpr (by simp; omega)
    refine ⟨((List.Perm.swap x y (nz B)).append_left (nz A)).trans hP, ?_⟩
    have hsw := before_swap hnd hcd hcm hdm
    have hcdc : cdc n g c d i (j + 1) = ((c = x ∧ d = y) ∨ (c = y ∧ d = x) : Bool) := by
      simp only [cdc, ht, decide_true, Bool.true_and, show j + 1 - 1 = j by omega]
      by_cases h1 : c = x <;> by_cases h2 : d = y <;> by_cases h3 : c = y <;> by_cases h4 : d = x <;>
        simp_all <;> omega
    by_cases hpair : (c = x ∧ d = y) ∨ (c = y ∧ d = x)
    · have hflip : Before (nz A ++ y :: x :: nz B) c d ↔ ¬ Before (nz A ++ x :: y :: nz B) c d := by
        by_cases hb : Before (nz A ++ x :: y :: nz B) c d <;> simp_all
      have : cdc n g c d i (j + 1) = true := by rw [hcdc]; simpa using hpair
      rw [this]; simp only [↓reduceIte]; rw [← Nat.add_assoc]
      exact parity_flip hB hflip
    · have hkeep : Before (nz A ++ y :: x :: nz B) c d ↔ Before (nz A ++ x :: y :: nz B) c d :=
        hsw.mpr hpair
      have : cdc n g c d i (j + 1) = false := by rw [hcdc]; simpa using hpair
      rw [this]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [hkeep]
      exact hB
  · -- not a cross: the non-zero labels are unchanged
    have hcdc : cdc n g c d i (j + 1) = false := by simp [cdc, ht]
    rw [heq, hcdc]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ⟨hP, hB⟩

theorem front_row {n : ℕ} (g : Grid) {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    front n g (i - 1) 0 = 0 :: front n g i n := by
  simp only [front]
  rw [show n - (i - 1) = (n - i) + 1 by omega, show i - 1 + 1 = i by omega, List.range'_succ, labH_zero]
  simp [w]

theorem inv_row {n : ℕ} {g : Grid} (hg : IsBPD n g) {c d : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) (hd : 1 ≤ d)
    (hdn : d ≤ n) (hcd : c ≠ d) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (h : Inv n g c d i 0) :
    ∀ j, j ≤ n → Inv n g c d i j := by
  intro j
  induction j with
  | zero => intro; exact h
  | succ j ih => intro hj; exact inv_step hg hc hcn hd hdn hcd hi hin (by omega) (ih (by omega))

theorem inv_base {n : ℕ} {g : Grid} {c d : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) (hd : 1 ≤ d)
    (hdn : d ≤ n) : Inv n g c d n 0 := by
  have hf : front n g n 0 = 0 :: List.range' 1 n := by
    simp only [front, List.range'_zero, List.map_nil, List.nil_append, labH_zero, Nat.sub_zero, Nat.sub_self,
      List.append_nil, zero_add]
    congr 1
    conv_rhs => rw [← List.map_id (List.range' 1 n)]
    exact List.map_congr_left (fun k _ => labV_of_le g k le_rfl)
  have hnz : nz (front n g n 0) = List.range' 1 n := by
    rw [hf, nz, List.filter_cons]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact nz_eq_self (by intro a ha; simp at ha; omega)
  refine ⟨by rw [hnz], ?_⟩
  rw [hnz]
  simp [Before, idxOf_range' hc hcn, idxOf_range' hd hdn, below, rowCnt]
  omega

theorem inv_all {n : ℕ} {g : Grid} (hg : IsBPD n g) {c d : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) (hd : 1 ≤ d)
    (hdn : d ≤ n) (hcd : c ≠ d) : ∀ k i, i = n - k → 1 ≤ i → Inv n g c d i 0 := by
  intro k
  induction k with
  | zero => intro i hik hi; rw [hik, Nat.sub_zero]; exact inv_base hc hcn hd hdn
  | succ k ih =>
    intro i hik hi
    have hprev := ih (i + 1) (by omega) (by omega)
    have hrow := inv_row hg hc hcn hd hdn hcd (by omega) (by omega) hprev n le_rfl
    obtain ⟨hP, hB⟩ := hrow
    have hfr := front_row (n := n) g (i := i + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hfr
    have hnz : nz (front n g i 0) = nz (front n g (i + 1) n) := by
      rw [hfr, nz, List.filter_cons]; simp [nz]
    refine ⟨by rw [hnz]; exact hP, ?_⟩
    rw [hnz, show rowCnt n g c d i 0 = 0 by simp [rowCnt], Nat.add_zero,
      show i = i + 1 - 1 by omega, below_pred n g c d (by omega) (by omega), Nat.add_sub_cancel]
    exact hB

/-- **Crossing parity.** Pipes `c ≠ d` cross an even number of times exactly when their exit rows are in the same
order as their entry columns. -/
theorem crossParity {n : ℕ} {g : Grid} (hg : IsBPD n g) {c d : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) (hd : 1 ≤ d)
    (hdn : d ≤ n) (hcd : c ≠ d) :
    (π n g c < π n g d ↔ c < d) ↔ crossCount n g c d % 2 = 0 := by
  have hn : 1 ≤ n := by omega
  obtain ⟨hP, hB⟩ := inv_row hg hc hcn hd hdn hcd le_rfl hn (inv_all hg hc hcn hd hdn hcd (n - 1) 1
    (by omega) le_rfl) n le_rfl
  -- the final frontier lists the pipes by exit row
  have hf : nz (front n g 1 n) = (List.range' 1 n).map (w n g) := by
    simp only [front, Nat.sub_self, List.range'_zero, List.map_nil, List.nil_append]
    rw [nz_append, nz_eq_self (L := labH n g 1 n :: _)]
    · rw [show nz ((List.range' 1 n).map (fun k => labV n g (1 - 1) k)) = [] by
        unfold nz; rw [List.filter_eq_nil_iff]; intro a ha
        simp only [List.mem_map, List.mem_range'] at ha
        obtain ⟨k, hk, rfl⟩ := ha
        rw [labV_eq_zero g (by omega) (by simpa using hg.top1 k (by omega) (by omega))]; simp]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [List.range'_succ]; simp [w]
    · intro a ha
      simp only [List.mem_cons, List.mem_map, List.mem_range'] at ha
      rcases ha with rfl | ⟨k, hk, rfl⟩
      · exact (Nat.one_le_iff_ne_zero.mp (w_range hg le_rfl hn).1)
      · exact (Nat.one_le_iff_ne_zero.mp (w_range hg (by omega) (by omega)).1)
  rw [hf] at hP hB
  have hnd : ((List.range' 1 n).map (w n g)).Nodup := hP.nodup_iff.mpr List.nodup_range'
  have hidx : ∀ e, 1 ≤ e → e ≤ n → ((List.range' 1 n).map (w n g)).idxOf e = π n g e - 1 := by
    intro e he hen
    have hpr := pi_range hg he hen
    have hlt : π n g e - 1 < ((List.range' 1 n).map (w n g)).length := by simp; omega
    have := hnd.idxOf_getElem (π n g e - 1) hlt
    rwa [List.getElem_map, List.getElem_range', show 1 + 1 * (π n g e - 1) = π n g e by omega,
      w_pi hg he hen] at this
  have hb : Before ((List.range' 1 n).map (w n g)) c d ↔ π n g c < π n g d := by
    have := pi_range hg hc hcn; have := pi_range hg hd hdn
    simp only [Before, hidx c hc hcn, hidx d hd hdn]; omega
  rw [hb] at hB
  unfold crossCount
  rw [show (0 : ℕ) = 1 - 1 from rfl, below_pred n g c d le_rfl hn]
  exact hB

end SymplecticBPD

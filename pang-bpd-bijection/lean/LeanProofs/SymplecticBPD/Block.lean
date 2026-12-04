import LeanProofs.SymplecticBPD.Step

/-!
# Lemma S: the rows above the first off-diagonal blank

`PROOF_P2_P3.md`, Lemma S. In a reduced symmetric BPD of a fixed-point-free involution, the rows before the first
row with an off-diagonal blank are the rows of the block grid `blk`:

* odd row `2k-1`: `|` left of column `2k-1`, a blank at `(2k-1, 2k-1)`, `r` at `(2k-1, 2k)`, then `-`;
* even row `2k`: `|` left of column `2k-1`, `r` at `(2k, 2k-1)`, `+` at `(2k, 2k)`, then `-`.

The proof goes row by row: left of the block by symmetry, then the tiles are forced by their top and left inputs
(Lemma B on the diagonal). An even row is forced even when it has an off-diagonal blank, so the first row with one
is odd (`Start.odd`). A grid with no off-diagonal blank is the block grid (`all_block`), whose involution is
`1FPF = 2143…` (`w_block`).
-/

namespace SymplecticBPD

/-- The block grid. -/
def blk (i j : ℕ) : Tile :=
  if j + 1 < 2 * ((i + 1) / 2) then .vert
  else if 2 * ((i + 1) / 2) < j then .horiz
  else if i % 2 = 1 then (if j = i then .blank else .r)
  else (if j = i then .cross else .r)

/-- The fixed-point-free involution `2143…`. -/
def fpf1 (c : ℕ) : ℕ := if c % 2 = 1 then c + 1 else c - 1

theorem Tile.eq_of_noTop_noLft {t : Tile} (h1 : t.top = false) (h2 : t.lft = false) : t = .blank ∨ t = .r := by
  cases t <;> simp_all [Tile.top, Tile.lft]

theorem Tile.eq_horiz {t : Tile} (h1 : t.top = false) (h2 : t.lft = true) : t = .horiz := by
  cases t <;> simp_all [Tile.top, Tile.lft]

section
variable {n : ℕ} {g : Grid}

/-- A row with no top inputs right of column `a`, and a right output at `a`, is `-` from `a + 1` on. -/
theorem horiz_run (hg : IsBPD n g) {i a : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (ha : 1 ≤ a) (hr : (g i a).rgt = true)
    (htop : ∀ j, a < j → j ≤ n → (g i j).top = false) : ∀ j, a < j → j ≤ n → g i j = .horiz := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro hj hjn
    have hl : (g i (j + 1)).lft = true := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with heq | hlt
      · rw [← hg.hmatch i j hi hin (by omega) (by omega), ← heq]; exact hr
      · rw [← hg.hmatch i j hi hin (by omega) (by omega), ih hlt (by omega)]; rfl
    exact Tile.eq_horiz (htop _ hj hjn) hl

/-- One row of Lemma S: given the earlier rows, row `i` is a block row (for odd `i`, provided it has no
off-diagonal blank). -/
theorem row_block (fb : FBPD n g) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    (hprev : ∀ i' j, 1 ≤ i' → i' < i → 1 ≤ j → j ≤ n → g i' j = blk i' j)
    (hodd : i % 2 = 1 → ¬ RowBlank n g i) : ∀ j, 1 ≤ j → j ≤ n → g i j = blk i j := by
  have hg := fb.hg
  -- left of the block: by symmetry
  have hleft : ∀ j, 1 ≤ j → j + 1 < 2 * ((i + 1) / 2) → g i j = .vert := by
    intro j hj hjb
    rw [fb.hsym.val, hprev j i hj (by omega) hi hin]
    have : ¬ i + 1 < 2 * ((j + 1) / 2) := by omega
    have : 2 * ((j + 1) / 2) < i := by omega
    unfold blk; split_ifs; rfl
  -- the top inputs of row `i` right of its block are absent
  have hblk_left : ∀ j, j + 1 < 2 * ((i + 1) / 2) → blk i j = .vert := fun j h => by simp [blk, h]
  rcases Nat.mod_two_eq_zero_or_one i with he | ho
  · -- even row
    have hi2 : 2 ≤ i := by omega
    have hb1 : g i (i - 1) = .r := by
      rw [fb.hsym.val, hprev (i - 1) i (by omega) (by omega) hi hin]
      have h1 : ¬ i + 1 < 2 * ((i - 1 + 1) / 2) := by omega
      have h2 : ¬ 2 * ((i - 1 + 1) / 2) < i := by omega
      have h3 : (i - 1) % 2 = 1 := by omega
      have h4 : ¬ i = i - 1 := by omega
      simp [blk, h1, h2, h3, h4]; rfl
    have hd : g i i = .cross := by
      have hl : (g i i).lft = true := by
        have hm := hg.hmatch i (i - 1) hi hin (by omega) (by omega)
        rw [show i - 1 + 1 = i by omega, hb1] at hm; rw [← hm]; rfl
      rcases lemmaB hg fb.hsym fb.hf hi hin with h | ⟨h, _⟩
      · rw [h] at hl; cases hl
      · exact h
    have hright : ∀ j, i < j → j ≤ n → g i j = .horiz := by
      refine horiz_run hg hi hin hi (by rw [hd]; rfl) (fun j hj hjn => ?_)
      have hm := hg.vmatch (i - 1) j (by omega) (by omega) (by omega) hjn
      rw [show i - 1 + 1 = i by omega, hprev (i - 1) j (by omega) (by omega) (by omega) hjn] at hm
      rw [← hm]
      have : 2 * ((i - 1 + 1) / 2) < j := by omega
      have : ¬ j + 1 < 2 * ((i - 1 + 1) / 2) := by omega
      unfold blk; split_ifs; rfl
    intro j hj hjn
    by_cases h1 : j + 1 < 2 * ((i + 1) / 2)
    · rw [hleft j hj h1, hblk_left j h1]
    rcases Nat.lt_trichotomy j i with h | rfl | h
    · obtain rfl : j = i - 1 := by omega
      rw [hb1]
      have h2 : ¬ 2 * ((i + 1) / 2) < i - 1 := by omega
      have h3 : i - 1 ≠ i := by omega
      simp [blk, h1, h2, he, h3]
    · rw [hd]
      have h2 : ¬ 2 * ((j + 1) / 2) < j := by omega
      simp [blk, h1, h2, he]
    · rw [hright j h hjn]
      have h2 : 2 * ((i + 1) / 2) < j := by omega
      simp [blk, h1, h2]
  · -- odd row
    have hnb := hodd ho
    have htop : ∀ j, i ≤ j → j ≤ n → (g i j).top = false := by
      intro j hj hjn
      rcases Nat.eq_or_lt_of_le hi with h | h
      · subst h; exact hg.top1 j (by omega) hjn
      · have hm := hg.vmatch (i - 1) j (by omega) (by omega) (by omega) hjn
        rw [show i - 1 + 1 = i by omega, hprev (i - 1) j (by omega) (by omega) (by omega) hjn] at hm
        rw [← hm]
        have : 2 * ((i - 1 + 1) / 2) < j := by omega
        have : ¬ j + 1 < 2 * ((i - 1 + 1) / 2) := by omega
        unfold blk; split_ifs; rfl
    have hlft : (g i i).lft = false := by
      rcases Nat.eq_or_lt_of_le hi with h | h
      · subst h; exact hg.left1 1 le_rfl hin
      · have hm := hg.hmatch i (i - 1) hi hin (by omega) (by omega)
        rw [show i - 1 + 1 = i by omega, hleft (i - 1) (by omega) (by omega)] at hm
        rw [← hm]; rfl
    have hd : g i i = .blank := by
      rcases lemmaB hg fb.hsym fb.hf hi hin with h | ⟨h, _⟩
      · exact h
      · have := htop i le_rfl hin; rw [h] at this; cases this
    have hin' : i < n := by
      by_contra hc
      obtain rfl : i = n := by omega
      have := hg.botn i hi hin; rw [hd] at this; cases this
    have hr : g i (i + 1) = .r := by
      have hl : (g i (i + 1)).lft = false := by rw [← hg.hmatch i i hi hin hi hin', hd]; rfl
      rcases Tile.eq_of_noTop_noLft (htop (i + 1) (by omega) hin') hl with h | h
      · exact (hnb ⟨i + 1, by omega, hin', by omega, h⟩).elim
      · exact h
    have hright : ∀ j, i + 1 < j → j ≤ n → g i j = .horiz :=
      horiz_run hg hi hin (by omega) (by rw [hr]; rfl) (fun j hj hjn => htop j (by omega) hjn)
    intro j hj hjn
    by_cases h1 : j + 1 < 2 * ((i + 1) / 2)
    · rw [hleft j hj h1, hblk_left j h1]
    rcases Nat.lt_trichotomy j (i + 1) with h | rfl | h
    · obtain rfl : j = i := by omega
      rw [hd]
      have h2 : ¬ 2 * ((j + 1) / 2) < j := by omega
      simp [blk, h1, h2, ho]
    · rw [hr]
      have h2 : ¬ 2 * ((i + 1) / 2) < i + 1 := by omega
      simp [blk, h1, h2, ho]
    · rw [hright j h hjn]
      have h2 : 2 * ((i + 1) / 2) < j := by omega
      simp [blk, h1, h2]

/-- **Lemma S.** If the odd rows up to `m` have no off-diagonal blank, rows `1..m` are block rows. -/
theorem block_upto (fb : FBPD n g) {m : ℕ} (hm : m ≤ n)
    (hodd : ∀ i, 1 ≤ i → i ≤ m → i % 2 = 1 → ¬ RowBlank n g i) :
    ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → g i j = blk i j := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro j hi him hj hjn
  exact row_block fb hi (by omega) (fun i' j' h1 h2 h3 h4 => ih i' h2 j' h1 (by omega) h3 h4)
    (fun ho => hodd i hi him ho) j hj hjn

/-- The first row with an off-diagonal blank is odd. -/
theorem Start.odd (fb : FBPD n g) {x0 y0 : ℕ} (h : Start n g x0 y0) : x0 % 2 = 1 := by
  by_contra he
  have he : x0 % 2 = 0 := by omega
  have hb := block_upto fb (m := x0 - 1) (by have := h.hx0n; omega)
    (fun i h1 h2 _ => h.first i h1 (by omega))
  have := row_block fb h.hx0 h.hx0n (fun i' j h1 h2 h3 h4 => hb i' j h1 (by omega) h3 h4)
    (fun ho => by omega) y0 h.hy0 h.hy0n
  rw [h.blank] at this
  unfold blk at this
  split_ifs at this

/-- A grid with no off-diagonal blank is the block grid. -/
theorem all_block (fb : FBPD n g) (hno : ∀ i, 1 ≤ i → i ≤ n → ¬ RowBlank n g i) :
    ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → g i j = blk i j :=
  block_upto fb le_rfl (fun i h1 h2 _ => hno i h1 h2)

/-- The block grid's involution is `1FPF`. -/
theorem w_block (fb : FBPD n g) (hno : ∀ i, 1 ≤ i → i ≤ n → ¬ RowBlank n g i) :
    ∀ c, 1 ≤ c → c ≤ n → w n g c = fpf1 c := by
  have hb := all_block fb hno
  have hg := fb.hg
  -- a column that is `|` below row `a` in the block grid carries its own pipe
  have hcol : ∀ k a, 1 ≤ k → k ≤ n → a ≤ n → (∀ z, a < z → z ≤ n → k + 1 < 2 * ((z + 1) / 2)) →
      labV n g a k = k := by
    intro k a hk hkn han hz
    refine labV_straight hkn han (fun z h1 h2 => Or.inl ?_)
    rw [hb z k (by omega) h2 hk hkn]
    simp [blk, hz z h1 h2]
  have hodd : ∀ c, 1 ≤ c → c ≤ n → c % 2 = 1 → w n g c = c + 1 := by
    intro c hc hcn ho
    have hcn' : c + 1 ≤ n := by
      by_contra h
      obtain rfl : c = n := by omega
      have := hg.botn c hc hcn
      rw [hb c c hc hcn hc hcn] at this
      have h2 : ¬ 2 * ((c + 1) / 2) < c := by omega
      have h1 : ¬ c + 1 < 2 * ((c + 1) / 2) := by omega
      simp [blk, h1, h2, ho, Tile.bot] at this
    have hd : g (c + 1) (c + 1) = .cross := by
      rw [hb (c + 1) (c + 1) (by omega) hcn' (by omega) hcn']
      have h1 : ¬ c + 1 + 1 < 2 * ((c + 1 + 1) / 2) := by omega
      have h2 : ¬ 2 * ((c + 1 + 1) / 2) < c + 1 := by omega
      have h3 : ¬ (c + 1) % 2 = 1 := by omega
      simp [blk, h1, h2, h3]
    have hr : g (c + 1) c = .r := by
      rw [hb (c + 1) c (by omega) hcn' hc hcn]
      have h1 : ¬ c + 1 < 2 * ((c + 1 + 1) / 2) := by omega
      have h2 : ¬ 2 * ((c + 1 + 1) / 2) < c := by omega
      have h3 : ¬ (c + 1) % 2 = 1 := by omega
      simp [blk, h1, h2, h3]
    rcases lemmaB hg fb.hsym fb.hf (i := c + 1) (by omega) hcn' with h | ⟨_, hw⟩
    · rw [hd] at h; cases h
    rw [labH_horiz g (by omega) (Or.inr hd), Nat.add_sub_cancel, labH_r g hc hr,
      hcol c (c + 1) hc hcn hcn' (fun z h1 _ => by omega),
      hcol (c + 1) (c + 1) (by omega) hcn' hcn' (fun z h1 _ => by omega)] at hw
    exact hw
  intro c hc hcn
  rcases Nat.mod_two_eq_zero_or_one c with he | ho
  · have hc2 : 2 ≤ c := by omega
    have h1 := hodd (c - 1) (by omega) (by omega) (by omega)
    rw [show c - 1 + 1 = c by omega] at h1
    have h2 := fb.hsym.w_w hg (i := c - 1) (by omega) (by omega)
    rw [h1] at h2
    rw [h2]; simp [fpf1, he]
  · rw [hodd c hc hcn ho]; simp [fpf1, ho]

end

end SymplecticBPD

import LeanProofs.SymplecticBPD.ColMovePerm

/-!
# Where the column move stops

`PROOF_P1.md`, Lemma A: for a reduced BPD with a blank at `(x, y)`, `(x, y+1)` not blank and `y < n`, walk down
column `y+1` from row `x`. Either the walk meets a `j` at row `x1` (case i), and reducedness forces `(x1, y)` to be
`-` or `r`; or it reaches the bottom, so the pipe in column `y+1` is pipe `y+1`, and `x1` is the row where pipe `y`
leaves column `y` at its `r` (case ii). Either way `MoveSetup n g x y x1` holds.
-/

open Finset

namespace SymplecticBPD

section
variable {n : ℕ} {g : Grid}

/-- Walking up column `k` from a tile with a bottom input, below a tile with none, ends at an `r`. -/
theorem walk_up (hg : IsBPD n g) {k lo : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hlo1 : 1 ≤ lo) (hlo : (g lo k).bot = false) :
    ∀ h, lo < h → h ≤ n → (g h k).bot = true →
      ∃ w, lo < w ∧ w ≤ h ∧ g w k = .r ∧ ∀ z, w < z → z ≤ h → g z k = .vert ∨ g z k = .cross := by
  intro h
  induction h with
  | zero => intro h; omega
  | succ h ih =>
    intro hlt hn hb
    by_cases hr : g (h + 1) k = .r
    · exact ⟨h + 1, hlt, le_rfl, hr, fun z h1 h2 => by omega⟩
    have hvc : g (h + 1) k = .vert ∨ g (h + 1) k = .cross := by
      rcases ht : g (h + 1) k <;> rw [ht] at hb hr <;> simp_all [Tile.bot]
    have htop : (g (h + 1) k).top = true := by rcases hvc with h' | h' <;> rw [h'] <;> rfl
    have hlo' : lo < h := by
      by_contra hc
      obtain rfl : lo = h := by omega
      have := hg.vmatch lo k (by omega) (by omega) hk hkn
      rw [hlo, htop] at this; exact absurd this (by decide)
    have hbh : (g h k).bot = true := by rw [hg.vmatch h k (by omega) (by omega) hk hkn]; exact htop
    obtain ⟨w, h1, h2, h3, h4⟩ := ih hlo' (by omega) hbh
    refine ⟨w, h1, by omega, h3, fun z hz1 hz2 => ?_⟩
    rcases Nat.lt_or_ge h z with hz | hz
    · obtain rfl : z = h + 1 := by omega
      exact hvc
    · exact h4 z hz1 hz

/-- Walking down column `k` from a tile with a bottom input: a `j` is met, or the column is straight to the bottom. -/
theorem walk_down (hg : IsBPD n g) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∀ m a, n - a = m → 1 ≤ a → a ≤ n → (g a k).bot = true →
      (∃ x1, a < x1 ∧ x1 ≤ n ∧ g x1 k = .j ∧ ∀ z, a < z → z < x1 → g z k = .vert ∨ g z k = .cross) ∨
      (∀ z, a < z → z ≤ n → g z k = .vert ∨ g z k = .cross) := by
  intro m
  induction m with
  | zero => intro a ha _ _ _; exact Or.inr (fun z h1 h2 => by omega)
  | succ m ih =>
    intro a ha ha1 han hb
    have htop : (g (a + 1) k).top = true := by rw [← hg.vmatch a k ha1 (by omega) hk hkn]; exact hb
    by_cases hj : g (a + 1) k = .j
    · exact Or.inl ⟨a + 1, by omega, by omega, hj, fun z h1 h2 => by omega⟩
    have hvc : g (a + 1) k = .vert ∨ g (a + 1) k = .cross := by
      rcases ht : g (a + 1) k <;> rw [ht] at htop hj <;> simp_all [Tile.top]
    have hb' : (g (a + 1) k).bot = true := by rcases hvc with h' | h' <;> rw [h'] <;> rfl
    rcases ih (a + 1) (by omega) (by omega) (by omega) hb' with ⟨x1, h1, h2, h3, h4⟩ | h
    · refine Or.inl ⟨x1, by omega, h2, h3, fun z hz1 hz2 => ?_⟩
      rcases Nat.lt_or_ge (a + 1) z with hz | hz
      · exact h4 z hz hz2
      · obtain rfl : z = a + 1 := by omega
        exact hvc
    · refine Or.inr (fun z hz1 hz2 => ?_)
      rcases Nat.lt_or_ge (a + 1) z with hz | hz
      · exact h z hz hz2
      · obtain rfl : z = a + 1 := by omega
        exact hvc

/-- A pipe keeps its label along a vertical run. -/
theorem labV_run {k a : ℕ} (hkn : k ≤ n) : ∀ b, a ≤ b → b ≤ n → (∀ z, a < z → z ≤ b → g z k = .vert ∨ g z k = .cross) →
    labV n g a k = labV n g b k := by
  intro b
  induction b with
  | zero => intro h _ _; obtain rfl : a = 0 := by omega
            rfl
  | succ b ih =>
    intro hab hbn hrun
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · rfl
    rw [ih (by omega) (by omega) (fun z h1 h2 => hrun z h1 (by omega))]
    have hT := (lab_sol n g).top (b + 1) k (by omega) hbn (by omega)
    rw [Nat.add_sub_cancel] at hT
    rw [hT]
    rcases hrun (b + 1) (by omega) le_rfl with h | h <;> rw [h] <;> rfl

theorem cdc_comm (c d i k : ℕ) : cdc n g c d i k = cdc n g d c i k := by
  unfold cdc; cases decide (g i k = .cross) <;> simp [Bool.or_comm]

theorem crossCount_comm (c d : ℕ) : crossCount n g c d = crossCount n g d c := by
  rw [crossCount_eq_sum, crossCount_eq_sum]; simp only [cdc_comm c d]

/-- Two different cells where `c` and `d` cross give at least two crossings. -/
theorem crossCount_two {c d i k i' k' : ℕ} (hi : i ∈ Icc 1 n) (hk : k ∈ Icc 1 n) (hi' : i' ∈ Icc 1 n)
    (hk' : k' ∈ Icc 1 n) (hne : k ≠ k') (h1 : cdc n g c d i k = true) (h2 : cdc n g c d i' k' = true) :
    2 ≤ crossCount n g c d := by
  rw [crossCount_eq_sum, ← sum_product' (f := fun i k => if cdc n g c d i k then 1 else 0)]
  have hsub : ({(i, k), (i', k')} : Finset (ℕ × ℕ)) ⊆ Icc 1 n ×ˢ Icc 1 n := by
    intro p hp; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp_all
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  rw [sum_pair (by simp [hne])]
  simp [h1, h2]

/-- **Lemma A, setup.** In a reduced BPD, a blank `(x, y)` with a non-blank right neighbour and `y < n` admits a
column move; in case (ii) both columns run straight to the bottom below `x1` (so the pipes there are `y` and
`y+1`, see `GoodSetup.labels`). -/
theorem exists_moveSetup (hg : IsBPD n g) (hred : Reduced n g) {x y : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n) (hy : 1 ≤ y)
    (hyn : y < n) (hb : g x y = .blank) (hnb : g x (y + 1) ≠ .blank) :
    ∃ x1, MoveSetup n g x y x1 ∧ (g x1 (y + 1) = .cross → ∀ z, x1 < z → z ≤ n →
      (g z y = .vert ∨ g z y = .cross) ∧ (g z (y + 1) = .vert ∨ g z (y + 1) = .cross)) := by
  have hl : (g x (y + 1)).lft = false := by rw [← hg.hmatch x y hx hxn hy hyn, hb]; rfl
  have htop : g x (y + 1) = .vert ∨ g x (y + 1) = .r := by
    rcases ht : g x (y + 1) <;> rw [ht] at hl hnb <;> simp_all [Tile.lft]
  have hbot : (g x (y + 1)).bot = true := by rcases htop with h | h <;> rw [h] <;> rfl
  have hxlt : x < n := by
    by_contra hc
    obtain rfl : x = n := by omega
    have := hg.botn y hy (by omega); rw [hb] at this; exact absurd this (by decide)
  have hbx : (g x y).bot = false := by rw [hb]; rfl
  rcases walk_down hg (k := y + 1) (by omega) (by omega) (n - x) x rfl hx hxn hbot with
    ⟨x1, h1, h2, h3, h4⟩ | hall
  · -- case (i)
    refine ⟨x1, ⟨hx, h1, h2, hy, hyn, hb, htop, h4, Or.inl ⟨h3, ?_⟩⟩, fun h => by rw [h3] at h; cases h⟩
    have hrg : (g x1 y).rgt = true := by rw [hg.hmatch x1 y (by omega) h2 hy hyn, h3]; rfl
    rcases ht : g x1 y with _ | _ | _ | _ | _ | _ <;> rw [ht] at hrg <;> simp [Tile.rgt] at hrg
    · exact Or.inl rfl
    · -- a cross at (x1, y): its vertical pipe crosses p twice
      exfalso
      have hb1 : (g (x1 - 1) y).bot = true := by
        rw [hg.vmatch (x1 - 1) y (by omega) (by omega) hy (by omega), show x1 - 1 + 1 = x1 by omega, ht]; rfl
      have hx1x : x < x1 - 1 := by
        by_contra hc
        obtain h' : x1 - 1 = x := by omega
        rw [h', hbx] at hb1; exact absurd hb1 (by decide)
      obtain ⟨w, hw1, hw2, hw3, hw4⟩ := walk_up hg hy (by omega) hx hbx (x1 - 1) hx1x (by omega) hb1
      have hL := lab_sol n g
      -- labels
      set P := labH n g x1 (y - 1) with hP
      set v := labV n g x1 y with hv
      have hcol : labV n g (x1 - 1) y = v := by
        have := hL.top x1 y (by omega) h2 (by omega); rw [this, ht]; rfl
      have hvw : labV n g w y = v := by rw [labV_run (k := y) (by omega) (x1 - 1) hw2 (by omega) hw4, hcol]
      have hHw : labH n g w y = v := by
        have := hL.rgt w y (by omega) hy (by omega); rw [this, hw3]; exact hvw
      have hPcol : labV n g (x1 - 1) (y + 1) = P := by
        have := hL.top x1 (y + 1) (by omega) h2 (by omega)
        rw [this, h3, Nat.add_sub_cancel]; simp only [topOut]
        have := hL.rgt x1 y (by omega) hy (by omega); rw [this, ht]; rfl
      have hPw : labV n g w (y + 1) = P := by
        rw [labV_run (k := y + 1) (by omega) (x1 - 1) hw2 (by omega) (fun z hz1 hz2 => h4 z (by omega) (by omega)), hPcol]
      have hcw : g w (y + 1) = .cross := by
        have hlw : (g w (y + 1)).lft = true := by rw [← hg.hmatch w y (by omega) (by omega) hy hyn, hw3]; rfl
        rcases h4 w (by omega) (by omega) with h | h <;> rw [h] at hlw ⊢
        · exact absurd hlw (by decide)
      have c1 : cdc n g P v w (y + 1) = true := by
        simp [cdc, hcw, hPw, hHw]
      have c2 : cdc n g P v x1 y = true := by
        simp [cdc, ht, ← hv, ← hP]
      have two := crossCount_two (g := g) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        (show y + 1 ≠ y by omega) c1 c2
      have hne := cross_labels_ne hg (by omega) h2 hy (by omega) ht
      have hPr := labH_range hg (i := x1) (j := y - 1)
      have hvr := labV_range hg (i := x1) (j := y) (by omega) h2 hy (by omega) (by rw [ht]; rfl)
      -- P is a real pipe: y ≥ 2 because column 1 has no left input
      have hy2 : 2 ≤ y := by
        by_contra hc
        obtain rfl : y = 1 := by omega
        have := hg.left1 x1 (by omega) h2; rw [ht] at this; exact absurd this (by decide)
      have hPr' := hPr (by omega) h2 (by omega) (by omega)
        (by rw [hg.hmatch x1 (y - 1) (by omega) h2 (by omega) (by omega), show y - 1 + 1 = y by omega, ht]; rfl)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := hred P v (by omega) hlt (by omega); omega
      · have := hred v P (by omega) hlt (by omega); rw [crossCount_comm] at this; omega
    · exact Or.inr rfl
  · -- case (ii): pipe y+1 runs straight up column y+1; pipe y leaves column y at its `r`
    have hbn : (g n y).bot = true := hg.botn y hy (by omega)
    obtain ⟨w, hw1, hw2, hw3, hw4⟩ := walk_up hg hy (by omega) hx hbx n hxlt le_rfl hbn
    have hcw : g w (y + 1) = .cross := by
      have hlw : (g w (y + 1)).lft = true := by rw [← hg.hmatch w y (by omega) hw2 hy hyn, hw3]; rfl
      rcases hall w hw1 hw2 with h | h <;> rw [h] at hlw ⊢
      · exact absurd hlw (by decide)
    exact ⟨w, ⟨hx, hw1, hw2, hy, hyn, hb, htop, fun z h1 h2 => hall z h1 (by omega), Or.inr ⟨hcw, hw3⟩⟩,
      fun _ z h1 h2 => ⟨hw4 z h1 h2, hall z (by omega) h2⟩⟩

end

end SymplecticBPD

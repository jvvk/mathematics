import LeanProofs.SymplecticBPD.Basic

/-!
# The permutation of a BPD, symmetric BPDs, and Lemma B

* `labRange`: occupied edges carry labels in `[1, n]`.
* `w_pi`, `pi_w`: `w` (pipe leaving row `i`) and `π` (row where pipe `c` leaves) are inverse bijections of `[1, n]`.
* For a symmetric grid (`g.T = g`), `π = w`, so `w` is an involution.
* Lemma B (`PROOF_P1.md`): in a symmetric BPD of a fixed-point-free involution, every diagonal tile is blank, or a
  cross whose two pipes are partners.
-/

namespace SymplecticBPD

/-- Labels of occupied edges lie in `[1, n]`. -/
theorem labRange {n : ℕ} {g : Grid} (hg : IsBPD n g) :
    ∀ k i, i = n - k → 1 ≤ i → i ≤ n → ∀ j, 1 ≤ j → j ≤ n →
      ((g i j).bot = true → 1 ≤ labV n g i j ∧ labV n g i j ≤ n) ∧
      ((g i j).rgt = true → 1 ≤ labH n g i j ∧ labH n g i j ≤ n) := by
  intro k
  induction k with
  | zero =>
    intro i hik hi hin
    have hin' : i = n := by omega
    subst hin'
    -- bottom row
    have hB : ∀ j, 1 ≤ j → j ≤ i → (g i j).bot = true → 1 ≤ labV i g i j ∧ labV i g i j ≤ i :=
      fun j hj hjn _ => by rw [labV_of_le g j le_rfl]; exact ⟨hj, hjn⟩
    have hR : ∀ j, 1 ≤ j → j ≤ i → (g i j).rgt = true → 1 ≤ labH i g i j ∧ labH i g i j ≤ i := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j IHj =>
        intro hj hjn hr
        rcases hgt : g i (j + 1) with _ | _ | _ | _ | _ | _ <;> rw [hgt] at hr <;>
          simp [Tile.rgt] at hr
        · have hj2 : 1 ≤ j := by
            by_contra h
            have := hg.left1 i hi le_rfl
            obtain rfl : j = 0 := by omega
            rw [hgt] at this; exact absurd this (by decide)
          rw [labH_horiz g (by omega) (Or.inl hgt)]
          exact IHj hj2 (by omega) (by rw [hg.hmatch i j hi le_rfl hj2 (by omega), hgt]; rfl)
        · have hj2 : 1 ≤ j := by
            by_contra h
            have := hg.left1 i hi le_rfl
            obtain rfl : j = 0 := by omega
            rw [hgt] at this; exact absurd this (by decide)
          rw [labH_horiz g (by omega) (Or.inr hgt)]
          exact IHj hj2 (by omega) (by rw [hg.hmatch i j hi le_rfl hj2 (by omega), hgt]; rfl)
        · rw [labH_r g hj hgt]; exact hB _ hj hjn (by rw [hgt]; rfl)
    exact fun j hj hjn => ⟨hB j hj hjn, hR j hj hjn⟩
  | succ k IHk =>
    intro i hik hi hin
    by_cases hkn : n ≤ k
    · omega
    have hlt : i < n := by omega
    have IH := IHk (i + 1) (by omega) (by omega) (by omega)
    have hB : ∀ j, 1 ≤ j → j ≤ n → (g i j).bot = true → 1 ≤ labV n g i j ∧ labV n g i j ≤ n := by
      intro j hj hjn hb
      have ht : (g (i + 1) j).top = true := by rw [← hg.vmatch i j hi hlt hj hjn]; exact hb
      rw [labV_of_lt g j hlt]
      rcases hgt : g (i + 1) j with _ | _ | _ | _ | _ | _ <;> rw [hgt] at ht <;>
        simp [Tile.top] at ht <;> simp only
      · exact (IH j hj hjn).1 (by rw [hgt]; rfl)
      · exact (IH j hj hjn).1 (by rw [hgt]; rfl)
      · have hj2 : 2 ≤ j := by
          by_contra h
          have := hg.left1 (i + 1) (by omega) (by omega)
          obtain rfl : j = 1 := by omega
          rw [hgt] at this; exact absurd this (by decide)
        exact (IH (j - 1) (by omega) (by omega)).2
          (by rw [hg.hmatch (i + 1) (j - 1) (by omega) (by omega) (by omega) (by omega),
                show j - 1 + 1 = j by omega, hgt]; rfl)
    have hR : ∀ j, 1 ≤ j → j ≤ n → (g i j).rgt = true → 1 ≤ labH n g i j ∧ labH n g i j ≤ n := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j IHj =>
        intro hj hjn hr
        rcases hgt : g i (j + 1) with _ | _ | _ | _ | _ | _ <;> rw [hgt] at hr <;>
          simp [Tile.rgt] at hr
        · have hj2 : 1 ≤ j := by
            by_contra h
            have := hg.left1 i hi hin
            obtain rfl : j = 0 := by omega
            rw [hgt] at this; exact absurd this (by decide)
          rw [labH_horiz g (by omega) (Or.inl hgt)]
          exact IHj hj2 (by omega) (by rw [hg.hmatch i j hi hin hj2 (by omega), hgt]; rfl)
        · have hj2 : 1 ≤ j := by
            by_contra h
            have := hg.left1 i hi hin
            obtain rfl : j = 0 := by omega
            rw [hgt] at this; exact absurd this (by decide)
          rw [labH_horiz g (by omega) (Or.inr hgt)]
          exact IHj hj2 (by omega) (by rw [hg.hmatch i j hi hin hj2 (by omega), hgt]; rfl)
        · rw [labH_r g hj hgt]; exact hB _ hj hjn (by rw [hgt]; rfl)
    exact fun j hj hjn => ⟨hB j hj hjn, hR j hj hjn⟩

theorem labV_range {n : ℕ} {g : Grid} (hg : IsBPD n g) {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j)
    (hjn : j ≤ n) (hb : (g i j).bot = true) : 1 ≤ labV n g i j ∧ labV n g i j ≤ n :=
  (labRange hg (n - i) i (by omega) hi hin j hj hjn).1 hb

theorem labH_range {n : ℕ} {g : Grid} (hg : IsBPD n g) {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j)
    (hjn : j ≤ n) (hr : (g i j).rgt = true) : 1 ≤ labH n g i j ∧ labH n g i j ≤ n :=
  (labRange hg (n - i) i (by omega) hi hin j hj hjn).2 hr

/-! ## `w` and `π` are inverse bijections of `[1, n]` -/

theorem w_range {n : ℕ} {g : Grid} (hg : IsBPD n g) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    1 ≤ w n g i ∧ w n g i ≤ n :=
  labH_range hg hi hin (by omega) le_rfl (hg.rightn i hi hin)

theorem pi_eq_w_T (n : ℕ) (g : Grid) (c : ℕ) : π n g c = w n g.T c := rfl

theorem pi_range {n : ℕ} {g : Grid} (hg : IsBPD n g) {c : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) :
    1 ≤ π n g c ∧ π n g c ≤ n := w_range hg.transpose hc hcn

/-- Pipe `c` leaves in row `π c`. -/
theorem w_pi {n : ℕ} {g : Grid} (hg : IsBPD n g) {c : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) : w n g (π n g c) = c := by
  have := (consistency hg n (by omega) le_rfl c hc hcn).2 (hg.botn c hc hcn)
  rwa [labV_of_le g c le_rfl] at this

/-- The exit row of the pipe on an occupied right edge is `π` of its label. -/
theorem pi_labH {n : ℕ} {g : Grid} (hg : IsBPD n g) {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j)
    (hjn : j ≤ n) (hr : (g i j).rgt = true) : π n g (labH n g i j) = exitH n g i j := by
  have := (consistency hg.transpose j hj hjn i hi hin).2 (by simpa using hr)
  simpa [exitV, exitH, π, w] using this

/-- The exit row of the pipe on an occupied bottom edge is `π` of its label. -/
theorem pi_labV {n : ℕ} {g : Grid} (hg : IsBPD n g) {i j : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j)
    (hjn : j ≤ n) (hb : (g i j).bot = true) : π n g (labV n g i j) = exitV n g i j := by
  have := (consistency hg.transpose j hj hjn i hi hin).1 (by simpa using hb)
  simpa [exitV, exitH, π, w] using this

/-- Row `i` is left by pipe `w i`, which leaves in row `i`. -/
theorem pi_w {n : ℕ} {g : Grid} (hg : IsBPD n g) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) : π n g (w n g i) = i := by
  have := pi_labH hg hi hin (by omega) le_rfl (hg.rightn i hi hin)
  change π n g (labH n g i n) = i
  rw [this]
  simp [exitH, labV_of_le]

/-- `w` is a bijection of `[1, n]`. -/
theorem w_bijOn {n : ℕ} {g : Grid} (hg : IsBPD n g) : Set.BijOn (w n g) (Set.Icc 1 n) (Set.Icc 1 n) := by
  refine ⟨fun i hi => w_range hg hi.1 hi.2, fun a ha b hb hab => ?_, fun c hc => ?_⟩
  · rw [← pi_w hg ha.1 ha.2, ← pi_w hg hb.1 hb.2, hab]
  · exact ⟨π n g c, pi_range hg hc.1 hc.2, w_pi hg hc.1 hc.2⟩

/-! ## Symmetric BPDs -/

/-- A grid is symmetric if it equals its transpose. -/
def Symm (g : Grid) : Prop := g.T = g

theorem Symm.pi_eq_w {g : Grid} (hs : Symm g) (n c : ℕ) : π n g c = w n g c := by
  rw [pi_eq_w_T, hs]

/-- A symmetric BPD has an involution as its permutation. -/
theorem Symm.w_w {n : ℕ} {g : Grid} (hg : IsBPD n g) (hs : Symm g) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    w n g (w n g i) = i := by
  have := pi_w hg hi hin
  rwa [hs.pi_eq_w] at this

theorem Symm.diag {g : Grid} (hs : Symm g) (i : ℕ) : (g i i).transpose = g i i := by
  have := congrFun (congrFun hs i) i
  simpa using this

theorem Symm.exitV_eq {n : ℕ} {g : Grid} (hs : Symm g) (i j : ℕ) : exitV n g i j = labH n g j i := by
  rw [exitV, hs]

theorem Symm.exitH_eq {n : ℕ} {g : Grid} (hs : Symm g) (i j : ℕ) : exitH n g i j = labV n g j i := by
  rw [exitH, hs]

/-- `w` is fixed-point-free on `[1, n]`. -/
def FPF (n : ℕ) (g : Grid) : Prop := ∀ c, 1 ≤ c → c ≤ n → w n g c ≠ c

/-- **Lemma B.** In a symmetric BPD whose involution is fixed-point-free, every diagonal tile is blank, or a cross
of partner pipes (the vertical pipe is `w` of the horizontal one). -/
theorem lemmaB {n : ℕ} {g : Grid} (hg : IsBPD n g) (hs : Symm g) (hf : FPF n g) {i : ℕ} (hi : 1 ≤ i)
    (hin : i ≤ n) :
    g i i = .blank ∨ (g i i = .cross ∧ w n g (labH n g i i) = labV n g i i) := by
  have hd := hs.diag i
  rcases hgt : g i i with _ | _ | _ | _ | _ | _
  · exact Or.inl rfl
  · rw [hgt] at hd; exact absurd hd (by decide)
  · rw [hgt] at hd; exact absurd hd (by decide)
  · -- cross
    refine Or.inr ⟨rfl, ?_⟩
    have := (consistency hg i hi hin i hi hin).2 (by rw [hgt]; rfl)
    rwa [hs.exitV_eq] at this
  · -- r: its pipe would be a fixed point
    exfalso
    have := (consistency hg i hi hin i hi hin).2 (by rw [hgt]; rfl)
    rw [hs.exitV_eq, labH_r g hi hgt] at this
    have hr := labV_range hg hi hin hi hin (by rw [hgt]; rfl)
    exact hf _ hr.1 hr.2 this
  · -- j: its pipe would be a fixed point
    exfalso
    have hi2 : 2 ≤ i := by
      by_contra h
      have := hg.left1 i hi hin
      obtain rfl : i = 1 := by omega
      rw [hgt] at this; exact absurd this (by decide)
    have hr : (g i (i - 1)).rgt = true := by
      rw [hg.hmatch i (i - 1) hi hin (by omega) (by omega), show i - 1 + 1 = i by omega, hgt]; rfl
    have := (consistency hg i hi hin (i - 1) (by omega) (by omega)).1 hr
    rw [hs.exitH_eq, labV_pred_j g hi hin hgt] at this
    have hrange := labH_range hg hi hin (by omega) (by omega) hr
    exact hf _ hrange.1 hrange.2 this

end SymplecticBPD

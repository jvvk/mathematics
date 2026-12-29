import LeanProofs.DeletionRate.Lower

/-!
# The backward chain and the splice

Fix an input `x : ℕ → Bool` of length `n` (only `x 0, …, x (n-1)` matter). A configuration
`e : Fin (n+1) → Bool` holds reset indicators `e j` for `j < n` and a terminal bit `e n`. Its path is read backwards:
`path e n = e n`, and for `j < n`, `path e j = x j` after a reset and `path e (j+1)` after a copy. `L e` counts the
matches `path e j = x j`, `j < n`. Under `nu r` the resets are independent with probability `r` and the terminal bit is
fair.

* `realise`: splicing the resets of `e` below `i`, a forced reset at `i`, and `e'` above `i`, gives the path of `e`
  up to `i` and the path of `e'` after `i`, provided `i` is a match of `e`.
* `exists_splice`: if `L e ≥ m > L e'`, some splice has exactly `m` matches (first crossing of a count that moves by
  at most one per step).
* `sum_splice`: the splice pushes `nu ⊗ nu` forward to `nu` conditioned on a reset at `i`, scaled by `1 / r`.
* `exists_good_r`: if both bits occur fewer than `m` times in `x`, some `r ∈ (0, 1)` has
  `Σ nu r [L = m] ≥ 1 / (8 n ^ 2)`.
-/

namespace DeletionCover.Rate

open Finset

variable {n : ℕ}

/-- The path of a configuration, read backwards from the terminal bit. -/
def path (x : ℕ → Bool) (e : Fin (n + 1) → Bool) (j : ℕ) : Bool :=
  if h : j < n then (if e ⟨j, by omega⟩ then x j else path x e (j + 1)) else e (Fin.last n)
termination_by n - j

variable (x : ℕ → Bool)

theorem path_lt (e : Fin (n + 1) → Bool) {j : ℕ} (h : j < n) :
    path x e j = if e ⟨j, by omega⟩ then x j else path x e (j + 1) := by
  rw [path, dif_pos h]

theorem path_ge (e : Fin (n + 1) → Bool) {j : ℕ} (h : n ≤ j) : path x e j = e (Fin.last n) := by
  rw [path, dif_neg (by omega)]

/-- A miss copies the next requested bit. -/
theorem path_miss (e : Fin (n + 1) → Bool) {j : ℕ} (h : j < n) (hm : path x e j ≠ x j) :
    path x e j = path x e (j + 1) := by
  have := path_lt x e h
  split_ifs at this with he
  · exact absurd this hm
  · exact this

/-- `path e j` (for `j ≤ n`) depends only on the coordinates of `e` from `j` on. -/
theorem path_local (e e' : Fin (n + 1) → Bool) :
    ∀ d j, n - j = d → j ≤ n → (∀ k : Fin (n + 1), j ≤ (k : ℕ) → e k = e' k) →
      path x e j = path x e' j := by
  intro d
  induction d with
  | zero =>
    intro j hd hj hk
    rw [path_ge x e (by omega), path_ge x e' (by omega)]
    exact hk _ (by simp; omega)
  | succ d ih =>
    intro j hd hj hk
    have hjn : j < n := by omega
    rw [path_lt x e hjn, path_lt x e' hjn, hk ⟨j, by omega⟩ le_rfl,
      ih (j + 1) (by omega) (by omega) (fun k hk' => hk k (by omega))]

/-- With no resets the path is constant. -/
theorem path_noreset (e : Fin (n + 1) → Bool) (h : ∀ k : Fin (n + 1), (k : ℕ) < n → e k = false) :
    ∀ d j, n - j = d → path x e j = e (Fin.last n) := by
  intro d
  induction d with
  | zero => intro j hd; exact path_ge x e (by omega)
  | succ d ih =>
    intro j hd
    rw [path_lt x e (by omega), h ⟨j, by omega⟩ (by simp; omega)]
    exact ih (j + 1) (by omega)

/-- With every reset the path is the input. -/
theorem path_allreset (e : Fin (n + 1) → Bool) (h : ∀ k : Fin (n + 1), (k : ℕ) < n → e k = true)
    {j : ℕ} (hj : j < n) : path x e j = x j := by
  rw [path_lt x e hj, h ⟨j, by omega⟩ (by simp; omega)]; rfl

/-- Number of positions `j < n` at which `w` agrees with the input. -/
def cntW (w : ℕ → Bool) : ℕ := ((range n).filter fun j => w j = x j).card

/-- Number of matches of a configuration. -/
def L (e : Fin (n + 1) → Bool) : ℕ := cntW (n := n) x (path x e)

/-- The splice of `e` (below `i`), a reset at `i`, and `e'` (above `i`, including the terminal bit). -/
def sig (i : ℕ) (e e' : Fin (n + 1) → Bool) : Fin (n + 1) → Bool := fun j =>
  if (j : ℕ) < i then e j else if (j : ℕ) = i then true else e' j

theorem realise {i : ℕ} (hi : i < n) (e e' : Fin (n + 1) → Bool) (he : path x e i = x i) :
    ∀ j, j ≤ n → path x (sig i e e') j = if j ≤ i then path x e j else path x e' j := by
  intro j hj
  by_cases hji : j ≤ i
  · rw [if_pos hji]
    -- downward induction from `i`
    have key : ∀ d, ∀ j, i - j = d → j ≤ i → path x (sig i e e') j = path x e j := by
      intro d
      induction d with
      | zero =>
        intro j hd hj'
        have : j = i := by omega
        subst this
        rw [path_lt x _ hi, he]
        simp [sig]
      | succ d ih =>
        intro j hd hj'
        have hjn : j < n := by omega
        rw [path_lt x _ hjn, path_lt x e hjn, ih (j + 1) (by omega) (by omega)]
        have : sig i e e' ⟨j, by omega⟩ = e ⟨j, by omega⟩ := by
          simp [sig, show j < i by omega]
        rw [this]
    exact key _ j rfl hji
  · rw [if_neg hji]
    apply path_local x _ _ _ j rfl hj
    intro k hk
    simp [sig, show ¬ (k : ℕ) < i by omega, show (k : ℕ) ≠ i by omega]

/-- The intermediate strings: `e`'s path below `i`, `e'`'s path from `i` on. -/
def W (e e' : Fin (n + 1) → Bool) (i : ℕ) : ℕ → Bool := fun j =>
  if j < i then path x e j else path x e' j

theorem cntW_W_succ_le (e e' : Fin (n + 1) → Bool) (i : ℕ) :
    cntW (n := n) x (W x e e' (i + 1)) ≤ cntW (n := n) x (W x e e' i) + 1 := by
  unfold cntW
  calc ((range n).filter fun j => W x e e' (i + 1) j = x j).card
      ≤ (insert i ((range n).filter fun j => W x e e' i j = x j)).card := by
        apply card_le_card
        intro j
        simp only [mem_filter, mem_range, mem_insert]
        intro ⟨hj, hw⟩
        by_cases hji : j = i
        · exact Or.inl hji
        · right
          refine ⟨hj, ?_⟩
          simp only [W] at hw ⊢
          split_ifs at hw ⊢ <;> first | exact hw | omega
    _ ≤ _ := card_insert_le _ _

theorem cntW_W_succ_le_of_miss (e e' : Fin (n + 1) → Bool) (i : ℕ) (hm : path x e i ≠ x i) :
    cntW (n := n) x (W x e e' (i + 1)) ≤ cntW (n := n) x (W x e e' i) := by
  unfold cntW
  apply card_le_card
  intro j
  simp only [mem_filter, mem_range]
  intro ⟨hj, hw⟩
  refine ⟨hj, ?_⟩
  simp only [W] at hw ⊢
  by_cases hji : j = i
  · subst hji; rw [if_pos (by omega)] at hw; exact absurd hw hm
  · split_ifs at hw ⊢ <;> first | exact hw | omega

theorem cntW_W_zero (e e' : Fin (n + 1) → Bool) : cntW (n := n) x (W x e e' 0) = L x e' := by
  have : W x e e' 0 = path x e' := by funext j; simp [W]
  rw [this]; rfl

theorem cntW_W_n (e e' : Fin (n + 1) → Bool) : cntW (n := n) x (W x e e' n) = L x e := by
  unfold L cntW
  congr 1
  apply filter_congr
  intro j hj
  simp [W, mem_range.mp hj]

/-- First crossing: some splice has exactly `m` matches. -/
theorem exists_splice {m : ℕ} (e e' : Fin (n + 1) → Bool) (h1 : m ≤ L x e) (h2 : L x e' < m) :
    ∃ i < n, L x (sig i e e') = m := by
  classical
  have hP : ∃ k, m ≤ cntW (n := n) x (W x e e' k) := ⟨n, by rw [cntW_W_n]; exact h1⟩
  set k0 := Nat.find hP with hk0
  have hk0P : m ≤ cntW (n := n) x (W x e e' k0) := Nat.find_spec hP
  have hk0n : k0 ≤ n := Nat.find_min' hP (by rw [cntW_W_n]; exact h1)
  have hk0z : k0 ≠ 0 := by
    intro h; rw [h, cntW_W_zero] at hk0P; omega
  obtain ⟨i, hi⟩ : ∃ i, k0 = i + 1 := ⟨k0 - 1, by omega⟩
  have hnot : ¬ m ≤ cntW (n := n) x (W x e e' i) := Nat.find_min hP (by omega)
  rw [hi] at hk0P
  have hstep := cntW_W_succ_le x e e' i
  have hmatch : path x e i = x i := by
    by_contra hm
    have := cntW_W_succ_le_of_miss x e e' i hm
    omega
  have hin : i < n := by omega
  refine ⟨i, hin, ?_⟩
  have heq : cntW (n := n) x (W x e e' (i + 1)) = m := by omega
  rw [← heq]
  unfold L cntW
  congr 1
  apply filter_congr
  intro j hj
  have hj' := mem_range.mp hj
  rw [realise x hin e e' hmatch j (by omega)]
  simp only [W]
  by_cases h : j ≤ i
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

/-! ### The product measure on configurations -/

/-- Weight of one coordinate: a reset has probability `r`; the terminal bit is fair. -/
noncomputable def pw (r : ℝ) (j : Fin (n + 1)) (d : Bool) : ℝ :=
  if (j : ℕ) < n then (if d then r else 1 - r) else 1 / 2

noncomputable def nu (r : ℝ) (e : Fin (n + 1) → Bool) : ℝ := ∏ j, pw r j (e j)

theorem pw_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (j : Fin (n + 1)) (d : Bool) : 0 ≤ pw r j d := by
  unfold pw; split_ifs <;> linarith

theorem nu_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (e : Fin (n + 1) → Bool) : 0 ≤ nu r e :=
  prod_nonneg fun j _ => pw_nonneg hr0 hr1 j _

theorem sum_pw (r : ℝ) (j : Fin (n + 1)) : ∑ d : Bool, pw r j d = 1 := by
  unfold pw; by_cases h : (j : ℕ) < n <;> simp [h]

/-- Sums over configurations of product weights factor coordinatewise. -/
theorem sum_prod_eq (f : Fin (n + 1) → Bool → ℝ) :
    ∑ e : Fin (n + 1) → Bool, ∏ j, f j (e j) = ∏ j, ∑ d : Bool, f j d := by
  rw [prod_univ_sum, Fintype.piFinset_univ]

theorem sum_nu (r : ℝ) : ∑ e : Fin (n + 1) → Bool, nu r e = 1 := by
  unfold nu; rw [sum_prod_eq]; exact prod_eq_one (fun j _ => sum_pw r j)

/-- Mass of a cylinder set given by coordinatewise Boolean constraints. -/
theorem sum_nu_cyl (r : ℝ) (c : Fin (n + 1) → Bool → Bool) :
    ∑ e : Fin (n + 1) → Bool, nu r e * (if ∀ j, c j (e j) = true then 1 else 0) =
      ∏ j, ∑ d : Bool, pw r j d * (if c j d = true then 1 else 0) := by
  rw [← sum_prod_eq]
  apply sum_congr rfl
  intro e _
  unfold nu
  rw [prod_mul_distrib, Fintype.prod_boole]
  by_cases h : ∀ j, c j (e j) = true <;> simp [h]

theorem sum_nu_reset (r : ℝ) (i : Fin (n + 1)) (hi : (i : ℕ) < n) :
    ∑ e : Fin (n + 1) → Bool, nu r e * (if e i = true then 1 else 0) = r := by
  have := sum_nu_cyl (n := n) r (fun j d => if j = i then d else true)
  have hcond : ∀ e : Fin (n + 1) → Bool,
      (∀ j, (if j = i then e j else true) = true) ↔ e i = true := by
    intro e; constructor
    · intro h; simpa using h i
    · intro h j; split_ifs with hj
      · subst hj; exact h
      · rfl
  simp only [hcond] at this
  rw [this, ← mul_prod_erase univ _ (mem_univ i)]
  rw [prod_eq_one]
  · simp [pw, hi]
  · intro j hj
    simp only [mem_erase] at hj
    simpa [if_neg hj.1, Fintype.sum_bool] using sum_pw r j

/-- Push-forward of a product weight under a coordinatewise map. -/
theorem sum_pushforward {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (μ : ι → α → ℝ) (g : ι → α → β) (φ : (ι → β) → ℝ) :
    ∑ F : ι → α, (∏ i, μ i (F i)) * φ (fun i => g i (F i)) =
      ∑ E : ι → β, (∏ i, ∑ a ∈ univ.filter (fun a => g i a = E i), μ i a) * φ E := by
  simp_rw [prod_univ_sum, sum_mul]
  rw [← Finset.sum_fiberwise univ (fun F : ι → α => fun i => g i (F i))]
  apply sum_congr rfl
  intro E _
  apply sum_congr_set_eq
  · ext F; simp [funext_iff]
  · intro F hF; simp at hF; rw [hF]
where
  sum_congr_set_eq {s t : Finset (ι → α)} {f₁ : (ι → α) → ℝ} {f₂ : (ι → α) → ℝ}
      (h : s = t) (hf : ∀ F ∈ s, f₁ F = f₂ F) : ∑ F ∈ s, f₁ F = ∑ F ∈ t, f₂ F := by
    subst h; exact sum_congr rfl hf

/-- Coordinate map of the splice at `i`. -/
def gsp (i : ℕ) (j : Fin (n + 1)) (p : Bool × Bool) : Bool :=
  if (j : ℕ) < i then p.1 else if (j : ℕ) = i then true else p.2

theorem inner_gsp (r : ℝ) (i : ℕ) (j : Fin (n + 1)) (c : Bool) :
    ∑ a ∈ univ.filter (fun a => gsp (n := n) i j a = c), pw r j a.1 * pw r j a.2 =
      if (j : ℕ) = i then (if c then 1 else 0) else pw r j c := by
  have hs := sum_pw r j
  rw [Fintype.sum_bool] at hs
  have hf : pw r j false = 1 - pw r j true := by linarith
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, gsp]
  by_cases h1 : (j : ℕ) < i
  · have h2 : (j : ℕ) ≠ i := by omega
    cases c <;> simp [h1, h2, hf] <;> ring
  · by_cases h2 : (j : ℕ) = i
    · cases c <;> simp [h1, h2, hf] <;> ring
    · cases c <;> simp [h1, h2, hf] <;> ring

/-- **Fibre lemma.** The splice at `i` pushes `nu ⊗ nu` to `nu` restricted to a reset at `i`, times `1 / r`. -/
theorem sum_splice {r : ℝ} (hr : 0 < r) {i : ℕ} (hi : i < n) (φ : (Fin (n + 1) → Bool) → ℝ) :
    ∑ e : Fin (n + 1) → Bool, ∑ e' : Fin (n + 1) → Bool, nu r e * nu r e' * φ (sig i e e') =
      (1 / r) * ∑ e : Fin (n + 1) → Bool, nu r e * (if e ⟨i, by omega⟩ = true then 1 else 0) * φ e := by
  set i' : Fin (n + 1) := ⟨i, by omega⟩
  have hL : ∑ e : Fin (n + 1) → Bool, ∑ e' : Fin (n + 1) → Bool, nu r e * nu r e' * φ (sig i e e') =
      ∑ F : Fin (n + 1) → Bool × Bool, (∏ j, pw r j (F j).1 * pw r j (F j).2) *
        φ (fun j => gsp i j (F j)) := by
    rw [← Fintype.sum_prod_type']
    rw [← (Equiv.arrowProdEquivProdArrow (Fin (n + 1)) (fun _ => Bool) (fun _ => Bool)).sum_comp]
    apply sum_congr rfl
    intro F _
    simp only [nu, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, prod_mul_distrib]
    rfl
  rw [hL, sum_pushforward (fun j (p : Bool × Bool) => pw r j p.1 * pw r j p.2) (gsp i)]
  simp only [inner_gsp]
  rw [mul_sum]
  apply sum_congr rfl
  intro E _
  have hsplit : ∀ f : Fin (n + 1) → ℝ, ∏ j, f j = f i' * ∏ j ∈ univ.erase i', f j :=
    fun f => (mul_prod_erase univ f (mem_univ i')).symm
  rw [hsplit, nu, hsplit]
  have hrest : ∏ j ∈ univ.erase i', (if (j : ℕ) = i then (if E j = true then (1 : ℝ) else 0) else pw r j (E j))
      = ∏ j ∈ univ.erase i', pw r j (E j) := by
    apply prod_congr rfl
    intro j hj
    have : (j : ℕ) ≠ i := fun h => (mem_erase.mp hj).1 (Fin.ext h)
    simp [this]
  rw [hrest]
  have hi'v : ((i' : Fin (n + 1)) : ℕ) = i := rfl
  cases hE : E i'
  · simp [hi'v, hE]
  · simp only [hi'v, if_true, hE, pw, show i < n from hi]
    field_simp

/-! ### Choosing `r` -/

variable (m : ℕ)

/-- Probability of at least `m` matches. -/
noncomputable def Fv (n : ℕ) (x : ℕ → Bool) (m : ℕ) (r : ℝ) : ℝ := ∑ e : Fin (n + 1) → Bool, nu r e * (if m ≤ L x e then 1 else 0)

/-- Probability of exactly `m` matches. -/
noncomputable def Gv (n : ℕ) (x : ℕ → Bool) (m : ℕ) (r : ℝ) : ℝ := ∑ e : Fin (n + 1) → Bool, nu r e * (if L x e = m then 1 else 0)

theorem one_sub_Fv (r : ℝ) :
    1 - Fv n x m r = ∑ e : Fin (n + 1) → Bool, nu r e * (if m ≤ L x e then 0 else 1) := by
  calc 1 - Fv n x m r = (∑ e : Fin (n + 1) → Bool, nu r e) - Fv n x m r := by rw [sum_nu]
    _ = _ := by
      rw [Fv, ← sum_sub_distrib]
      apply sum_congr rfl
      intro e _
      split_ifs <;> ring

/-- **Splice inequality.** `F (1 - F) ≤ (n / r) G`. -/
theorem Fv_mul_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Fv n x m r * (1 - Fv n x m r) ≤ n / r * Gv n x m r := by
  rw [one_sub_Fv, Fv, sum_mul_sum]
  have hnu := nu_nonneg (n := n) hr0.le hr1
  calc ∑ e, ∑ e', nu r e * (if m ≤ L x e then 1 else 0) * (nu r e' * (if m ≤ L x e' then 0 else 1))
      ≤ ∑ e, ∑ e', nu r e * nu r e' *
          ∑ i ∈ range n, (if L x (sig i e e') = m then (1 : ℝ) else 0) := by
        apply sum_le_sum; intro e _; apply sum_le_sum; intro e' _
        have hpos : 0 ≤ nu r e * nu r e' := mul_nonneg (hnu e) (hnu e')
        by_cases h1 : m ≤ L x e
        · by_cases h2 : m ≤ L x e'
          · simp only [h1, h2, if_true, if_false]; simp only [mul_zero]
            exact mul_nonneg hpos (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
          · obtain ⟨i, hi, hL⟩ := exists_splice x e e' h1 (by omega)
            simp only [h1, h2, if_true, if_false, mul_one]
            have : (1 : ℝ) ≤ ∑ i ∈ range n, (if L x (sig i e e') = m then (1 : ℝ) else 0) := by
              calc (1 : ℝ) = (if L x (sig i e e') = m then (1 : ℝ) else 0) := by simp [hL]
                _ ≤ _ := single_le_sum (f := fun i => if L x (sig i e e') = m then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) (mem_range.mpr hi)
            nlinarith
        · simp only [h1, if_false, mul_zero, zero_mul]
          exact mul_nonneg hpos (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    _ = ∑ i ∈ range n, ∑ e, ∑ e', nu r e * nu r e' * (if L x (sig i e e') = m then (1 : ℝ) else 0) := by
        simp_rw [mul_sum]
        exact (sum_congr rfl fun e _ => sum_comm).trans sum_comm
    _ ≤ ∑ _i ∈ range n, (1 / r) * Gv n x m r := by
        apply sum_le_sum; intro i hi
        rw [sum_splice hr0 (mem_range.mp hi) (fun e => if L x e = m then (1 : ℝ) else 0)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum; intro e _
        have := hnu e
        split_ifs <;> nlinarith
    _ = n / r * Gv n x m r := by simp; ring

theorem continuous_pw (j : Fin (n + 1)) (d : Bool) : Continuous fun r => pw r j d := by
  by_cases h : (j : ℕ) < n <;> cases d <;> simp [pw, h] <;> fun_prop

theorem continuous_Fv : Continuous (Fv n x m) := by
  unfold Fv nu
  exact continuous_finsetSum _ fun e _ =>
    (continuous_finsetProd _ fun j _ => continuous_pw j _).mul continuous_const

theorem nu_eq_zero_of {r : ℝ} {e : Fin (n + 1) → Bool} (k : Fin (n + 1)) (hk : (k : ℕ) < n)
    (h : pw r k (e k) = 0) : nu r e = 0 :=
  prod_eq_zero (mem_univ k) h

section counts

variable (hcnt : ∀ b : Bool, ((range n).filter fun j => x j = b).card < m)
include hcnt

theorem L_lt_of_noreset (e : Fin (n + 1) → Bool) (h : ∀ k : Fin (n + 1), (k : ℕ) < n → e k = false) :
    L x e < m := by
  have hp : ∀ j, path x e j = e (Fin.last n) := fun j => path_noreset x e h _ j rfl
  unfold L cntW
  simp only [hp]
  have := hcnt (e (Fin.last n))
  calc ((range n).filter fun j => e (Fin.last n) = x j).card
      = ((range n).filter fun j => x j = e (Fin.last n)).card := by
        congr 1; apply filter_congr; intro j _; exact eq_comm
    _ < m := this

theorem Fv_zero : Fv n x m 0 = 0 := by
  apply sum_eq_zero
  intro e _
  by_cases h : ∀ k : Fin (n + 1), (k : ℕ) < n → e k = false
  · simp [L_lt_of_noreset x m hcnt e h, not_le.mpr]
  · push_neg at h
    obtain ⟨k, hk, hek⟩ := h
    rw [nu_eq_zero_of k hk (by simp [pw, hk, hek]), zero_mul]

omit hcnt in
theorem Fv_one (hmn : m ≤ n) : Fv n x m 1 = 1 := by
  rw [Fv]
  conv_rhs => rw [← sum_nu (n := n) (1 : ℝ)]
  apply sum_congr rfl
  intro e _
  by_cases h : ∀ k : Fin (n + 1), (k : ℕ) < n → e k = true
  · have : L x e = n := by
      unfold L cntW
      rw [filter_true_of_mem (fun j hj => path_allreset x e h (mem_range.mp hj)), card_range]
    simp [this, hmn]
  · push_neg at h
    obtain ⟨k, hk, hek⟩ := h
    rw [nu_eq_zero_of k hk (by simp [pw, hk, hek])]
    simp

theorem Fv_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : Fv n x m r ≤ n * r := by
  have hnu := nu_nonneg (n := n) hr0 hr1
  have hind : ∀ e : Fin (n + 1) → Bool, (if m ≤ L x e then (1 : ℝ) else 0) ≤
      ∑ k : Fin n, (if e k.castSucc = true then (1 : ℝ) else 0) := by
    intro e
    have hnn : 0 ≤ ∑ k : Fin n, (if e k.castSucc = true then (1 : ℝ) else 0) :=
      sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases h : ∀ k : Fin (n + 1), (k : ℕ) < n → e k = false
    · rw [if_neg (not_le.mpr (L_lt_of_noreset x m hcnt e h))]; exact hnn
    · push_neg at h
      obtain ⟨k, hk, hek⟩ := h
      set kk : Fin n := ⟨k, hk⟩
      have hkk : e kk.castSucc = true := by
        have : kk.castSucc = k := Fin.ext rfl
        rw [this]; simpa using hek
      have h1 : (1 : ℝ) ≤ ∑ k : Fin n, (if e k.castSucc = true then (1 : ℝ) else 0) := by
        calc (1 : ℝ) = (if e kk.castSucc = true then (1 : ℝ) else 0) := by rw [if_pos hkk]
          _ ≤ _ := single_le_sum (f := fun k : Fin n => if e k.castSucc = true then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (mem_univ kk)
      split_ifs
      · exact h1
      · exact hnn
  calc Fv n x m r ≤ ∑ e : Fin (n + 1) → Bool,
        nu r e * ∑ k : Fin n, (if e k.castSucc = true then (1 : ℝ) else 0) :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hind e) (hnu e)
    _ = ∑ k : Fin n, ∑ e : Fin (n + 1) → Bool, nu r e * (if e k.castSucc = true then (1 : ℝ) else 0) := by
        simp_rw [mul_sum]; rw [sum_comm]
    _ = ∑ _k : Fin n, r := by
        apply sum_congr rfl; intro k _
        exact sum_nu_reset r k.castSucc (by simp)
    _ = n * r := by simp

/-- **Choice of `r`.** Some `r ∈ (0, 1)` has `Σ nu r [L = m] ≥ 1 / (8 n ^ 2)`. -/
theorem exists_good_r (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∃ r, 0 < r ∧ r < 1 ∧ 1 / (8 * (n : ℝ) ^ 2) ≤ Gv n x m r := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hm1 hmn
  have h01 : (1 / 2 : ℝ) ∈ Set.Icc (Fv n x m 0) (Fv n x m 1) := by
    rw [Fv_zero x m hcnt, Fv_one x m hmn]; constructor <;> norm_num
  obtain ⟨r, ⟨hr0, hr1⟩, hFr⟩ :=
    intermediate_value_Icc zero_le_one (continuous_Fv x m).continuousOn h01
  have hr0' : 0 < r := by
    rcases hr0.lt_or_eq with h | h
    · exact h
    · subst h; rw [Fv_zero x m hcnt] at hFr; norm_num at hFr
  have hr1' : r < 1 := by
    rcases hr1.lt_or_eq with h | h
    · exact h
    · subst h; rw [Fv_one x m hmn] at hFr; norm_num at hFr
  refine ⟨r, hr0', hr1', ?_⟩
  have hsp := Fv_mul_le (n := n) x m hr0' hr1
  have hle := Fv_le x m hcnt hr0 hr1
  rw [hFr] at hsp hle
  have hG : r / (4 * n) ≤ Gv n x m r := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 / 2 : ℝ) * (1 - 1 / 2) * r ≤ n / r * Gv n x m r * r := by
      exact mul_le_mul_of_nonneg_right hsp hr0'.le
    field_simp at this
    nlinarith
  calc 1 / (8 * (n : ℝ) ^ 2) ≤ r / (4 * n) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ ≤ Gv n x m r := hG

end counts

end DeletionCover.Rate

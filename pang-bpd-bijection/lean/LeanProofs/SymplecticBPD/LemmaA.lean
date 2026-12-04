import LeanProofs.SymplecticBPD.ColMoveSetup
import LeanProofs.SymplecticBPD.ColMoveCross

/-!
# Lemma A: one column move

`PROOF_P1.md`, Lemma A. For a reduced BPD of `π` with a blank at `(x, y)`, a non-blank `(x, y+1)` and `y < n`, the
column move gives a reduced BPD: of `π` in case (i), and of `π ∘ s_y` with one inversion fewer in case (ii).
-/

open Finset

namespace SymplecticBPD

section
variable {n : ℕ}

/-- If the exit pipes change by an involution `σ` of `[1, n]`, the permutation changes by `σ` on the right. -/
theorem pi_eq_of_w {g g' : Grid} (hg : IsBPD n g) (hg' : IsBPD n g') {σ : ℕ → ℕ}
    (hσ : ∀ c, 1 ≤ c → c ≤ n → 1 ≤ σ c ∧ σ c ≤ n) (hσσ : ∀ c, σ (σ c) = c)
    (hw : ∀ i, 1 ≤ i → i ≤ n → w n g' i = σ (w n g i)) {c : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) :
    π n g' c = π n g (σ c) := by
  obtain ⟨h1, h2⟩ := hσ c hc hcn
  have ha := pi_range hg h1 h2
  have hb := pi_range hg' hc hcn
  refine (w_bijOn hg').injOn ⟨hb.1, hb.2⟩ ⟨ha.1, ha.2⟩ ?_
  rw [w_pi hg' hc hcn, hw _ ha.1 ha.2, w_pi hg h1 h2, hσσ]

/-- Reindexing a sum over `[1, n]` by the transposition `(y, y+1)`. -/
theorem sum_swap {M : Type*} [AddCommMonoid M] {y : ℕ} (hy : 1 ≤ y) (hyn : y < n) (h : ℕ → M) :
    ∑ c ∈ Icc 1 n, h (Equiv.swap y (y + 1) c) = ∑ c ∈ Icc 1 n, h c := by
  refine Equiv.Perm.sum_comp _ _ _ ?_
  intro a ha
  simp only [Set.mem_setOf_eq, coe_Icc, Set.mem_Icc] at ha ⊢
  by_contra hc
  apply ha
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-- One inversion term, before and after the transposition `(y, y+1)` of positions. -/
theorem inv_term {y : ℕ} {P : ℕ → ℕ} (hP : P (y + 1) < P y) (c d : ℕ) :
    (if c < d ∧ P d < P c then 1 else 0) =
      (if Equiv.swap y (y + 1) c < Equiv.swap y (y + 1) d ∧ P d < P c then 1 else 0) +
        (if c = y ∧ d = y + 1 then 1 else 0 : ℕ) := by
  by_cases h1 : c = y ∧ d = y + 1
  · obtain ⟨rfl, rfl⟩ := h1
    simp [hP]
  by_cases h2 : c = y + 1 ∧ d = y
  · obtain ⟨rfl, rfl⟩ := h2
    simp [Nat.lt_asymm hP]
  have : Equiv.swap y (y + 1) c < Equiv.swap y (y + 1) d ↔ c < d := by
    simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  simp [this, h1]

/-- Composing with `s_y` on the right removes one inversion when `π y > π (y+1)`. -/
theorem inv_swap {g g' : Grid} {y : ℕ} (hy : 1 ≤ y) (hyn : y < n)
    (hπ : ∀ c, 1 ≤ c → c ≤ n → π n g' c = π n g (Equiv.swap y (y + 1) c)) (hP : π n g (y + 1) < π n g y) :
    inv n g' + 1 = inv n g := by
  set s := Equiv.swap y (y + 1)
  have hs : ∀ c, s (s c) = c := Equiv.swap_apply_self _ _
  -- rewrite inv g' through s × s
  have h1 : inv n g' = ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n,
      if s c < s d ∧ π n g d < π n g c then 1 else 0 := by
    unfold inv
    rw [← sum_swap hy hyn]
    refine sum_congr rfl (fun c hc => ?_)
    rw [← sum_swap hy hyn]
    refine sum_congr rfl (fun d hd => ?_)
    have hsc : 1 ≤ s c ∧ s c ≤ n := by
      simp only [mem_Icc] at hc; simp only [s, Equiv.swap_apply_def]; split_ifs <;> omega
    have hsd : 1 ≤ s d ∧ s d ≤ n := by
      simp only [mem_Icc] at hd; simp only [s, Equiv.swap_apply_def]; split_ifs <;> omega
    rw [hπ _ hsc.1 hsc.2, hπ _ hsd.1 hsd.2, hs, hs]
  have h2 : inv n g = ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n,
      ((if s c < s d ∧ π n g d < π n g c then 1 else 0) + (if c = y ∧ d = y + 1 then 1 else 0)) := by
    unfold inv
    exact sum_congr rfl (fun c _ => sum_congr rfl (fun d _ => inv_term hP c d))
  rw [h2, h1]
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single y, sum_eq_single (y + 1)]
  · simp
  · intro d _ hd; simp [hd]
  · intro h; simp at h; omega
  · intro c _ hc; simp [hc]
  · intro h; simp at h; omega

/-- A cell where `c` and `d` cross gives at least one crossing. -/
theorem crossCount_one {g : Grid} {c d i k : ℕ} (hi : i ∈ Icc 1 n) (hk : k ∈ Icc 1 n)
    (h1 : cdc n g c d i k = true) : 1 ≤ crossCount n g c d := by
  rw [crossCount_eq_sum]
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hi)
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hk)
  simp [h1]

variable {g : Grid} {x y x1 : ℕ}

/-- **Lemma A, case (i).** A non-final move gives a reduced BPD of the same permutation. -/
theorem MoveSetup.lemmaA_i (hs : MoveSetup n g x y x1) (hg : IsBPD n g) (hred : Reduced n g)
    (hj : g x1 (y + 1) = .j) :
    Reduced n (colMove g x y x1) ∧ ∀ c, 1 ≤ c → c ≤ n → π n (colMove g x y x1) c = π n g c := by
  have hg' := hs.isBPD hg
  have hπ : ∀ c, 1 ≤ c → c ≤ n → π n (colMove g x y x1) c = π n g c := fun c hc hcn =>
    pi_eq_of_w (σ := id) hg hg' (fun c h1 h2 => ⟨h1, h2⟩) (fun _ => rfl)
      (fun i _ hi => hs.w_colMove_i hg hj hi) hc hcn
  refine ⟨(reduced_iff hg').mp ?_, hπ⟩
  have hT := hs.totalCross_colMove hg
  rw [hj, if_neg (by decide)] at hT
  have hinv : inv n (colMove g x y x1) = inv n g := by
    unfold inv
    refine sum_congr rfl (fun c hc => sum_congr rfl (fun d hd => ?_))
    simp only [mem_Icc] at hc hd
    rw [hπ c hc.1 hc.2, hπ d hd.1 hd.2]
  rw [hinv, ← (reduced_iff hg).mpr hred]
  omega

/-- **Lemma A, case (ii).** The final move uncrosses pipes `y` and `y+1`: a reduced BPD of `π ∘ s_y`, with one
inversion fewer. -/
theorem MoveSetup.lemmaA_ii (hs : MoveSetup n g x y x1) (hg : IsBPD n g) (hred : Reduced n g)
    (hc : g x1 (y + 1) = .cross) (hpq : labV n g x1 (y + 1) = y + 1 ∧ labV n g x1 y = y) :
    Reduced n (colMove g x y x1) ∧
      (∀ c, 1 ≤ c → c ≤ n → π n (colMove g x y x1) c = π n g (Equiv.swap y (y + 1) c)) ∧
      π n g (y + 1) < π n g y ∧ inv n (colMove g x y x1) + 1 = inv n g := by
  have hx := hs.hx; have hxx1 := hs.hxx1; have hx1n := hs.hx1n; have hy := hs.hy; have hyn := hs.hyn
  have hg' := hs.isBPD hg
  have hr : g x1 y = .r := by
    rcases hs.bot with ⟨h, _⟩ | ⟨_, h⟩
    · rw [hc] at h; cases h
    · exact h
  have hσ : ∀ c, 1 ≤ c → c ≤ n → 1 ≤ Equiv.swap y (y + 1) c ∧ Equiv.swap y (y + 1) c ≤ n := by
    intro c h1 h2; simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  have hπ : ∀ c, 1 ≤ c → c ≤ n → π n (colMove g x y x1) c = π n g (Equiv.swap y (y + 1) c) := fun c h1 h2 =>
    pi_eq_of_w hg hg' hσ (Equiv.swap_apply_self _ _)
      (fun i _ hi => by rw [hs.w_colMove_ii hg hc hi, hpq.1, hpq.2, Equiv.swap_comm]) h1 h2
  -- pipes y and y+1 cross exactly once, at (x1, y+1)
  have hcdc : cdc n g y (y + 1) x1 (y + 1) = true := by
    have hH : labH n g x1 y = y := by
      rw [(lab_sol n g).rgt x1 y (by omega) hy (by omega), hr]; exact hpq.2
    simp [cdc, hc, hpq.1, hH]
  have h1 := crossCount_one (by simp; omega) (by simp; omega) hcdc
  have h2 := hred y (y + 1) hy (by omega) (by omega)
  have hodd : crossCount n g y (y + 1) % 2 = 1 := by
    obtain h : crossCount n g y (y + 1) = 1 := by omega
    rw [h]
  have hpar := crossParity hg hy (by omega) (by omega) (by omega) (show y ≠ y + 1 by omega)
  have hP : π n g (y + 1) < π n g y := by
    have hne : π n g y ≠ π n g (y + 1) := by
      intro he
      have := congrArg (w n g) he
      rw [w_pi hg hy (by omega), w_pi hg (by omega) (by omega)] at this; omega
    by_contra hcon
    have : π n g y < π n g (y + 1) := by omega
    have := hpar.mp (by simp [this])
    omega
  have hinv := inv_swap hy hyn hπ hP
  refine ⟨(reduced_iff hg').mp ?_, hπ, hP, hinv⟩
  have hT := hs.totalCross_colMove hg
  rw [hc, if_pos rfl] at hT
  have := (reduced_iff hg).mpr hred
  omega

end

end SymplecticBPD

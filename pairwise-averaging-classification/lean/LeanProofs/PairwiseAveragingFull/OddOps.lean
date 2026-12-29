import LeanProofs.PairwiseAveragingFull.Circle

/-!
# Pairwise averaging: operations on paired lists of odd length

Positions of a list of length `2k + 1` are `(Fin k × Bool) ⊕ Unit`: `k` pairs and one singleton. `Λ x s` has the
value `x i` on both members of pair `i` and `s` on the singleton.

Labelling pair `i` by `±2(i + 1)` and the singleton by `0` identifies these positions with `ZMod (2k + 1)`, turning
`Λ x s` into a symmetric list. The reflection of `Circle` becomes, for `k ≥ 3` and pairs `i ≠ j`,

  `R_ij : x i ↦ x i + s - x j,  s ↦ 2 x j - s`,

and from it (report, "One swap gives both subtraction and halving"):

* `x i ↦ x i + x j - x l` (`R_ij` then `R_il`);
* `x i ↦ (x i + x j) / 2` (`R_ij`, then average the singleton with one copy of pair `i`).

`St x` is the centred integer paired list: pairs `x`, singleton `-2 ∑ x`.
-/

namespace PairwiseAveragingFull

open Finset

variable {k : ℕ}

/-- Positions of an odd-length paired list. -/
abbrev OddPos (k : ℕ) := (Fin k × Bool) ⊕ Unit

/-- Pairs `x`, singleton `s`. -/
def Λ (x : Fin k → ℚ) (s : ℚ) : OddPos k → ℚ
  | .inl (i, _) => x i
  | .inr _ => s

@[simp] theorem Λ_inl (x : Fin k → ℚ) (s : ℚ) (i : Fin k) (b : Bool) : Λ x s (.inl (i, b)) = x i := rfl
@[simp] theorem Λ_inr (x : Fin k → ℚ) (s : ℚ) (u : Unit) : Λ x s (.inr u) = s := rfl

/-! ### Relabelling the pairs -/

/-- A permutation of the pairs, as a permutation of the positions. -/
def liftPerm (σ : Equiv.Perm (Fin k)) : Equiv.Perm (OddPos k) :=
  Equiv.sumCongr (Equiv.prodCongr σ (Equiv.refl Bool)) (Equiv.refl Unit)

theorem Λ_comp (x : Fin k → ℚ) (s : ℚ) (σ : Equiv.Perm (Fin k)) :
    Λ (x ∘ σ) s = Λ x s ∘ liftPerm σ := by
  funext a
  rcases a with ⟨i, b⟩ | u <;> rfl

theorem solvable_Λ_comp (x : Fin k → ℚ) (s : ℚ) (σ : Equiv.Perm (Fin k)) :
    Solvable (Λ (x ∘ σ) s) ↔ Solvable (Λ x s) := by
  rw [Λ_comp, solvable_comp_iff]

theorem exists_perm_two {a b i j : Fin k} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin k), σ a = i ∧ σ b = j := by
  set b₁ := Equiv.swap a i b
  have hb₁ : b₁ ≠ i := by
    intro h
    have : Equiv.swap a i b = Equiv.swap a i a := by rw [Equiv.swap_apply_left]; exact h
    exact hab (Equiv.injective _ this).symm
  refine ⟨Equiv.swap b₁ j * Equiv.swap a i, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hb₁) hij]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-! ### Labels on `ℤ/n` -/

/-- Pair `i` sits at `±2 (i + 1)`. -/
def lab : OddPos k → ℤ
  | .inl (i, b) => if b then -(2 * ((i : ℤ) + 1)) else 2 * ((i : ℤ) + 1)
  | .inr _ => 0

theorem lab_injective : Function.Injective (lab (k := k)) := by
  rintro (⟨i, b⟩ | u) (⟨j, c⟩ | v) h
  · cases b <;> cases c <;> simp only [lab, if_true, if_false, Bool.false_eq_true] at h
    · have : i = j := Fin.ext (by omega)
      rw [this]
    · omega
    · omega
    · have : i = j := Fin.ext (by omega)
      rw [this]
  · cases b <;> simp [lab] at h <;> omega
  · cases c <;> simp [lab] at h <;> omega
  · rfl

/-- The labelling `OddPos k → ZMod (2k+1)`. -/
def ψ (k : ℕ) (a : OddPos k) : ZMod (2 * k + 1) := (lab a : ZMod (2 * k + 1))

theorem ψ_injective : Function.Injective (ψ k) := by
  intro a a' h
  apply lab_injective
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  obtain ⟨c, hc⟩ := hd
  have hb : ∀ a : OddPos k, -(2 * (k : ℤ)) ≤ lab a ∧ lab a ≤ 2 * k ∧ Even (lab a) := by
    rintro (⟨i, b⟩ | u)
    · have := i.isLt
      cases b <;> simp only [lab, if_true, if_false, Bool.false_eq_true]
      · refine ⟨by omega, by omega, ⟨(i : ℤ) + 1, by ring⟩⟩
      · refine ⟨by omega, by omega, ⟨-((i : ℤ) + 1), by ring⟩⟩
    · simp [lab]
  obtain ⟨h1, h2, ⟨e, he⟩⟩ := hb a
  obtain ⟨h1', h2', ⟨e', he'⟩⟩ := hb a'
  push_cast at hc
  have hc1 : -2 < c := by nlinarith
  have hc2 : c < 2 := by nlinarith
  interval_cases c <;> omega

instance : NeZero (2 * k + 1) := ⟨by omega⟩

/-- The labelling as an equivalence. -/
noncomputable def ψe (k : ℕ) : OddPos k ≃ ZMod (2 * k + 1) :=
  Equiv.ofBijective (ψ k) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ψ_injective, by simp [ZMod.card]; ring⟩)

/-- Swap the two members of each pair. -/
def flipPos : OddPos k → OddPos k
  | .inl (i, b) => .inl (i, !b)
  | .inr u => .inr u

theorem ψ_flip (a : OddPos k) : ψ k (flipPos a) = -ψ k a := by
  rcases a with ⟨i, b⟩ | u
  · cases b <;> simp [ψ, lab, flipPos]
  · simp [ψ, lab, flipPos]

theorem Λ_flip (x : Fin k → ℚ) (s : ℚ) (a : OddPos k) : Λ x s (flipPos a) = Λ x s a := by
  rcases a with ⟨i, b⟩ | u <;> rfl

/-- `Λ x s` as a list on `ℤ/n`. -/
noncomputable def toCircle (x : Fin k → ℚ) (s : ℚ) : ZMod (2 * k + 1) → ℚ := Λ x s ∘ (ψe k).symm

theorem toCircle_ψ (x : Fin k → ℚ) (s : ℚ) (a : OddPos k) : toCircle x s (ψ k a) = Λ x s a := by
  simp only [toCircle, Function.comp]
  congr 1
  exact (ψe k).symm_apply_apply a

theorem toCircle_symm (x : Fin k → ℚ) (s : ℚ) : Symm (toCircle x s) := by
  intro p
  obtain ⟨a, rfl⟩ := (ψe k).surjective p
  change toCircle x s (-ψ k a) = toCircle x s (ψ k a)
  rw [← ψ_flip, toCircle_ψ, toCircle_ψ, Λ_flip]

theorem solvable_toCircle (x : Fin k → ℚ) (s : ℚ) : Solvable (toCircle x s) ↔ Solvable (Λ x s) :=
  solvable_comp_iff _ _

/-- **Reflection `R₀₁`.** -/
theorem solvable_of_R01 (hk : 3 ≤ k) (x : Fin k → ℚ) (s : ℚ) :
    Solvable (Λ (Function.update x ⟨0, by omega⟩ (x ⟨0, by omega⟩ + (s - x ⟨1, by omega⟩)))
      (2 * x ⟨1, by omega⟩ - s)) → Solvable (Λ x s) := by
  intro h
  rw [← solvable_toCircle]
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  apply solvable_of_reflect hodd (by omega) (toCircle_symm x s)
  set i0 : Fin k := ⟨0, by omega⟩
  set i1 : Fin k := ⟨1, by omega⟩
  have hp0 : ψ k (.inr ()) = 0 := by simp [ψ, lab]
  have hp2 : ψ k (.inl (i0, false)) = 2 := by simp [ψ, lab, i0]
  have hpm2 : ψ k (.inl (i0, true)) = -2 := by simp [ψ, lab, i0]
  have hp4 : ψ k (.inl (i1, false)) = 4 := by simp [ψ, lab, i1]
  have X0 : toCircle x s 0 = s := by rw [← hp0, toCircle_ψ]; rfl
  have X4 : toCircle x s 4 = x i1 := by rw [← hp4, toCircle_ψ]; rfl
  rw [← solvable_toCircle] at h
  convert h using 1
  funext p
  obtain ⟨a, rfl⟩ := (ψe k).surjective p
  change toCircle x s (ψ k a) + (toCircle x s 0 - toCircle x s 4) * E (ψ k a) = toCircle _ _ (ψ k a)
  rw [toCircle_ψ, toCircle_ψ, X0, X4]
  have hE : ∀ q : OddPos k, E (ψ k q) =
      (if q = .inl (i0, false) then 1 else 0) + (if q = .inl (i0, true) then 1 else 0)
        - 2 * (if q = .inr () then 1 else 0) := by
    intro q
    simp only [E]
    rw [← hpm2, ← hp2, ← hp0]
    simp only [ψ_injective.eq_iff]
  rw [hE]
  rcases a with ⟨i, b⟩ | u
  · by_cases hi : i = i0
    · subst hi; cases b <;> simp [Function.update]
    · simp [Function.update, hi]
  · simp; ring

/-- **Reflection `R_ij`**: pair `i` gains `s - x j`, the singleton becomes `2 x j - s`. -/
theorem solvable_of_R (hk : 3 ≤ k) (x : Fin k → ℚ) (s : ℚ) {i j : Fin k} (hij : i ≠ j) :
    Solvable (Λ (Function.update x i (x i + (s - x j))) (2 * x j - s)) → Solvable (Λ x s) := by
  intro h
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_two h01 hij
  rw [← solvable_Λ_comp x s σ]
  apply solvable_of_R01 hk
  have e0 : (x ∘ σ) ⟨0, by omega⟩ = x i := by simp [hσ0]
  have e1 : (x ∘ σ) ⟨1, by omega⟩ = x j := by simp [hσ1]
  have h0 : (⟨0, by omega⟩ : Fin k) = σ.symm i := by rw [← hσ0, Equiv.symm_apply_apply]
  rw [e0, e1, h0, ← Function.update_comp_equiv, solvable_Λ_comp]
  exact h

/-- **Midpoint**: pair `i` becomes `(x i + x j) / 2`. -/
theorem solvable_of_mid (hk : 3 ≤ k) (x : Fin k → ℚ) (s : ℚ) {i j : Fin k} (hij : i ≠ j) :
    Solvable (Λ (Function.update x i ((x i + x j) / 2)) (x i + s - x j)) → Solvable (Λ x s) := by
  intro h
  apply solvable_of_R hk x s hij
  set x' := Function.update x i (x i + (s - x j))
  refine solvable_of_reachable
    (step_move (x := Λ x' (2 * x j - s)) (i := .inr ()) (j := .inl (i, false)) (by simp)) ?_
  rw [← solvable_comp_swap _ (.inr ()) (.inl (i, true))]
  convert h using 1
  funext a
  rcases a with ⟨l, b⟩ | u
  · by_cases hl : l = i
    · subst hl
      cases b
      · simp [move, Equiv.swap_apply_def, x']; ring
      · simp [move, Equiv.swap_apply_def, x']; ring
    · simp [move, Equiv.swap_apply_def, x', hl]
  · simp [move, Equiv.swap_apply_def, x']; ring

/-- One nonzero pair `v` and the singleton `-2 v`: three moves finish. -/
theorem solvable_single (hk : 2 ≤ k) (a : Fin k) (v : ℚ) :
    Solvable (Λ (Pi.single a v) (-2 * v)) := by
  obtain ⟨b, hb⟩ : ∃ b : Fin k, b ≠ a := by
    by_cases h : a = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h⟩
  set X0 := Λ (Pi.single a v) (-2 * v)
  set X1 := move X0 (.inr ()) (.inl (b, false))
  set X2 := move X1 (.inr ()) (.inl (a, false))
  set X3 := move X2 (.inl (b, false)) (.inl (a, true))
  have r : Reachable X0 X3 :=
    ((step_move (by simp)).trans' (step_move (by simp))).trans' (step_move (by simp [hb]))
  refine solvable_of_reachable r (solvable_of_const (x := X3) ?_)
  have hz : ∀ q, X3 q = 0 := by
    rintro (⟨l, c⟩ | u)
    · by_cases hla : l = a
      · subst hla
        cases c <;> simp [X3, X2, X1, X0, move, hb, Ne.symm hb] <;> ring
      · by_cases hlb : l = b
        · subst hlb
          cases c <;> simp [X3, X2, X1, X0, move, hla] <;> ring
        · cases c <;> simp [X3, X2, X1, X0, move, hla, hlb]
    · simp [X3, X2, X1, X0, move, hb, Ne.symm hb]; ring
  intro p q
  rw [hz p, hz q]

/-! ### Centred integer paired lists -/

/-- Pairs `x`, singleton `-2 ∑ x`. -/
def St (x : Fin k → ℤ) : OddPos k → ℚ := Λ (fun i => (x i : ℚ)) (-2 * ∑ i, (x i : ℚ))

/-- The singleton of `St x`. -/
def S (x : Fin k → ℤ) : ℤ := -2 * ∑ i, x i

theorem sum_update (x : Fin k → ℤ) (i : Fin k) (v : ℤ) :
    ∑ l, Function.update x i v l = ∑ l, x l - x i + v := by
  rw [Finset.sum_update_of_mem (mem_univ i), Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i) x]
  ring

theorem cast_update (x : Fin k → ℤ) (i : Fin k) (v : ℤ) :
    (fun l => ((Function.update x i v l : ℤ) : ℚ)) = Function.update (fun l => (x l : ℚ)) i (v : ℚ) := by
  funext l
  by_cases h : l = i
  · subst h; simp
  · simp [h]

theorem St_eq (x : Fin k → ℤ) : St x = Λ (fun i => (x i : ℚ)) (S x : ℚ) := by
  simp only [St, S]; push_cast; rfl

theorem S_update (x : Fin k → ℤ) (i : Fin k) (v : ℤ) :
    S (Function.update x i v) = S x + 2 * x i - 2 * v := by
  simp only [S, sum_update]; ring

theorem St_update (x : Fin k → ℤ) (i : Fin k) (v : ℤ) :
    St (Function.update x i v) =
      Λ (Function.update (fun l => (x l : ℚ)) i (v : ℚ)) ((S x + 2 * x i - 2 * v : ℤ) : ℚ) := by
  rw [St_eq, cast_update, S_update]

/-- `R_ij` on centred integer lists. -/
theorem St_R (hk : 3 ≤ k) (x : Fin k → ℤ) {i j : Fin k} (hij : i ≠ j) :
    Solvable (St (Function.update x i (x i + (S x - x j)))) → Solvable (St x) := by
  intro h
  rw [St_eq]
  apply solvable_of_R hk _ _ hij
  rw [St_update] at h
  have e1 : ((x i + (S x - x j) : ℤ) : ℚ) = (x i : ℚ) + ((S x : ℚ) - x j) := by push_cast; ring
  have e2 : ((S x + 2 * x i - 2 * (x i + (S x - x j)) : ℤ) : ℚ) = 2 * (x j : ℚ) - S x := by
    push_cast; ring
  rw [e1, e2] at h
  exact h

/-- `x i ↦ x i + x j - x l` on centred integer lists. -/
theorem St_op1 (hk : 3 ≤ k) (x : Fin k → ℤ) {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l) :
    Solvable (St (Function.update x i (x i + x j - x l))) → Solvable (St x) := by
  intro h
  apply St_R hk x hij
  set x' := Function.update x i (x i + (S x - x j))
  apply St_R hk x' hil
  have hl : x' l = x l := by simp [x', Ne.symm hil]
  have hi : x' i = x i + (S x - x j) := by simp [x']
  have hS : S x' = 2 * x j - S x := by simp only [x', S_update]; ring
  have e : Function.update x' i (x' i + (S x' - x' l)) = Function.update x i (x i + x j - x l) := by
    rw [hl, hi, hS]
    simp only [x', Function.update_idem]
    congr 1; ring
  rw [e]; exact h

/-- `x i ↦ (x i + x j) / 2` on centred integer lists, when the sum is even. -/
theorem St_mid (hk : 3 ≤ k) (x : Fin k → ℤ) {i j : Fin k} (hij : i ≠ j) {m : ℤ}
    (hm : x i + x j = 2 * m) :
    Solvable (St (Function.update x i m)) → Solvable (St x) := by
  intro h
  rw [St_eq]
  apply solvable_of_mid hk _ _ hij
  rw [St_update] at h
  have hq : ((x i : ℚ) + x j) = 2 * m := by exact_mod_cast hm
  have e1 : ((x i : ℚ) + x j) / 2 = (m : ℚ) := by rw [hq]; ring
  have e2 : ((S x + 2 * x i - 2 * m : ℤ) : ℚ) = (x i : ℚ) + S x - x j := by
    push_cast; linear_combination hq
  rw [e1, ← e2]
  exact h

theorem St_single (hk : 2 ≤ k) (a : Fin k) (v : ℤ) : Solvable (St (Pi.single a v)) := by
  have h := solvable_single hk a (v : ℚ)
  rw [St_eq]
  have e1 : (fun l => (((Pi.single a v : Fin k → ℤ) l : ℤ) : ℚ)) = Pi.single a (v : ℚ) := by
    funext l; by_cases hl : l = a
    · subst hl; simp
    · simp [hl]
  have e2 : S (Pi.single a v : Fin k → ℤ) = -2 * v := by simp [S]
  rw [e1, e2]
  push_cast
  exact h

end PairwiseAveragingFull

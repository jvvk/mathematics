import LeanProofs.Commutator84.Cycles

/-!
# Section 4, Step 1: removing the parity condition

A tuple is `(π, A, B, ε, δ)`: a permutation `π` of `[n]`, sets `A`, `B` with `|A| + |B| = n + 1`, and two signs on each
cycle of `π`, written as functions on the points that are constant along `π` (`true` is the sign `-1`). The two
auxiliary permutations `σ`, `τ` are counted by their number, `(|A| - 1)! (|B| - 1)!` (`wtE`).

* `O n` counts the tuples in which every cycle meets `A` and `B` in an odd number of points; the pair `(ε, δ)` on a
  cycle is its decoration, one of four. This is the note's `O_n`.
* `E n` is the signed size of all tuples, with sign `∏_C ε_C^{|A ∩ C| + 1} δ_C^{|B ∩ C| + 1}` (`sgnE`); the product
  over cycles is taken at the least point of each cycle (`IsRep`).

`E_eq_O` is Step 1: if some cycle meets `A` or `B` evenly, take the one with the smallest least element and flip `ε`
on it if `|A ∩ C|` is even, otherwise `δ`. This reverses the sign and is an involution; the unpaired tuples are those
counted by `O n`, each with sign `+1`.
-/

namespace Commutator84

open Finset Equiv Equiv.Perm

/-- `±1` from a Boolean: `true` is `-1`. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

lemma sgn_pow_even (b : Bool) {k : ℕ} (hk : Even k) : sgn b ^ k = 1 := by
  cases b <;> simp [sgn, hk.neg_one_pow]

variable {n : ℕ}

/-- A tuple `(π, A, B, ε, δ)`. -/
abbrev Tup (n : ℕ) := Perm (Fin n) × Finset (Fin n) × Finset (Fin n) × (Fin n → Bool) × (Fin n → Bool)

namespace Tup
variable (t : Tup n)
def π : Perm (Fin n) := t.1
def A : Finset (Fin n) := t.2.1
def B : Finset (Fin n) := t.2.2.1
def ε : Fin n → Bool := t.2.2.2.1
def δ : Fin n → Bool := t.2.2.2.2
end Tup

/-- `x` is the least point of its cycle. -/
def IsRep (π : Perm (Fin n)) (x : Fin n) : Prop := ∀ y ∈ cyc π x, x ≤ y

instance (π : Perm (Fin n)) : DecidablePred (IsRep π) := fun _ => by unfold IsRep; infer_instance

/-- The signs are constant along `π`, and `|A| + |B| = n + 1`. -/
def Consistent (t : Tup n) : Prop :=
  (∀ x, t.ε (t.π x) = t.ε x) ∧ (∀ x, t.δ (t.π x) = t.δ x) ∧ t.A.card + t.B.card = n + 1

/-- The cycle through `x` meets `A` and `B` oddly. -/
def OddAt (t : Tup n) (x : Fin n) : Prop := Odd (t.A ∩ cyc t.π x).card ∧ Odd (t.B ∩ cyc t.π x).card

/-- Every cycle meets `A` and `B` oddly. -/
def Good (t : Tup n) : Prop := ∀ x, OddAt t x

instance : DecidablePred (Consistent (n := n)) := fun _ => by unfold Consistent; infer_instance
instance (t : Tup n) : DecidablePred (OddAt t) := fun _ => by unfold OddAt; infer_instance
instance : DecidablePred (Good (n := n)) := fun _ => by unfold Good; infer_instance

/-- The number of choices of the two auxiliary permutations. -/
def wtE (t : Tup n) : ℤ := ((t.A.card - 1).factorial * (t.B.card - 1).factorial : ℕ)

/-- The factor of the cycle through `x`, taken at its least point. -/
def sgnAt (t : Tup n) (x : Fin n) : ℤ :=
  if IsRep t.π x then sgn (t.ε x) ^ ((t.A ∩ cyc t.π x).card + 1) * sgn (t.δ x) ^ ((t.B ∩ cyc t.π x).card + 1)
  else 1

/-- The sign `∏_C ε_C^{|A ∩ C| + 1} δ_C^{|B ∩ C| + 1}`. -/
def sgnE (t : Tup n) : ℤ := ∏ x, sgnAt t x

/-- The note's `O_n`. -/
def O (n : ℕ) : ℤ := ∑ t ∈ univ.filter (fun t : Tup n => Consistent t ∧ Good t), wtE t

/-- The signed set `𝓔_n` of Step 1. -/
def E (n : ℕ) : ℤ := ∑ t ∈ univ.filter (fun t : Tup n => Consistent t), sgnE t * wtE t

/-! ## Cycles and their least points -/

lemma cyc_eq_of_mem {π : Perm (Fin n)} {x y : Fin n} (h : y ∈ cyc π x) : cyc π y = cyc π x := by
  rw [mem_cyc] at h
  ext z; rw [mem_cyc, mem_cyc]
  exact ⟨fun h' => h.trans h', fun h' => h.symm.trans h'⟩

lemma mem_cyc_self (π : Perm (Fin n)) (x : Fin n) : x ∈ cyc π x := mem_cyc.2 (SameCycle.refl _ _)

lemma apply_mem_cyc_iff {π : Perm (Fin n)} {x y : Fin n} : π y ∈ cyc π x ↔ y ∈ cyc π x := by
  rw [mem_cyc, mem_cyc, sameCycle_apply_right]

lemma isRep_unique {π : Perm (Fin n)} {x y : Fin n} (hx : IsRep π x) (hy : IsRep π y) (h : y ∈ cyc π x) :
    x = y :=
  le_antisymm (hx y h) (hy x (by rw [cyc_eq_of_mem h]; exact mem_cyc_self _ _))

lemma sgnE_good {t : Tup n} (h : Good t) : sgnE t = 1 := by
  refine Finset.prod_eq_one fun x _ => ?_
  unfold sgnAt
  split_ifs
  · rw [sgn_pow_even _ (h x).1.add_one, sgn_pow_even _ (h x).2.add_one, mul_one]
  · rfl

/-! ## The involution -/

/-- The least point lying on a cycle that meets `A` or `B` evenly. -/
def x0 (t : Tup n) (h : ¬ Good t) : Fin n :=
  (univ.filter fun x => ¬ OddAt t x).min' (by
    simp only [Good, not_forall] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, by simp [hx]⟩)

lemma x0_bad (t : Tup n) (h : ¬ Good t) : ¬ OddAt t (x0 t h) := by
  have := min'_mem (univ.filter fun x => ¬ OddAt t x) (by
    simp only [Good, not_forall] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, by simp [hx]⟩)
  simpa [x0] using this

lemma x0_le (t : Tup n) (h : ¬ Good t) {x : Fin n} (hx : ¬ OddAt t x) : x0 t h ≤ x :=
  min'_le _ _ (by simpa using hx)

lemma oddAt_congr (t : Tup n) {x y : Fin n} (h : y ∈ cyc t.π x) : OddAt t y ↔ OddAt t x := by
  unfold OddAt; rw [cyc_eq_of_mem h]

lemma isRep_x0 (t : Tup n) (h : ¬ Good t) : IsRep t.π (x0 t h) := fun y hy =>
  x0_le t h (by rw [oddAt_congr t hy]; exact x0_bad t h)

/-- Flip `b` on the points of `C`. -/
def flipOn (C : Finset (Fin n)) (b : Fin n → Bool) : Fin n → Bool := fun y => if y ∈ C then !b y else b y

/-- The involution of Step 1. -/
def step1 (t : Tup n) (h : ¬ Good t) : Tup n :=
  if Even (t.A ∩ cyc t.π (x0 t h)).card then (t.π, t.A, t.B, flipOn (cyc t.π (x0 t h)) t.ε, t.δ)
  else (t.π, t.A, t.B, t.ε, flipOn (cyc t.π (x0 t h)) t.δ)

lemma step1_π (t : Tup n) (h : ¬ Good t) : (step1 t h).π = t.π := by unfold step1; split_ifs <;> rfl
lemma step1_A (t : Tup n) (h : ¬ Good t) : (step1 t h).A = t.A := by unfold step1; split_ifs <;> rfl
lemma step1_B (t : Tup n) (h : ¬ Good t) : (step1 t h).B = t.B := by unfold step1; split_ifs <;> rfl

lemma oddAt_step1 (t : Tup n) (h : ¬ Good t) (x : Fin n) : OddAt (step1 t h) x ↔ OddAt t x := by
  unfold OddAt; rw [step1_π, step1_A, step1_B]

lemma not_good_step1 (t : Tup n) (h : ¬ Good t) : ¬ Good (step1 t h) := by
  unfold Good; simp only [oddAt_step1]; exact h

lemma x0_step1 (t : Tup n) (h : ¬ Good t) : x0 (step1 t h) (not_good_step1 t h) = x0 t h := by
  unfold x0; congr 1; ext x; simp [oddAt_step1]

lemma flipOn_flipOn (C : Finset (Fin n)) (b : Fin n → Bool) : flipOn C (flipOn C b) = b := by
  funext y; unfold flipOn; split_ifs <;> simp

lemma flipOn_const {π : Perm (Fin n)} {C : Finset (Fin n)} (hC : ∀ y, π y ∈ C ↔ y ∈ C) {b : Fin n → Bool}
    (hb : ∀ x, b (π x) = b x) (x : Fin n) : flipOn C b (π x) = flipOn C b x := by
  simp only [flipOn, hC x, hb x]

lemma step1_step1 (t : Tup n) (h : ¬ Good t) : step1 (step1 t h) (not_good_step1 t h) = t := by
  have hx := x0_step1 t h
  obtain ⟨π, A, B, ε, δ⟩ := t
  unfold step1 at hx ⊢
  by_cases he : Even (A ∩ cyc π (x0 (π, A, B, ε, δ) h)).card
  · simp only [Tup.π, Tup.A, Tup.B, Tup.ε, Tup.δ, he, ↓reduceIte] at hx ⊢
    rw [hx]; simp [he, flipOn_flipOn]
  · simp only [Tup.π, Tup.A, Tup.B, Tup.ε, Tup.δ, he, ↓reduceIte] at hx ⊢
    rw [hx]; simp [he, flipOn_flipOn]

lemma consistent_step1 (t : Tup n) (h : ¬ Good t) (hc : Consistent t) : Consistent (step1 t h) := by
  have hC : ∀ y, t.π y ∈ cyc t.π (x0 t h) ↔ y ∈ cyc t.π (x0 t h) := fun y => apply_mem_cyc_iff
  obtain ⟨h1, h2, h3⟩ := hc
  unfold step1
  split_ifs
  · exact ⟨flipOn_const hC h1, h2, h3⟩
  · exact ⟨h1, flipOn_const hC h2, h3⟩

lemma sgnAt_step1_of_ne (t : Tup n) (h : ¬ Good t) {x : Fin n} (hx : x ≠ x0 t h) :
    sgnAt (step1 t h) x = sgnAt t x := by
  unfold sgnAt
  rw [step1_π, step1_A, step1_B]
  split_ifs with hr
  · have hnot : x ∉ cyc t.π (x0 t h) := fun hm => hx (isRep_unique (isRep_x0 t h) hr hm).symm
    unfold step1
    split_ifs <;> simp [Tup.ε, Tup.δ, flipOn, hnot]
  · rfl

lemma sgnAt_step1_x0 (t : Tup n) (h : ¬ Good t) : sgnAt (step1 t h) (x0 t h) = -sgnAt t (x0 t h) := by
  have hbad := x0_bad t h
  unfold sgnAt
  rw [step1_π, step1_A, step1_B]
  simp only [isRep_x0 t h, ↓reduceIte]
  unfold step1
  split_ifs with he
  · simp only [Tup.ε, Tup.δ, flipOn, mem_cyc_self, ↓reduceIte, sgn_not]
    rw [(he.add_one).neg_pow]; ring
  · have hB : Even (t.B ∩ cyc t.π (x0 t h)).card := by
      unfold OddAt at hbad
      rw [Nat.not_even_iff_odd] at he
      exact Nat.not_odd_iff_even.1 fun hB => hbad ⟨he, hB⟩
    simp only [Tup.ε, Tup.δ, flipOn, mem_cyc_self, ↓reduceIte, sgn_not]
    rw [(hB.add_one).neg_pow]; ring

lemma sgnE_step1 (t : Tup n) (h : ¬ Good t) : sgnE (step1 t h) = -sgnE t := by
  unfold sgnE
  rw [← Finset.mul_prod_erase _ _ (mem_univ (x0 t h)), ← Finset.mul_prod_erase _ _ (mem_univ (x0 t h)),
    sgnAt_step1_x0, Finset.prod_congr rfl fun x hx => sgnAt_step1_of_ne t h (ne_of_mem_erase hx)]
  ring

lemma wtE_step1 (t : Tup n) (h : ¬ Good t) : wtE (step1 t h) = wtE t := by
  unfold wtE; rw [step1_A, step1_B]

/-- **Step 1.** The signed size of `𝓔_n` is `O_n`. -/
theorem E_eq_O (n : ℕ) : E n = O n := by
  unfold E O
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun t : Tup n => Good t), Finset.filter_filter]
  have hbad : ∑ t ∈ (univ.filter fun t : Tup n => Consistent t).filter (fun t => ¬ Good t), sgnE t * wtE t = 0 := by
    refine Finset.sum_involution (fun t ht => step1 t (mem_filter.1 ht).2) ?_ ?_ ?_ ?_
    · intro t ht
      rw [sgnE_step1, wtE_step1]; ring
    · intro t ht _ heq
      have h := (mem_filter.1 ht).2
      have := congrArg (fun s => sgnE s) heq
      simp only [sgnE_step1] at this
      have h0 : sgnE t = 0 := by linarith
      have : sgnE t ≠ 0 := by
        unfold sgnE
        refine Finset.prod_ne_zero_iff.2 fun x _ => ?_
        unfold sgnAt; split_ifs
        · cases t.ε x <;> cases t.δ x <;> simp [sgn]
        · exact one_ne_zero
      exact this h0
    · intro t ht
      obtain ⟨hc, hg⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, consistent_step1 t hg (mem_filter.1 hc).2⟩,
        not_good_step1 t hg⟩
    · intro t ht
      exact step1_step1 t _
  rw [hbad, add_zero]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [sgnE_good (mem_filter.1 ht).2.2, one_mul]

end Commutator84

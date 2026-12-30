import LeanProofs.SortTime.Definitions

/-! Stable sorting, permanent prefixes, and zero witnesses. -/
namespace SortTime
noncomputable section
variable {m n : ℕ}

def perm (A : Mat m n) := Tuple.sort fun i => toLex (A i)

def Front (A : Mat m n) (r : ℕ) : Prop :=
  ∀ i j, i.val < r → i < j → toLex (A i) ≤ toLex (A j)

def Cut (A : Mat m n) (r : ℕ) : Prop :=
  ∀ i j, i < j → ∀ k : Fin n, k.val < r → (∀ l < k, A i l = A j l) → A i k ≤ A j k

def Holds (A : Mat m n) (r : ℕ) : Prop :=
  ∀ i : Fin m, i.val < r → perm A i = i

theorem sorted (A : Mat m n) : Monotone (fun i => toLex (rowSort A i)) :=
  Tuple.monotone_sort (fun i => toLex (A i))

theorem sorted_cut (A : Mat m n) (r : ℕ) : Cut (rowSort A) r :=
  fun _ _ h _ _ he => Pi.apply_le_of_toLex (sorted A h.le) he

theorem front_holds {A : Mat m n} {r : ℕ} (h : Front A r) : Holds A r := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    let σ := perm A
    have small : ∀ k < i, σ k = k := fun k hk => ih k hk (by omega)
    have h1 : i ≤ σ i := by
      by_contra! hlt
      exact hlt.ne (σ.injective (small _ hlt))
    rcases h1.eq_or_lt with e|hl
    · exact e.symm
    obtain ⟨j, hj⟩ := σ.surjective i
    have hij : i < j := by
      rcases lt_trichotomy j i with hj'|rfl|hj'
      · exact False.elim (hj'.ne ((small j hj').symm.trans hj))
      · exact False.elim (hl.ne hj.symm)
      · exact hj'
    have hle : toLex (A (σ i)) ≤ toLex (A (σ j)) := sorted A hij.le
    have he : toLex (A (σ i)) = toLex (A (σ j)) :=
      le_antisymm hle (by rw [hj]; exact h i _ hi hl)
    have stable := (Tuple.eq_sort_iff.mp (show σ = Tuple.sort (fun i => toLex (A i)) from rfl)).2
    have hh : σ i ≤ σ j := stable hij.le he
    exact le_antisymm (hh.trans hj.le) h1

theorem holds_cut {A : Mat m n} {r : ℕ} (h : Holds A r) (hc : Cut (tr A) r) :
    Cut (tr (rowSort A)) r := by
  intro i j hij k hk he
  change A (perm A k) i ≤ A (perm A k) j
  rw [h k hk]
  apply hc i j hij k hk
  intro l hl
  have e : A (perm A l) i = A (perm A l) j := he l hl
  rwa [h l (by omega)] at e

theorem advance {A : Mat m n} {r : ℕ} (hs : Monotone (fun i => toLex (A i)))
    (hc : Cut (tr A) r) : Front (colSort A) (r + 1) := by
  intro i j hi hij
  let σ := perm (tr A)
  by_contra! hrev
  obtain ⟨b, hb, hbad⟩ := hrev
  change A j (σ b) < A i (σ b) at hbad
  have hlt : toLex (A i) < toLex (A j) := by
    apply lt_of_le_of_ne (hs hij.le)
    intro he
    exact hbad.ne (congrFun (congrArg ofLex he) (σ b)).symm
  obtain ⟨a, ha, hgood⟩ := hlt
  change A i a < A j a at hgood
  have hab : a < σ b := by
    rcases lt_trichotomy a (σ b) with h|e|h
    · exact h
    · subst a; exact False.elim (asymm hgood hbad)
    · exact False.elim (hbad.ne (ha _ h).symm)
  obtain ⟨c, rfl⟩ := σ.surjective a
  have hbc : b < c := by
    rcases lt_trichotomy c b with h|e|h
    · exact False.elim (hgood.ne (hb c h).symm)
    · subst c; exact False.elim (lt_irrefl _ hab)
    · exact h
  have hcol : toLex (tr A (σ b)) ≤ toLex (tr A (σ c)) :=
    sorted (tr A) hbc.le
  have he : ∀ l < i, tr A (σ b) l = tr A (σ c) l := by
    intro l
    induction l using WellFoundedLT.induction with
    | ind l ih =>
      intro hl
      have he' : ∀ k < l, tr A (σ b) k = tr A (σ c) k :=
        fun k hk => ih k hk (hk.trans hl)
      exact le_antisymm (Pi.apply_le_of_toLex hcol he')
        (hc _ _ hab l (by omega) fun k hk => (he' k hk).symm)
  have hh : A i (σ b) ≤ A i (σ c) := Pi.apply_le_of_toLex hcol he
  cases e : A i (σ b) with
  | false => rw [e] at hbad; exact (not_lt_of_ge bot_le) hbad
  | true =>
    have hx := hh.trans_lt hgood
    rw [e] at hx
    exact (not_lt_of_ge le_top) hx

def R (A : Mat m n) (k : ℕ) := seq A (2 * k + 1)
def C (A : Mat m n) (k : ℕ) := seq A (2 * k + 2)

theorem R_eq (A : Mat m n) (k : ℕ) : R A k = rowSort (seq A (2 * k)) := by
  simp [R, seq]

theorem C_eq (A : Mat m n) (k : ℕ) : C A k = colSort (R A k) := by
  simp [C, R, seq, Nat.add_mod]

theorem R_next (A : Mat m n) (k : ℕ) : R A (k + 1) = rowSort (C A k) := by
  rw [R_eq, Nat.mul_add, Nat.mul_one]; rfl

theorem row_permanence (A : Mat m n) (k : ℕ) : Holds (C A k) (k + 1) := by
  apply front_holds
  rw [C_eq]
  apply advance
  · rw [R_eq]; exact sorted _
  induction k with
  | zero => intro i j _ l hl; omega
  | succ k ih =>
    rw [R_next]
    apply holds_cut
    · rw [C_eq]
      exact front_holds (advance (by rw [R_eq]; exact sorted _) ih)
    · rw [C_eq]; exact sorted_cut (tr (R A k)) _

theorem col_permanence (A : Mat m n) (k : ℕ) : Holds (tr (R A (k + 1))) (k + 1) := by
  rw [R_next]
  apply front_holds
  apply advance (A := tr (C A k))
  · rw [C_eq]; exact sorted (tr (R A k))
  induction k with
  | zero => intro i j _ l hl; omega
  | succ k ih =>
    rw [C_eq]
    apply holds_cut (A := tr (R A (k + 1)))
    · rw [R_next]
      apply front_holds
      apply advance (A := tr (C A k)) _ ih
      rw [C_eq]; exact sorted (tr (R A k))
    · rw [R_eq]; exact sorted_cut _ _

def Witness (A : Mat m n) (r : ℕ) : Prop :=
  ∀ i j : Fin m, i.val < r → i < j →
    ∃ a, (∀ l ≤ i, A l a = false) ∧ A j a = true

theorem witness_move (A : Mat m n) {r : ℕ} (h : Witness A r) :
    Witness (colSort A) r := by
  intro i j hi hij
  obtain ⟨a, h0, h1⟩ := h i j hi hij
  obtain ⟨b, rfl⟩ := (perm (tr A)).surjective a
  exact ⟨b, h0, h1⟩

theorem witness_pair {A : Mat m n} {i j : Fin m} {a : Fin n}
    (h0 : ∀ l ≤ i, A l a = false) (h1 : A j a = true)
    (hs : Monotone (fun k => toLex (tr A k))) : toLex (A i) < toLex (A j) := by
  apply lt_of_not_ge
  intro h
  have hi : ∀ l ≤ i, ∀ b ≤ a, A l b = false := by
    intro l
    induction l using WellFoundedLT.induction with
    | ind l ih =>
      intro hl b hb
      have he : ∀ k < l, tr A b k = tr A a k :=
        fun k hk => (ih k hk (hk.le.trans hl) b hb).trans (h0 k (hk.le.trans hl)).symm
      exact le_bot_iff.mp ((Pi.apply_le_of_toLex (hs hb) he).trans (h0 l hl).le)
  have hj : ∀ b ≤ a, A j b = false := by
    intro b
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      intro hb
      have he : ∀ k < b, A j k = A i k :=
        fun k hk => (ih k hk (hk.le.trans hb)).trans (hi i le_rfl k (hk.le.trans hb)).symm
      exact le_bot_iff.mp ((Pi.apply_le_of_toLex h he).trans (hi i le_rfl b hb).le)
  exact Bool.false_ne_true ((hj a le_rfl).symm.trans h1)

theorem witness_step {A : Mat m n} {r : ℕ} (h : Witness A r) :
    Holds (colSort A) r ∧ Witness (rowSort (colSort A)) r := by
  have hw := witness_move A h
  have hh : Holds (colSort A) r := by
    apply front_holds
    intro i j hi hij
    obtain ⟨a, h0, h1⟩ := hw i j hi hij
    exact (witness_pair h0 h1 (sorted (tr A))).le
  refine ⟨hh, ?_⟩
  intro i j hi hij
  let σ := perm (colSort A)
  have hl : i < σ j := by
    by_contra! he
    have e : σ j = j := σ.injective (show σ (σ j) = σ j from hh _ (by omega))
    exact hij.not_ge (e.ge.trans he)
  obtain ⟨a, h0, h1⟩ := hw i _ hi hl
  refine ⟨a, fun l he => ?_, h1⟩
  change colSort A (perm (colSort A) l) a = false
  rw [hh l (by omega)]
  exact h0 l he

theorem row_witness {A : Mat m n} {r k : ℕ} (h : Witness (R A k) r) (s : ℕ) :
    Witness (R A (k + s)) r ∧ Holds (C A (k + s)) r := by
  suffices hw : Witness (R A (k + s)) r from ⟨hw, by rw [C_eq]; exact (witness_step hw).1⟩
  induction s with
  | zero => exact h
  | succ s ih => rw [← Nat.add_assoc, R_next, C_eq]; exact (witness_step ih).2

theorem col_witness {A : Mat m n} {r k : ℕ} (h : Witness (tr (seq A (2 * k))) r) (s : ℕ) :
    Witness (tr (seq A (2 * (k + s)))) r ∧ Holds (tr (R A (k + s))) r := by
  suffices hw : Witness (tr (seq A (2 * (k + s)))) r from
    ⟨hw, by rw [R_eq]; exact (witness_step hw).1⟩
  induction s with
  | zero => exact h
  | succ s ih =>
    rw [← Nat.add_assoc, Nat.mul_add, Nat.mul_one]
    change Witness (tr (C A (k + s))) r
    rw [C_eq, R_eq]
    exact (witness_step ih).2

end
end SortTime

import SawBound.Certificate
import SawBound.Strips

/-! Base 2^144, least significant digit first. Arithmetic on whole tables
is justified digit by digit. All bounds below are on the first 2304 digits. -/
namespace SawBound.Pack
open Finset
def radix : ℕ := 2^144
def cap64 : ℕ := 2^64
def slot (x i : ℕ) := (x >>> (144*i)) &&& (radix-1)
def idx (g : Gap) := g.2.val + 48*g.1.val
theorem idx_lt (g : Gap) : idx g < 2304 := by unfold idx; omega
def entry (x : ℕ) (g : Gap) := slot x (idx g)
def Small (x : ℕ) := ∀ i < 2304, slot x i < cap64

theorem slot_eq (x i : ℕ) : slot x i = x / radix^i % radix := by
  rw [slot,Nat.shiftRight_eq_div_pow,radix,Nat.and_two_pow_sub_one_eq_mod,pow_mul]

theorem slot_and (x y i : ℕ) : slot (x &&& y) i = slot x i &&& slot y i := by
  have e (k : ℕ) : (x &&& y) >>> k = x >>> k &&& y >>> k := by
    apply Nat.eq_of_testBit_eq
    simp [Nat.testBit_and,Nat.testBit_shiftRight]
  simp only [slot,e,radix,Nat.and_two_pow_sub_one_eq_mod,Nat.and_mod_two_pow]

theorem slot_zero (i : ℕ) : slot 0 i = 0 := by simp [slot_eq]

-- No carries up to and including position n.
theorem add_slot {x y n : ℕ} (h : ∀ i ≤ n, slot x i + slot y i < radix) :
    slot (x+y) n = slot x n + slot y n := by
  have aux (k : ℕ) (hk : k ≤ n) :
      (x+y)/radix^k = x/radix^k + y/radix^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega),← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul]
      have hh := h k (by omega)
      simp only [slot_eq] at hh
      generalize x / radix ^ k = a, y / radix ^ k = b at *
      have e : a+b = a%radix + b%radix + radix*(a/radix+b/radix) := by
        rw [mul_add]; have := Nat.mod_add_div a radix; have := Nat.mod_add_div b radix; omega
      rw [e,Nat.add_mul_div_left _ _ (by decide : 0 < radix),Nat.div_eq_of_lt hh,zero_add]
  have hh := h n le_rfl
  simp only [slot_eq] at hh ⊢
  rw [aux n le_rfl,Nat.add_mod,Nat.mod_eq_of_lt hh]

theorem mul_slot {a x n : ℕ} (h : ∀ i ≤ n, a * slot x i < radix) :
    slot (a*x) n = a * slot x n := by
  have aux (k : ℕ) (hk : k ≤ n) : (a*x)/radix^k = a*(x/radix^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega),← Nat.div_div_eq_div_mul]
      have hh := h k (by omega)
      simp only [slot_eq] at hh
      generalize x / radix ^ k = b at *
      have e : a*b = a*(b%radix) + radix*(a*(b/radix)) := by
        conv => lhs; rw [← Nat.mod_add_div b radix]
        ring
      rw [e,Nat.add_mul_div_left _ _ (by decide : 0 < radix),Nat.div_eq_of_lt hh,zero_add]
  have hh := h n le_rfl
  simp only [slot_eq] at hh ⊢
  rw [aux n le_rfl,← Nat.mul_mod_mod,Nat.mod_eq_of_lt hh]

theorem sum_slot {α : Type} {f : α → ℕ} {s : Finset α} {n : ℕ}
    (h : ∀ i ≤ n, (∑ j ∈ s, slot (f j) i) < radix) :
    slot (∑ j ∈ s, f j) n = ∑ j ∈ s, slot (f j) n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp [slot_zero]
  | @insert j s hj ih =>
    simp only [sum_insert hj] at h ⊢
    have e (i) (hi : i ≤ n) := ih (n := i) (fun k hk =>
      lt_of_le_of_lt (Nat.le_add_left _ _) (h k (by omega)))
    rw [add_slot (fun i hi => by rw [e i hi]; exact h i hi),e n le_rfl]

def onesN (n : ℕ) := ((1 <<< (144*n))-1)/(radix-1)
def ones := onesN 2304
theorem ones_succ (n : ℕ) : onesN (n+1) = 1 + radix * onesN n := by
  have e (k : ℕ) : onesN k = (radix^k-1)/(radix-1) := by
    simp [onesN,Nat.shiftLeft_eq,radix,pow_mul]
  have h : 0 < radix := by decide
  have g : 0 < radix-1 := by decide
  have hmul (k : ℕ) : (radix-1)*onesN k = radix^k-1 := by
    rw [e,Nat.mul_div_cancel' (show radix-1 ∣ radix^k-1 by simpa using Nat.sub_dvd_pow_sub_pow radix 1 k)]
  apply Nat.eq_of_mul_eq_mul_left g
  rw [hmul,mul_add,mul_one,mul_left_comm _ radix,hmul,pow_succ',Nat.mul_sub,mul_one]
  have := Nat.mul_le_mul_left radix (show 1 ≤ radix^n from Nat.one_le_pow _ _ h)
  omega

theorem slot_onesN (n i : ℕ) (hi : i < n) : slot (onesN n) i = 1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [ones_succ,slot_eq]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left]; decide
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0 < radix),
        Nat.div_eq_of_lt (by decide : 1 < radix),zero_add,← slot_eq]
      exact ih i (by omega)

theorem spread {a i : ℕ} (ha : a < radix) (hi : i < 2304) : slot (a*ones) i = a := by
  have e (k) (hk : k ≤ i) : slot ones k = 1 := slot_onesN _ _ (by omega)
  rw [mul_slot (fun k hk => by rw [e k hk,mul_one]; exact ha),e i le_rfl,mul_one]

def fits (b x : ℕ) : Bool := x &&& ((b-1)*ones) == x
theorem fits_spec {b x : ℕ} (hb : 0 < b) (hr : b ≤ radix) (h : fits b x)
    (i : ℕ) (hi : i < 2304) : slot x i < b := by
  have e := congrArg (fun z => slot z i) (beq_iff_eq.mp h)
  rw [slot_and,spread (by omega) hi] at e
  exact lt_of_le_of_lt (e ▸ Nat.and_le_right (n := slot x i) (m := b-1) : slot x i ≤ b-1) (by omega)

theorem small {x : ℕ} (h : fits cap64 x) : Small x :=
  fits_spec (by decide : 0 < cap64) (by decide) h

-- b-a is a proposed nonnegative digitwise difference. Check its size and
-- the full equality a + (b-a) = b before reading the inequality.
def leTest (a b : ℕ) : Bool := (a + (b-a) == b) && fits (2^140) (b-a)
theorem le_spec {a b : ℕ} (h : leTest a b) {i : ℕ} (hi : i < 2304)
    (ha : ∀ k ≤ i, slot a k < 2^140) : slot a i ≤ slot b i := by
  obtain ⟨e,hf⟩ := Bool.and_eq_true_iff.mp h
  have hw := fits_spec (by decide : 0 < 2^140) (by decide) hf
  have he := congrArg (fun z => slot z i) (beq_iff_eq.mp e)
  rw [add_slot (fun k hk => by
    have := hw k (by omega)
    have := ha k hk
    unfold radix
    omega)] at he
  omega
end SawBound.Pack

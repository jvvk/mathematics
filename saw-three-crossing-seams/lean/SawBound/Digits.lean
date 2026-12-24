import SawBound.Tests
namespace SawBound.Pack
open Finset

def Rep (x b : ℕ) (f : ℕ → ℕ) := ∀ i < 2304, slot x i = f i ∧ f i < b

variable {x y b c a : ℕ} {f g : ℕ → ℕ}
theorem Small.rep (h : Small x) : Rep x cap64 (slot x) := fun i hi => ⟨rfl,h i hi⟩
theorem ok_small {z : Box} (h : ok z) : Small z.lo ∧ Small z.hi := by
  obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨small hl,small hh⟩

theorem Rep.plus (h : Rep x b f) (k : Rep y c g) (hb : b+c ≤ radix) :
    Rep (x+y) (b+c) (fun i => f i + g i) := by
  intro i hi
  have e (j) (hj : j ≤ i) : slot x j + slot y j < radix := by
    obtain ⟨r,s⟩ := h j (by omega)
    obtain ⟨t,u⟩ := k j (by omega)
    omega
  rw [add_slot e,(h i hi).1,(k i hi).1]
  exact ⟨rfl, Nat.add_lt_add (h i hi).2 (k i hi).2⟩

theorem Rep.times (h : Rep x b f) (ha : a < c) (hb : c*b ≤ radix) :
    Rep (a*x) (c*b) (fun i => a*f i) := by
  intro i hi
  have e (j) (hj : j ≤ i) : a * slot x j < c*b := by
    obtain ⟨r,s⟩ := h j (by omega)
    rw [r]
    exact Nat.mul_lt_mul_of_lt_of_lt ha s
  rw [mul_slot (fun j hj => (e j hj).trans_le hb)]
  exact ⟨by rw [(h i hi).1],Nat.mul_lt_mul_of_lt_of_lt ha (h i hi).2⟩

theorem Rep.le (h : Rep x b f) (k : Rep y c g) (hb : b ≤ 2^140) (e : leTest x y)
    (i : ℕ) (hi : i < 2304) : f i ≤ g i := by
  rw [← (h i hi).1,← (k i hi).1]
  apply le_spec e hi
  intro j hj
  obtain ⟨_,_⟩ := h j (by omega)
  omega

theorem products {s : Finset ℕ} {a v : ℕ → ℕ} (hs : s.card ≤ 17)
    (ha : ∀ j ∈ s, a j < cap64) (hv : ∀ j ∈ s, Small (v j)) :
    Rep (∑ j ∈ s, a j*v j) (2^134) (fun i => ∑ j ∈ s, a j * slot (v j) i) := by
  have p (j) (hj : j ∈ s) := (hv j hj).rep.times (ha j hj) (by decide)
  have e (i) (hi : i < 2304) :
      (∑ j ∈ s, slot (a j*v j) i) = ∑ j ∈ s, a j * slot (v j) i :=
    sum_congr rfl fun j hj => (p j hj i hi).1
  have bnd (i) (hi : i < 2304) : (∑ j ∈ s, slot (a j*v j) i) < 2^134 := calc
    _ ≤ ∑ _j ∈ s, cap64*cap64 := by rw [e i hi]; exact sum_le_sum fun j hj => (p j hj i hi).2.le
    _ = s.card*(cap64*cap64) := by simp
    _ ≤ 17*(cap64*cap64) := Nat.mul_le_mul_right _ hs
    _ < 2^134 := by decide
  intro i hi
  dsimp only
  rw [sum_slot (fun j hj => (bnd j (by omega)).trans (by decide : 2^134 < radix)),← e i hi]
  exact ⟨rfl,bnd i hi⟩

theorem cut_digits {l r z : Box} {t : ℕ} {lo hi : ℕ → ℕ}
    (hl : ok l) (hz : ok z) (hr : Rep r.lo (2^134) lo) (hr' : Rep r.hi (2^134) hi)
    (ht : cutTest l r z t) (i : ℕ) (hi' : i < 2304) :
    (slot z.lo i = 0 ∨ S*slot z.lo i + hi i ≤ S*slot l.lo i) ∧
    S*slot l.hi i ≤ S*slot z.hi i + lo i := by
  simp only [cutTest,Bool.and_eq_true,beq_iff_eq] at ht
  obtain ⟨⟨⟨hmask,hzero⟩,h₁⟩,h₂⟩ := ht
  have hm : Rep t 2 (slot t) :=
    fun k hk => ⟨rfl,fits_spec (by decide : 0 < 2) (by decide) hmask k hk⟩
  have prod {n : ℕ} (h : Small n) := h.rep.times (by decide : S < cap64) (by decide)
  obtain ⟨a,b⟩ := ok_small hl
  obtain ⟨c,d⟩ := ok_small hz
  refine ⟨?_, (prod b).le ((prod d).plus hr (by decide)) (by decide) h₂ i hi'⟩
  by_cases h : slot t i = 0
  · have he := ((prod c).plus hr' (by decide)).le
      ((prod a).plus (hm.times (by decide : 2^135 < 2^136) (by decide)) (by decide))
      (by decide) h₁ i hi'
    right
    simpa only [h,mul_zero,add_zero] using he
  · left
    have m := (hm i hi').2
    have eq := (hm.times (by decide : cap64-1 < cap64) (by decide) i hi').1
    dsimp only at eq
    rw [show slot t i = 1 by omega,mul_one] at eq
    have e := congrArg (fun x => slot x i) hzero
    rw [slot_and,slot_zero,eq,cap64,Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show slot z.lo i < 2^64 from c i hi')] at e
    exact e

theorem component_digits (g : Gap) :
    0 < u g ∧ 0 < v g ∧ factor*u g + 39981395150000 ≤ S*v g + factor*Pack.y g := by
  obtain ⟨_,_,hv,hy,hu',hv',test⟩ := sums_ok
  have hu : Small U := (ok_small (vec_ok 0 (by decide))).1
  have h1 : Rep ones 2 (fun _ => 1) := fun i hi => ⟨slot_onesN 2304 i hi,by exact Nat.lt_succ_self 1⟩
  have hf : factor < cap64 := by decide
  exact ⟨h1.le hu.rep (by decide) hu' _ (idx_lt g),
    h1.le (small hv).rep (by decide) hv' _ (idx_lt g),
    ((hu.rep.times hf (by decide)).plus
      (h1.times (by decide : 39981395150000 < cap64) (by decide)) (by decide)).le
      (((small hv).rep.times (by decide : S < cap64) (by decide)).plus
        ((small hy).rep.times hf (by decide)) (by decide)) (by decide) test _ (idx_lt g)⟩
end SawBound.Pack

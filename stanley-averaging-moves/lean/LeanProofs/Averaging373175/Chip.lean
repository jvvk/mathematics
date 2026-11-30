import LeanProofs.Averaging373175.Upper

/-!
# MO 373175: chip-firing on ℤ, least action and convexity (PROOF.md §2)

A configuration is a `Multiset ℤ` (a chip at `x` for each copy of `x`). A site with at least two
chips may fire, sending one chip to each neighbour. Firing `x` is the reverse of the averaging move
`(x-1, x+1) ↦ (x, x)` (`Fire.reverse`), and it raises `Ψ` by exactly 8 (`Fire.psi`).

`Odo τ M u` says that `M = τ + Δu` as count functions, where `u` is the odometer (firings per site).

* `least_action` (PROOF.md §2, proof of (F2), the first-excess argument): if `τ + Δv ≤ 1` with `v`
  integer valued, a legal firing never pushes the odometer past `v`.
* `stabilise`: firing while possible terminates (at most `Σ v` firings) in a stable configuration
  with odometer `u' ≤ v`. This is the paper's "the same first-excess argument ... gives termination
  directly, and (F1) is not needed".
* `convex_zero`: the convexity step of PROOF.md §2 "Equality".
* `reach_M0_of_odometer`: if `τ + Δv = 1_[1,n]`, `v ≥ 0` and `v = 0` off `[2, n-1]`, then the
  stabilisation of `τ` is `1_[1,n]`, its odometer is `v`, and so an averaging sequence leads from
  `{1..n}` back to `τ`.
-/

namespace Averaging373175

open Finset

/-- Firing a site `x` holding at least two chips (PROOF.md §2). -/
def Fire (M M' : Multiset ℤ) : Prop :=
  ∃ x : ℤ, 2 ≤ M.count x ∧ M' = (x - 1) ::ₘ (x + 1) ::ₘ (M.erase x).erase x

/-- `FReach k A B`: `k` legal firings lead from `A` to `B`. -/
inductive FReach : ℕ → Multiset ℤ → Multiset ℤ → Prop
  | refl (M : Multiset ℤ) : FReach 0 M M
  | tail {k : ℕ} {A B C : Multiset ℤ} : FReach k A B → Fire B C → FReach (k + 1) A C

/-- PROOF.md §2: firing `x` is exactly the reverse of the averaging move `(x-1, x+1) ↦ (x, x)`. -/
lemma Fire.reverse {M M' : Multiset ℤ} (h : Fire M M') : Step M' M := by
  obtain ⟨x, hx, rfl⟩ := h
  have h1 : x ∈ M := Multiset.count_pos.1 (by omega)
  have h2 : x ∈ M.erase x := Multiset.count_pos.1 (by rw [Multiset.count_erase_self]; omega)
  refine ⟨x - 1, x + 1, by simp, by simp, by omega, by omega, ?_⟩
  rw [Multiset.erase_cons_head, Multiset.erase_cons_head,
    show (x - 1 + (x + 1)) / 2 = x by omega, Multiset.cons_erase h2, Multiset.cons_erase h1]

/-- PROOF.md §2: a legal firing sequence from `τ` to `σ`, read backwards, is an averaging sequence
from `σ` to `τ`. -/
lemma FReach.reverse {k : ℕ} {A B : Multiset ℤ} (h : FReach k A B) : Reach k B A := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ hf ih => exact Reach.step hf.reverse ih

/-- PROOF.md §2: the reversed move has `|a - b| = 2`, so firing raises `Ψ` by exactly `2·2² = 8`. -/
lemma Fire.psi {s : ℤ} {M M' : Multiset ℤ} (h : Fire M M') : Psi s M' = Psi s M + 8 := by
  obtain ⟨x, hx, rfl⟩ := h
  have h1 : x ∈ M := Multiset.count_pos.1 (by omega)
  have h2 : x ∈ M.erase x := Multiset.count_pos.1 (by rw [Multiset.count_erase_self]; omega)
  have hM : M = x ::ₘ x ::ₘ (M.erase x).erase x := by
    rw [Multiset.cons_erase h2, Multiset.cons_erase h1]
  conv_rhs => rw [hM]
  simp only [Psi, Multiset.map_cons, Multiset.sum_cons]
  ring

/-- `Ψ` along a firing sequence: `Ψ(B) = Ψ(A) + 8k`. -/
lemma FReach.psi {s : ℤ} {k : ℕ} {A B : Multiset ℤ} (h : FReach k A B) :
    Psi s B = Psi s A + 8 * k := by
  induction h with
  | refl => simp
  | tail _ hf ih => rw [hf.psi, ih]; push_cast; ring

/-! ### Odometer -/

/-- The discrete Laplacian `Δu(x) = u(x-1) + u(x+1) - 2u(x)` (PROOF.md §2). -/
def lap (u : ℤ → ℤ) (x : ℤ) : ℤ := u (x - 1) + u (x + 1) - 2 * u x

/-- `M = τ + Δu` as count functions: `u` is an odometer from `τ` to `M`. -/
def Odo (τ M : Multiset ℤ) (u : ℤ → ℤ) : Prop :=
  ∀ y, (M.count y : ℤ) = τ.count y + lap u y

lemma count_fire (M : Multiset ℤ) (x y : ℤ) (hx : 2 ≤ M.count x) :
    (((x - 1) ::ₘ (x + 1) ::ₘ (M.erase x).erase x).count y : ℤ) =
      M.count y + (if y = x - 1 then 1 else 0) + (if y = x + 1 then 1 else 0) -
        2 * (if y = x then 1 else 0) := by
  by_cases hy : y = x
  · subst hy
    simp only [Multiset.count_cons, Multiset.count_erase_self]
    split_ifs <;> omega
  · simp only [Multiset.count_cons, Multiset.count_erase_of_ne hy]
    split_ifs <;> omega

/-- Firing `x` adds one to the odometer at `x`. -/
lemma Odo.fire {τ M : Multiset ℤ} {u : ℤ → ℤ} (h : Odo τ M u) {x : ℤ} (hx : 2 ≤ M.count x) :
    Odo τ ((x - 1) ::ₘ (x + 1) ::ₘ (M.erase x).erase x)
      (fun y => u y + if y = x then 1 else 0) := by
  intro y
  rw [count_fire M x y hx, h y]
  unfold lap
  simp only
  split_ifs <;> omega

/-- **Least action, first-excess argument (PROOF.md §2, proof of (F2)).** Let `v` be integer valued
with `τ + Δv ≤ 1`. If every site has so far fired at most `v` times and `x` can fire, then `x` has
fired fewer than `v(x)` times: otherwise `x` holds `τ(x) + Δu(x) ≤ τ(x) + Δv(x) ≤ 1` chips. -/
theorem least_action {τ M : Multiset ℤ} {u v : ℤ → ℤ} (h : Odo τ M u) (huv : ∀ y, u y ≤ v y)
    (hτv : ∀ y, (τ.count y : ℤ) + lap v y ≤ 1) {x : ℤ} (hx : 2 ≤ M.count x) : u x < v x := by
  by_contra hlt
  have hxe : u x = v x := le_antisymm (huv x) (not_lt.1 hlt)
  have h1 := h x
  have h2 := hτv x
  have h3 := huv (x - 1)
  have h4 := huv (x + 1)
  unfold lap at h1 h2
  omega

/-- PROOF.md §2: firing while possible from `τ` stops, after at most `Σ v` firings, in a stable
configuration (every site holds at most one chip) whose odometer `u'` satisfies `0 ≤ u' ≤ v`. -/
theorem stabilise (τ : Multiset ℤ) (v : ℤ → ℤ) (S : Finset ℤ) (hv0 : ∀ y, 0 ≤ v y)
    (hS : ∀ y, 0 < v y → y ∈ S) (hτv : ∀ y, (τ.count y : ℤ) + lap v y ≤ 1) :
    ∃ k M u, FReach k τ M ∧ Odo τ M u ∧ (∀ y, 0 ≤ u y ∧ u y ≤ v y) ∧ (k : ℤ) = ∑ y ∈ S, u y ∧
      ∀ y, M.count y ≤ 1 := by
  suffices H : ∀ N : ℕ, ∀ k M u, (∑ y ∈ S, (v y - u y)).toNat = N → FReach k τ M → Odo τ M u →
      (∀ y, 0 ≤ u y ∧ u y ≤ v y) → (k : ℤ) = ∑ y ∈ S, u y →
      ∃ k M u, FReach k τ M ∧ Odo τ M u ∧ (∀ y, 0 ≤ u y ∧ u y ≤ v y) ∧
        (k : ℤ) = ∑ y ∈ S, u y ∧ ∀ y, M.count y ≤ 1 from
    H _ 0 τ (fun _ => 0) rfl (FReach.refl τ) (fun y => by simp [lap])
      (fun y => ⟨le_refl 0, hv0 y⟩) (by simp)
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro k M u hN hR hO hb hk
    by_cases hst : ∀ y, M.count y ≤ 1
    · exact ⟨k, M, u, hR, hO, hb, hk, hst⟩
    push Not at hst
    obtain ⟨x, hx⟩ := hst
    have hlt := least_action hO (fun y => (hb y).2) hτv hx
    have hxS : x ∈ S := hS x (by have := (hb x).1; omega)
    set u' : ℤ → ℤ := fun y => u y + if y = x then 1 else 0
    have hsum : ∑ y ∈ S, (v y - u' y) = ∑ y ∈ S, (v y - u y) - 1 := by
      simp only [u', sub_add_eq_sub_sub, sum_sub_distrib, sum_ite_eq', hxS, ↓reduceIte]
    have hpos : 0 ≤ ∑ y ∈ S, (v y - u' y) :=
      sum_nonneg fun y _ => by
        simp only [u']; have := (hb y).2; split_ifs with hy
        · subst hy; omega
        · omega
    have hge : v x - u x ≤ ∑ y ∈ S, (v y - u y) :=
      single_le_sum (f := fun y => v y - u y) (fun y _ => sub_nonneg.2 (hb y).2) hxS
    refine ih (∑ y ∈ S, (v y - u' y)).toNat (by omega) (k + 1) _ u' rfl
      (FReach.tail hR ⟨x, hx, rfl⟩) (hO.fire (by omega)) (fun y => ?_) ?_
    swap
    · simp only [u', sum_add_distrib, sum_ite_eq', hxS, ↓reduceIte]; push_cast; omega
    simp only [u']
    have := hb y
    split_ifs with hy
    · subst hy; omega
    · omega

/-- **Convexity (PROOF.md §2, "Equality").** A function that is `≥ 0` on `[a, b]`, vanishes at `a`
and `b`, and has `Δw ≥ 0` strictly inside, vanishes on `[a, b]`. The forward differences
`w(y+1) - w(y)` are nondecreasing, start `≥ 0` (as `w(a+1) ≥ 0 = w(a)`) and end `≤ 0`, so all
vanish. -/
theorem convex_zero (w : ℤ → ℤ) (a b : ℤ) (hab : a < b) (h0 : ∀ y, a ≤ y → y ≤ b → 0 ≤ w y)
    (ha : w a = 0) (hb : w b = 0) (hc : ∀ y, a < y → y < b → 0 ≤ lap w y) :
    ∀ y, a ≤ y → y ≤ b → w y = 0 := by
  -- forward differences are nondecreasing on `[a, b-1]`
  have mono : ∀ j : ℕ, ∀ y, a ≤ y → y + j ≤ b - 1 →
      w (y + 1) - w y ≤ w (y + j + 1) - w (y + j) := by
    intro j
    induction j with
    | zero => intro y _ _; simp
    | succ j ih =>
      intro y hy hj
      have h1 := ih y hy (by push_cast at hj; omega)
      have h2 := hc (y + j + 1) (by omega) (by push_cast at hj; omega)
      unfold lap at h2
      push_cast
      rw [show y + j + 1 - 1 = y + j by ring] at h2
      rw [show y + (j + 1) + 1 = y + j + 1 + 1 by ring, show y + (j + 1) = y + j + 1 by ring]
      linarith
  have hD : ∀ y, a ≤ y → y ≤ b - 1 → w (y + 1) - w y = 0 := by
    intro y hy1 hy2
    have l1 := mono (y - a).toNat a le_rfl (by omega)
    have l2 := mono (b - 1 - y).toNat y hy1 (by omega)
    rw [show a + ((y - a).toNat : ℤ) = y by omega] at l1
    rw [show y + ((b - 1 - y).toNat : ℤ) = b - 1 by omega, show b - 1 + 1 = b by ring] at l2
    have := h0 (a + 1) (by omega) (by omega)
    have := h0 (b - 1) (by omega) (by omega)
    linarith
  have hj : ∀ j : ℕ, a + j ≤ b → w (a + j) = 0 := by
    intro j
    induction j with
    | zero => intro; simpa using ha
    | succ j ih =>
      intro hj
      have := hD (a + j) (by omega) (by push_cast at hj; omega)
      push_cast
      rw [← add_assoc]
      linarith [ih (by push_cast at hj; omega)]
  intro y hy1 hy2
  have := hj (y - a).toNat (by omega)
  rwa [show a + ((y - a).toNat : ℤ) = y by omega] at this

lemma count_M0 (n : ℕ) (y : ℤ) : (M0 n).count y = if 1 ≤ y ∧ y ≤ n then 1 else 0 := by
  unfold M0
  split_ifs with h
  · exact Multiset.count_eq_one_of_mem (Icc 1 (n : ℤ)).nodup (by simpa using h)
  · exact Multiset.count_eq_zero.2 (by simpa using h)

/-- **PROOF.md §2, "Equality".** Let `v ≥ 0` be integer valued, `v = 0` off `[2, n-1]`, with
`τ + Δv = 1_[1,n]`. Then the stabilisation of `τ` has odometer exactly `v` and final configuration
`1_[1,n] = {1..n}`; reversed, it is an averaging sequence from `{1..n}` to `τ`. The number of
firings is `Σ v`. -/
theorem reach_M0_of_odometer (n : ℕ) (τ : Multiset ℤ) (v : ℤ → ℤ) (hv0 : ∀ y, 0 ≤ v y)
    (hvz : ∀ y, (y ≤ 1 ∨ (n : ℤ) ≤ y) → v y = 0)
    (hid : ∀ y, (τ.count y : ℤ) + lap v y = if 1 ≤ y ∧ y ≤ n then 1 else 0) :
    ∃ k u, FReach k τ (M0 n) ∧ Odo τ (M0 n) u ∧ u = v ∧ (k : ℤ) = ∑ y ∈ Icc 0 (n : ℤ), v y := by
  obtain ⟨k, M, u, hR, hO, hb, hk, hst⟩ := stabilise τ v (Icc 0 n) hv0
    (fun y hy => by
      have : ¬ (y ≤ 1 ∨ (n : ℤ) ≤ y) := fun h => by rw [hvz y h] at hy; exact lt_irrefl _ hy
      simp only [mem_Icc]; omega)
    (fun y => by rw [hid y]; split_ifs <;> omega)
  -- `w = v - u' ≥ 0`, and `Δw = 1_[1,n] - σ' ≥ 0` on `[1, n]`
  set w : ℤ → ℤ := fun y => v y - u y
  have hw0 : ∀ y, 0 ≤ w y := fun y => by simp only [w]; linarith [(hb y).2]
  have hwz : ∀ y, (y ≤ 1 ∨ (n : ℤ) ≤ y) → w y = 0 := fun y h => by
    simp only [w]; have := hb y; rw [hvz y h] at this ⊢; omega
  have hlap : ∀ y : ℤ, 1 ≤ y → y ≤ n → 0 ≤ lap w y := by
    intro y h1 h2
    have e1 := hid y
    have e2 := hO y
    have e3 := hst y
    simp only [h1, h2, and_self, ↓reduceIte] at e1
    have : lap w y = lap v y - lap u y := by simp only [lap, w]; ring
    omega
  have hw : ∀ y, w y = 0 := by
    intro y
    by_cases hy : y ≤ 1 ∨ (n : ℤ) ≤ y
    · exact hwz y hy
    · exact convex_zero w 1 n (by omega) (fun z _ _ => hw0 z) (hwz 1 (Or.inl le_rfl))
        (hwz n (Or.inr le_rfl)) (fun z h1 h2 => hlap z h1.le h2.le) y (by omega) (by omega)
  have huv : u = v := funext fun y => by have := hw y; simp only [w] at this; omega
  have hM : M = M0 n := by
    ext y
    have e := hO y
    rw [huv, hid y] at e
    rw [count_M0]
    split_ifs at e ⊢ <;> omega
  subst hM
  exact ⟨k, u, hR, hO, huv, huv ▸ hk⟩

end Averaging373175

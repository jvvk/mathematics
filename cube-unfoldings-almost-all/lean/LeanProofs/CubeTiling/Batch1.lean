import LeanProofs.CubeTiling.Lists

/-!
# One batch: the loads at positions (first half of Lemma 10.5)

`V` is the set of cells placed by the batch, `own v` the variable that places `v`, and the position of
`v` is `ev (x v) z = ± z + b` when the variable has the value `z`. `cmp v u` is the comparison: it gives
the position of `u` in terms of the position of `v`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

variable {N : ℕ} [NeZero N]

/-- `S`-regularity of a set of positions, in the form in which Lemma 10.3 is used. -/
def Spread (Q : Finset (ZMod N)) (α ω : ℝ) (L : ℕ) : Prop :=
  ∀ S : Finset (Fin 13 × ZMod N), #S ≤ L → (∀ a ∈ S, slope a.1 ≠ 0) →
    |(#(univ.filter fun s => ∀ a ∈ S, ev a s ∈ Q) : ℝ) - α ^ #S * N| ≤ ω * N

structure Batch (N : ℕ) [NeZero N] (I V : Type) [Fintype I] [Fintype V] (K0 : ℕ) where
  own : V → I
  x : V → Fin 13 × ZMod N
  sign : ∀ v, (x v).1 = 7 ∨ (x v).1 = 5
  inj : ∀ v u, own v = own u → x v = x u → v = u
  size : ∀ i, #(univ.filter fun v => own v = i) ≤ K0

namespace Batch

variable {I V : Type} [Fintype I] [Fintype V] {K0 : ℕ} (D : Batch N I V K0)

theorem s7 : slope 7 = 1 := by decide
theorem s5 : slope 5 = -1 := by decide

/-- The comparison of `v` and `u`. -/
def cmp (v u : V) : Fin 13 × ZMod N :=
  if (D.x u).1 = (D.x v).1 then (7, (D.x u).2 - (D.x v).2) else (5, (D.x u).2 + (D.x v).2)

theorem ev_cmp (v u : V) (z : ZMod N) : ev (D.cmp v u) (ev (D.x v) z) = ev (D.x u) z := by
  unfold cmp ev
  rcases D.sign v with h | h <;> rcases D.sign u with g | g <;> rw [h, g] <;>
    simp [s7, s5] <;> ring

theorem cmp_self (v : V) : D.cmp v v = (7, 0) := by simp [cmp]

theorem cmp_slope (v u : V) : slope (D.cmp v u).1 ≠ 0 := by
  unfold cmp; split_ifs
  · exact (by decide : slope 7 ≠ 0)
  · exact (by decide : slope 5 ≠ 0)

theorem cmp_inj {v u u' : V} (h1 : D.own u = D.own v) (h2 : D.own u' = D.own v)
    (h : D.cmp v u = D.cmp v u') : u = u' := by
  refine D.inj _ _ (h1.trans h2.symm) (Prod.ext ?_ ?_)
  · unfold cmp at h
    rcases D.sign v with a | a <;> rcases D.sign u with b | b <;> rcases D.sign u' with c | c <;>
      rw [a, b, c] at h <;> simp_all
  · unfold cmp at h
    rcases D.sign v with a | a <;> rcases D.sign u with b | b <;> rcases D.sign u' with c | c <;>
      rw [a, b, c] at h <;> simp_all

/-- The cells of the group of `v`. -/
def grp (v : V) : Finset V := univ.filter fun u => D.own u = D.own v

/-- The list of expressions of `v`. -/
def S (v : V) : Finset (Fin 13 × ZMod N) := (D.grp v).image (D.cmp v)

theorem self_mem (v : V) : v ∈ D.grp v := by simp [grp]

theorem id_mem (v : V) : ((7, 0) : Fin 13 × ZMod N) ∈ D.S v :=
  mem_image.2 ⟨v, D.self_mem v, D.cmp_self v⟩

theorem card_S (v : V) : #(D.S v) = #(D.grp v) :=
  Finset.card_image_of_injOn fun u hu u' hu' h =>
    D.cmp_inj (mem_filter.1 hu).2 (mem_filter.1 hu').2 h

theorem card_S_pos (v : V) : 1 ≤ #(D.S v) := Finset.card_pos.2 ⟨_, D.id_mem v⟩

theorem card_S_le (v : V) : #(D.S v) ≤ K0 := by rw [card_S]; exact D.size _

theorem slope_S {v : V} {a : Fin 13 × ZMod N} (h : a ∈ D.S v) : slope a.1 ≠ 0 := by
  obtain ⟨u, _, rfl⟩ := mem_image.1 h; exact D.cmp_slope v u

/-- All cells of the group are placed in `Q` when `v` is placed at `s`. -/
def g (Q : Finset (ZMod N)) (v : V) (s : ZMod N) : ℝ := if ∀ a ∈ D.S v, ev a s ∈ Q then 1 else 0

theorem g_mem (Q : Finset (ZMod N)) (v : V) (s : ZMod N) : 0 ≤ D.g Q v s ∧ D.g Q v s ≤ 1 := by
  unfold g; split_ifs <;> norm_num

/-- The pairs of comparisons which take the same value. -/
def eqPairs : Finset ((V × V) × (V × V)) := univ.filter fun q =>
  (D.own q.1.1 = D.own q.1.2 ∧ q.1.1 ≠ q.1.2) ∧ (D.own q.2.1 = D.own q.2.2 ∧ q.2.1 ≠ q.2.2) ∧
    D.cmp q.1.1 q.1.2 = D.cmp q.2.1 q.2.2

theorem ev_id (s : ZMod N) : ev ((7, 0) : Fin 13 × ZMod N) s = s := by simp [ev, s7]

theorem expand_prod {α : ℝ} (hα : α ≠ 0) (k k' : ℕ) (A B q : Prop) {_ : Decidable A}
    {_ : Decidable B} {_ : Decidable q} {_ : Decidable (A ∧ B)} (p3 : A → q) (p4 : B → q) :
    ((if A then (1 : ℝ) else 0) / α ^ k - (if q then 1 else 0) / α) *
      ((if B then (1 : ℝ) else 0) / α ^ k' - (if q then 1 else 0) / α) =
    (if A ∧ B then (1 : ℝ) else 0) / α ^ (k + k') - (if A then (1 : ℝ) else 0) / α ^ (k + 1) -
      (if B then (1 : ℝ) else 0) / α ^ (k' + 1) + (if q then (1 : ℝ) else 0) / α ^ 2 := by
  by_cases a : A
  · have hq := p3 a
    by_cases b : B
    · simp only [a, b, hq, and_self, if_true, pow_add]; field_simp; ring
    · simp only [a, b, hq, and_false, if_true, if_false, pow_add]; field_simp; ring
  · by_cases b : B
    · have hq := p4 b
      simp only [a, b, hq, false_and, if_true, if_false, pow_add]; field_simp; ring
    · by_cases hq : q
      · simp only [a, b, hq, false_and, if_true, if_false]; field_simp; ring
      · simp [a, b, hq]

/-- The second moment of the centred loads. -/
theorem second_moment {Q : Finset (ZMod N)} {α ω : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hK : 1 ≤ K0)
    (hQ : Spread Q α ω (2 * K0)) :
    ∑ s, (∑ v, (D.g Q v s / α ^ #(D.S v) - (if s ∈ Q then 1 else 0) / α)) ^ 2 ≤
      (4 * ω * (Fintype.card V : ℝ) ^ 2 + #D.eqPairs) * N / α ^ (2 * K0) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let h : V → ZMod N → ℝ := fun v s => D.g Q v s / α ^ #(D.S v) - (if s ∈ Q then 1 else 0) / α
  let c := 1 / α ^ K0
  have hc : 0 < c := by positivity
  have hω : 0 ≤ ω := by
    have h1 := (abs_nonneg _).trans (hQ ∅ (by simp) (by simp))
    exact nonneg_of_mul_nonneg_left h1 hN
  have hcp : ∀ k, k ≤ K0 → 1 / α ^ k ≤ c := fun k hk =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hα.le hα1 hk)
  have hbd : ∀ v s, |h v s| ≤ c := by
    intro v s
    have h1 : 0 ≤ D.g Q v s / α ^ #(D.S v) ∧ D.g Q v s / α ^ #(D.S v) ≤ c := by
      refine ⟨div_nonneg (D.g_mem Q v s).1 (by positivity), ?_⟩
      exact (div_le_div_of_nonneg_right (D.g_mem Q v s).2 (by positivity)).trans (hcp _ (D.card_S_le v))
    have h2 : 0 ≤ (if s ∈ Q then (1 : ℝ) else 0) / α ∧ (if s ∈ Q then (1 : ℝ) else 0) / α ≤ c := by
      refine ⟨by split_ifs <;> positivity, ?_⟩
      refine le_trans (div_le_div_of_nonneg_right (?_ : _ ≤ (1 : ℝ)) hα.le)
        (by simpa using hcp 1 hK)
      split_ifs <;> norm_num
    simp only [h]; rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have cc : c * c = 1 / α ^ (2 * K0) := by
    simp only [c]; rw [two_mul, pow_add]; field_simp
  let bad : V × V → Prop := fun q => ∃ u u', D.own q.1 = D.own u ∧ q.1 ≠ u ∧ D.own q.2 = D.own u' ∧
    q.2 ≠ u' ∧ D.cmp q.1 u = D.cmp q.2 u'
  have hgood : ∀ q : V × V, ¬ bad q → ∑ s, h q.1 s * h q.2 s ≤ 4 * ω * N * (c * c) := by
    rintro ⟨v, u⟩ hq
    let G : Finset (Fin 13 × ZMod N) → ℝ := fun S => #(univ.filter fun s => ∀ a ∈ S, ev a s ∈ Q)
    have e1 : ∀ s, h v s * h u s =
        (if ∀ a ∈ D.S v ∪ D.S u, ev a s ∈ Q then (1 : ℝ) else 0) / α ^ (#(D.S v) + #(D.S u)) -
        (if ∀ a ∈ D.S v, ev a s ∈ Q then (1 : ℝ) else 0) / α ^ (#(D.S v) + 1) -
        (if ∀ a ∈ D.S u, ev a s ∈ Q then (1 : ℝ) else 0) / α ^ (#(D.S u) + 1) +
        (if ∀ a ∈ ({(7, 0)} : Finset (Fin 13 × ZMod N)), ev a s ∈ Q then (1 : ℝ) else 0) / α ^ 2 := by
      intro s
      have p1 : (∀ a ∈ D.S v ∪ D.S u, ev a s ∈ Q) ↔
          (∀ a ∈ D.S v, ev a s ∈ Q) ∧ ∀ a ∈ D.S u, ev a s ∈ Q := by
        simp only [mem_union, or_imp, forall_and]
      have p2 : (∀ a ∈ ({(7, 0)} : Finset (Fin 13 × ZMod N)), ev a s ∈ Q) ↔ s ∈ Q := by
        simp [ev_id]
      have p3 : (∀ a ∈ D.S v, ev a s ∈ Q) → s ∈ Q := fun H => by
        have := H _ (D.id_mem v); rwa [ev_id] at this
      have p4 : (∀ a ∈ D.S u, ev a s ∈ Q) → s ∈ Q := fun H => by
        have := H _ (D.id_mem u); rwa [ev_id] at this
      simp only [h, g]
      rw [if_congr p1 rfl rfl, if_congr p2 rfl rfl]
      exact expand_prod hα.ne' _ _ _ _ _ p3 p4
    have e2 : ∑ s, h v s * h u s = G (D.S v ∪ D.S u) / α ^ (#(D.S v) + #(D.S u)) -
        G (D.S v) / α ^ (#(D.S v) + 1) - G (D.S u) / α ^ (#(D.S u) + 1) + G {(7, 0)} / α ^ 2 := by
      rw [Finset.sum_congr rfl fun s _ => e1 s]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_boole, G]
    have hinter : D.S v ∩ D.S u = {(7, 0)} := by
      ext a
      simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨w, hw, rfl⟩ := mem_image.1 h1
        obtain ⟨w', hw', h3⟩ := mem_image.1 h2
        by_contra hne
        refine hq ⟨w, w', (mem_filter.1 hw).2.symm, fun h4 => hne ?_, (mem_filter.1 hw').2.symm,
          fun h4 => hne ?_, h3.symm⟩
        · simp only at h4; rw [← h4, D.cmp_self]
        · simp only at h4; rw [← h3, ← h4, D.cmp_self]
      · rintro rfl; exact ⟨D.id_mem v, D.id_mem u⟩
    have hcard : #(D.S v ∪ D.S u) + 1 = #(D.S v) + #(D.S u) := by
      rw [← Finset.card_union_add_card_inter, hinter, Finset.card_singleton]
    have k1 := D.card_S_pos v
    have k2 := D.card_S_pos u
    have k3 := D.card_S_le v
    have k4 := D.card_S_le u
    have err : ∀ (S : Finset (Fin 13 × ZMod N)) (k : ℕ), #S ≤ 2 * K0 → (∀ a ∈ S, slope a.1 ≠ 0) →
        k ≤ 2 * K0 → |G S / α ^ k - α ^ #S * N / α ^ k| ≤ ω * N * (c * c) := by
      intro S k h1 h2 h3
      rw [← sub_div, abs_div, abs_of_pos (pow_pos hα k), cc, mul_one_div]
      refine div_le_div₀ (by positivity) (hQ S h1 h2) (by positivity) ?_
      exact pow_le_pow_of_le_one hα.le hα1 h3
    have s1 := err (D.S v ∪ D.S u) (#(D.S v) + #(D.S u)) (by omega) (fun a ha => by
      rcases mem_union.1 ha with h | h
      · exact D.slope_S h
      · exact D.slope_S h) (by omega)
    have s2 := err (D.S v) (#(D.S v) + 1) (by omega) (fun a ha => D.slope_S ha) (by omega)
    have s3 := err (D.S u) (#(D.S u) + 1) (by omega) (fun a ha => D.slope_S ha) (by omega)
    have s4 := err {(7, 0)} 2 (by simp; omega) (by simp; decide) (by omega)
    have m1 : α ^ #(D.S v ∪ D.S u) * N / α ^ (#(D.S v) + #(D.S u)) = N / α := by
      rw [← hcard, pow_succ]; field_simp
    have m2 : ∀ k : ℕ, α ^ k * N / α ^ (k + 1) = N / α := fun k => by rw [pow_succ]; field_simp
    have m3 : α ^ #({(7, 0)} : Finset (Fin 13 × ZMod N)) * N / α ^ 2 = N / α := by
      rw [Finset.card_singleton]; exact m2 1
    rw [m1] at s1; rw [m2] at s2 s3; rw [m3] at s4
    rw [e2]
    linarith [(abs_le.1 s1).2, (abs_le.1 s2).1, (abs_le.1 s3).1, (abs_le.1 s4).2]
  have hbadc : #(univ.filter bad) ≤ #D.eqPairs := by
    have : univ.filter bad ⊆ D.eqPairs.image fun q => (q.1.1, q.2.1) := by
      rintro ⟨v, u⟩ hq
      obtain ⟨w, w', h1, h2, h3, h4, h5⟩ := (mem_filter.1 hq).2
      exact mem_image.2 ⟨((v, w), (u, w')), mem_filter.2 ⟨mem_univ _, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, rfl⟩
    exact (Finset.card_le_card this).trans Finset.card_image_le
  have hswap : ∑ s, (∑ v, h v s) ^ 2 = ∑ q : V × V, ∑ s, h q.1 s * h q.2 s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pow_two, Finset.sum_mul_sum, Fintype.sum_prod_type]
  change ∑ s, (∑ v, h v s) ^ 2 ≤ _
  rw [hswap]
  calc _ ≤ ∑ q : V × V, (4 * ω * N * (c * c) + if bad q then N * (c * c) else 0) := by
        refine Finset.sum_le_sum fun q _ => ?_
        by_cases hq : bad q
        · rw [if_pos hq]
          have : ∑ s, h q.1 s * h q.2 s ≤ N * (c * c) := by
            refine (Finset.sum_le_card_nsmul _ _ (c * c) fun s _ => ?_).trans_eq
              (by rw [Finset.card_univ, ZMod.card, nsmul_eq_mul])
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            exact mul_le_mul (hbd _ _) (hbd _ _) (abs_nonneg _) hc.le
          have : 0 ≤ 4 * ω * N * (c * c) := by positivity
          linarith
        · rw [if_neg hq, add_zero]; exact hgood q hq
    _ = (Fintype.card V : ℝ) ^ 2 * (4 * ω * N * (c * c)) + #(univ.filter bad) * (N * (c * c)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (Fintype.card V : ℝ) ^ 2 * (4 * ω * N * (c * c)) + #D.eqPairs * (N * (c * c)) := by
        have : (#(univ.filter bad) : ℝ) ≤ #D.eqPairs := by exact_mod_cast hbadc
        gcongr
    _ = _ := by rw [cc]; ring

end Batch
end CubeTiling

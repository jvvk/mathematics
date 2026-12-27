import LeanProofs.CubeTiling.Pairs
import LeanProofs.CubeTiling.Order5

/-!
# The room condition (Section 11.3, deterministic part)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {p : V → Option V} {o : V} {S : Finset V}

/-- The number of vertices with a cluster of size at least `k`. -/
def bad (p : V → Option V) (Fl : V → Prop) (k : ℕ) : ℕ := #(univ.filter fun u => k ≤ #(cl p Fl u))

/-- The number of vertices with at least `L` descendants. -/
def big (p : V → Option V) (L : ℕ) : ℕ := #(univ.filter fun v => L ≤ #(desc p v))

theorem sum_cl_le {Fl : V → Prop} {M : ℕ} (hM : ∀ v, #(cl p Fl v) ≤ M) (T : Finset V) (c : ℕ) :
    ∑ v ∈ T, #(cl p Fl v) ≤ c * #T + ∑ k ∈ Ico c M, bad p Fl (k + 1) := by
  have h1 : ∀ v, #(cl p Fl v) ≤ c + ∑ k ∈ Ico c M, if k + 1 ≤ #(cl p Fl v) then 1 else 0 := by
    intro v
    rw [← Finset.card_filter]
    have : Ico c #(cl p Fl v) ⊆ (Ico c M).filter fun k => k + 1 ≤ #(cl p Fl v) := by
      intro k hk
      obtain ⟨a, b⟩ := Finset.mem_Ico.1 hk
      exact mem_filter.2 ⟨Finset.mem_Ico.2 ⟨a, b.trans_le (hM v)⟩, b⟩
    have := Finset.card_le_card this
    rw [Nat.card_Ico] at this
    omega
  calc _ ≤ ∑ v ∈ T, (c + ∑ k ∈ Ico c M, if k + 1 ≤ #(cl p Fl v) then 1 else 0) :=
        Finset.sum_le_sum fun v _ => h1 v
    _ = c * #T + ∑ k ∈ Ico c M, ∑ v ∈ T, if k + 1 ≤ #(cl p Fl v) then 1 else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by
        gcongr with k _
        rw [← Finset.card_filter]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))

theorem rank_count (H : RT p o) {Fl : V → Prop} {ax : V → I}
    (hheads : ∀ i, #(univ.filter fun z => ax z = i) ≤ 6) {g j : ℕ} (hg : 6 * j < g) (L : ℕ) :
    #(S.filter fun v => g ≤ rank p Fl ax S v) ≤ big p L + 6 * bad p Fl (j + 1) * L := by
  let B : Finset V := univ.filter fun u => j + 1 ≤ #(cl p Fl u)
  let W : Finset V := univ.filter fun u => g ≤ weight p Fl ax u
  have hW : #W ≤ 6 * #B := by
    have h1 : W ⊆ B.biUnion fun u => univ.filter fun z => ax z = ax u := by
      intro v hv
      have hv' := (mem_filter.1 hv).2
      by_contra hcon
      have h2 : ∀ u, ax u = ax v → #(cl p Fl u) ≤ j := by
        intro u hu
        by_contra h
        push Not at h
        exact hcon (mem_biUnion.2 ⟨u, mem_filter.2 ⟨mem_univ _, h⟩, mem_filter.2 ⟨mem_univ _, hu.symm⟩⟩)
      have h3 : weight p Fl ax v ≤ 6 * j := by
        refine (Finset.sum_le_card_nsmul _ _ j fun u hu => h2 u (mem_filter.1 hu).2).trans ?_
        rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (hheads _)
      omega
    refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ 6 fun u _ => hheads _).trans ?_)
    rw [mul_comm]
  have h2 : (S.filter fun v => g ≤ rank p Fl ax S v) ⊆
      (univ.filter fun v => L ≤ #(desc p v)) ∪
        W.biUnion fun u => univ.filter fun v => Le p v u ∧ #(desc p v) ≤ L := by
    intro v hv
    obtain ⟨-, h3⟩ := mem_filter.1 hv
    by_cases hL : L ≤ #(desc p v)
    · exact mem_union_left _ (by simp [hL])
    · refine mem_union_right _ ?_
      have h4 : ∃ u ∈ S.filter (fun u => Le p v u), g ≤ weight p Fl ax u := by
        by_contra hcon
        push Not at hcon
        have : rank p Fl ax S v < g := (Finset.sup_lt_iff (by rw [bot_eq_zero]; omega)).2 hcon
        omega
      obtain ⟨u, hu, hu'⟩ := h4
      exact mem_biUnion.2 ⟨u, by simp [W, hu'], by simp [(mem_filter.1 hu).2]; omega⟩
  refine (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (Finset.card_biUnion_le_card_mul _ _ L fun u _ => ?_).trans (Nat.mul_le_mul_right _ hW)
  convert chain_le H (fun v => #(desc p v) ≤ L) u fun z hz => hz

theorem pow100 {g : ℕ} (hg : 13 ≤ g) : 108 * (g : ℝ) ^ 2 ≤ 100 ^ g := by
  have a1 : (g : ℝ) ≤ 2 ^ g := by exact_mod_cast (Nat.lt_two_pow_self (n := g)).le
  have a2 : (g : ℝ) ^ 2 ≤ 4 ^ g := by
    calc (g : ℝ) ^ 2 ≤ (2 ^ g) ^ 2 := by gcongr
      _ = 4 ^ g := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have a3 : (108 : ℝ) ≤ 25 ^ g := by
    calc (108 : ℝ) ≤ 25 ^ 2 := by norm_num
      _ ≤ 25 ^ g := pow_le_pow_right₀ (by norm_num) (by omega)
  calc _ ≤ (25 : ℝ) ^ g * 4 ^ g := by gcongr
    _ = 100 ^ g := by rw [← mul_pow]; norm_num

theorem room_num {θ N U : ℝ} {g : ℕ} (hN : 0 ≤ N) (hg : 13 ≤ g) (h0 : 0 < θ)
    (h : U ≤ 9 * g * (θ / 100) ^ g * N) : 6 * g * U ≤ θ ^ g * N / 2 := by
  have e7 := pow100 hg
  have hx : 0 ≤ (θ / 100) ^ g := by positivity
  calc _ ≤ 6 * (g : ℝ) * (9 * g * (θ / 100) ^ g * N) := by gcongr
    _ = 108 * (g : ℝ) ^ 2 * ((θ / 100) ^ g * N) / 2 := by ring
    _ ≤ 100 ^ g * ((θ / 100) ^ g * N) / 2 := by gcongr
    _ = θ ^ g * N / 2 := by
        rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (100 : ℝ) ≠ 0)]

theorem room_num' {θ N U s : ℝ} {g : ℕ} (hN : 0 ≤ N) (hg : g < 13) (h0 : 0 < θ) (h1 : θ ≤ 1)
    (hs0 : 0 ≤ s) (hs : 144 * s ≤ θ ^ 12) (h : U ≤ s * N) : 6 * g * U ≤ θ ^ g * N / 2 := by
  have e2 : θ ^ 12 ≤ θ ^ g := pow_le_pow_of_le_one h0.le h1 (by omega)
  have e3 : (g : ℝ) ≤ 12 := by exact_mod_cast (show g ≤ 12 by omega)
  calc _ ≤ 6 * (g : ℝ) * (s * N) := by gcongr
    _ ≤ 6 * (12 : ℝ) * (s * N) := by gcongr
    _ = 144 * s * N / 2 := by ring
    _ ≤ θ ^ g * N / 2 := by gcongr; exact hs.trans e2

/-- What the clusters and subtrees of a typical tree satisfy. -/
structure Small (N : ℕ) (p : V → Option V) (S : Finset V) (Fl : V → Prop) (M A : ℕ) (θ κ σ : ℝ) :
    Prop where
  s : (#S : ℝ) ≤ σ * N
  l : ∀ g, 1 ≤ g → (big p (A ^ g) : ℝ) ≤ (θ / 100) ^ g * N
  b : ∀ k, 1 ≤ k → k ≤ M → (bad p Fl (k + 1) : ℝ) ≤ (κ ^ 12) ^ k * N
  last : (κ ^ 12) ^ M * N < 1

theorem Small.room {N M A : ℕ} {Fl : V → Prop} {ax : V → I} {θ κ σ : ℝ}
    (T : Small N p S Fl M A θ κ σ) (H : RT p o) (hheads : ∀ i, #(univ.filter fun z => ax z = i) ≤ 6)
    (hM : 1 ≤ M) (hA : 1 ≤ A) (h0 : 0 < θ) (h1 : θ ≤ 1) (hκ : 0 < κ) (hκA : A * κ ≤ θ / 100)
    (hσ : 0 ≤ σ) (hs : 144 * (σ + 2 * κ ^ 12) ≤ θ ^ 12) :
    (∀ v, #(cl p Fl v) ≤ M) ∧ ((∑ v ∈ S, #(cl p Fl v) : ℕ) : ℝ) ≤ θ * N ∧
      ∀ g, 6 * g * (∑ v ∈ S.filter (fun v => g ≤ rank p Fl ax S v), #(cl p Fl v) : ℕ) ≤
        θ ^ g * N / 2 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hκ1 : κ ≤ θ / 100 := le_trans (by nlinarith) hκA
  have hκ2 : κ ≤ 1 / 2 := by linarith
  set τ := κ ^ 12 with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 / 2 := by
    calc τ ≤ κ ^ 1 := pow_le_pow_of_le_one hκ.le (by linarith) (by norm_num)
      _ ≤ _ := by rw [pow_one]; exact hκ2
  have hcl : ∀ v, #(cl p Fl v) ≤ M := by
    have h2 : bad p Fl (M + 1) = 0 := by
      have := (T.b M hM le_rfl).trans_lt T.last
      have : bad p Fl (M + 1) < 1 := by exact_mod_cast this
      omega
    intro v
    by_contra hcon
    push Not at hcon
    exact absurd (Finset.card_eq_zero.1 h2) (Finset.Nonempty.ne_empty ⟨v, by simp; omega⟩)
  have hb : ∀ k, 1 ≤ k → (bad p Fl (k + 1) : ℝ) ≤ τ ^ k * N := by
    intro k hk
    by_cases hkM : k ≤ M
    · exact T.b k hk hkM
    · have : bad p Fl (k + 1) = 0 := by
        rw [bad, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ h
        have := hcl v; omega
      rw [this, Nat.cast_zero]; positivity
  have hsum : ∀ (T' : Finset V) (c : ℕ), 1 ≤ c →
      ((∑ v ∈ T', #(cl p Fl v) : ℕ) : ℝ) ≤ c * #T' + 2 * τ ^ c * N := by
    intro T' c hc
    refine (Nat.cast_le.2 (sum_cl_le hcl T' c)).trans ?_
    push_cast
    gcongr
    calc ∑ k ∈ Ico c M, (bad p Fl (k + 1) : ℝ) ≤ ∑ k ∈ Ico c M, τ ^ k * N :=
          Finset.sum_le_sum fun k hk => hb k (hc.trans (Finset.mem_Ico.1 hk).1)
      _ = (∑ k ∈ Ico c M, τ ^ k) * N := by rw [Finset.sum_mul]
      _ ≤ (τ ^ c / (1 - τ)) * N := by
          gcongr
          exact geom_sum_Ico_le_of_lt_one hτ0.le (by linarith)
      _ ≤ _ := by
          gcongr
          rw [div_le_iff₀ (by linarith)]
          nlinarith [pow_pos hτ0 c]
  have hS := hsum S 1 le_rfl
  have hS' : ((∑ v ∈ S, #(cl p Fl v) : ℕ) : ℝ) ≤ (σ + 2 * τ) * N := by
    refine hS.trans ?_
    have := T.s
    rw [pow_one, Nat.cast_one, one_mul]; linarith
  refine ⟨hcl, hS'.trans ?_, fun g => ?_⟩
  · gcongr
    have : θ ^ 12 ≤ θ ^ 1 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    rw [pow_one] at this
    have : 0 ≤ σ + 2 * τ := by positivity
    linarith
  · rcases Nat.lt_or_ge g 13 with hg | hg
    · have e1 : ((∑ v ∈ S.filter (fun v => g ≤ rank p Fl ax S v), #(cl p Fl v) : ℕ) : ℝ) ≤
          (σ + 2 * τ) * N := le_trans (by
            exact_mod_cast Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hS'
      exact room_num' hN hg h0 h1 (by positivity) hs e1
    · obtain ⟨j, hj1, hj2, hj3⟩ : ∃ j, 6 * j < g ∧ g ≤ 12 * j ∧ 1 ≤ j := ⟨(g - 1) / 6, by omega, by omega, by omega⟩
      let x := (θ / 100) ^ g
      have hx0 : 0 ≤ x := by positivity
      have e1 : τ ^ j ≤ κ ^ g := by
        rw [hτ, ← pow_mul]; exact pow_le_pow_of_le_one hκ.le (by linarith) hj2
      have e2 : κ ^ g ≤ x := pow_le_pow_left₀ hκ.le hκ1 _
      have e3 : (A : ℝ) ^ g * κ ^ g ≤ x := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hκA _
      have e4 : (#(S.filter fun v => g ≤ rank p Fl ax S v) : ℝ) ≤ 7 * x * N := by
        refine (Nat.cast_le.2 (rank_count H hheads hj1 (A ^ g))).trans ?_
        push_cast
        have := T.l g (by omega)
        have h6 : 6 * (bad p Fl (j + 1) : ℝ) * (A : ℝ) ^ g ≤ 6 * (κ ^ g * N) * (A : ℝ) ^ g := by
          gcongr; exact (hb j hj3).trans (by gcongr)
        have h7 : 6 * (κ ^ g * N) * (A : ℝ) ^ g ≤ 6 * (x * N) := by
          calc _ = 6 * ((A : ℝ) ^ g * κ ^ g * N) := by ring
            _ ≤ _ := by gcongr
        linarith
      have e5 := hsum (S.filter fun v => g ≤ rank p Fl ax S v) j hj3
      have hjg : (j : ℝ) ≤ g := by exact_mod_cast (show j ≤ g by omega)
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
      have e6 : ((∑ v ∈ S.filter (fun v => g ≤ rank p Fl ax S v), #(cl p Fl v) : ℕ) : ℝ) ≤ 9 * g * x * N := by
        refine e5.trans ?_
        calc _ ≤ (g : ℝ) * (7 * x * N) + 2 * x * N := by gcongr; exact e1.trans e2
          _ ≤ (g : ℝ) * (7 * x * N) + 2 * x * N * g := by
              have : 0 ≤ 2 * x * N := by positivity
              have := le_mul_of_one_le_right this hg1
              linarith
          _ = _ := by ring
      exact room_num hN hg h0 e6

end CubeTiling

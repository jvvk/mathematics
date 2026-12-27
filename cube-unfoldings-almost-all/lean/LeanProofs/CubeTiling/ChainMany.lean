import LeanProofs.CubeTiling.Chains
import LeanProofs.CubeTiling.TreeSide

/-!
# Almost every tree has linearly many pendant chains
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real Filter
open scoped Classical Topology

variable {V : Type} [Fintype V]

def nch (q : V → Option V) : ℕ := #(univ.filter fun t : V × V × V => Chn q t)

theorem nch_le (q : V → Option V) : nch q ≤ Fintype.card V := by
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun t => t.1) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro t ht t' ht' e
  exact (mem_filter.1 (mem_coe.1 ht)).2.ext_a (mem_filter.1 (mem_coe.1 ht')).2 e

theorem nch_first (hN : 4 ≤ Fintype.card V) :
    (Fintype.card V - 3) ^ Fintype.card V ≤ ∑ q ∈ rootedTrees V, nch q := by
  have h0 : ∑ q ∈ rootedTrees V, nch q =
      ∑ t : V × V × V, #((rootedTrees V).filter fun q => Chn q t) := by
    simp only [nch, Finset.card_filter]; exact Finset.sum_comm
  have hinj : Function.Injective fun f : Fin 3 ↪ V => ((f 0, f 1, f 2) : V × V × V) := by
    intro f g h
    simp only [Prod.mk.injEq] at h
    ext i; fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have h1 : (Fintype.card V - 3) ^ 3 ≤ Fintype.card (Fin 3 ↪ V) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_sub_le_descFactorial _ _)
  calc (Fintype.card V - 3) ^ Fintype.card V =
        (Fintype.card V - 3) ^ 3 * (Fintype.card V - 3) ^ (Fintype.card V - 3) := by
        rw [← pow_add]; congr 1; omega
    _ ≤ Fintype.card (Fin 3 ↪ V) * (Fintype.card V - 3) ^ (Fintype.card V - 3) := Nat.mul_le_mul_right _ h1
    _ = ∑ _f : Fin 3 ↪ V, (Fintype.card V - 3) ^ (Fintype.card V - 3) := by simp
    _ ≤ ∑ f : Fin 3 ↪ V, #((rootedTrees V).filter fun q => Chn q ((f 0, f 1, f 2) : V × V × V)) := by
        refine Finset.sum_le_sum fun f _ => chain_lower ?_ ?_ ?_ hN
        · exact f.injective.ne (by decide)
        · exact f.injective.ne (by decide)
        · exact f.injective.ne (by decide)
    _ = ∑ t ∈ univ.image (fun f : Fin 3 ↪ V => ((f 0, f 1, f 2) : V × V × V)),
          #((rootedTrees V).filter fun q => Chn q t) :=
        (Finset.sum_image (f := fun t => #((rootedTrees V).filter fun q => Chn q t)) hinj.injOn).symm
    _ ≤ _ := by rw [h0]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem nch_second (hN : 7 ≤ Fintype.card V) :
    ∑ q ∈ rootedTrees V, nch q ^ 2 ≤ ∑ q ∈ rootedTrees V, nch q +
      Fintype.card V ^ 6 * (Fintype.card V - 6) ^ (Fintype.card V - 5) := by
  have h1 : ∀ q : V → Option V, nch q ^ 2 = nch q +
      #((univ : Finset ((V × V × V) × (V × V × V))).filter fun z => z.1 ≠ z.2 ∧ Chn q z.1 ∧ Chn q z.2) := by
    intro q
    have : (univ.filter fun t : V × V × V => Chn q t) ×ˢ (univ.filter fun t : V × V × V => Chn q t) =
        (univ.filter fun t : V × V × V => Chn q t).diag ∪
          (univ : Finset ((V × V × V) × (V × V × V))).filter fun z => z.1 ≠ z.2 ∧ Chn q z.1 ∧ Chn q z.2 := by
      ext z
      simp only [mem_product, mem_filter, mem_univ, true_and, mem_union, Finset.mem_diag]
      constructor
      · intro h
        by_cases e : z.1 = z.2
        · exact Or.inl ⟨h.1, e⟩
        · exact Or.inr ⟨e, h⟩
      · rintro (⟨a, b⟩ | h)
        · exact ⟨a, b ▸ a⟩
        · exact h.2
    rw [pow_two, nch, ← Finset.card_product, this, Finset.card_union_of_disjoint, Finset.diag_card]
    rw [Finset.disjoint_left]
    intro z h h'
    exact (mem_filter.1 h').2.1 (Finset.mem_diag.1 h).2
  simp only [h1]
  rw [Finset.sum_add_distrib]
  refine Nat.add_le_add_left ?_ _
  have h2 : ∑ q ∈ rootedTrees V, #((univ : Finset ((V × V × V) × (V × V × V))).filter fun z =>
      z.1 ≠ z.2 ∧ Chn q z.1 ∧ Chn q z.2) =
      ∑ z : (V × V × V) × (V × V × V), #((rootedTrees V).filter fun q => z.1 ≠ z.2 ∧ Chn q z.1 ∧ Chn q z.2) := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  rw [h2]
  refine (Finset.sum_le_card_nsmul _ _ ((Fintype.card V - 6) ^ (Fintype.card V - 5)) fun z _ => ?_).trans
    (le_of_eq ?_)
  · by_cases e : z.1 = z.2
    · rw [Finset.filter_eq_empty_iff.2 fun q _ h => h.1 e]; simp
    · refine le_trans (Finset.card_le_card fun q hq => ?_) (chain_upper hN e)
      obtain ⟨a, b⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨a, b.2⟩
  · rw [Finset.card_univ, smul_eq_mul]
    simp only [Fintype.card_prod]
    ring

theorem chain_num1 {N : ℕ} (hN : 100 ≤ N) : (N : ℝ) / 60 ≤ ((N : ℝ) - 3) ^ N / (N : ℝ) ^ (N - 1) := by
  have hN' : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : exp (-4) ≤ (((N : ℝ) - 3) / N) ^ N := by
    have hx : (0 : ℝ) < ((N : ℝ) - 3) / N := div_pos (by linarith) (by linarith)
    have h2 : exp (-(4 / N)) ≤ ((N : ℝ) - 3) / N := by
      rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) hx, inv_div]
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [div_add_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    calc exp (-4) = exp (-(4 / N)) ^ N := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ _ := by gcongr
  have h3 : (1 : ℝ) / 60 ≤ exp (-4) := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (exp_pos _) ?_
    calc exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 4 := by gcongr; exact Real.exp_one_lt_d9.le
      _ ≤ 60 := by norm_num
  have h4 : (N : ℝ) ^ N = N ^ (N - 1) * N := by rw [← pow_succ]; congr 1; omega
  calc (N : ℝ) / 60 = N * (1 / 60) := by ring
    _ ≤ N * (((N : ℝ) - 3) / N) ^ N := by gcongr; exact h3.trans h1
    _ = _ := by rw [div_pow, h4]; field_simp

theorem chain_num2 {N : ℕ} (hN : 100 ≤ N) :
    (N : ℝ) ^ 6 * ((N : ℝ) - 6) ^ (N - 5) / (N : ℝ) ^ (N - 1) ≤
      (((N : ℝ) - 3) ^ N / (N : ℝ) ^ (N - 1)) ^ 2 * (1 + 60 / (N - 3)) := by
  have hN' : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : (0 : ℝ) < (N : ℝ) - 3 := by linarith
  have h6 : (0 : ℝ) < (N : ℝ) - 6 := by linarith
  have h0 : (0 : ℝ) < N := by linarith
  have a1 : ((N : ℝ) * (N - 6)) ^ (N - 5) ≤ (((N : ℝ) - 3) ^ 2) ^ (N - 5) := by gcongr; nlinarith
  have a2 : ((N : ℝ) / (N - 3)) ^ 10 ≤ 1 + 60 / (N - 3) := by
    have hx : (30 : ℝ) / (N - 3) ≤ 1 := by rw [div_le_one h3]; linarith
    have hx0 : (0 : ℝ) < 30 / (N - 3) := by positivity
    have b1 := Real.abs_exp_sub_one_sub_id_le (x := 30 / ((N : ℝ) - 3)) (by rw [abs_of_pos hx0]; exact hx)
    have b2 := (abs_le.1 b1).2
    calc ((N : ℝ) / (N - 3)) ^ 10 ≤ exp (3 / (N - 3)) ^ 10 := by
          gcongr
          refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
          field_simp; ring
      _ = exp (30 / (N - 3)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ 1 + 2 * (30 / (N - 3)) := by nlinarith
      _ = _ := by ring
  have e1 : (N : ℝ) ^ (N - 1) = N ^ (N - 5) * N ^ 4 := by rw [← pow_add]; congr 1; omega
  have e2 : ((N : ℝ) - 3) ^ N = (N - 3) ^ (N - 5) * (N - 3) ^ 5 := by rw [← pow_add]; congr 1; omega
  have a3 : (N : ℝ) ^ 10 ≤ (N - 3) ^ 10 * (1 + 60 / (N - 3)) := by
    rw [div_pow, div_le_iff₀ (by positivity)] at a2; linarith
  rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), e1, e2]
  have hpos : (0 : ℝ) < 1 + 60 / (N - 3) := by positivity
  calc (N : ℝ) ^ 6 * ((N : ℝ) - 6) ^ (N - 5) * (N ^ (N - 5) * N ^ 4) ^ 2 =
        ((N : ℝ) * (N - 6)) ^ (N - 5) * N ^ 10 * (N ^ (N - 5) * N ^ 4) := by
        rw [mul_pow (N : ℝ) ((N : ℝ) - 6)]; ring
    _ ≤ (((N : ℝ) - 3) ^ 2) ^ (N - 5) * ((N - 3) ^ 10 * (1 + 60 / (N - 3))) * (N ^ (N - 5) * N ^ 4) := by
        gcongr
    _ = _ := by rw [← pow_mul, mul_comm 2, pow_mul]; ring

/-- **Linearly many pendant chains.** -/
theorem chain_many {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop, ∀ {V : Type} [Fintype V] [Nonempty V]
    {opp : V → V}, Fintype.card V = N → IsPairing opp →
      Pr opp (fun q _ => (nch q : ℝ) < N / 120) ≤ δ := by
  filter_upwards [eventually_ge_atTop 100, ev_nat (32000 / δ)] with N hN hN2 V _ _ opp hV hopp
  subst hV
  set N := Fintype.card V with hNV
  have hN' : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have hT : (0 : ℝ) < (N : ℝ) ^ (N - 1) := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = ((N : ℝ) - 3) ^ N / (N : ℝ) ^ (N - 1) := ⟨_, rfl⟩
  have hm1 : (N : ℝ) / 60 ≤ m := hm ▸ chain_num1 hN
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm1
  have c3 : ((N - 3 : ℕ) : ℝ) = (N : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have c6 : ((N - 6 : ℕ) : ℝ) = (N : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; norm_num
  have s1 : m * (N : ℝ) ^ (N - 1) ≤ ∑ q ∈ rootedTrees V, (nch q : ℝ) := by
    have := nch_first (V := V) (by omega)
    rw [hm, div_mul_cancel₀ _ hT.ne', ← c3]
    exact_mod_cast this
  have s2 : ∑ q ∈ rootedTrees V, (nch q : ℝ) ≤ N * (N : ℝ) ^ (N - 1) := by
    refine (Finset.sum_le_card_nsmul _ _ (N : ℝ) fun q _ => by exact_mod_cast nch_le q).trans ?_
    rw [card_rooted, nsmul_eq_mul]; push_cast; exact (mul_comm _ _).le
  have s3 : ∑ q ∈ rootedTrees V, (nch q : ℝ) ^ 2 ≤ ∑ q ∈ rootedTrees V, (nch q : ℝ) +
      m ^ 2 * (1 + 60 / (N - 3)) * (N : ℝ) ^ (N - 1) := by
    have h := nch_second (V := V) (by omega)
    have h' : ∑ q ∈ rootedTrees V, (nch q : ℝ) ^ 2 ≤ ∑ q ∈ rootedTrees V, (nch q : ℝ) +
        (N : ℝ) ^ 6 * ((N : ℝ) - 6) ^ (N - 5) := by rw [← c6]; exact_mod_cast h
    have := chain_num2 hN
    rw [div_le_iff₀ hT, ← hm] at this
    linarith
  have h1 : Pr opp (fun q _ => (nch q : ℝ) < N / 120) ≤
      Ex opp (fun q _ => 4 / m ^ 2 * ((nch q : ℝ) - m) ^ 2) := by
    refine Ex_mono hopp fun q o μ _ _ => ?_
    split_ifs with h
    · have h2 : m / 2 ≤ m - nch q := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    · positivity
  refine h1.trans ?_
  rw [Ex_tree, div_le_iff₀ hT, ← Finset.mul_sum]
  have h2 : ∑ q ∈ rootedTrees V, ((nch q : ℝ) - m) ^ 2 = ∑ q ∈ rootedTrees V, (nch q : ℝ) ^ 2 -
      2 * m * ∑ q ∈ rootedTrees V, (nch q : ℝ) + m ^ 2 * (N : ℝ) ^ (N - 1) := by
    have hc : (#(rootedTrees V) : ℝ) = (N : ℝ) ^ (N - 1) := by rw [card_rooted]; push_cast; rfl
    rw [← hc, mul_comm (m ^ 2), ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h3 : ∑ q ∈ rootedTrees V, ((nch q : ℝ) - m) ^ 2 ≤
      (N + m ^ 2 * (60 / (N - 3))) * (N : ℝ) ^ (N - 1) := by
    rw [h2]
    have := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 2 * m by positivity)
    nlinarith
  calc 4 / m ^ 2 * ∑ q ∈ rootedTrees V, ((nch q : ℝ) - m) ^ 2 ≤
        4 / m ^ 2 * ((N + m ^ 2 * (60 / (N - 3))) * (N : ℝ) ^ (N - 1)) := by gcongr
    _ = (4 * N / m ^ 2 + 240 / (N - 3)) * (N : ℝ) ^ (N - 1) := by
        have : (N : ℝ) - 3 ≠ 0 := by linarith
        field_simp; ring
    _ ≤ δ * (N : ℝ) ^ (N - 1) := by
        gcongr
        have t1 : 4 * (N : ℝ) / m ^ 2 ≤ 14400 / N := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : ((N : ℝ) / 60) ^ 2 ≤ m ^ 2 := by gcongr
          nlinarith
        have t2 : 240 / ((N : ℝ) - 3) ≤ 480 / N := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
        have t3 : 32000 / (N : ℝ) ≤ δ := by
          rw [div_le_iff₀ hδ] at hN2; rw [div_le_iff₀ (by positivity)]; linarith
        have t4 : 14400 / (N : ℝ) + 480 / N ≤ 32000 / N := by
          rw [← add_div]; gcongr; norm_num
        linarith

end CubeTiling

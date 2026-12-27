import LeanProofs.CubeTiling.Average
import LeanProofs.CubeTiling.TreeMain
import LeanProofs.CubeTiling.LegalCount

/-!
# Almost every legal tree has a good labelling
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset RandomTree.Colour Real Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {opp : V → V}

theorem prob_unif {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    prob (unif A) P = (#(univ.filter P) : ℝ) / Fintype.card A := by
  unfold prob; rw [mean_unif, Finset.sum_boole]

/-- Averaging over the partners of the chosen middles. -/
theorem swap_avg (hopp : IsPairing opp) [Nonempty V] {q : V → Option V} {lf : V → V} {U E : Finset V}
    {C1 C2 : Finset (V × V × V)} (P : Split q lf U E C1 C2) (m : ℕ) (A B : (V → V) → Prop) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (h : ∀ μ, IsPairing μ → A μ → ∀ x l y q' a b c : Fin m → V, Grp q μ x l y q' a b c →
      Function.Injective a → Function.Injective b → Function.Injective c →
      prob (unif (Equiv.Perm (Fin m))) (fun τ => B (cj μ (mv y τ))) ≤ δ) :
    mprob opp (fun μ => m ≤ nsel U E lf μ ∧ A μ ∧ B μ) ≤ δ := by
  obtain ⟨pick, hpick⟩ := exists_pick V m
  let J : (V → V) → Finset V := fun μ => U.filter fun x => μ x ∈ E ∧ μ (lf x) ∈ E
  let x : (V → V) → Fin m → V := fun μ => pick (J μ)
  let g : Equiv.Perm V → Equiv.Perm (Fin m) → Equiv.Perm V := fun σ τ =>
    mv (cj opp σ ∘ x (cj opp σ)) τ * σ
  let Hs : Finset (Equiv.Perm V) := univ.filter fun σ => m ≤ #(J (cj opp σ))
  have hg : ∀ σ τ, cj opp (g σ τ) = cj (cj opp σ) (mv (cj opp σ ∘ x (cj opp σ)) τ) := fun σ τ => cj_mul _ _
  have hG : ∀ μ, IsPairing μ → m ≤ #(J μ) → ∃ a b c : Fin m → V,
      Grp q μ (x μ) (lf ∘ x μ) (μ ∘ x μ) (μ ∘ lf ∘ x μ) a b c ∧ Function.Injective a ∧
      Function.Injective b ∧ Function.Injective c := by
    intro μ hμ hm
    obtain ⟨h1, h2⟩ := hpick (J μ) hm
    exact P.grp hμ h1 (fun i => (mem_filter.1 (h2 i)).1) (fun i => (mem_filter.1 (h2 i)).2.1)
      fun i => (mem_filter.1 (h2 i)).2.2
  have hJ : ∀ μ, IsPairing μ → m ≤ #(J μ) → ∀ τ, J (cj μ (mv (μ ∘ x μ) τ)) = J μ ∧
      cj μ (mv (μ ∘ x μ) τ) ∘ x μ = (μ ∘ x μ) ∘ τ := by
    intro μ hμ hm τ
    obtain ⟨a, b, c, G, -, -, -⟩ := hG μ hμ hm
    obtain ⟨h1, h2⟩ := hpick (J μ) hm
    have hxU : ∀ i, x μ i ∈ U := fun i => (mem_filter.1 (h2 i)).1
    have hyE : ∀ i, μ (x μ i) ∈ E := fun i => (mem_filter.1 (h2 i)).2.1
    have hx := cj_mv_x G hμ τ
    refine ⟨?_, funext hx⟩
    refine Finset.filter_congr fun v hv => ?_
    have e2 : cj μ (mv (μ ∘ x μ) τ) (lf v) = μ (lf v) := cj_mv_ne G hμ τ (fun i => P.lf_ne_mid hv (hxU i))
      fun i e => (P.notE hv).2 (e ▸ hyE i)
    rw [e2]
    by_cases hi : ∃ i, v = x μ i
    · obtain ⟨i, rfl⟩ := hi
      rw [hx i]
      exact ⟨fun h => ⟨hyE i, h.2⟩, fun h => ⟨hyE _, h.2⟩⟩
    · push Not at hi
      rw [cj_mv_ne G hμ τ hi fun i e => (P.notE hv).1 (e ▸ hyE i)]
  have key := orbit_avg Hs g ?_ ?_ ?_ (fun σ => A (cj opp σ)) (fun σ => B (cj opp σ)) hδ ?_
  · unfold mprob
    rw [prob_unif, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun σ hσ => ?_)) (key.trans ?_)
    · simp only [mem_filter, mem_univ, true_and] at hσ
      obtain ⟨a, b⟩ := hσ
      unfold nsel at a
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, b⟩
      convert a
    · gcongr; exact Finset.card_le_univ _
  · intro σ hσ τ
    have hm := (mem_filter.1 hσ).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [hg, (hJ _ (cj_pairing hopp σ) hm τ).1]; exact hm
  · intro σ hσ τ τ'
    have hm := (mem_filter.1 hσ).2
    have hp := cj_pairing hopp σ
    obtain ⟨a, b, c, G, -, -, -⟩ := hG _ hp hm
    obtain ⟨h1, h2⟩ := hJ _ hp hm τ
    have h3 : cj opp (g σ τ) ∘ x (cj opp (g σ τ)) = (cj opp σ ∘ x (cj opp σ)) ∘ τ := by
      rw [hg]
      have : x (cj (cj opp σ) (mv (cj opp σ ∘ x (cj opp σ)) τ)) = x (cj opp σ) := congrArg pick h1
      rw [this]; exact h2
    change mv (cj opp (g σ τ) ∘ x (cj opp (g σ τ))) τ' * g σ τ = _
    rw [h3, ← mul_assoc, mv_mul (G.injy hp)]
  · intro σ _
    change mv _ 1 * σ = σ
    rw [mv_one, one_mul]
  · intro σ hσ hA
    have hm := (mem_filter.1 hσ).2
    have hp := cj_pairing hopp σ
    obtain ⟨a, b, c, G, ha, hb, hc⟩ := hG _ hp hm
    have := h _ hp hA _ _ _ _ _ _ _ G ha hb hc
    rw [prob_unif, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at this
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun τ hτ => ?_)) this
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← hg]; exact (mem_filter.1 hτ).2

/-- Splitting the chains. -/
theorem exists_split (q : V → Option V) : ∃ (lf : V → V) (U E : Finset V) (C1 C2 : Finset (V × V × V)),
    (∃ o, RT q o) → Split q lf U E C1 C2 ∧ nch q ≤ 2 * #U + 1 ∧ nch q ≤ 2 * #E + 1 := by
  by_cases H : ∃ o, RT q o
  swap
  · exact ⟨id, ∅, ∅, ∅, ∅, fun h => absurd h H⟩
  let C : Finset (V × V × V) := univ.filter fun t => Chn q t
  obtain ⟨C1, h1, h2⟩ := Finset.exists_subset_card_eq (show #C / 2 ≤ #C by omega)
  obtain ⟨C2, h3, h4⟩ := Finset.exists_subset_card_eq (show #C / 2 ≤ #(C \ C1) by
    rw [Finset.card_sdiff_of_subset h1]; omega)
  have hC : ∀ t ∈ C, Chn q t := fun t ht => (mem_filter.1 ht).2
  have hC1 : ∀ t ∈ C1, Chn q t := fun t ht => hC t (h1 ht)
  have hC2 : ∀ t ∈ C2, Chn q t := fun t ht => hC t (mem_sdiff.1 (h3 ht)).1
  let lf : V → V := fun x => if h : ∃ t ∈ C1, t.2.1 = x then h.choose.2.2 else x
  refine ⟨lf, C1.image fun t => t.2.1, C2.image fun t => t.2.2, C1, C2, fun _ => ⟨⟨hC1, hC2, ?_, rfl, rfl,
    fun t ht => ?_⟩, ?_, ?_⟩⟩
  · rw [Finset.disjoint_left]
    exact fun t ht ht' => (mem_sdiff.1 (h3 ht')).2 ht
  · have h : ∃ t' ∈ C1, t'.2.1 = t.2.1 := ⟨t, ht, rfl⟩
    simp only [lf, dif_pos h]
    rw [(hC1 _ h.choose_spec.1).ext_x (hC1 t ht) h.choose_spec.2]
  · rw [Finset.card_image_of_injOn fun t ht t' ht' e =>
      (hC1 t (mem_coe.1 ht)).ext_x (hC1 t' (mem_coe.1 ht')) e, h2]
    change #C ≤ _; omega
  · rw [Finset.card_image_of_injOn fun t ht t' ht' e =>
      (hC2 t (mem_coe.1 ht)).ext_l (hC2 t' (mem_coe.1 ht')) e, h4]
    change #C ≤ _; omega

theorem sel_num {N u e : ℕ} (hN : 100000 ≤ N) (hu : (N : ℝ) / 120 ≤ 2 * u + 1) (he : (N : ℝ) / 120 ≤ 2 * e + 1) :
    2 * ((N : ℝ) / 10 ^ 9) ≤ u * (((e * (e - 1) : ℕ) : ℝ) / (2 * (N : ℝ) ^ 2)) := by
  have hN' : (100000 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ) / 300 ≤ u := by linarith
  have h2 : (N : ℝ) / 300 ≤ e := by linarith
  have h3 : (N : ℝ) / 400 ≤ ((e - 1 : ℕ) : ℝ) := by
    have : 1 ≤ e := by
      have : (0 : ℝ) < e := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub this]; push_cast; linarith
  have hp : (0 : ℝ) < N := by linarith
  rw [← mul_div_assoc (u : ℝ), le_div_iff₀ (by positivity)]
  push_cast
  calc 2 * ((N : ℝ) / 10 ^ 9) * (2 * N ^ 2) ≤ (N : ℝ) / 300 * (N / 300 * (N / 400)) := by
        have : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
        nlinarith
    _ ≤ _ := by gcongr

theorem ev_tail {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop,
    2 * exp (-(((N : ℝ) / 10 ^ 9) ^ 2 / (512 * N))) ≤ δ := by
  filter_upwards [ev_nat (512 * 10 ^ 18 * (2 / δ)), eventually_ge_atTop 1] with N h1 h2
  have hN : (0 : ℝ) < N := by exact_mod_cast h2
  have e : ((N : ℝ) / 10 ^ 9) ^ 2 / (512 * N) = N / (512 * 10 ^ 18) := by field_simp
  rw [e, Real.exp_neg]
  have h3 : 2 / δ ≤ exp (N / (512 * 10 ^ 18)) := by
    refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    rw [le_div_iff₀ (by positivity)]; linarith
  rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  rwa [div_le_iff₀ hδ, mul_comm] at h3

/-- **Almost every legal pair of a tree and a pairing has a labelling that meets each slot once.** -/
theorem almost_all {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ N0 : ℕ, ∀ N ≥ N0, ∀ {V : Type} [Fintype V] [Nonempty V]
    {opp : V → V} {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card V = N →
      N = 2 * (Fintype.card ι + 1) → IsPairing opp →
      Pr opp (fun q μ => Legal μ (gr q) ∧ ¬ Good ι (2 * N) q μ) ≤ 12 * ε := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / 10 ^ 9 := ⟨_, rfl⟩
  obtain ⟨θ, hθ, hθ1, hfix⟩ := fixed (r := r) (by rw [hr]; positivity) (by rw [hr]; norm_num)
  obtain ⟨K, hK, htree⟩ := tree_side hθ hθ1 hε hε1
  obtain ⟨β, hβ, hfix⟩ := hfix K hK
  obtain ⟨N1, hfix⟩ := hfix ε hε
  obtain ⟨N2, htree⟩ := htree β hβ
  obtain ⟨N3, h3⟩ := eventually_atTop.1 ((chain_many hε).and ((ev_tail hε).and (ev_nat (4 / θ))))
  refine ⟨max (max N1 N2) (max N3 100000), fun N hN V _ _ opp ι _ _ hV hι hopp => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨⟨hN1, hN2⟩, hN3, hN4⟩ := hN
  obtain ⟨hch, htail, hθN⟩ := h3 N hN3
  haveI : NeZero N := ⟨by omega⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have p1 := htree N hN2 hV hopp
  have p2 := hch hV hopp
  choose lf U E C1 C2 hsplit using exists_split (V := V)
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊r * N / 4⌋₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) ≤ r * N / 4 := hm ▸ Nat.floor_le (by rw [hr]; positivity)
  have hm2 : r * N / 4 < m + 1 := hm ▸ Nat.lt_floor_add_one _
  have hm3 : |4 * (m : ℝ) - r * N| ≤ θ * N := by
    rw [div_le_iff₀ hθ] at hθN
    rw [abs_le]; constructor <;> linarith
  -- few selections
  have p3 : Pr opp (fun q μ => (N : ℝ) / 120 ≤ nch q ∧ (nsel (U q) (E q) (lf q) μ : ℝ) < N / 10 ^ 9) ≤ ε := by
    refine Pr_mprob hopp hε.le fun q o H hG => ?_
    obtain ⟨P, s1, s2⟩ := hsplit q ⟨o, H⟩
    refine (nsel_tail hopp (by omega) P.lf_inj (fun x hx => P.x_ne hx) (fun x hx => P.notE hx)
      (by positivity) ?_).trans ?_
    · rw [hV]
      refine sel_num hN4 (hG.trans ?_) (hG.trans ?_)
      · exact_mod_cast s1
      · exact_mod_cast s2
    · rw [hV]; exact htail
  -- groups
  have p4 : Pr opp (fun q μ => True ∧ (m ≤ nsel (U q) (E q) (lf q) μ ∧
      (TreeGood N K θ β q μ ∧ Legal μ (gr q)) ∧ ¬ Good ι (2 * N) q μ)) ≤ ε := by
    refine Pr_mprob hopp hε.le fun q o H _ => ?_
    obtain ⟨P, -, -⟩ := hsplit q ⟨o, H⟩
    refine swap_avg hopp P m (fun μ => TreeGood N K θ β q μ ∧ Legal μ (gr q))
      (fun μ => ¬ Good ι (2 * N) q μ) hε.le ?_
    rintro μ hμ ⟨hT, hL⟩ x l y q' a b c G ha hb hc
    obtain ⟨f, hf⟩ := exists_frame hμ o (ι := ι) (by omega)
    obtain ⟨R, -, hR⟩ := exists_rolling hμ hL o f hf
    obtain ⟨mm, nc, B1, B2, B3, Y, T⟩ := hT.2 (Option ι) R.axo o H
      (fun i => by convert R.axo_heads H hμ hL hT.1 i)
      (fun v hv => by obtain ⟨z, z1, z2, -, z3⟩ := R.axo_copy H hμ hL hv; exact ⟨z, z1, z2, z3⟩)
    exact hfix N m hN1 hm3 hV H hμ hL G ha hb hc hT.1 R hR _ _ _ _ _ _ _ Y T
  refine le_trans (Pr_mono hopp (B := fun q μ => (¬ TreeGood N K θ β q μ) ∨ ((nch q : ℝ) < N / 120) ∨
    ((N : ℝ) / 120 ≤ nch q ∧ (nsel (U q) (E q) (lf q) μ : ℝ) < N / 10 ^ 9) ∨
    (True ∧ (m ≤ nsel (U q) (E q) (lf q) μ ∧ (TreeGood N K θ β q μ ∧ Legal μ (gr q)) ∧
      ¬ Good ι (2 * N) q μ))) fun q o μ H hμ h => ?_) ?_
  · by_cases c1 : TreeGood N K θ β q μ
    swap
    · exact Or.inl c1
    rcases lt_or_ge (nch q : ℝ) (N / 120) with c2 | c2
    · exact Or.inr (Or.inl c2)
    rcases lt_or_ge (nsel (U q) (E q) (lf q) μ : ℝ) (N / 10 ^ 9) with c3 | c3
    · exact Or.inr (Or.inr (Or.inl ⟨c2, c3⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨trivial, ?_, ⟨c1, h.1⟩, h.2⟩))
      have : (m : ℝ) ≤ nsel (U q) (E q) (lf q) μ := by
        refine le_trans ?_ c3
        rw [hr] at hm1
        have : 1 / 10 ^ 9 * (N : ℝ) / 4 ≤ N / 10 ^ 9 := by
          rw [one_div_mul_eq_div]; exact div_le_self (by positivity) (by norm_num)
        linarith
      exact_mod_cast this
  · refine (Pr_or hopp _ _).trans ((add_le_add p1 ((Pr_or hopp _ _).trans (add_le_add p2
      ((Pr_or hopp _ _).trans (add_le_add p3 p4))))).trans ?_)
    linarith

end CubeTiling

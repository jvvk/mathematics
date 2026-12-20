import Charges
open MeasureTheory Finset Filter
open scoped ENNReal
noncomputable section
namespace Corner.Mesh
lemma credit_height {w : Pattern} {h : ℕ} {A : Phase} {x : Site} (v : w ∈ credit h A x) :
    w ∈ atHeight x h := by
  obtain ⟨c,s,⟨p,⟨_,l⟩,f,a,b⟩,e⟩ := v
  have k := l.change_base e
  have g := k.pair f
  rw [a,b] at g
  exact (k.atHeight_iff f h).mpr (g.unique p).2
lemma credit_charge (h : ℕ) (x : Site) (w : Pattern) :
    ∑ A : Phase, countMark (credit h A x) 1 w ≤
    ∑ y ∈ offsets 1, countMark (charge h x y) 1 w := by
  by_cases e : ∃ A, w ∈ credit h A x
  · obtain ⟨A,k⟩ := e
    obtain ⟨y,hy,v⟩ := credit_anchor k
    have j : w ∈ charge h x y := ⟨credit_height k,v⟩
    rw [sum_eq_single_of_mem A (mem_univ _)]
    · apply le_trans _ (single_le_sum (f := fun y => countMark (charge h x y) 1 w)
        (fun _ _ => bot_le) hy)
      simp [countMark,k,j]
    · exact fun B _ n => Set.indicator_of_notMem (fun u => n (credit_unique u k).2) _
  · push Not at e
    exact le_trans (le_of_eq (sum_eq_zero fun A _ => Set.indicator_of_notMem (e A) _)) bot_le
lemma totalW_le (p q : Bias) (h : ℕ) : totalW p q h ≤ pop p q h := by
  have k (A : Phase) := outer_mean p q (orient_sign A h) (start A h) h
  have f := Mean.finite univ (fun A _ => k A) (fun A _ => W_nonneg p q A h)
  apply (ENNReal.ofReal_le_ofReal_iff (pop_nonneg ..)).mp
  rw [show ENNReal.ofReal (totalW p q h) = _ from f.2.symm]
  refine le_trans (lintegral_mono ?_) (charge_integral p q h)
  intro w
  dsimp only
  simp_rw [credit_sum]
  have r := ENNReal.tsum_le_tsum fun x => credit_charge h x w
  rw [sum_exchange] at r
  exact r
theorem vertex_law (p q : Bias) : totalW p q = pop p q := by
  funext h
  refine (totalW_le p q h).eq_or_lt.resolve_right fun e => ?_
  have a := total_sum p q
  have b := pop_total p q
  have r := a.summable.tsum_lt_tsum (totalW_le p q) e b.summable
  rw [a.tsum_eq,b.tsum_eq] at r
  exact (lt_irrefl _) r
theorem origin_recurrence (p q : Bias) : Rec (pop p q) := by
  rw [←vertex_law]; exact biased_recurrence p q
theorem origin_bound (p q : Bias) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      pop p q n ≤ C*(n:ℝ)^(-(1+alpha)) ∧
      4 - (∑ j ∈ range n, pop p q j) ≤ C/(n:ℝ)^alpha := by
  rw [←vertex_law]; exact vertex_bound p q
theorem origin_alternative (p q : Bias) :
    surfaceOrder (pop p q) ∨ Scale (pop p q) (-(1+alpha)) (fun _ => True) := by
  rw [←vertex_law]; exact biased_alternative p q
#print axioms vertex_law
#print axioms origin_recurrence
#print axioms origin_bound
#print axioms origin_alternative
end Corner.Mesh


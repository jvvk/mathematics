import LeanProofs.InvolutionGrothendieck.IGTFRectangle

open IGF
namespace IG

theorem retained_cell {N J K t p q : ℕ} {v x : Inv}
 (hv : v ∈ allInvs N) (hx : x ∈ allInvs N) (hJ : J ≤ N) (hK : K ≤ N) (hvk : ev v J = K) (ht : t < ev x K)
 (sep : ∀ i, FreeRise v J i → J < ev v i ∨ K < i)
 (dom : ∀ r s, r ≤ N → s ≤ N → crk v r s ≤ crk x r s)
 (eq : ∀ r s, r ≤ N → s ≤ N → ¬ inD v J r s → ¬ inD v J s r → crk x r s = crk v r s)
 (cell : inD v J p q) (inc : crk v p q < crk x p q) :
 ∃ a, FreeRise v J a ∧ t < a ∧ a ≤ p ∧ p < J ∧ ev v a ≤ q ∧ q < K := by
  obtain ⟨i,hi,hip,hp,hc,hq⟩ := cell
  rw [hvk] at hq
  by_cases hti : t < i
  · exact ⟨i,hi,hti,hip,hp,hc,hq⟩
  have hi1 := hi.1
  have hiK := hi.2.2.1
  rw [hvk] at hiK
  have hz : crk x J q = crk v J q := by
    apply eq _ _ hJ (by omega)
    · rintro ⟨b, _, _, h, _⟩; omega
    · rintro ⟨b, hb, hbq, _, h1, h2⟩
      rcases sep b hb with h | h <;> omega
  have hb : crk x p K = crk v p K := by
    apply eq _ _ (by omega) hK
    · rintro ⟨b, _, _, _, _, h⟩; omega
    · rintro ⟨b, hbf, hbK, _, h1, _⟩
      rcases sep b hbf with h | h <;> omega
  have ha := forced_endpoint hv hx hJ hK hvk hi hip hp hc hq inc
    (dom J (K-1) hJ (by omega)) hz hb
  have haN := ev_range hx (a := K) (by omega) hK
  have htK := ev_invol hx (a := K) (by omega) hK
  have hr := ev_range hv haN.1 haN.2
  have hfr : FreeRise v J (ev x K) := by
    by_contra hnf
    have four : ∀ r s, (r = ev x K - 1 ∨ r = ev x K) →
        (s = ev v (ev x K) - 1 ∨ s = ev v (ev x K)) → crk x r s = crk v r s := by
      intro r s h1 h2
      apply eq _ _ (by omega) (by omega)
      · exact rowloc_not_inD hv (by omega) hJ haN.1 haN.2 (by omega) hnf r s h1 h2
      · rintro ⟨b,hbf,_,hJ',hr',hrK⟩
        have := hbf.2.1
        rcases sep b hbf with h | h
        · omega
        · rcases sep i hi with h' | h' <;> omega
    have x1 := four _ _ (Or.inl rfl) (Or.inl rfl)
    have x2 := four _ _ (Or.inr rfl) (Or.inl rfl)
    have x3 := four _ _ (Or.inl rfl) (Or.inr rfl)
    have x4 := four _ _ (Or.inr rfl) (Or.inr rfl)
    have ee : ev x K - 1 + 1 = ev x K := by omega
    have ex : ev x (ev x K) = ev v (ev x K) := by
      simpa only [ee] using (row_eq_of_cells (x := x) (p := ev x K - 1) hv (by omega)
        (by simpa only [ee] using x1) (by simpa only [ee] using x2)
        (by simpa only [ee] using x3) (by simpa only [ee] using x4))
    have := ev_inj hv haN.1 haN.2 (by omega : 1 ≤ J) hJ (ex.symm.trans (htK.trans hvk.symm))
    omega
  refine ⟨_,hfr,ht,ha,hp,?_,hq⟩
  by_contra h
  exact hi.2.2.2 _ (by omega) (by omega) ⟨by omega, hfr.2.2.1⟩

#print axioms retained_cell
end IG

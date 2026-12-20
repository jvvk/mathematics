import Separated
open MeasureTheory Set
noncomputable section
namespace Corner.Duration
def retain (p : Bias) := flux p * (1-p.val) / 512
lemma retain_pos (p : Bias) : 0 < retain p := by
  have := flux_pos p.property
  have := p.property.2
  unfold retain; exact div_pos (mul_pos (flux_pos p.property) (by linarith)) (by norm_num)
lemma retain_axis (p q : Bias) {n : ℕ} (hn : 0 < n) (b : Bool) (a : ℤ) (e : a%2=0) :
    flux (marginal p q b) * (1-marginal p q b) / 512 ≤
      (n:ℝ)^2 * (law p q).real (slow b 1 (tall n) a (spanTime n)) := by
  have hp := effective_ok p q b 1 a
  have eq : effective p q b 1 a = marginal p q b := by simp only [effective,e,ite_true]
  have hh : (2:ℤ) ≤ tall n := by unfold tall; omega
  have he : (↑(tall n):ℤ)%2=0 := by unfold tall; omega
  have ht : 8+24*(spanTime n:ℝ) ≤ resistance (effective p q b 1 a) (tall n)^2 := by
    rw [resistance,ite_eq_left he]
    have u : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [Int.cast_natCast,add_zero]
    simp only [spanTime,tall,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    nlinarith
  have v := slow_lower p q b a (Or.inl rfl) (by omega : 0 < (tall n:ℤ)) ht
  have u := even_mass hp hh he
  rw [←eq]
  rw [Int.cast_natCast,show (tall n : ℝ)=16*n by simp [tall]] at u
  linear_combination u/512 + (n:ℝ)^2*v
theorem select_lower (p q : Bias) {n : ℕ} (hn : 0<n) (z : Fin (n^2) × Fin (n^2)) :
    retain p * retain q ≤ (n:ℝ)^4 * (law p q).real (selected n z) := by
  have u : retain p ≤ _ := retain_axis p q hn true (startAt z true) (start_even z true)
  have t : retain q ≤ _ := retain_axis p q hn false (startAt z false) (start_even z false)
  have v := mul_le_mul u t (retain_pos q).le ((retain_pos p).le.trans u)
  have dis : Disjoint (band true) (band false) := Set.disjoint_left.mpr
    fun _ a b => (by decide : true ≠ false) ((show _ = true from a).symm.trans b)
  rw [selected,disjoint_factor p q (slow_meas ..) (slow_meas ..) (slow_dep true 1 _ _ _) (slow_dep false 1 _ _ _) dis]
  exact v.trans_eq (by ring)
theorem selected_lower (p q : Bias) {n : ℕ} (hn : 0<n) :
    retain p * retain q ≤ (law p q).real (⋃ z, selected n z) := by
  have k := event_sum p q (selected_meas n) (fun _ _ e =>
    Set.disjoint_left.mpr fun _ a b => e (unique_selected hn a b))
  have v := Finset.sum_le_sum (s:=Finset.univ) fun z _ => select_lower p q hn z
  have a := k.tsum_eq
  rw [tsum_fintype] at a
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,a] at v
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at v
  rw [show (n:ℝ)^2*n^2=(n:ℝ)^4 by ring] at v
  exact le_of_mul_le_mul_left v (by positivity)
#print axioms selected_lower
end Corner.Duration


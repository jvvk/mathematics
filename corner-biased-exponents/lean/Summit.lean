import Trial
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Corner
variable {p q : Bias} {s : Pins} {d i H a : ℤ} {b : Bool}
def crest (b : Bool) (d H a : ℤ) (t : ℕ) :=
  choice b a (fun v => advance b d H t (a+1) (gain d a v))
lemma crest_mass (p q : Bias) (hd : d = 1 ∨ d = -1) (hh : 0 < H)
    (t : ℕ) (hs : ahead s b a) :
    (law p q).real (crest b d H a t ∩ s.area) =
      effective p q b d a * success (effective p q b d a) H t 1 * (law p q).real s.area := by
  have k : success (effective p q b d a) H t (-1) = 0 := by
    cases t <;> rw [success] <;> split_ifs <;> first | rfl | omega
  have g := gain_update hd p q b a 0 (success (effective p q b d a) H t)
  simp only [zero_add,zero_sub,sub_zero,upProb,Int.zero_emod,ite_true,k,mul_zero,add_zero] at g
  rw [←g]
  apply branch_mass p q hs (fun v => advance b d H t (a+1) (gain d a v))
    (fun _ => advance_meas ..) (fun v => success (effective p q b d a) H t (gain d a v))
  intro v
  have eq : effective p q b d (a+1-gain d a v) = effective p q b d a := by
    have := gain_cases hd a v
    unfold effective
    rw [show (a+1-gain d a v)%2 = a%2 by omega]
  rw [advance_mass p q hd H t (still_ahead hs v),eq]
lemma advance_inc (b : Bool) (d H a i : ℤ) (t : ℕ) :
    advance b d H t a i ⊆ advance b d H (t+1) a i := by
  induction t generalizing a i with
  | zero =>
    rw [advance,advance]
    intro w h
    change H ≤ i at h
    rw [ite_eq_left h]; trivial
  | succ t ih =>
    rw [advance,advance]
    split_ifs
    · exact Subset.rfl
    · exact Subset.rfl
    exact fun w hw => ih _ _ hw
def summit (b : Bool) (d H a : ℤ) := ⋃ t, crest b d H a t
theorem summit_mass (p q : Bias) (hd : d = 1 ∨ d = -1) (hh : 0 < H) (hs : ahead s b a) :
    (law p q).real (summit b d H a ∩ s.area) =
      flux (effective p q b d a) / resistance (effective p q b d a) H * (law p q).real s.area := by
  let D (t : ℕ) := crest b d H a t ∩ s.area
  have m : Monotone D := monotone_nat_of_le_succ fun t w u =>
    ⟨advance_inc b d H _ _ t u.1,u.2⟩
  have L := tendsto_measure_iUnion_atTop (μ:=law p q) m
  have L' : Tendsto (fun t => (law p q).real (D t)) atTop
      (𝓝 ((law p q).real (⋃ t, D t))) := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp L
  simp only [D,crest_mass p q hd hh _ hs] at L'
  have G := ((success_limit (effective_ok p q b d a) hh (show (0:ℤ) ≤ 1 by omega)
    (by omega : (1:ℤ) ≤ H)).const_mul (effective p q b d a)).mul_const ((law p q).real s.area)
  rw [summit,iUnion_inter]
  apply (tendsto_nhds_unique L' G).trans
  congr 1
  norm_num [flux,resistance]
  ring
#print axioms summit_mass
end Corner

import Pins
noncomputable section
namespace Corner
open Set MeasureTheory
set_option maxHeartbeats 1200000
variable {p q : Bias} {r : Ray} {n : ℕ} {s : Pins}
def fresh (s : Pins) (r : Ray) (n : ℕ) := ∀ i, 2*n ≤ i → line r i ∉ s.seen
def extendsAlong (s s' : Pins) (r : Ray) :=
  s'.area ⊆ s.area ∧ ∀ i ∈ s'.seen, i ∈ s.seen ∨ ∃ k, i = line r k
lemma fork_bits (h : fresh s r n) (u v : Bool) :
    extendsAlong s (fork s r n u v) r ∧ fresh (fork s r n u v) r (n+1) ∧
    ∀ w ∈ (fork s r n u v).area, rise w r n = jump u v := by
  have t : line r (2*n+1) ∉ (s.add (line r (2*n)) u).seen := by
    intro a
    rcases Finset.mem_insert.mp a with b|b
    · have := (line_inj b).2; omega
    · exact h _ (by omega) b
  have k (w : Pattern) (hw : w ∈ (fork s r n u v).area) :=
    (Pins.split t v w).mp hw
  refine ⟨⟨fun w hw => ((Pins.split (h _ le_rfl) u w).mp (k w hw).1).1,?_⟩,?_,?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with e|e
    · exact Or.inr ⟨_,e⟩
    rcases Finset.mem_insert.mp e with e|e
    · exact Or.inr ⟨_,e⟩
    · exact Or.inl e
  · intro i hi hm
    rcases Finset.mem_insert.mp hm with e|e
    · have := (line_inj e).2; omega
    rcases Finset.mem_insert.mp e with e|e
    · have := (line_inj e).2; omega
    · exact h _ (by omega) e
  · intro w hw
    rw [rise,(k w hw).2,((Pins.split (h _ le_rfl) u w).mp (k w hw).1).2]; rfl

def subsol (H i : ℤ) (T t : ℕ) (v : ℝ) :=
  (i:ℝ)/H - 1 + (t:ℝ)/T - i*((H:ℝ)-i)/(2*v*T)
def variance (p q : Bias) (r : Ray) := θ p q r*(1-θ p q r)
lemma var_pos (p q : Bias) (r : Ray) : 0 < variance p q r :=
  mul_pos (θ_bounds _ _ _).1 (sub_pos.mpr (θ_bounds _ _ _).2)

lemma subsol_step (H i : ℤ) {T : ℕ} (t : ℕ) (hT : 0 < T) {v : ℝ} (hv : 0 < v) :
    subsol H i T (t+1) v = subsol H i T t v +
      v*(subsol H (i+1) T t v + subsol H (i+ -1) T t v - 2*subsol H i T t v) := by
  unfold subsol
  push_cast
  field_simp
  ring
lemma subsol_top {H : ℤ} (hh : 0 < H) {t T : ℕ} (hT : 0 < T) (ht : t ≤ T) (v : ℝ) :
    subsol H H T t v ≤ 1 := by
  have u : (0:ℝ) < H := by exact_mod_cast hh
  simp only [subsol,div_self u.ne',sub_self,mul_zero,zero_div,zero_add,sub_zero]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast ht)
lemma subsol_zero (H : ℤ) {t T : ℕ} (hT : 0 < T) (ht : t ≤ T) (v : ℝ) :
    subsol H 0 T t v ≤ 0 := by
  simp [subsol]
  have : (t:ℝ)/T ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ht)
  linarith
lemma subsol_initial {H i : ℤ} (hh : 0 < H) (hi : 0 ≤ i) (hi' : i ≤ H)
    (T : ℕ) {v : ℝ} (hv : 0 < v) : subsol H i T 0 v ≤ 0 := by
  have a : (0:ℝ) < H := by exact_mod_cast hh
  have b : (i:ℝ) ≤ H := by exact_mod_cast hi'
  have c : (0:ℝ) ≤ i := by exact_mod_cast hi
  have z := sub_nonneg.mpr b
  simp only [subsol,Nat.cast_zero,zero_div,add_zero]
  exact sub_nonpos.mpr ((sub_nonpos.mpr ((div_le_one a).mpr b)).trans (by positivity))

lemma cap_hit {D : Set Pattern} (hd : MeasurableSet D) {B d : ℝ} (bd : d ≤ B)
    (g : ∀ s, Cap p q D s B) {H : ℤ} (hH : 0 < H) {T : ℕ} (hT : 0 < T)
    {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ H) {t : ℕ} (ht : t ≤ T) (hs : fresh s r n)
    (finish : ∀ z, extendsAlong s z r → (∀ w ∈ z.area, hit w r H n i t) → Cap p q D z d) :
    Cap p q D s (B-(B-d)*subsol H i T t (variance p q r)) := by
  have hv := var_pos p q r
  have hbd := sub_nonneg.mpr bd
  induction t generalizing i n s with
  | zero =>
    exact cap_weaken (g _) (by linarith [mul_nonpos_of_nonneg_of_nonpos hbd (subsol_initial hH hi hi' T hv)])
  | succ t ih =>
    rcases hi.eq_or_lt with e|l
    · subst i
      exact cap_weaken (g _) (by linarith [mul_nonpos_of_nonneg_of_nonpos hbd (subsol_zero H hT ht (variance p q r))])
    rcases hi'.eq_or_lt with e|u
    · subst i
      have a := finish s ⟨Subset.rfl,fun _ h => Or.inl h⟩ (by intros; rw [hit]; exact Or.inl le_rfl)
      apply cap_weaken a
      linarith [mul_le_of_le_one_right hbd (subsol_top hH hT ht (variance p q r))]
    let f (k : ℤ) := B-(B-d)*subsol H (i+k) T t (variance p q r)
    have eq : B-(B-d)*subsol H i T (t+1) (variance p q r) =
        f 0+θ p q r*(1-θ p q r)*(f 1+f (-1)-2*f 0) := by
      rw [subsol_step H i t hT hv]
      simp only [f,add_zero,variance]; ring
    rw [eq]
    apply cap_fork hd hs
    intro a b
    obtain ⟨z,k,e⟩ := fork_bits hs a b
    have j : -1 ≤ jump a b ∧ jump a b ≤ 1 := by unfold jump; split_ifs <;> omega
    refine ih (i:=i+jump a b) (by omega) (by omega) (by omega) k ?_
    intro y ey hy
    apply finish y
    · refine ⟨ey.1.trans z.1,fun m hm => ?_⟩
      rcases ey.2 m hm with h|h
      · exact z.2 m h
      · exact Or.inr h
    · intro w hw
      rw [hit,e w (ey.1 hw)]
      exact Or.inr ⟨l,hy w hw⟩
end Corner


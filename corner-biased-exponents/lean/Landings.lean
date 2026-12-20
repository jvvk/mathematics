import Rounded
open Set MeasureTheory
noncomputable section
namespace Corner.Bands
open Duration
lemma on_tile {M n t T : ℕ} (hn : 0 < n) (hm : 0 < M) (ht : 1 ≤ t) (u : t ≤ T)
    (g : Grid) {x y v r : ℝ} {w : Pattern} {h : ℤ} (a : near n t M g.x M x 1)
    (b : near n t M g.y g.k y v)
    (e : r*n^2/2=2*(M:ℝ)*T^2)
    (l : landing w g.b n h x y v (eps M) r) (j : landing w g.b n h x y v (eps M) (r/2)) :
    w ∈ g.test M T := by
  obtain ⟨s,d,p,q⟩ := l
  obtain ⟨z,c,o,i⟩ := j
  have E : r/2*n^2/2=(1:ℤ)*(M:ℝ)*T^2 := by push_cast; linarith
  have H : r*n^2/2=(2:ℤ)*(M:ℝ)*T^2 := by push_cast; linarith
  have A := rounded hn hm ht u a (.inl rfl) E (z:=lattice z g.b) (by simpa using o)
  have B := rounded hn hm ht u a (.inr rfl) H (z:=lattice s g.b) (by simpa using p)
  have C := rounded hn hm ht u b (.inl rfl) E i
  have D := rounded hn hm ht u b (.inr rfl) H q
  simp only [widthAt,show (M:ℤ) ≠ 0 by omega,ite_false,one_mul] at A B
  rw [one_mul] at C
  have R := y_error g w T (half z (!g.b)) (half s (!g.b)) C D
  have L := transfer_error (g.X M T) w g.b (half z g.b) (half s g.b)
    (by simpa only [half,Grid.X,box,show (M:ℤ) ≠ 0 by omega,ite_false] using A)
    (by simpa only [half,Grid.X,box,show (M:ℤ) ≠ 0 by omega,ite_false] using B)
  have S := score_error w g.b s d
  have Z := score_error w g.b z c
  rw [abs_le] at R L S Z
  simp only [Grid.test,mem_ofPred_eq,abs_le]
  constructor <;> linarith
def tuned (n t M J : ℕ) :=
  ∀ i ≤ J, radius (2*J-i)*n^2/2 = 2*(M:ℝ)*(sizeAt t i)^2
lemma tuned_iff {n t M J : ℕ} (z : (n:ℝ)^2 = 4*M*t^2*(16:ℝ)^J) :
    tuned n t M J := by
  intro i hi
  rw [radius,sizeAt,z,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    one_div,inv_pow,show (16:ℝ)^J = 4^(2*J) by rw [pow_mul]; norm_num]
  rw [mul_pow,←pow_mul,mul_comm i, pow_mul (2:ℝ)]
  rw [show (2:ℝ)^2 = 4 by norm_num]
  rw [show (4:ℝ)^(2*J) = 4^(2*J-i)*4^i by rw [←pow_add,Nat.sub_add_cancel (by omega)]]
  field_simp; ring
#print axioms on_tile
end Corner.Bands


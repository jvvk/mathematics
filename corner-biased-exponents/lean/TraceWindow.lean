import TraceExtension
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
namespace Corner.Duration
def lattice (s : Site) (b : Bool) : ℤ := if b then s.1 else s.2
def landing (w : Pattern) (b : Bool) (n : ℕ) (h : ℤ) (x y v ε r : ℝ) :=
  ∃ s : Site, |score w s - h| ≤ 3 ∧
    |(lattice s b:ℝ)/n^2-(x+r)| < ε*r ∧ |(lattice s (!b):ℝ)/n^2-(y+v*r)| < ε*r
def align (n K J : ℕ) (ε : ℝ) := {w : Pattern |
  ∃ (b : Bool) (h : ℤ) (x y v : ℝ), |v| ≤ 1 ∧ |x| ≤ K+8 ∧ |y| ≤ K+8 ∧
    ∀ j ∈ Finset.Icc J (2*J), landing w b n h x y v ε (radius j) ∧
      landing w b n h x y v ε (radius j/2)}
lemma radius_le {j l : ℕ} (u : j ≤ l) : radius l ≤ radius j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) u
lemma radius_one (j : ℕ) : radius j ≤ 1 := by
  simpa [radius] using radius_le (Nat.zero_le j)
lemma from_fit {w : Pattern} {n K J L : ℕ} {ε : ℝ} {b : Bool} {h : ℤ} {F G : ℝ → ℝ}
    (k : fits F G (ε/2) J) (p : F ∈ boxPaths (K+4) K) (q : G ∈ boxPaths (K+4) K)
    (e : 0 < ε) (u : ε ≤ 1) (g : J ≤ L) (t : 1/(n:ℝ)^2 ≤ ε/2 * (radius (2*L)/2))
    (close : ∀ s, ∃ z : Site, |score w z-h| ≤ 3 ∧
      |F s-(lattice z b:ℝ)/n^2| ≤ 1/(n:ℝ)^2 ∧ |G s-(lattice z (!b):ℝ)/n^2| ≤ 1/(n:ℝ)^2) :
    w ∈ align n K J ε := by
  obtain ⟨x,y,v,hv,a⟩ := k
  have R := radius_one J
  have P := radius_pos J
  have ⟨s,l,r⟩ := (a J (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).1
  have b₁ := p.1 s
  have b₂ := q.1 s
  rw [Set.mem_Icc] at b₁ b₂
  rw [abs_lt] at l r
  have a₁ := mul_le_mul_of_nonneg_right (abs_le.mp hv).1 P.le
  have a₂ := mul_le_mul_of_nonneg_right (abs_le.mp hv).2 P.le
  have a₃ := mul_le_mul_of_nonneg_right u P.le
  refine ⟨b,h,x,y,v,hv,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  have step (d : ℝ) (l : radius (2*L)/2 ≤ d) (v' : localMatch F G x y v (ε/2) d) :
      landing w b n h x y v ε d := by
    obtain ⟨z,i,j⟩ := v'
    obtain ⟨o,ho,u₁,u₂⟩ := close z
    have B := t.trans (mul_le_mul_of_nonneg_left l (by positivity))
    rw [abs_le] at u₁ u₂
    rw [abs_lt] at i j
    exact ⟨o,ho,abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  intro j hj
  have H := radius_le (show j ≤ 2*L by have := Finset.mem_Icc.mp hj; omega)
  exact ⟨step _ (by linarith [radius_pos j]) (a j hj).1,step _ (by linarith) (a j hj).2⟩
#print axioms from_fit
end Corner.Duration


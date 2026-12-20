import DiameterUpper
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Bands
def overflow (n : ℕ) (H : ℝ) := {w : Pattern | ∃ i : ℤ, i.natAbs ≤ n ∧
    (∀ k : ℕ, k < i.natAbs → w ∈ long origin k) ∧ H ≤ |drift w true i|}
def jump (l : ℤ) (t : ℕ) (s H : ℝ) :=
    hit true (2*l) t s (s*H/4) ∪ hit true (2*l) t (-s) (s*H/4)
lemma jump_of {l i : ℤ} {w : Pattern} {H s : ℝ} {t : ℕ}
    (a : l ≤ i) (b : i ≤ l+t) (p : 0 < s)
    (e : H/4 ≤ |drift w true i - drift w true l|) : w ∈ jump l t s H := by
  rcases le_abs.mp e with v|v
  · left; refine ⟨(i-l).toNat,by omega,?_⟩
    rw [show 2*l+2*↑(i-l).toNat=2*i by omega]
    unfold drift at v; nlinarith
  · right; refine ⟨(i-l).toNat,by omega,?_⟩
    rw [show 2*l+2*↑(i-l).toNat=2*i by omega]
    unfold drift at v; nlinarith
lemma escape {k n : ℕ} {s : ℝ} (h : k ≤ n) (g : 0 < s) (H : ℝ) :
    overflow n H ⊆ overflow k (H/2) ∪
      (long origin k ∩ jump k (n-k) s H) ∪
      (long origin k ∩ jump (-(n:ℤ)) (n-k) s H) := by
  rintro w ⟨i,u,l,e⟩
  by_cases j : i.natAbs ≤ k
  · exact Or.inl (Or.inl ⟨i,j,l,by linarith [abs_nonneg (drift w true i)]⟩)
  have m := l k (by omega)
  by_cases t : w ∈ overflow k (H/2)
  · exact Or.inl (Or.inl t)
  have a (x : ℤ) (f : x.natAbs ≤ k) : |drift w true x| < H/2 :=
    lt_of_not_ge fun y => t ⟨x,f,fun r z => l r (by omega),y⟩
  by_cases r : 0 ≤ i
  · refine Or.inl (Or.inr ⟨m,jump_of (by omega) (by omega : i ≤ (k:ℤ)+↑(n-k)) g ?_⟩)
    linarith [abs_sub_abs_le_abs_sub (drift w true i) (drift w true k),
      a k (by omega),abs_nonneg (drift w true k)]
  · refine Or.inr ⟨m,?_⟩
    by_cases z : H/4 ≤ |drift w true i - drift w true (-(n:ℤ))|
    · exact jump_of (by omega) (by omega) g z
    apply jump_of (i:=-(k:ℤ)) (by omega) (by omega) g
    linarith [a (-(k:ℤ)) (by omega),
      abs_sub_abs_le_abs_sub (drift w true i) (drift w true (-(n:ℤ))),
      abs_abs_sub_abs_le (drift w true (-(k:ℤ))) (drift w true (-(n:ℤ))) |>.trans' (neg_le_abs _)]
#print axioms escape
end Corner.Bands


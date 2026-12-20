import UniformMesh
open Finset
noncomputable section
namespace Corner.Mesh
def gridSum (n r : ℕ) (X Y : ℕ → ℝ) :=
  ∑ i ∈ (range (n+1)).filter (fun i => i%2=r), X i * Y (n-i)
def mesh (h : ℕ) := 1/(h:ℝ)
lemma mesh_pos {h : ℕ} (hh : 0 < h) : 0 < mesh h := by unfold mesh; positivity
lemma mesh_le {h : ℕ} (hh : 0 < h) : mesh h ≤ 1 := by
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by exact_mod_cast hh : (1:ℝ) ≤ h) |>.trans (by norm_num)
lemma mesh_mul {h : ℕ} (hh : 0 < h) : mesh h * h = 1 := by unfold mesh; field_simp
def Profile (h r : ℕ) (u : ℝ) (X : ℕ → ℝ) :=
  ∃ b c d : ℝ, |b| ≤ 5 ∧ |c| ≤ 5 ∧ |d| ≤ 30 ∧ b+c=u ∧
    ∀ i : ℕ, i ≤ h → i%2 = r → X i = Q b c d (mesh h) (mesh h*i)
variable {h r n m l : ℕ} {u v M : ℝ} {X Y : ℕ → ℝ}
lemma Profile.reflect (p : Profile h ((h+r)%2) u X) (hh : 0 < h) :
    Profile h r u (fun j => X (h-j)) := by
  obtain ⟨b,c,d,hb,hc,hd,e,t⟩ := p
  refine ⟨c,b,d,hc,hb,hd,by linarith,?_⟩
  intro i hi hr
  dsimp only
  rw [t (h-i) (by omega) (by omega),Nat.cast_sub hi,mul_sub,mesh_mul hh]
  unfold Q; ring
lemma Profile.shift (p : Profile h r u X) (hr : r ≤ 1) :
    ∃ b c d : ℝ, |b| ≤ 100 ∧ |c| ≤ 100 ∧ |d| ≤ 100 ∧ b+c=u ∧
      ∀ i : ℕ, i ≤ h → i%2=r → X i = Q b c d (mesh h) (mesh h*i-mesh h*r) := by
  obtain ⟨b,c,d,hb,hc,hd,e,t⟩ := p
  refine ⟨b+r,c-r,d+(c-b)*r-(r:ℝ)^2,?_,?_,?_,by linarith,?_⟩
  · rw [abs_le] at *; have : (r:ℝ) ≤ 1 := by exact_mod_cast hr
    have : (0:ℝ) ≤ r := by positivity
    constructor <;> linarith
  · rw [abs_le] at *; have : (r:ℝ) ≤ 1 := by exact_mod_cast hr
    have : (0:ℝ) ≤ r := by positivity
    constructor <;> linarith
  · simp only [abs_le] at *
    interval_cases r <;> norm_num <;> constructor <;> linarith
  · intro i hi g; rw [t i hi g]; unfold Q; ring
lemma grid_summation (hr : r ≤ 1) (n : ℕ) (X Y : ℕ → ℝ) :
    gridSum n r X Y = ∑ j ∈ range ((n+2-r)/2), X (2*j+r) * Y (n-(2*j+r)) := by
  symm
  apply sum_bij' (fun j _ => 2*j+r) (fun i _ => i/2)
  all_goals simp only [mem_filter,mem_range]; intros; try omega
  all_goals trivial
lemma grid_exact (hr : r ≤ 1) (hh : 0 < h) (e : n+m+l=h) (hl : l ≤ 1)
    (p : Profile h r u X) (q : Profile h ((n+r)%2) v Y) :
    ∃ b c d B C D k : ℝ, |b| ≤ 100 ∧ |c| ≤ 100 ∧ |d| ≤ 100 ∧
      |B| ≤ 100 ∧ |C| ≤ 100 ∧ |D| ≤ 100 ∧ |k| ≤ 3 ∧ b+c=u ∧ B+C=v ∧
      mesh h * gridSum n r X Y =
        conv b c d B C D (mesh h) (loc (m/h:ℝ) (mesh h) k) := by
  let s := (n+r)%2
  have hs : s ≤ 1 := by unfold s; omega
  obtain ⟨b,c,d,hb,hc,hd,g,f⟩ := p.shift hr
  obtain ⟨B,C,D,hB,hC,hD,G,F⟩ := q.shift hs
  let k := (r:ℝ)+s+l
  have hk : |k| ≤ 3 := by
    unfold k; rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (by omega : r+s+l ≤ 3)
  refine ⟨b,c,d,B,C,D,k,hb,hc,hd,hB,hC,hD,hk,g,G,?_⟩
  have rel : ((n:ℝ)+m+l) = h := by exact_mod_cast e
  have h1 : loc (m/h:ℝ) (mesh h) k = mesh h*((n:ℝ)-r-s) := by
    unfold loc k mesh; field_simp; linarith
  have num : 2*((((n+2-r)/2:ℕ):ℝ))+(r:ℝ)+s = n+2 := by
    exact_mod_cast (show 2*((n+2-r)/2)+r+s = n+2 by unfold s; omega)
  have h2 : 2*mesh h*((((n+2-r)/2:ℕ):ℝ)-1) = loc (m/h:ℝ) (mesh h) k := by
    rw [h1]; linear_combination mesh h * num
  rw [grid_summation hr,←convolution _ _ _ _ _ _ _ _ _ h2]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [f _ (by omega) (by omega), F _ (by omega) (by omega),h1,
    Nat.cast_sub (by omega : 2*j+r ≤ n)]
  push_cast
  rw [show mesh h*(2*j+r:ℝ)-mesh h*r = 2*mesh h*j by ring]
  unfold s
  congr 2
  all_goals ring
#print axioms grid_exact
end Corner.Mesh

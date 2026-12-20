import GreenProfile
open Finset
noncomputable section
namespace Corner.Mesh
variable {p q M : ℝ} {m n h r l : ℕ}
def V (p : ℝ) (h : ℕ) (rev : Bool) (i : ℕ) :=
  visitShape p h (if rev then h-i else i)
def kernel (p q : ℝ) (h m r : ℕ) (rev : Bool) :=
  mesh h * gridSum (h-m-(if rev then 1 else 0)) r (V p h rev) (V q h rev)
def halfCount (p q : ℝ) (h : ℕ) :=
  2*p*(mesh h*gridSum h 0 (crossShape p h) (visitShape q h)) +
  2*(1-p)*(mesh h*gridSum h 1 (crossShape p h) (visitShape q h))
def edgeCount (p q : ℝ) (h : ℕ) := halfCount p q h + halfCount q p h
def corr (p q : ℝ) (h : ℕ) := correction p h + correction q h
def approxB (p q : ℝ) (h m : ℕ) := approx (m/h:ℝ) (mesh h) (corr p q h)
def err (M : ℝ) (h m : ℕ) := M*mesh h^2*((m:ℝ)+1)
lemma grid_bound {X Y : ℕ → ℝ} {u v : ℝ} (good : Correct M) (hh : 0 < h)
    (hr : r ≤ 1) (e : n+m+l=h) (hl : l ≤ 1) (a : Profile h r u X)
    (b : Profile h ((n+r)%2) v Y) :
    |mesh h * gridSum n r X Y - approx (m/h:ℝ) (mesh h) (u+v)| ≤ err M h m := by
  obtain ⟨x,y,d,B,C,D,k,hx,hy,hd,hB,hC,hD,hk,rfl,rfl,g⟩ := grid_exact hr hh e hl a b
  rw [g]
  have ma : (m/h:ℝ) ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ) < h)).mpr (by exact_mod_cast (by omega : m ≤ h))
  exact (good _ _ _ _ _ _ _ _ _ hx hy hd hB hC hD (by positivity) ma
    (mesh_pos hh).le (mesh_le hh) hk).trans_eq (by unfold err mesh; ring)
lemma V_profile (hp : 0 < p ∧ p < 1) (hh : 0 < h) (r : ℕ) (rev : Bool) :
    Profile h r (correction p h) (V p h rev) := by
  cases rev
  · exact visit_profile hp hh r
  · exact (visit_profile hp hh _).reflect hh
theorem kernel_bound (good : Correct M) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hm : m < h) (hr : r ≤ 1) (rev : Bool) :
    |kernel p q h m r rev - approxB p q h m| ≤ err M h m := by
  have hh : 0 < h := by omega
  unfold kernel approxB corr
  refine grid_bound (l:=if rev then 1 else 0) good hh hr ?_ ?_
    (V_profile hp hh r rev) (V_profile hq hh _ rev) <;> split <;> omega
lemma half_bound (good : Correct M) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hh : 0 < h) :
    |halfCount p q h - 2*approxB p q h 0| ≤ 2*err M h 0 := by
  have b (r : ℕ) (hr : r ≤ 1) :
      |mesh h * gridSum h r (crossShape p h) (visitShape q h) - approxB p q h 0| ≤
      err M h 0 :=
    grid_bound (l:=0) good hh hr (by omega) (by decide)
      (cross_profile hp hh r) (visit_profile hq hh _)
  have a := abs_le.mp (b 0 (by decide))
  have c := abs_le.mp (b 1 (by decide))
  have k := hp.1.le
  have t := sub_nonneg.mpr hp.2.le
  unfold halfCount
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left a.1 k,mul_le_mul_of_nonneg_left c.1 t]
  · linarith [mul_le_mul_of_nonneg_left a.2 k,mul_le_mul_of_nonneg_left c.2 t]
theorem edge_bound (good : Correct M) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hh : 0 < h) :
    |edgeCount p q h - 4*approxB p q h 0| ≤ 4*err M h 0 := by
  have a := abs_le.mp (half_bound good hp hq hh)
  have b := abs_le.mp (half_bound good hq hp hh)
  rw [show approxB q p h 0 = approxB p q h 0 by unfold approxB corr; rw [add_comm]] at b
  unfold edgeCount
  rw [abs_le]; constructor <;> linarith
#print axioms kernel_bound
#print axioms edge_bound
end Corner.Mesh

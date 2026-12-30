import LeanProofs.NgonHalfDisc.Leaves
noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Ngon.Envelope
variable {k m : ℕ}

def Rounded (δ a b l u : ℝ) :=
  a-δ ≤ l ∧ l ≤ a ∧ b ≤ u ∧ u ≤ b+δ

-- A full depth run with per-ordinate error e and per-endpoint rounding δ.
-- An exact early exit is allowed at any depth.
inductive Run (e δ : ℝ) : ℕ → Mesh (k+1) m → ℝ → ℝ → Prop
  | stop {d v l} (exactVal : portion v 0 = l) : Run e δ d v l l
  | tip {v z a b l u} (h : ∀ D, Small v D → Leaf v z a b D e)
      (rounding : Rounded δ (fraction a) (fraction b) l u) : Run e δ 0 v l u
  | fork {d v i j a b c f l u} (h : i ≠ j)
      (long : ∀ x y, distSq (v x) (v y) ≤ distSq (v i) (v j))
      (left : Run e δ d (child v i j) a b) (right : Run e δ d (child v j i) c f)
      (rounding : Rounded δ ((a+c)/2) ((b+f)/2) l u) : Run e δ (d+1) v l u

def Reach (d : ℕ) (v : Mesh (k+1) m) (D : ℝ) :=
  ∀ p : ℕ → Mesh (k+1) m, p 0 = v → (∀ i < d, Step (p i) (p (i+1))) → Small (p d) D

lemma Reach.next {v w : Mesh (k+1) m} {D : ℝ} {d : ℕ} (h : Reach (d+1) v D)
    (hs : Step v w) : Reach d w D := by
  intro p hp ht
  let q : ℕ → Mesh (k+1) m := fun i => Nat.casesOn i v p
  apply h q rfl
  intro i hi
  cases i with
  | zero => change Step v (p 0); rwa [hp]
  | succ i => exact ht i (by omega)

lemma portion_anti (v : Mesh (k+1) m) {r s : ℝ} (h : r ≤ s) : portion v s ≤ portion v r :=
  measureReal_mono (fun y hy => h.trans_lt hy)

theorem Run.bounds {v : Mesh (k+1) m} {e δ l u r D : ℝ} {d : ℕ}
    (run : Run e δ d v l u) (hd : 0 ≤ δ) (hr : 0 ≤ r)
    (h : π^2/2*D+2*e ≤ r) (hv : Reach d v D) :
    Enclosed v r (((d:ℝ)+1)*δ) l u := by
  induction run with
  | @stop d v l he =>
    have h₁ := portion_anti v hr
    have h₂ := portion_anti v (neg_nonpos.mpr hr)
    have h₃ : 0 ≤ ((d:ℝ)+1)*δ := by positivity
    unfold Enclosed; constructor
    · linarith
    exact ⟨he.ge,he.le,by linarith⟩
  | @tip v z a b l u hl he =>
    have hh := leaf_bounds (hl D (hv (fun _ => v) rfl (by simp))) h
    norm_num [Enclosed] at hh ⊢
    unfold Rounded at he
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  | @fork d v i j a b c f l u hij ht _ _ he ih jh =>
    have ha : Step v (child v i j) := ⟨i,j,hij,ht,rfl⟩
    have hb : Step v (child v j i) :=
      ⟨j,i,hij.symm,by rw [dist_symm (v j) (v i)]; exact ht,rfl⟩
    specialize ih (hv.next ha)
    specialize jh (hv.next hb)
    unfold Enclosed at *
    unfold Rounded at he
    rw [portion_split v hij r,portion_split v hij 0,portion_split v hij (-r)]
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

def meshStep (d : ℕ) : ℝ := 1/2^(d+20)

lemma mesh_limit : Tendsto (fun d : ℕ => ((d:ℝ)+1)*meshStep d) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h := (h₁.add h₂).div_const (2^20)
  simp only [pow_one,zero_add,zero_div] at h
  apply h.congr'
  filter_upwards with d
  rw [meshStep,pow_add,div_pow,one_pow]; ring

lemma small_exists (v : Mesh (k+1) m) : ∃ D : ℝ, 0 ≤ D ∧ Small v D := by
  obtain ⟨⟨i,j⟩,_,h⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (k+1) × Fin (k+1)))
    (fun p => distSq (v p.1) (v p.2)) Finset.univ_nonempty
  exact ⟨distSq (v i) (v j), Finset.sum_nonneg fun _ _ => sq_nonneg _,
    fun a b => h (a,b) (Finset.mem_univ _)⟩

theorem target (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ l u : ℝ,
      Run (3*meshStep d) (meshStep d) d (initial (k+2)) l u →
      l ≤ p (k+2) ∧ p (k+2) ≤ u ∧ u-l < ε := by
  obtain ⟨r,hr,h⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    ((portion_limit k).eventually_lt_const (half_pos he))).exists
  change 0 < r at hr
  obtain ⟨D,hD,hv⟩ := small_exists (initial (k+2))
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const D).const_mul (π^2/2)
  rw [zero_mul,mul_zero] at ht
  obtain ⟨j,hj⟩ := (ht.eventually_lt_const (half_pos hr)).exists
  filter_upwards [eventually_ge_atTop (j*(k+2).choose 2),
    mesh_limit.eventually_lt_const (by positivity : 0 < ε/4),
    mesh_limit.eventually_lt_const (by positivity : 0 < r/12)] with d hd h₁ h₂
  intro l u run
  have hδ : 0 ≤ meshStep d := by unfold meshStep; positivity
  have h₃ : π^2/2*((3/4)^j*D)+2*(3*meshStep d) ≤ r := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hδ]
  have hm : Reach d (initial (k+2)) ((3/4)^j*D) := by
    intro q hq hstep
    exact shrink_depth q hstep hD (hq.symm ▸ hv) j hd
  obtain ⟨a,b,c,f⟩ := run.bounds hδ hr.le h₃ hm
  rw [portion_initial] at b c
  exact ⟨b,c,by linarith⟩
end Ngon.Envelope

import LeanProofs.NgonHalfDisc.Tree
noncomputable section
open MeasureTheory Real Set Filter
namespace Ngon.Envelope
variable {k m : ℕ}

def center (v : Mesh (k+1) m) : Vec m := fun a => (∑ i, v i a)/((k:ℝ)+1)
lemma center_dist (v : Mesh (k+1) m) {D : ℝ} (h : Small v D) (i) :
    distSq (v i) (center v) ≤ D := by
  have he (a : Fin m) :
      ((k:ℝ)+1)*(v i a-center v a)^2 ≤ ∑ j, (v i a-v j a)^2 := by
    have hh := Finset.sum_nonneg (s := Finset.univ) fun j _ => sq_nonneg (v j a-center v a)
    have e (j) : (v i a-v j a)^2 =
        (v i a-center v a)^2+(v j a-center v a)^2+2*(v i a-center v a)*(center v a-v j a) := by ring
    simp_rw [e]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
    push_cast
    have hc : ((k:ℝ)+1)*center v a = ∑ i, v i a := by unfold center; field_simp
    rw [hc,sub_self,mul_zero,add_zero]
    exact le_add_of_nonneg_right hh
  have ht := Finset.sum_le_sum (s := Finset.univ) fun a _ => he a
  rw [← Finset.mul_sum,Finset.sum_comm] at ht
  have hu := Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at hu
  exact le_of_mul_le_mul_left (ht.trans hu) (by positivity)

lemma longest (v : Mesh (k+2) m) :
    ∃ i j, i ≠ j ∧ ∀ a b, distSq (v a) (v b) ≤ distSq (v i) (v j) := by
  let s := (Finset.univ : Finset (Fin (k+2) × Fin (k+2))).filter (fun p => p.1 ≠ p.2)
  obtain ⟨⟨i,j⟩,hi,h⟩ := Finset.exists_max_image s (fun p => distSq (v p.1) (v p.2))
    ⟨(0,1),by simp [s]⟩
  refine ⟨i,j,(Finset.mem_filter.mp hi).2,fun a b => ?_⟩
  by_cases hab : a = b
  · subst b; rw [show distSq (v a) (v a) = 0 by simp [distSq]]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact h (a,b) (by simp [s,hab])

def grid (δ x : ℝ) := (⌊x/δ⌋ : ℝ)*δ

lemma grid_spec {δ : ℝ} (hd : 0 < δ) (x : ℝ) : x-δ ≤ grid δ x ∧ grid δ x ≤ x := by
  have h := (le_div_iff₀ hd).mp (Int.floor_le (x/δ))
  have h' := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x/δ))
  unfold grid; exact ⟨by linarith,h⟩

lemma grid_round {δ : ℝ} (hd : 0 < δ) (x y : ℝ) :
    Rounded δ x y (grid δ x) (-grid δ (-y)) := by
  unfold Rounded
  exact ⟨(grid_spec hd x).1,(grid_spec hd x).2,by linarith [grid_spec hd (-y)],
    by linarith [grid_spec hd (-y)]⟩

lemma child_nonneg {v : Mesh (k+1) m} (hv : ∀ i a, 0 ≤ v i a) (i j) :
    ∀ l a, 0 ≤ child v i j l a := by
  intro l a
  by_cases h : l = i
  · subst l; simp [child,mid]; linarith [hv i a,hv j a]
  simpa [child,h] using hv l a

theorem run_exists (d : ℕ) (v : Mesh (k+2) m) (hv : ∀ i a, 0 ≤ v i a)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ l u, Run (3*δ) δ d v l u ∧ (∃ i : ℤ, l = i*δ) ∧ (∃ j : ℤ, u = j*δ) := by
  suffices ∃ x y, Run (3*δ) δ d v (grid δ x) (-grid δ (-y)) by
    obtain ⟨x,y,h⟩ := this
    exact ⟨_,_,h,⟨_,rfl⟩,⟨-⌊-y/δ⌋,by simp [grid]⟩⟩
  induction d generalizing v with
  | zero =>
    let a := fun i => grid δ (value (v i))-δ
    let b := fun i => grid δ (plane (center v) (v i))+2*δ
    refine ⟨_,_,Run.tip (z := center v) (a := a) (b := b) ?_ (grid_round hd _ _)⟩
    intro D hD
    refine ⟨hv,fun j => div_nonneg (Finset.sum_nonneg fun i _ => hv i j) (by positivity),
      center_dist v hD,?_,?_⟩
    · intro i; unfold a; constructor <;> linarith [grid_spec hd (value (v i))]
    intro i; unfold b; constructor <;> linarith [grid_spec hd (plane (center v) (v i))]
  | succ d ih =>
    obtain ⟨i,j,hij,ht⟩ := longest v
    obtain ⟨x,y,h₁⟩ := ih _ (child_nonneg hv i j)
    obtain ⟨a,b,h₂⟩ := ih _ (child_nonneg hv j i)
    exact ⟨_,_,Run.fork hij ht h₁ h₂ (grid_round hd _ _)⟩

theorem arbitrary_accuracy (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∃ i j : ℤ,
      Run (3*meshStep d) (meshStep d) d (initial (k+2)) (i*meshStep d) (j*meshStep d) ∧
      i*meshStep d ≤ p (k+2) ∧ p (k+2) ≤ j*meshStep d ∧ j*meshStep d-i*meshStep d < ε := by
  filter_upwards [target k he] with d hd
  have h : ∀ i a, 0 ≤ initial (k+2) i a := by
    intro i a; unfold initial corner; split <;> positivity
  obtain ⟨_,_,hr,⟨i,rfl⟩,⟨j,rfl⟩⟩ := run_exists d _ h (by unfold meshStep; positivity : 0 < meshStep d)
  exact ⟨i,j,hr,hd _ _ hr⟩
end Ngon.Envelope

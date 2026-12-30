import LeanProofs.NgonHalfDisc.Geometry
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Ngon.Envelope
variable {n k : ℕ}
abbrev Mesh (n k : ℕ) := Fin n → Vec k
def Step (v w : Mesh n k) :=
  ∃ i j, i ≠ j ∧ (∀ a b, distSq (v a) (v b) ≤ distSq (v i) (v j)) ∧
    w = Function.update v i (mid (v i) (v j))
def Small (v : Mesh n k) (D : ℝ) := ∀ a b, distSq (v a) (v b) ≤ D
def longEdges (v : Mesh n k) (D : ℝ) :=
  ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2)).filter (fun p => D < distSq (v p.1) (v p.2))

lemma dist_symm (x y : Vec k) : distSq x y = distSq y x := by
  unfold distSq
  apply Finset.sum_congr rfl; intros; ring

lemma step_count {v w : Mesh n k} {D : ℝ} (h : Step v w) (hd : 0 ≤ D) (hv : Small v D) :
    Small w D ∧ (Small w (3/4*D) ∨
      (longEdges w (3/4*D)).card < (longEdges v (3/4*D)).card) := by
  obtain ⟨i,j,hij,hl,rfl⟩ := h
  let u := Function.update v i (mid (v i) (v j))
  have hm (a) : distSq (u i) (u a) ≤ 3/4*distSq (v i) (v j) := by
    by_cases ha : a = i
    · rw [ha,show distSq (u i) (u i) = 0 by simp [distSq]]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp only [u,Function.update_self,Function.update_of_ne ha]
    exact median_bound _ _ _ (hl i a) (hl j a)
  have h₀ (a b) : distSq (u a) (u b) ≤ distSq (v i) (v j) := by
    have hn : 0 ≤ distSq (v i) (v j) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases ha : a = i
    · rw [ha]; linarith [hm b]
    by_cases hb : b = i
    · rw [hb,dist_symm]; linarith [hm a]
    simpa only [u,Function.update_of_ne ha,Function.update_of_ne hb] using hl a b
  refine ⟨fun a b => (h₀ a b).trans (hv i j),?_⟩
  rcases le_or_gt (distSq (v i) (v j)) (3/4*D) with he|he
  · exact Or.inl fun a b => (h₀ a b).trans he
  right
  have he' (a) : distSq (u i) (u a) ≤ 3/4*D := (hm a).trans
    (mul_le_mul_of_nonneg_left (hv i j) (by norm_num))
  apply Finset.card_lt_card
  change longEdges u _ ⊆ _ ∧ ¬ _ ⊆ longEdges u _
  constructor
  · rintro ⟨a,b⟩ h
    obtain ⟨hab,hg⟩ := Finset.mem_filter.mp h
    change 3/4*D < distSq (u a) (u b) at hg
    have ha : a ≠ i := by intro e; rw [e] at hg; exact (he' b).not_gt hg
    have hb : b ≠ i := by intro e; rw [e,dist_symm] at hg; exact (he' a).not_gt hg
    simp only [u,Function.update_of_ne ha,Function.update_of_ne hb] at hg
    exact Finset.mem_filter.mpr ⟨hab,hg⟩
  intro h
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · have e := h (show (i,j) ∈ longEdges v (3/4*D) by simp [longEdges,hlt,he])
    exact (he' j).not_gt (Finset.mem_filter.mp e).2
  · have e := h (show (j,i) ∈ longEdges v (3/4*D) by
      simp [longEdges,hlt,dist_symm (v j),he])
    have hne : distSq (u j) (u i) ≤ 3/4*D := by rw [dist_symm]; exact he' j
    exact hne.not_gt (Finset.mem_filter.mp e).2

theorem shrink_finite (v : ℕ → Mesh n k) (hs : ∀ i < n.choose 2, Step (v i) (v (i+1)))
    {D : ℝ} (hd : 0 ≤ D) (hv : Small (v 0) D) :
    Small (v (n.choose 2)) (3/4*D) := by
  have h (i : ℕ) (hi : i ≤ n.choose 2) : Small (v i) D ∧ (Small (v i) (3/4*D) ∨
      (longEdges (v i) (3/4*D)).card+i ≤ n.choose 2) := by
    induction i with
    | zero =>
      refine ⟨hv,Or.inr ?_⟩
      simp only [longEdges,Nat.add_zero]
      apply (Finset.card_filter_le _ _).trans
      rw [Finset.card_product_filter_lt]; simp
    | succ i ih =>
      specialize ih (by omega)
      obtain ⟨h₁,h₂⟩ := step_count (hs i hi) hd ih.1
      refine ⟨h₁,?_⟩
      rcases ih.2 with he|he
      · exact Or.inl (step_count (hs i hi) (by positivity) he).1
      rcases h₂ with e|e
      · exact Or.inl e
      exact Or.inr (by omega)
  rcases (h (n.choose 2) le_rfl).2 with e|e
  · exact e
  have he : longEdges (v (n.choose 2)) (3/4*D) = ∅ := Finset.card_eq_zero.mp (by omega)
  intro a b
  by_contra! hlt
  rcases lt_trichotomy a b with h|h|h
  · have : (a,b) ∈ longEdges (v (n.choose 2)) (3/4*D) := by simp [longEdges,h,hlt]
    simp [he] at this
  · subst b; simp [distSq] at hlt; linarith
  have : (b,a) ∈ longEdges (v (n.choose 2)) (3/4*D) := by
    simp [longEdges,h,dist_symm (v _ b),hlt]
  simp [he] at this

theorem shrink_block (v : ℕ → Mesh n k) (hs : ∀ i, Step (v i) (v (i+1)))
    {D : ℝ} (hd : 0 ≤ D) (hv : Small (v 0) D) :
    Small (v (n.choose 2)) (3/4*D) :=
  shrink_finite v (fun i _ => hs i) hd hv

theorem shrink_iterate (v : ℕ → Mesh n k) (hs : ∀ i, Step (v i) (v (i+1)))
    {D : ℝ} (hd : 0 ≤ D) (hv : Small (v 0) D) (j : ℕ) :
    Small (v (j * n.choose 2)) ((3/4)^j*D) := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [Nat.succ_mul,pow_succ',mul_assoc]
    exact shrink_block (fun i => v (j*n.choose 2+i)) (fun i => hs _) (by positivity) ih
theorem shrink_depth (v : ℕ → Mesh n k) {d : ℕ}
    (hs : ∀ i < d, Step (v i) (v (i+1)))
    {D : ℝ} (hd : 0 ≤ D) (hv : Small (v 0) D) (j : ℕ) (hj : j*n.choose 2 ≤ d) :
    Small (v d) ((3/4)^j*D) := by
  have h (a : ℕ) (ha : a ≤ j) : Small (v (a*n.choose 2)) ((3/4)^a*D) := by
    induction a with
    | zero => simpa using hv
    | succ a ih =>
      have he := (Nat.mul_le_mul_right (n.choose 2) ha).trans hj
      rw [Nat.succ_mul] at he
      rw [Nat.succ_mul,pow_succ',mul_assoc]
      exact shrink_finite (fun i => v (a*n.choose 2+i))
        (fun i hi => hs _ (by omega)) (by positivity) (ih (by omega))
  suffices ∀ i, j*n.choose 2 ≤ i → i ≤ d → Small (v i) ((3/4)^j*D) from this _ hj le_rfl
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => exact fun _ => h j le_rfl
  | succ i hi ih =>
    intro hh
    exact (step_count (hs i hh) (by positivity) (ih (by omega))).1
end Ngon.Envelope

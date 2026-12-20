import Join
import Plan
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1500000
variable {n k m d : ℕ}
lemma flip_edges (d : ℕ) (g : Cuts m → Fin m → ℝ) :
    ∑ T ∈ layer m (d+1), ∑ i ∈ T, g T i =
      ∑ U ∈ layer m d, ∑ i ∈ Uᶜ, g (insert i U) i := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun p _ => ⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨T,i⟩ h
    simp only [mem_sigma,in_layer] at h
    simp [card_erase_of_mem h.2,h.1]
  · rintro ⟨T,i⟩ h ⟨V,j⟩ v e
    simp only [mem_sigma] at h v
    simp only [Sigma.mk.injEq,heq_eq_eq] at e
    obtain ⟨e,rfl⟩ := e
    rw [←insert_erase h.2,e,insert_erase v.2]
  · rintro ⟨U,j⟩ h
    simp only [mem_sigma,in_layer,mem_compl] at h
    exact ⟨⟨insert j U,j⟩,by simp [card_insert_of_notMem h.2,h.1],by simp [erase_insert h.2]⟩
  · rintro ⟨T,i⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
def push (k d : ℕ) (f : Rate (Fin m)) (s : Shape (m+1) k) (t : Shape (m+1) (k+1)) :=
  ∑ T ∈ layer m (d+1), ∑ i ∈ T,
    if pack k T = s ∧ pack (k+1) (T.erase i) = t then mass T * f T i else 0
lemma push_rows (f : Rate (Fin m)) (s : Shape (m+1) k) (d : ℕ) :
    ∑ t, push k d f s t =
    ∑ T ∈ layer m (d+1), (if pack k T = s then mass T else 0) * (∑ i ∈ T, f T i) := by
  unfold push
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : pack k T = s <;> simp [h]
lemma push_cols (f : Rate (Fin m)) (t : Shape (m+1) (k+1)) (d : ℕ) :
    ∑ s, push k d f s t =
    ∑ U ∈ layer m d, (if pack (k+1) U = t then mass U else 0) * col f U := by
  unfold push
  simp_rw [flip_edges d]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  unfold col
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have e := mem_compl.mp hj
  by_cases h : pack (k+1) U = t <;> simp [h,erase_insert e,mass_ins U j e]
  ring
def Pushed (n k : ℕ) : Prop := ∃ F : Shape n k → Shape n (k+1) → ℝ,
    (∀ s t, 0 ≤ F s t) ∧ (∀ s t, 0 < F s t → joins s t) ∧
    (((∀ s, ∑ t, F s t = wt s) ∧ (∀ t, ∑ s, F s t ≤ wt t)) ∨
     ((∀ s, ∑ t, F s t ≤ wt s) ∧ (∀ t, ∑ s, F s t = wt t)))
lemma push_plan (hk : k+d=m) (p : Plan m d) : Pushed (m+1) k := by
  obtain ⟨f,hn,h⟩ := p
  have r := gather (m:=m) (k:=k) (d:=d+1) (by omega)
  have c := gather (m:=m) (k:=k+1) (d:=d) (by omega)
  refine ⟨push k d f,?_,?_,?_⟩
  · intro s t
    refine sum_nonneg fun T ht => sum_nonneg fun i hi => ?_
    split
    · exact mul_nonneg (mass_pos _).le (hn T (in_layer.mp ht) i hi)
    · exact le_rfl
  · intro s t hv
    by_contra hne
    apply hv.ne'
    refine sum_eq_zero fun T ht => sum_eq_zero fun i hi => ?_
    split
    · rename_i eq
      rw [←eq.1,←eq.2] at hne
      exact (hne (pack_join hk T (in_layer.mp ht) i hi)).elim
    · rfl
  · rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · left; constructor
      · intro s
        rw [push_rows,←r s]
        exact sum_congr rfl fun T ht => by rw [h₁ T (in_layer.mp ht),mul_one]
      · intro t
        rw [push_cols,←c t]
        refine sum_le_sum fun U hu => mul_le_of_le_one_right ?_ (h₂ U (in_layer.mp hu))
        split; exact (mass_pos _).le; exact le_rfl
    · right; constructor
      · intro s
        rw [push_rows,←r s]
        refine sum_le_sum fun T ht => mul_le_of_le_one_right ?_ (h₁ T (in_layer.mp ht))
        split; exact (mass_pos _).le; exact le_rfl
      · intro t
        rw [push_cols,←c t]
        exact sum_congr rfl fun U hu => by rw [h₂ U (in_layer.mp hu),mul_one]
end OrderedCuts


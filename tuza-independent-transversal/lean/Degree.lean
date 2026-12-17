import Core
import Reach
import Optimal
import Count
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
variable [Fintype E] [Fintype C]

omit [Fintype C] in
theorem b_pos (sp : Sparse G) (hp : Best G p) {x e} (h : BI G p x e) : 0 < degD G p x := by
  obtain ⟨i, hi, j, hj, _⟩ := b_info sp hp h.2
  rcases h.1 with rfl | rfl
  · obtain ⟨f, hf⟩ := a_hit hp.toOK hi
    exact (num_pos (P := Hit G p _)).mpr ⟨f, hf⟩
  · obtain ⟨f, hf⟩ := a_hit hp.toOK hj
    exact (num_pos (P := Hit G p _)).mpr ⟨f, hf⟩

theorem degree_sum (sp : Sparse G) (hp : Best G p) (loc : Local G) (x : V)
    (h : 0 < degD G p x) :
    num (A G p x) + degB G p x ≤ 3 := by
  have hd : num (fun e => A G p x e ∨ BI G p x e) = num (A G p x) + degB G p x := by
    unfold degB
    rw [num_sum, num_sum, num_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ind_add _ _ ?_)
    rintro ⟨hA, hinc, ex, n1, n2⟩
    rcases hinc with rfl | rfl
    · exact n1 hA
    · exact n2 hA
  rw [← hd]
  rcases loc x with hc | hm
  · have hsub0 : (Finset.univ.filter (fun i => Used G p x i ∧ True)) ⊆ G.L x := by
      intro i hi
      obtain ⟨e, he, hpe⟩ := (Finset.mem_filter.mp hi).2.1
      exact hp.toOK.elig e i hpe x he
    have hsub : (Finset.univ.filter (fun i => Used G p x i ∧ True)) ⊂ G.L x := by
      refine (Finset.ssubset_iff_of_subset hsub0).2 ?_
      obtain ⟨f, hf⟩ := (num_pos (P := Hit G p x)).mp h
      obtain ⟨i, hi⟩ := hf.2
      have hfr := hi x hf.1
      exact ⟨i, hfr.1, fun hm => hfr.2 (Finset.mem_filter.mp hm).2.1⟩
    have hc2 : num (fun i => Used G p x i ∧ True) < (G.L x).card :=
      by unfold num; convert Finset.card_lt_card hsub using 2; ext; simp
    have hs : num (fun i => Used G p x i ∧ True)
        = num (fun e => Inc G x e ∧ ∃ i, p e = some i ∧ True) :=
      slots_num hp.toOK x (fun _ => True)
    have hle : num (fun e => A G p x e ∨ BI G p x e)
        ≤ num (fun e => Inc G x e ∧ ∃ i, p e = some i ∧ True) := by
      refine num_mono ?_
      rintro e (hA | hB)
      · obtain ⟨hi, i, hpe, _⟩ := hA
        exact ⟨hi, i, hpe, trivial⟩
      · obtain ⟨hinc, ⟨⟨i, ra, rb⟩, _⟩⟩ := hB
        have on := common_on sp hp ra rb
        cases hpe : p e with
        | none => exact absurd hpe on
        | some k => exact ⟨hinc, k, rfl, trivial⟩
    omega
  · refine le_trans (num_mono ?_) hm
    rintro e (hA | hB)
    · exact ⟨hA.1, a_multi hp.toOK hA⟩
    · exact ⟨hB.1, b_multi sp hp hB.2⟩

theorem db_sum (sp : Sparse G) (hp : Best G p) (loc : Local G) (x : V)
    (h : 0 < degD G p x) :
    degD G p x + degB G p x ≤ 3 := by
  have h1 : degD G p x ≤ num (A G p x) :=
    num_mono (P := Hit G p x) (Q := A G p x) (fun e he => hit_a sp hp he)
  have h2 := degree_sum sp hp loc x h
  omega

end TC

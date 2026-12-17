import Core
import RingFacts
import Peel
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
variable [Fintype E] [Fintype C]
theorem colour (sp : Sparse G) (hp : Best G p) (loc : Local G) (S : Finset V) :
 ∃ c, 3 * num (bad G p S c) ≤ marks G p S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  by_cases hlow : ∃ x ∈ S, Low G p S x
  · obtain ⟨x, hx, hl⟩ := hlow
    obtain ⟨c, hc⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
    obtain ⟨d, hd⟩ := peel hl hx c
    refine ⟨d, ?_⟩
    have : marks G p (S.erase x) ≤ marks G p S :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    omega
  · by_cases hne : S = ∅
    · subst hne
      refine ⟨fun _ => true, ?_⟩
      have : num (bad G p ∅ fun _ => true) = 0 := by
        unfold num; simp [bad]
      omega
    · have hring : RingSet G p S :=
        ⟨nonempty_iff_ne_empty.2 hne, fun x hx hl => hlow ⟨x, hx, hl⟩⟩
      have hF : (S.powerset.filter (fun T => RingSet G p T)).Nonempty :=
        ⟨S, mem_filter.2 ⟨mem_powerset.2 subset_rfl, hring⟩⟩
      obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image _ Finset.card hF
      obtain ⟨hT', hTr⟩ := mem_filter.1 hT
      have hTS : T ⊆ S := mem_powerset.1 hT'
      have hm : ∀ T', T' ⊂ T → ¬ RingSet G p T' := fun T' h hr =>
        absurd (hmin T' (mem_filter.2 ⟨mem_powerset.2 (h.subset.trans hTS), hr⟩))
          (not_le.2 (card_lt_card h))
      have hT1 : ∃ c, 3 * num (bad G p T c) ≤ marks G p T := by
        by_cases hm3 : marks G p T < 3
        · obtain ⟨c, hc⟩ := few_marks sp hp loc hTr hm3
          refine ⟨c, ?_⟩
          have : num (bad G p T c) = 0 := by
            unfold num
            rw [card_eq_zero, filter_eq_empty_iff]
            intro e _ h
            obtain ⟨hb, ha, hb2, hce⟩ := h
            exact hc _ ha _ hb2 (be_link hb) hce
          omega
        · obtain ⟨c, hc⟩ := one_bad (b_bound sp hp loc) hTr hm
          exact ⟨c, by omega⟩
      obtain ⟨c1, h1⟩ := hT1
      have hss : S \ T ⊂ S := sdiff_ssubset hTS hTr.1
      obtain ⟨c2, h2⟩ := ih _ hss
      refine ⟨fun x => if x ∈ T then c1 x else c2 x, ?_⟩
      have hsub : num (bad G p S (fun x => if x ∈ T then c1 x else c2 x))
          ≤ num (bad G p T c1) + num (bad G p (S \ T) c2) := by
        calc num (bad G p S (fun x => if x ∈ T then c1 x else c2 x))
            ≤ num (fun e => bad G p T c1 e ∨ bad G p (S \ T) c2 e) := by
              apply num_mono
              intro e he
              obtain ⟨hb, ha, hb2, hce⟩ := he
              by_cases haT : G.a e ∈ T
              · have hbT : G.b e ∈ T := closed sp hp loc hTr haT (be_link hb)
                left
                refine ⟨hb, haT, hbT, ?_⟩
                simpa [haT, hbT] using hce
              · have hbT : G.b e ∉ T := fun h =>
                  haT (closed sp hp loc hTr h (link_sym (be_link hb)))
                right
                refine ⟨hb, mem_sdiff.2 ⟨ha, haT⟩, mem_sdiff.2 ⟨hb2, hbT⟩, ?_⟩
                simpa [haT, hbT] using hce
          _ ≤ _ := by
              unfold num
              refine le_trans (card_le_card ?_) (card_union_le _ _)
              intro e he
              simp only [mem_filter, mem_univ, true_and, mem_union] at he ⊢
              exact he
      have hm2 : marks G p T + marks G p (S \ T) ≤ marks G p S := by
        unfold marks
        have hi : T.filter (Mark G p) ∩ (S \ T).filter (Mark G p) = ∅ := by
          ext x
          simp only [mem_inter, mem_filter, mem_sdiff, notMem_empty, iff_false]
          tauto
        have h := card_union_add_card_inter (T.filter (Mark G p)) ((S \ T).filter (Mark G p))
        rw [hi, card_empty] at h
        have hle : (T.filter (Mark G p) ∪ (S \ T).filter (Mark G p)).card
            ≤ (S.filter (Mark G p)).card := by
          apply card_le_card
          intro x hx
          simp only [mem_union, mem_filter, mem_sdiff] at hx ⊢
          rcases hx with ⟨h, m⟩ | ⟨⟨h, _⟩, m⟩
          · exact ⟨hTS h, m⟩
          · exact ⟨h, m⟩
        omega
      omega

end TC

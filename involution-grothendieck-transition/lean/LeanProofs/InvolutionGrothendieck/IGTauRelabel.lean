import Mathlib
import LeanProofs.InvolutionGrothendieck.IGThetaPerm
import LeanProofs.InvolutionGrothendieck.IGPair

set_option maxHeartbeats 5000000

open IGF

namespace IG

theorem sv_inj (d x y : ℕ) : sv d x = sv d y ↔ x = y :=
  ⟨fun h => by simpa [sv_invol] using congrArg (sv d) h, fun h => by rw [h]⟩

theorem sv_injective (d : ℕ) : Function.Injective (sv d) := fun _ _ h => (sv_inj d _ _).1 h

theorem ev_susL_sv {N d : ℕ} {y : Inv} (hd1 : 1 ≤ d) (hd2 : d < N) {a : ℕ}
    (h1 : 1 ≤ a) (h2 : a ≤ N) :
    ev (susL N d y) (sv d a) = sv d (ev y a) := by
  obtain ⟨r1, r2⟩ := sv_range hd1 hd2 h1 h2
  rw [ev_susL r1 r2, sv_invol]

theorem sv_mono_mem {d : ℕ} {T : List ℕ} (hT : d ∉ T ∨ d + 1 ∉ T) {a b : ℕ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) : sv d a ≤ sv d b := by
  rcases lt_or_eq_of_le hab with h | h
  · apply le_of_lt
    apply sv_lt h
    rintro ⟨h1, h2⟩
    rcases hT with hT | hT
    · apply hT; rw [← h1]; exact ha
    · apply hT; rw [← h2]; exact hb
  · rw [h]

theorem sort_map (d : ℕ) (T : List ℕ) (hT : d ∉ T ∨ d + 1 ∉ T) :
    ((T.map (sv d)).dedup).insertionSort (· ≤ ·)
      = ((T.dedup).insertionSort (· ≤ ·)).map (sv d) := by
  have p1 : (T.map (sv d)).dedup.Perm (T.dedup.map (sv d)) := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_dedup _)
      ((List.nodup_dedup _).map (sv_injective d))]
    intro x
    simp [List.mem_dedup]
  have hp : (((T.map (sv d)).dedup).insertionSort (· ≤ ·)).Perm
      (((T.dedup).insertionSort (· ≤ ·)).map (sv d)) :=
    (List.perm_insertionSort _ _).trans
      (p1.trans (List.Perm.map (sv d) (List.perm_insertionSort _ _).symm))
  have hs1 : List.Pairwise (· ≤ ·) (((T.map (sv d)).dedup).insertionSort (· ≤ ·)) := by
    first
    | exact List.pairwise_insertionSort _ _
    | exact List.sorted_insertionSort _ _
  have hs0 : List.Pairwise (· ≤ ·) ((T.dedup).insertionSort (· ≤ ·)) := by
    first
    | exact List.pairwise_insertionSort _ _
    | exact List.sorted_insertionSort _ _
  have hs2 : List.Pairwise (· ≤ ·) (((T.dedup).insertionSort (· ≤ ·)).map (sv d)) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hs0
    intro a b ha hb hab
    exact sv_mono_mem hT
      (List.mem_dedup.1 ((List.perm_insertionSort _ _).mem_iff.1 ha))
      (List.mem_dedup.1 ((List.perm_insertionSort _ _).mem_iff.1 hb)) hab
  first
  | exact List.Perm.eq_of_pairwise (fun {a b} _ _ h1 h2 => le_antisymm h1 h2) hs1 hs2 hp
  | exact List.eq_of_perm_of_sorted hp hs1 hs2
  | exact List.Perm.eq_of_sorted hp hs1 hs2
  | exact List.Perm.eq_of_pairwise (fun {a b} _ _ h1 h2 => le_antisymm h1 h2) hp hs1 hs2

theorem lk_map (d : ℕ) (ps : List (ℕ × ℕ)) (a : ℕ) :
    lk a (ps.map fun p => (sv d p.1, sv d p.2)) = (lk (sv d a) ps).map (sv d) := by
  induction ps with
  | nil => simp [lk]
  | cons q r ih =>
    obtain ⟨p, s⟩ := q
    simp only [List.map_cons, lk]
    rw [ih]
    by_cases h : p = sv d a
    · subst h
      simp [sv_invol]
    · have h' : ¬ sv d p = a := fun h' => h (by rw [← h', sv_invol])
      simp [h, h']

theorem upd_susL {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N)
    (ps : List (ℕ × ℕ)) :
    susL N d (upd y ps) = upd (susL N d y) (ps.map fun p => (sv d p.1, sv d p.2)) := by
  have hl := mem_allInvs_length hy
  apply pair_ev_ext (N := N)
  · simp [susL]
  · simp [upd, susL]
  · intro a h1 h2
    obtain ⟨r1, r2⟩ := sv_range hd1 hd2 h1 h2
    rw [pair_ev_susL h1 h2, ev_upd (z := y) r1 (by rw [hl]; exact r2),
      ev_upd (z := susL N d y) h1 (by simp [susL, h2]), lk_map]
    cases h : lk (sv d a) ps <;> simp [pair_ev_susL h1 h2]

theorem tau_relabel {N d i j : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N)
    (hi : 1 ≤ i) (hij : i < j) (hjN : j ≤ N)
    (hE : d ∉ [i, j, ev y i, ev y j] ∨ d + 1 ∉ [i, j, ev y i, ev y j]) :
    susL N d (tau y i j) = tau (susL N d y) (sv d i) (sv d j) := by
  have hiN : i ≤ N := by omega
  have hj1 : 1 ≤ j := by omega
  have hevl : ∀ a, 1 ≤ a → a ≤ N → ev (susL N d y) (sv d a) = sv d (ev y a) :=
    fun a h1 h2 => ev_susL_sv hd1 hd2 h1 h2
  have h1 : [sv d i, sv d j, ev (susL N d y) (sv d i), ev (susL N d y) (sv d j)]
      = [i, j, ev y i, ev y j].map (sv d) := by
    simp only [hevl i hi hiN, hevl j hj1 hjN, List.map_cons, List.map_nil]
  have hsort : List.insertionSort (· ≤ ·)
        (List.dedup [sv d i, sv d j, ev (susL N d y) (sv d i), ev (susL N d y) (sv d j)])
      = (List.insertionSort (· ≤ ·) (List.dedup [i, j, ev y i, ev y j])).map (sv d) := by
    rw [h1]; exact sort_map d _ hE
  have hR : ∀ a ∈ List.insertionSort (· ≤ ·) (List.dedup [i, j, ev y i, ev y j]),
      1 ≤ a ∧ a ≤ N := by
    intro a ha
    have h := List.mem_dedup.1 ((List.perm_insertionSort _ _).mem_iff.1 ha)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h | h
    · rw [h]; omega
    · rw [h]; omega
    · rw [h]; exact ev_range hy (by omega) (by omega)
    · rw [h]; exact ev_range hy (by omega) (by omega)
  unfold tau
  rw [hsort]
  generalize List.insertionSort (· ≤ ·) (List.dedup [i, j, ev y i, ev y j]) = S at hR ⊢
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨w, _ | ⟨f, l⟩⟩⟩⟩⟩
  · first | rfl | simp
  · first | rfl | simp
  · have ha := hR a (by simp)
    have hb := hR b (by simp)
    simp only [List.map_cons, List.map_nil, hevl a ha.1 ha.2, hevl b hb.1 hb.2, sv_inj]
    split_ifs <;> first | rfl | exact upd_susL hy hd1 hd2 _
  · have ha := hR a (by simp)
    have hb := hR b (by simp)
    have hc := hR c (by simp)
    simp only [List.map_cons, List.map_nil, hevl a ha.1 ha.2, hevl b hb.1 hb.2,
      hevl c hc.1 hc.2, sv_inj]
    split_ifs <;> first | rfl | exact upd_susL hy hd1 hd2 _
  · have ha := hR a (by simp)
    have hb := hR b (by simp)
    have hc := hR c (by simp)
    have hw := hR w (by simp)
    simp only [List.map_cons, List.map_nil, hevl a ha.1 ha.2, hevl b hb.1 hb.2,
      hevl c hc.1 hc.2, hevl w hw.1 hw.2, sv_inj]
    split_ifs <;> first | rfl | exact upd_susL hy hd1 hd2 _
  · first | rfl | simp

#print axioms sort_map
#print axioms upd_susL
#print axioms tau_relabel

end IG

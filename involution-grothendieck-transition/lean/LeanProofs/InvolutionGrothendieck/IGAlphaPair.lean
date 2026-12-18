import LeanProofs.InvolutionGrothendieck.IGAlphaCorner
import LeanProofs.InvolutionGrothendieck.IGPull

open IGF

namespace IG

def RowProfile (N d : ℕ) (w : Inv) (G : List Inv) : Prop :=
  ∀ q, q ≤ N → (d,q) ∉ Rset N w G →
    (¬ (ev w d ≤ q ∧ q < ev w (d+1))) ∧
    (ev w (d+1) ≤ q → (d+1,q) ∉ Rset N w G) ∧
    (q < ev w d → (d-1,q) ∉ Rset N w G)

theorem alpha_pair {N d : ℕ} {w u : Inv} {G : List Inv}
    (hw : w ∈ allInvs N) (hg : ∀ g ∈ G, g ∈ allInvs N)
    (hd : 1 ≤ d) (hn : d < N) (hprof : RowProfile N d w G)
    (hu : u ∈ Kset N w G) (ha : ev u d < ev u (d+1)) :
    theta N d u ∈ Kset N w G := by
  obtain ⟨huA, hle, heq⟩ := mem_Kset.mp hu
  have hd' : d ≤ N := hn.le
  have hth : theta N d u ∈ allInvs N := theta_mem huA hd hn
  have rowcase : ∀ q, q ≤ N → q ≠ d → (d,q) ∉ Rset N w G →
      crk (theta N d u) d q = crk w d q := by
    intro q hq hqd hnR
    obtain ⟨h1, h2, h3⟩ := hprof q hq hnR
    exact row_exact hu hd hn hqd hq ha hnR
      (fun a b => absurd ⟨a, b⟩ h1) (fun _ h => h2 h) (fun _ h => h3 h)
  refine mem_Kset.mpr ⟨hth, ?_, ?_⟩
  · intro p q hp hq
    exact le_trans (hle p q hp hq) (crk_theta_ge_asc huA hd hn ha hp hq)
  · intro p q hp hq hnR
    by_cases hpd : p = d
    · subst hpd
      by_cases hqd : q = p
      · subst hqd
        obtain ⟨h1, h2, h3⟩ := hprof q hq hnR
        exact corner_exact hu hd hn ha hnR
          (fun a b => absurd ⟨a, b⟩ h1) (fun _ h => h2 h) (fun _ h => h3 h)
      · exact rowcase q hq hqd hnR
    · by_cases hqd : q = d
      · subst hqd
        have hnR' : (q, p) ∉ Rset N w G := by
          intro hm
          apply hnR
          rw [mem_Rset_iff hp hq]
          rw [mem_Rset_iff hq hp] at hm
          obtain ⟨g, hg', hne⟩ := hm
          refine ⟨g, hg', fun h => hne ?_⟩
          have s1 := crk_symm (hg g hg') p hp q hq
          have s2 := crk_symm hw p hp q hq
          omega
        have e := rowcase p hp hpd hnR'
        have s1 := crk_symm hth p hp q hq
        have s2 := crk_symm hw p hp q hq
        omega
      · rw [crk_theta_off huA hd hn hp hq hpd hqd]
        exact heq p q hp hq hnR

end IG

#print axioms IG.alpha_pair

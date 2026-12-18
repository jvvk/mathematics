import LeanProofs.InvolutionGrothendieck.IGRect

namespace IG
open IGF

def CrossGen (N J K : ℕ) (v g : Inv) (i : ℕ) : Prop :=
  ev g K = i ∧ ev g J = ev v i ∧
  ∀ p q, p ≤ N → q ≤ N → (crk g p q ≠ crk v p q ↔
   (i ≤ p ∧ p < J ∧ ev v i ≤ q ∧ q < K) ∨ (ev v i ≤ p ∧ p < K ∧ i ≤ q ∧ q < J))

def CrossLaw (N J K : ℕ) (v : Inv) (G : List Inv) : Prop :=
  (∀ i, FreeRise v J i → J < ev v i ∨ K < i) ∧
  (∀ g ∈ G, ∃ i, FreeRise v J i ∧ CrossGen N J K v g i) ∧
  (∀ i, FreeRise v J i → ∃ g ∈ G, CrossGen N J K v g i)

theorem free_transpose {N J K i : ℕ} {v : Inv} (hv : v ∈ allInvs N) (hn : J ≤ N)
    (hvj : ev v J = K) (hi : FreeRise v J i) : FreeRise v K (ev v i) := by
  obtain ⟨h1, h2, h3, h4⟩ := hi
  have hJ : 1 ≤ J := by omega
  have iN : i ≤ N := by omega
  have rJ := ev_range hv hJ hn
  have rI := ev_range hv h1 iN
  have eJ := ev_invol hv hJ hn
  have eI := ev_invol hv h1 iN
  subst hvj
  refine ⟨rI.1, ?_, ?_, ?_⟩
  · omega
  · rw [eI, eJ]; exact h2
  · intro s hs1 hs2 hp
    obtain ⟨a, b⟩ := hp
    have sN : s ≤ N := by omega
    have s1 : 1 ≤ s := by omega
    have es := ev_invol hv s1 sN
    rw [eI] at a
    rw [eJ] at b
    exact h4 (ev v s) a b ⟨by rw [es]; exact hs1, by rw [es]; exact hs2⟩

theorem cg_t {N J K a : ℕ} {v g : Inv} (hv : v ∈ allInvs N) (h1 : 1 ≤ a) (h2 : a ≤ N)
    (h : CrossGen N J K v g a) : CrossGen N K J v g (ev v a) := by
  obtain ⟨e1, e2, e3⟩ := h
  have hh := ev_invol hv h1 h2
  refine ⟨e2, ?_, ?_⟩
  · rw [hh]; exact e1
  · intro p q hp hq
    rw [hh]
    have h5 := e3 p q hp hq
    tauto

theorem cross_dual {N J K : ℕ} {v : Inv} {G : List Inv} (hv : v ∈ allInvs N) (hj : 1 ≤ J)
    (hn : J ≤ N) (hK : K ≤ N) (hvj : ev v J = K) (h : CrossLaw N J K v G) :
    CrossLaw N K J v G := by
  obtain ⟨c1, c2, c3⟩ := h
  have hvj' : ev v K = J := by
    rw [← hvj]; exact ev_invol hv hj hn
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have f := free_transpose hv hK hvj' hi
    have i1 : 1 ≤ i := hi.1
    have iN : i ≤ N := by have := hi.2.1; omega
    have ei := ev_invol hv i1 iN
    have r := c1 _ f
    rw [ei] at r
    omega
  · intro g hg
    obtain ⟨i, hi, hc⟩ := c2 g hg
    exact ⟨ev v i, free_transpose hv hn hvj hi,
      cg_t hv hi.1 (by have := hi.2.1; omega) hc⟩
  · intro i hi
    have f := free_transpose hv hK hvj' hi
    have i1 : 1 ≤ i := hi.1
    have iN : i ≤ N := by have := hi.2.1; omega
    have ei := ev_invol hv i1 iN
    obtain ⟨g, hg, hc⟩ := c3 _ f
    refine ⟨g, hg, ?_⟩
    have r := ev_range hv i1 iN
    have t := cg_t hv r.1 r.2 hc
    rw [ei] at t
    exact t

end IG

#print axioms IG.cross_dual

import PathDefs
import Blocks
open Classical Finset
noncomputable section
namespace KN
open Rooted
theorem unpack_pack {m n : ℕ} {t : Trio} (hts : Paths m n t) :
    unpack (m+n) (pack (m+n) t) = t := by
  obtain ⟨⟨_, hα, _⟩, ⟨_, hβ, _⟩, ⟨_, hγ, _⟩, _, _⟩ := hts
  simp only [unpack, pack]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    by_cases h : i < m+n
    · simp [block, h, show 1+i-1=i by omega]
    · have := hα i (by omega)
      simp [block, h, this]
  · funext i
    by_cases h : i < m+n
    · have h1 : 1 + i ≤ m+n := by omega
      simp [block, h, h1, show 1+i-1=i by omega]
    · have := hβ i (by omega)
      simp [block, h, this]
  · funext i
    by_cases h : i < m+n
    · have h1 : ¬ (m+n+2+i ≤ m+n) := by omega
      have h2 : ¬ (m+n+2+i = m+n+1) := by omega
      have e : m+n+2+i-(m+n+2) = i := by omega
      simp [block, h, h1, h2, e]
    · have := hγ i (by omega)
      simp [block, h, this]

theorem paths_opp {m n : ℕ} {t : Trio} (hts : Paths m n t) :
    Opp m n (pack (m+n) t) := by
  have hu := unpack_pack hts
  obtain ⟨⟨hαb, hαz, hαs⟩, ⟨hβb, hβz, hβs⟩, ⟨hγb, hγz, hγs⟩, hb1, hb2⟩ := hts
  have hA0 : (pack (m+n) t).1 0 = 1 := by simp [pack]
  have hB0 : (pack (m+n) t).2 0 = 0 := by simp [pack]
  have hBd : (pack (m+n) t).2 (m+n+1) = 0 := by simp [pack]
  have e1 : block (m+n) 1 (pack (m+n) t).2 = t.2.1 :=
    congrArg (fun x : Trio => x.2.1) hu
  have e2 : block (m+n) (m+n+2) (pack (m+n) t).2 = t.2.2 :=
    congrArg (fun x : Trio => x.2.2) hu
  have F : ∀ k ≤ m+n, ht (m+n+1) (pack (m+n) t) (1+k)
      = 1 + (∑ i ∈ range k, t.1 i) - ∑ i ∈ range k, t.2.1 i := by
    intro k hk
    have := first_ht (d := m+n) (k := k) (pack (m+n) t) hk
    rw [hu, hA0, hB0] at this
    linarith
  have h1 : ht (m+n+1) (pack (m+n) t) (m+n+1) = 1 := by
    have := F (m+n) le_rfl
    rw [add_comm 1 (m+n), hαs, hβs] at this
    linarith
  have G : ∀ k ≤ m+n, ht (m+n+1) (pack (m+n) t) (m+n+2+k)
      = 2 + (∑ i ∈ range k, t.1 i) - ∑ i ∈ range k, t.2.2 i := by
    intro k hk
    have := second_ht (d := m+n) (k := k) (pack (m+n) t) hk
    rw [hu, h1, hA0, hBd] at this
    linarith
  have S1 : ∑ i ∈ range (m+n+1), (pack (m+n) t).2 i = n := by
    have s1 := block_sum (d := m+n) (start := 1) (k := m+n) (pack (m+n) t).2 le_rfl
    rw [e1, hβs, Finset.sum_range_one, hB0, add_comm 1 (m+n)] at s1
    linarith
  have S2 : ∑ i ∈ range (2*(m+n+1)), (pack (m+n) t).2 i = 2*n := by
    have s2 := block_sum (d := m+n) (start := m+n+2) (k := m+n) (pack (m+n) t).2 le_rfl
    rw [e2, hγs] at s2
    have s3 : ∑ i ∈ range (m+n+2), (pack (m+n) t).2 i
        = ∑ i ∈ range (m+n+1), (pack (m+n) t).2 i + (pack (m+n) t).2 (m+n+1) :=
      Finset.sum_range_succ _ _
    rw [hBd] at s3
    rw [show 2*(m+n+1) = m+n+2+(m+n) by omega]
    linarith
  have SA : ∑ i ∈ range (m+n+1), (pack (m+n) t).1 i = (n:ℤ) + 1 := by
    rw [Finset.sum_range_succ']
    simp [pack, hαs]
  unfold Opp
  refine ⟨?_, h1⟩
  unfold TgtW TgtP
  refine ⟨⟨hA0, hB0, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, SA, ?_⟩
  · intro i
    by_cases h : i = 0
    · subst h; right; simp [pack]
    · simpa [pack, h] using hαb (i-1)
  · intro i
    by_cases h0 : i = 0
    · subst h0; left; simp [pack]
    by_cases h1' : i ≤ m+n
    · simpa [pack, h0, h1'] using hβb (i-1)
    by_cases h2 : i = m+n+1
    · subst h2; left; simp [pack]
    · simpa [pack, h0, h1', h2] using hγb (i-(m+n+2))
  · have := G (m+n) le_rfl
    rw [show m+n+2+(m+n) = 2*(m+n+1) by omega] at this
    show ht (m+n+1) (pack (m+n) t) (2*(m+n+1)) = 2
    rw [hαs, hγs] at this
    linarith
  · intro k hk1 hk2
    rcases Nat.lt_or_ge k (m+n+1) with h | h
    · have := F (k-1) (by omega)
      have hb := hb1 (k-1) (by omega)
      rw [show 1+(k-1) = k by omega] at this
      show 1 ≤ ht (m+n+1) (pack (m+n) t) k
      linarith
    · have : k = m+n+1 := by omega
      subst this
      exact le_of_eq h1.symm
  · intro k hk1 hk2
    have := G (k-(m+n+2)) (by omega)
    have hb := hb2 (k-(m+n+2)) (by omega)
    rw [show m+n+2+(k-(m+n+2)) = k by omega] at this
    show 2 ≤ ht (m+n+1) (pack (m+n) t) k
    linarith
  · intro i hi
    have := hαz (i-1) (by omega)
    simpa [pack, show i ≠ 0 by omega] using this
  · intro i hi
    have := hγz (i-(m+n+2)) (by omega)
    simpa [pack, show i ≠ 0 by omega, show ¬ i ≤ m+n by omega,
      show i ≠ m+n+1 by omega] using this
  · rw [S2]

end KN

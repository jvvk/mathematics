import Mathlib

/-!
# Integer separating certificates for exact covers

Lemma 2 of the q-Fano report (route-r1-codex/REPORT.md, Section 4). Let `ℒ` be a finite nonempty set of lines and
`𝒯` a family of blocks, each a set of `r` lines of `ℒ`. An integer weight `y` on lines with
`|ℒ| · ∑_{ℓ ∈ T} y ℓ > r · ∑_{ℓ ∈ ℒ} y ℓ` for every `T ∈ 𝒯` rules out every exact cover of `ℒ` by members of `𝒯`.

Proof: an exact cover `𝒞` has `|ℒ| = r · |𝒞|` and `∑_{T ∈ 𝒞} ∑_{ℓ ∈ T} y ℓ = ∑_{ℓ ∈ ℒ} y ℓ`; summing the strict
inequality over the (nonempty) cover gives `|ℒ| · S > r · |𝒞| · S = |ℒ| · S`.

In the report `r = 7` (a plane of `𝔽₂⁷` has seven lines). The lemma is stated for any `r`.
-/

namespace QFano

open Finset

/-- `C` is an exact cover of `L`: its members are pairwise disjoint and their union is `L`. -/
def IsExactCover {α : Type*} [DecidableEq α] (L : Finset α) (C : Finset (Finset α)) : Prop :=
  (C : Set (Finset α)).PairwiseDisjoint id ∧ C.biUnion id = L

/-- **Lemma 2.** An integer certificate excludes every exact cover by blocks of size `r`. -/
theorem no_exactCover_of_certificate {α : Type*} [DecidableEq α] (L : Finset α) (T : Finset (Finset α))
    (r : ℕ) (hsize : ∀ B ∈ T, B.card = r) (hL : L.Nonempty) (y : α → ℤ)
    (hcert : ∀ B ∈ T, (r : ℤ) * ∑ l ∈ L, y l < (L.card : ℤ) * ∑ l ∈ B, y l) :
    ¬ ∃ C ⊆ T, IsExactCover L C := by
  rintro ⟨C, hCT, hdisj, hunion⟩
  have hsum : ∑ B ∈ C, ∑ l ∈ B, y l = ∑ l ∈ L, y l := by
    rw [← hunion, sum_biUnion hdisj]; rfl
  have hcard : L.card = r * C.card := by
    rw [← hunion, card_biUnion hdisj]
    simp only [id]
    rw [sum_const_nat (fun B hB => hsize B (hCT hB)), mul_comm]
  have hC : C.Nonempty := by
    rcases hL with ⟨l, hl⟩
    rw [← hunion, mem_biUnion] at hl
    obtain ⟨B, hB, -⟩ := hl
    exact ⟨B, hB⟩
  have hlt : ∑ _B ∈ C, (r : ℤ) * ∑ l ∈ L, y l < ∑ B ∈ C, (L.card : ℤ) * ∑ l ∈ B, y l :=
    sum_lt_sum_of_nonempty hC (fun B hB => hcert B (hCT hB))
  rw [sum_const, ← mul_sum, hsum, nsmul_eq_mul, hcard] at hlt
  push_cast at hlt
  linarith [hlt]

end QFano

/-
Staircase unimodality, V3 (abstract form, Pouzet / Livingstone-Wagner argument).
Let τ assign a "type" to every subset of a finite N-set, with the hereditary counting property:
for (k+1)-sets Y, Y' of the same type, every k-type t occurs equally often among the k-subsets of Y and of Y'.
Then, for 1 ≤ k and 2k < N, the number of types of k-sets is at most the number of types of (k+1)-sets.
(For the staircase: types = isomorphism types of an equivalence relation with classes of sizes 1, ..., n-1
restricted to the subset, i.e. partitions inside the staircase.)
-/
import LeanProofs.Staircase.Boolean

namespace Staircase.Pouzet

open Finset Staircase.Boolean

variable {α T : Type*} [Fintype α] [DecidableEq α] [DecidableEq T]

/-- `#{A ⊆ Y, |A| = k, τ A = t}`. -/
def cnt (τ : Finset α → T) (k : ℕ) (Y : Finset α) (t : T) : ℕ :=
  ((Y.powersetCard k).filter (fun A => τ A = t)).card

theorem types_mono (τ : Finset α → T) (k : ℕ) (hk : 1 ≤ k) (hN : 2 * k < Fintype.card α)
    (H : ∀ Y ∈ (univ : Finset α).powersetCard (k + 1), ∀ Y' ∈ (univ : Finset α).powersetCard (k + 1),
      τ Y = τ Y' → ∀ t, cnt τ k Y t = cnt τ k Y' t) :
    ((univ : Finset α).powersetCard k |>.image τ).card ≤
      ((univ : Finset α).powersetCard (k + 1) |>.image τ).card := by
  classical
  set Tk := ((univ : Finset α).powersetCard k).image τ
  set T1 := ((univ : Finset α).powersetCard (k + 1)).image τ
  rcases Tk.eq_empty_or_nonempty with hE | hNE
  · rw [hE]; simp
  haveI : Nonempty Tk := ⟨⟨hNE.choose, hNE.choose_spec⟩⟩
  -- representatives of (k+1)-types
  have hrep : ∀ t' : T1, ∃ Y ∈ (univ : Finset α).powersetCard (k + 1), τ Y = t' := by
    intro t'; exact mem_image.mp t'.2
  choose rep hrepmem hrepτ using hrep
  -- the matrix M t' t = cnt τ k (rep t') t
  let M : Matrix T1 Tk ℝ := fun t' t => (cnt τ k (rep t') t : ℝ)
  have hinj : Function.Injective (Matrix.toLin' M) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    -- f on all subsets: f A = g (τ A) if τ A ∈ Tk
    let f : Finset α → ℝ := fun A => if h : τ A ∈ Tk then g ⟨τ A, h⟩ else 0
    -- up k f Y = ∑_t g t * cnt τ k Y t
    have hup : ∀ Y : Finset α, up k f Y = ∑ t : Tk, g t * (cnt τ k Y t : ℝ) := by
      intro Y
      unfold up cnt
      rw [← sum_filter]
      have hsplit : ((univ : Finset α).powersetCard k).filter (fun A => A ⊆ Y) = Y.powersetCard k := by
        ext A; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; tauto
      rw [hsplit]
      -- group by type
      rw [← sum_fiberwise_of_maps_to (s := Y.powersetCard k) (t := (univ : Finset Tk))
        (g := fun A => (if h : τ A ∈ Tk then (⟨τ A, h⟩ : Tk) else Classical.arbitrary Tk))]
      · refine sum_congr rfl fun t _ => ?_
        rw [card_eq_sum_ones, Nat.cast_sum, mul_sum]
        have : (Y.powersetCard k).filter (fun A => τ A = (t : T)) =
            (Y.powersetCard k).filter (fun A => (if h : τ A ∈ Tk then (⟨τ A, h⟩ : Tk) else Classical.arbitrary Tk) = t) := by
          ext A
          simp only [mem_filter, mem_powersetCard]
          constructor
          · rintro ⟨hA, he⟩
            have hm : τ A ∈ Tk := mem_image.mpr ⟨A, mem_powersetCard.mpr ⟨subset_univ _, hA.2⟩, rfl⟩
            exact ⟨hA, by simp [hm, he]⟩
          · rintro ⟨hA, he⟩
            have hm : τ A ∈ Tk := mem_image.mpr ⟨A, mem_powersetCard.mpr ⟨subset_univ _, hA.2⟩, rfl⟩
            simp only [hm, dite_true] at he
            exact ⟨hA, by rw [← he]⟩
        rw [this]; push_cast
        refine sum_congr rfl fun A hA => ?_
        simp only [mem_filter] at hA
        have hm : τ A ∈ Tk := mem_image.mpr ⟨A, mem_powersetCard.mpr ⟨subset_univ _,
          (mem_powersetCard.mp hA.1).2⟩, rfl⟩
        simp only [f, hm, dite_true, mul_one]
        congr 1; simpa [hm] using hA.2
      · intro A _; exact mem_univ _
    -- U f vanishes on every (k+1)-set
    have hzero : ∀ Y ∈ (univ : Finset α).powersetCard (k + 1), up k f Y = 0 := by
      intro Y hY
      have hτ : τ Y ∈ T1 := mem_image.mpr ⟨Y, hY, rfl⟩
      have hg0 := congrFun hg ⟨τ Y, hτ⟩
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, M] at hg0
      rw [hup Y]
      have hcnt : ∀ t, (cnt τ k Y t : ℝ) = cnt τ k (rep ⟨τ Y, hτ⟩) t := by
        intro t
        exact_mod_cast H Y hY _ (hrepmem _) (by rw [hrepτ]) t
      simp_rw [hcnt]
      rw [← hg0]; refine sum_congr rfl fun t _ => by ring
    have hf0 := up_injective k hk hN f hzero
    funext t
    obtain ⟨A, hA, hAt⟩ := mem_image.mp t.2
    have hm : τ A ∈ Tk := mem_image.mpr ⟨A, hA, rfl⟩
    have h1 : f A = 0 := hf0 A hA
    have h2 : f A = g ⟨τ A, hm⟩ := by simp [f, hm]
    have h3 : (⟨τ A, hm⟩ : Tk) = t := Subtype.ext hAt
    rw [Pi.zero_apply, ← h3, ← h2, h1]
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using this

end Staircase.Pouzet

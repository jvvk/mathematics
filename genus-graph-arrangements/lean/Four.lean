import Rank
open LinearMap Module Submodule

namespace Genus
variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [DecidableEq ι]

structure Triangles (Z : Finset ι → Submodule ℚ V) where
  T : ι → ι → ι → V
  onThree : ∀ i j k, T i j k ∈ Z {i,j,k}
  rev : ∀ r a b, T r b a = -T r a b
  split : ∀ r i j k, T i j k = T r i j + T r j k - T r i k
  generate : ∀ r : ι, ∀ f : V →ₗ[ℚ] ℚ,
    (∀ i j, ∀ x ∈ Z {i,j}, f x = 0) →
    (∀ i j, f (T r i j) = 0) → ∀ x, f x = 0

private theorem card4 (a b c d : ι) : ({a,b,c,d} : Finset ι).card ≤ 4 := by
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))

theorem Triangles.four {Z : Finset ι → Submodule ℚ V}
    (C : Triangles Z) (mono : Monotone Z) (r : ι) : Four Z := by
  intro B alt van
  have zero (a b c d : ι) (x y : V) (hx : x ∈ Z {a,b,c,d}) (hy : y ∈ Z {a,b,c,d}) :
      B x y = 0 := van _ (card4 a b c d) _ hx _ hy
  have small (a b : ι) (x : V) (hx : x ∈ Z {a,b}) : ∀ y, B x y = 0 := by
    apply C.generate a (B x)
    · intro i j y hy
      apply zero a b i j
      · exact mono (by simp) hx
      · exact mono (show ({i,j} : Finset ι) ⊆ {a,b,i,j} from (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) hy
    · intro i j
      apply zero a b i j
      · exact mono (by simp) hx
      · exact mono (by simp) (C.onThree a i j)
  let E := C.T r
  have share (a b c : ι) : B (E a b) (E a c) = 0 := by
    apply zero r a b c
    · exact mono (by simp) (C.onThree r a b)
    · exact mono (by simp) (C.onThree r a c)
  have rev (a b : ι) : E b a = -E a b := C.rev r a b
  have chain (a b c : ι) : B (E a b) (E b c) = 0 := by
    rw [rev b a, map_neg, LinearMap.neg_apply, share, neg_zero]
  have swap (a b c d : ι) : B (E b c) (E a d) + B (E a c) (E b d) = 0 := by
    have z := zero a b c d (C.T a b c) (C.T a b d)
      (mono (by simp) (C.onThree a b c)) (mono (by simp) (C.onThree a b d))
    rw [C.split r a b c, C.split r a b d] at z
    change B (E a b + E b c - E a c) (E a b + E b d - E a d) = 0 at z
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      share, chain, ← alt.neg_eq (E a b) (E b c)] at z
    linarith only [z]
  have cross (a b c d : ι) : B (E a b) (E c d) = 0 := by
    have z := swap a c b d
    have w := swap b d a c
    rw [rev a d, rev c b, rev a b, rev c d] at w
    simp only [map_neg, LinearMap.neg_apply, neg_neg] at w
    linarith only [z,w,alt.neg_eq (E c b) (E a d)]
  intro x y
  suffices B y x = 0 by rw [← alt.neg_eq, this, neg_zero]
  revert x
  apply C.generate r (B y)
  · intro i j z hz
    rw [← alt.neg_eq, small i j z hz, neg_zero]
  · intro i j
    rw [← alt.neg_eq, neg_eq_zero]
    revert y
    apply C.generate r (B (E i j))
    · intro a b v hv
      rw [← alt.neg_eq, small a b v hv, neg_zero]
    · exact cross i j

end Genus

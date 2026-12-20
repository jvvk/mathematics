import Parameters
import Positivity
import Diagonal
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1200000
variable {ι : Type*} [LinearOrder ι] [Fintype ι]
lemma rate_floor (U : Finset ι) : (Fintype.card ι:ℝ)/2-5*U.card/6 ≤ R rate U := by
  apply global_rate _ removed
  norm_num [R,rate,leftN,rightN,beforeSet,afterSet,rone,div_eq_mul_inv]
lemma central {B T : Finset ι} (h₀ : 3 ≤ B.card+1)
    (h₁ : 104*B.card < 29*(Fintype.card ι-1))
    (hc : T.card = B.card+1) {u : ι} (hu : u ∈ T) : 0 < row (solve rate B) T u := by
  obtain ⟨l,a,c₀,P⟩ := params h₀ (by simpa using h₁ : 104*(B.card+1-1) < 29*(Fintype.card ι-1))
  let S := univ.filter (fun p : Finset ι × ι => p.1.card = B.card+1 ∧ p.2 ∈ p.1)
  let f (p : Finset ι × ι) := ∑ j ∈ p.1ᶜ, (rate (p.1.erase p.2) j-rate p.1 j)/(l+a*rate (p.1.erase p.2) j)
  obtain ⟨⟨V,v⟩,hh,mx⟩ := exists_max_image S f ⟨(T,u),mem_filter.mpr ⟨mem_univ _,hc,hu⟩⟩
  obtain ⟨hv,hm⟩ := (mem_filter.mp hh).2
  change V.card = B.card+1 at hv
  change v ∈ V at hm
  suffices H : Bounds (@rate ι _) B.card l a c₀ (f (V,v)) from strictly_positive H hc hu
  refine ⟨P.lp,P.an,P.cp,?_,fun _ _ _ => rp _ _,fun U j _ => rhalf (left_pos U j) (right_pos U j),
    fun U V j h _ => rate_anti U V j h,?_,?_,?_,?_⟩
  · refine sum_nonneg fun j _ => div_nonneg (sub_nonneg.mpr (rate_anti _ _ j (erase_subset _ _)))
      (add_nonneg P.lp.le (mul_nonneg P.an (rp _ _).le))
  · intro U he
    have t := P.fine
    push_cast at t
    have w := rate_floor U
    rw [he] at w
    linarith
  · intro X hx x h
    exact mx (X,x) (mem_filter.mpr ⟨mem_univ _,hx,h⟩)
  · intro t ht X hx x h
    apply diagonal h ht (by rw [hx]; exact P.size) (rp _ _).le
      (rhalf (left_pos _ _) (right_pos _ _)) P.lp P.an P.al
      (by rw [hx]; exact P.coeff) _ (unweighted_loss _ _ h) (reverse_loss _ _ h)
    exact le_trans (by rw [hx]; exact P.coarse) (rate_floor X)
  · obtain ⟨d,e,hd,hD,he,hE,ht⟩ := loss_cost P.lp P.an V v hm
    rw [hv] at hD hE
    have t := P.sides _ _ d e (left_pos (V.erase v) v) (right_pos (V.erase v) v)
      (by have := runs_le (V.erase v) v; have := card_erase_add_one hm; omega) hd hD he hE
    unfold z at t
    push_cast at t
    have := P.cp
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (by positivity)) t
#print axioms central
end OrderedCuts


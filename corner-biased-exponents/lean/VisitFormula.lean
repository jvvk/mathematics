import Bridges
import GreenValues
open Set MeasureTheory
noncomputable section
namespace Corner
variable {w : Pattern} {d H a i x : ℤ} {b : Bool} {n : ℕ}
def envelope (X : ℤ → ℤ) (a c H : ℤ) :=
  X c = X a ∧ ∀ j, a < j → j < c → X a < X j ∧ X j < X a+H
lemma bridge_iff (hi : 0 < i) : w ∈ bridge b d H a i n ↔
    walk w d b (a+n) - walk w d b a = i ∧
    ∃ c, a+n < c ∧ envelope (walk w d b) a c H := by
  constructor
  · rintro ⟨⟨l,u⟩,t⟩
    obtain ⟨m,v,r⟩ := mem_iUnion.mp t
    have z : m ≠ 0 := by
      intro k; subst m
      rw [Nat.cast_zero,add_zero] at v
      omega
    refine ⟨by omega,a+n+m,by omega,by omega,?_⟩
    intro j jl jr
    by_cases e : j ≤ a+n
    · exact u _ jl e
    · have := r j (by omega) jr; omega
  · rintro ⟨e,c,l,k,u⟩
    have t : a < a+n := by
      by_contra! h
      rw [show a+(n:ℤ) = a by omega] at e
      omega
    refine ⟨⟨by omega,fun j jl jr => u _ jl (by omega)⟩,mem_iUnion.mpr
      ⟨(c-(a+n)).toNat,?_,?_⟩⟩
    · rw [show a+↑n+↑(c-(a+↑n)).toNat=c by omega]; omega
    · intro j jl jr
      have := u j (by omega) (by omega); omega
lemma bridge_mono (hi : 0 < i) :
    bridge b d H a i n ⊆ bridge b d (H+1) a i n := by
  intro w hw
  obtain ⟨e,c,l,k,u⟩ := (bridge_iff hi).mp hw
  refine (bridge_iff hi).mpr ⟨e,c,l,k,?_⟩
  intro j jl jr; have := u j jl jr; omega
lemma bridge_meas (b : Bool) (d H a i : ℤ) (n : ℕ) : MeasurableSet (bridge b d H a i n) :=
  (ascend_meas ..).inter (fall_meas ..)
lemma mark_eq (hi : 0 < i) (b : Bool) (d H a : ℤ) (n : ℕ) :
    mark b d H a (a+n) i = bridge b d (H+1) a i n \ bridge b d H a i n := by
  ext w
  rw [mem_sdiff,bridge_iff hi,bridge_iff hi]
  constructor
  · rintro ⟨e,c,l,u,k,z,j,jl,jr,f⟩
    refine ⟨⟨e,c,l,k,fun y yl yr => by have := z y yl yr; omega⟩,?_⟩
    rintro ⟨_,t,tl,q,r⟩
    rcases lt_or_ge j t with jt|jt
    · have := r j jl jt; omega
    · have := z t (by omega) (by omega); omega
  · rintro ⟨⟨e,c,l,k,z⟩,u⟩
    have t : a < a+n := by
      by_contra! h; rw [show a+(n:ℤ)=a by omega] at e; omega
    refine ⟨e,c,l,by omega,k,fun y yl yr => by have := z y yl yr; omega,?_⟩
    by_contra! v
    apply u
    refine ⟨e,c,l,k,?_⟩
    intro j jl jr; have := v j jl jr; have := z j jl jr; omega
lemma ruin_diff (p : ℝ) (hp : 0 < p ∧ p < 1) {H : ℕ} (_hh : 0 < H) (i : ℕ) :
    ruin p (H+1) i ^ 2 - ruin p H i ^ 2 = excursionMass p H * Mesh.visit p H i := by
  have t := flux_pos hp
  unfold ruin excursionMass Mesh.visit
  dsimp only
  field_simp
  ring
theorem visit_mass (p q : Bias) (b : Bool) (a : ℤ) (hd : d=1 ∨ d= -1) {H i : ℕ}
    (hi : 0 < i) (hu : i ≤ H) :
    HasSum (fun n : ℕ => (law p q).real (mark b d H a (a+n) i))
      (excursionMass (effective p q b d a) H * Mesh.visit (effective p q b d a) H i) := by
  have z : 0 < (i:ℤ) := by omega
  rw [←ruin_diff _ (effective_ok ..) (show 0 < H by omega)]
  refine ((bridge_sum p q b a hd (by omega : 0 < (H:ℤ)+1) z.le (by omega)).sub
    (bridge_sum p q b a hd (by omega : 0 < (H:ℤ)) z.le (by omega))).congr_fun ?_
  intro n
  rw [mark_eq z,measureReal_sdiff (bridge_mono z) (bridge_meas ..)]
#print axioms visit_mass
end Corner

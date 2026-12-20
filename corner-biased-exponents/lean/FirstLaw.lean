import FirstPeak
open Set MeasureTheory
noncomputable section
namespace Corner.Duration
variable {w : Pattern} {b : Bool} {d H a : ℤ} {n m : ℕ}
lemma leg_iff (hh : 0 < H) (k : w ∈ first b d H a n) :
    Exc (walk w d b) a (a+n+m) H ↔ w ∈ fallAt b d (H+1) (a+n) H m := by
  have t := k.1
  have := first_pos hh k
  constructor
  · intro e
    refine ⟨by have := e.2.1; omega,?_⟩
    intro j l u
    have := e.2.2.1 j (by omega) u
    omega
  · intro e
    have u := e.1
    have z : 0 < m := by
      by_contra! g
      rw [show a+n+m=a+n by omega] at u
      omega
    refine ⟨by omega,by omega,?_,a+n,by omega,by omega,t⟩
    intro j l r
    rcases lt_or_ge j (a+n) with s|s
    · have := k.2 j l s; omega
    · have := e.2 j s r; omega
lemma first_fall (hh : 0 < H) (b : Bool) (d a : ℤ) (n : ℕ) :
    first b d H a n ∩ excursionEvent b d H a =
    first b d H a n ∩ fall b d (H+1) (a+n) H := by
  ext w
  refine and_congr_right fun k => ?_
  constructor
  · rintro ⟨c,e⟩
    obtain ⟨l,u,v⟩ := first_of_exc hh e
    obtain rfl := first_unique hh k u
    exact mem_iUnion.mpr ⟨(c-(a+n)).toNat,(leg_iff hh k).mp (by
      rwa [show a+n+↑(c-(a+n)).toNat=c by omega])⟩
  · intro g
    obtain ⟨m,t⟩ := mem_iUnion.mp g
    exact ⟨_,(leg_iff hh k).mpr t⟩
lemma first_factor (p q : Bias) (b : Bool) (a : ℤ) (n : ℕ) (hd : d=1 ∨ d= -1) (hh : 0 < H) :
    (law p q).real (first b d H a n ∩ excursionEvent b d H a) =
    (law p q).real (first b d H a n) * ruin (effective p q b d a) (H+1) H := by
  have dis : Disjoint (pastLines b (a+n)) (futureLines b (a+n)) :=
    Set.disjoint_left.mpr fun _ u v => v.2.not_ge u.2
  rw [first_fall hh,disjoint_factor p q (first_meas ..) (fall_meas ..) (first_dep b d H a n)
    (fall_dep b d (H+1) (a+n) H) dis]
  by_cases g : (a+n-H)%2=a%2
  · rw [fall_mass p q b hd (by omega : 0 < H+1) hh.le (by omega) g]
  have z : first b d H a n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have u := walk_parity hd w b (a+n)
    have := walk_parity hd w b a
    rw [hw.1] at u; omega
  simp [z]
#print axioms first_factor
end Corner.Duration


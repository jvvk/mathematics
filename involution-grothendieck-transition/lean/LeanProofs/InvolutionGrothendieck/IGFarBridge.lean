import LeanProofs.InvolutionGrothendieck.IGFarMirror
import LeanProofs.InvolutionGrothendieck.IGLeftShape
import LeanProofs.InvolutionGrothendieck.IGRightShape
open IGF
namespace IG

def FarChoice (v : Inv) (d j k : ℕ) : Prop :=
  Regular v d j k ∨ (k=j ∧ j=d+2 ∧ ev v d=d)

theorem closed_of_adm {n N j k : ℕ} {v : Inv} (hA : Admissible n N v j k) :
    ClosedMark N N v j k := by
  obtain ⟨a,b,_,c,d,e,f⟩ := hA
  exact ⟨by omega,b,fun _ _ _ => by omega,c,d,by omega,f⟩

theorem far_data {N d j k : ℕ} {v w : Inv} (V : ClosedMark N N v j k) (W : ClosedMark N N w j k)
    (hd : 1 ≤ d) (hn : d < N) (hf : d+1 < j ∨ k < d)
    (hdesc : ev v (d+1) < ev v d) (hne : susL N d v ≠ v) (hth : theta N d v = w) :
    FarData N d j k v w := by
  have hv := V.2.1
  refine ⟨V,W,hd,hn,hf,hdesc,?_,hth,?_⟩
  · intro h
    have := ev_invol hv hd hn.le
    rw [h] at this
    exact hne ((susL_fixed_iff hv hd hn).2 (Or.inr ⟨h,this⟩))
  · intro a ha hb
    rw [← hth,theta_eq_of_ne hne,ev_susL_sv hd hn ha hb]

theorem far_both {n N d j k : ℕ} {y : Inv} (hA : Admissible n N y j k) (hU : UA n y d)
    (hf : d+1 < j ∨ k < d) :
    Admissible n N (theta N d y) j k ∧ FarData N d j k (theta N d y) y ∧
    FarData N (N-d) (N+1-k) (N+1-j) (revI N (theta N d y)) (revI N y) := by
  obtain ⟨V,hdesc,hne,hth⟩ := up_data hA hU
  have hd := hU.1
  have hn := lt_trans hU.2.1 hA.1
  have hj := hA.2.2.2.1
  have hjk := hA.2.2.2.2.1
  have hk := hA.2.2.2.2.2.1.trans hA.1.le
  rw [sv_fix_aux (by omega : j ≠ d) (by omega),sv_fix_aux (by omega : k ≠ d) (by omega)] at V
  have hv := V.2.1
  refine ⟨V,far_data (closed_of_adm V) (closed_of_adm hA) hd hn hf hdesc hne hth,?_⟩
  exact far_data (rev_mark V) (rev_mark hA) (by omega) (by omega) (by omega)
    ((revI_desc hv hd hn).2 hdesc) (fun h => hne ((susL_fix_rev hv hd hn).1 h))
    (by rw [theta_rev hv hd hn,hth])

#print axioms far_both
end IG

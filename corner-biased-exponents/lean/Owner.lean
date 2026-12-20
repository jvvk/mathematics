import ExpectedRemoval
open Finset
noncomputable section
namespace Corner.Mesh
def owns (w : Pattern) (d : ℤ) (h : ℕ) (a : Bounds) (z : Cell)
    (r t : Bounds) (s : Finset Site) : Prop :=
  let A := phaseAt d a
  let i := rises A h z
  eligible a r i ∧ w ∈ boxEvent (signed d A h z) z.1 r t s ∩ containsAt d h a r t i
variable {w : Pattern} {d : ℤ} {a c r t : Bounds} {h : ℕ} {z : Cell} {s : Finset Site}
lemma owns.parent (u : owns w d h a z r t s) (hd : d=1 ∨ d= -1) (g : compatible d a h)
    (hh : 0 < h) : ∃ c, Pair w d a c h := by
  choose c hc using u.2.2.2
  exact ⟨c,hd,g,by omega,fun b => (hc b).2⟩
lemma owns.parity (u : owns w d h a z r t s) (hd : d=1 ∨ d= -1) :
    parityRise a r (rises (phaseAt d a) h z) := by
  intro b
  have l := congrFun u.2.2.1 b
  unfold baseRise at l
  have := walk_parity hd w b (r b)
  have := walk_parity hd w b (a b)
  omega
lemma owns.inner (u : owns w d h a z r t s) (v : valid (phaseAt d a) h z)
    (p : Pair w d a c h) : Inner w d a c h s := by
  refine ⟨_,r,t,_,u.2.1.1,?_,?_,u.2.1.2⟩
  · intro b
    obtain ⟨k,hk,l⟩ := u.2.2.2 b
    rw [←l.finish (p.2.2.2 b)]
    exact ⟨(u.1 b).2,hk⟩
  · unfold Child
    rw [u.2.2.1]
    exact allowed v (fun b => by have k := (u.1 b).1; unfold rises at k; exact_mod_cast k) d
lemma has_owner (p : Pair w d a c h) (l : Inner w d a c h s) :
    ∃ z, valid (phaseAt d a) h z ∧ ∃ r t, owns w d h a z r t s := by
  obtain ⟨e,r,t,m,k,u,j,v⟩ := l
  have := k.2.2.1
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m=n := ⟨m.toNat,by omega⟩
  have b : parityRise a r (baseRise w d a r) := by
    intro o
    have := walk_parity p.1 w o (r o)
    have := walk_parity p.1 w o (a o)
    unfold baseRise; omega
  obtain ⟨z,hz,hm,he,hi⟩ := child_index p.1 (m:=n) j b
  refine ⟨z,hz,r,t,?_⟩
  simp only [owns,hm,he,hi,Set.mem_inter_iff]
  refine ⟨?_,⟨k,v⟩,rfl,fun o => ⟨c o,(u o).2,p.2.2.2 o⟩⟩
  intro o
  have y := (k.2.2.2 o).1
  exact ⟨sub_pos.mpr ((p.2.2.2 o).2.2.1 _ (u o).1 (by have := (u o).2; omega)).1,(u o).1⟩
lemma owns.unique {y : Cell} {r' t' : Bounds} (u : owns w d h a z r t s)
    (v : owns w d h a y r' t' s) (hd : d=1 ∨ d= -1)
    (vz : valid (phaseAt d a) h z) (vy : valid (phaseAt d a) h y) :
    z=y ∧ r=r' ∧ t=t' := by
  obtain ⟨_,f,hf,kf⟩ := u.2.1.2
  obtain ⟨_,g,hg,kg⟩ := v.2.1.2
  have eq := frame_unique f g
  obtain rfl := hf.symm.trans (eq.1.trans hg)
  obtain rfl := kf.symm.trans (eq.2.trans kg)
  obtain ⟨e,l⟩ := u.2.1.1.unique v.2.1.1
  have p := cell_phase hd vz (u.parity hd)
  rw [e,cell_phase hd vy (v.parity hd)] at p
  exact ⟨cell_inj vz vy (by omega) p.symm (u.2.2.1.symm.trans v.2.2.1),rfl,rfl⟩
#print axioms has_owner
#print axioms owns.unique
end Corner.Mesh


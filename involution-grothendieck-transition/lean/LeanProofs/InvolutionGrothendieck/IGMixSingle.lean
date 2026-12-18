import LeanProofs.InvolutionGrothendieck.IGMixFree
namespace IG
open IGF

theorem mix_d {N d j : ℕ} {v w : Inv} (M : MixData N d j v w) : FreeRise v j d := by
  have hj := M.hj
  have h := M.D.desc
  have hfix := M.D.V.2.2.2.2.2.2
  have hf := M.fix
  refine ⟨M.D.hd,by omega,by omega,?_⟩
  intro s a b
  have : s = d+1 := by omega
  rw [this]
  omega

theorem mix_w {N d j : ℕ} {v w : Inv} (M : MixData N d j v w) {i : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    FreeRise w j (sv d i) ↔ i=d := by
  have hd := M.D.hd
  have hn := M.D.hn
  have hj := M.hj
  have he := M.D.rel d hd hn.le
  rw [M.fix] at he
  simp only [sv,ite_true] at he
  have hfix := M.D.W.2.2.2.2.2.2
  constructor
  · rintro ⟨a,b,c,h⟩
    have hne : ev w (sv d i) = d+1 → sv d i = d+1 := by
      intro e
      have := ev_invol M.D.W.2.1 a (by omega)
      rw [e,he] at this
      exact this.symm
    have : sv d i = d+1 := by
      by_contra hn'
      exact h (d+1) (by omega) (by omega) ⟨by omega,by omega⟩
    unfold sv at this
    split_ifs at this <;> omega
  · intro h
    rw [h,show sv d d = d+1 by simp [sv]]
    exact ⟨by omega,by omega,by omega,fun _ a b => by omega⟩

theorem mix_witness {N d j : ℕ} {v w : Inv} (M : MixData N d j v w) :
    Witness N d (ev v d) v [tau v d j] := by
  have hd := M.D.hd
  have hn := M.D.hn
  have hf := M.fix
  have h := mix_d M
  intro g hg p _ hp
  rw [List.mem_singleton] at hg
  subst g
  by_contra he
  have := (all_support M.D.V.2.1 le_rfl M.D.V.2.2.2.2.2.1 M.D.V.2.2.2.2.2.2 h p (ev v d-1) (by omega)).mp he
  omega

theorem mix_single {N d j : ℕ} {v w : Inv} (M : MixData N d j v w) (hF : FreeLaw N) :
    StepTD N d (Kset N v [tau v d j]).toFinset (KmFin N w j) := by
  apply far_transfer M.D hF (mix_witness M)
  intro g
  rw [List.mem_singleton]
  constructor
  · rintro rfl
    have hd := M.D.hd
    have hj : d < j := by have := M.hj; omega
    exact ⟨d,hd,hj,(mix_w M hd hj).2 rfl,rfl⟩
  · rintro ⟨i,a,b,c,rfl⟩
    rw [(mix_w M a b).1 c]

#print axioms mix_single
end IG

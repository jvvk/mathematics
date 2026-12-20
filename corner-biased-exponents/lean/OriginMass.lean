import LowerScale
import DiameterLaw
import Credits
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {w : Pattern} {s : Finset Site} {n h : ℕ}
lemma origin_record (l : Loop w s origin) (f : Frame s) :
    w ∈ cells none (diam f.lo f.hi) univ := by
  have t := l.pair f
  have v := t.2.2.1
  refine cell_mem.mpr ⟨(height w s origin f).toNat,mem_univ _,direction w s origin,f.lo,f.hi,?_,⟨?_,s,⟨⟨origin,l⟩,f,rfl,rfl⟩,?_⟩,rfl⟩
  · rw [Int.toNat_of_nonneg v.le]; exact t
  · simp [tag]
  · intro x e
    have : origin=x := Option.some.inj e
    subst x
    exact (l.mem _).mpr ⟨0,rfl⟩
lemma origin_info (e : w ∈ record none n h) :
    w ∈ atHeight origin h ∧ w ∈ exactDiam origin n ∧ ∀ k<n, w ∈ long origin k := by
  obtain ⟨d,a,c,t,⟨_,s,⟨⟨x,l⟩,f,rfl,rfl⟩,b⟩,rfl⟩ := e
  have g := l.change_base (b origin rfl)
  exact ⟨(g.atHeight_iff f h).mpr ((g.pair f).unique t).2,(g.exact_iff f _).mpr rfl,
    fun k v => (g.long_iff f k).mpr v⟩
lemma origin_eq (p q : Bias) : mass p q none = occupied p q := by
  funext n
  have eq : cells none n univ = exactDiam origin n := by
    ext w
    constructor
    · intro b
      obtain ⟨i,_,t⟩ := cell_mem.mp b
      exact (origin_info t).2.1
    · intro b
      have l := loop_of_finite ((finite_iff w origin).mpr ⟨n,b.2⟩)
      obtain ⟨f⟩ := l.frame
      rw [←(l.exact_iff f n).mp b]
      exact origin_record l f
  rw [mass,eq]; rfl
lemma origin_tail (p q : Bias) (k : ℕ) :
    (law p q).real (beyond none k univ) = tailProb p q k := by
  have hf : ∀ᵐ w ∂law p q, w ∈ allFinite :=
    ae_iff.mpr ((prob_compl_eq_zero_iff allFinite_meas).mpr (finite_loops p q))
  apply measureReal_congr
  filter_upwards [hf] with w g
  apply propext
  constructor
  · rintro ⟨n,u,b⟩
    obtain ⟨i,_,t⟩ := cell_mem.mp b
    exact (origin_info t).2.2 k u
  · intro b
    have l := loop_of_finite (g origin)
    obtain ⟨f⟩ := l.frame
    exact ⟨_,(l.long_iff f k).mp b,origin_record l f⟩
end Corner.Duration

import LeanProofs.CubeTiling.Order4
import LeanProofs.CubeTiling.OutsideFinal

/-!
# A tree with few flagged clusters is orderly (Proposition 11.1, deterministic part)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

variable {V W I : Type} [Fintype V] [Fintype W] [Fintype I]

/-- The numerical conditions on the tree and the pairing. -/
structure Typical (N : ℕ) (p : V → Option V) (o : V) (opp : V → V) (ax : V → I) (S : Finset V)
    (Fl : V → Prop) (K m nc B1 B2 B3 : ℕ) (θ β : ℝ) : Prop where
  size : ∀ v, v ∉ S → #(desc p v) ≤ K
  copies : #(univ.filter fun v => v ∉ S ∧ Le p (opp v) v ∧ ax v ∉ S.image ax) ≤ nc
  copies_le : (nc : ℝ) ≤ log N
  mlog : (6 * m : ℝ) ≤ log N
  room : ∀ g ≤ 6 * m, 12 * (48 * m ^ 2 : ℝ) + 6 * g *
    (∑ v ∈ S.filter (fun v => g ≤ rank p Fl ax S v), #(cl p Fl v) : ℕ) +
      2 * (N : ℝ) ^ (15 / 16 : ℝ) ≤ θ ^ g * N
  small : ((∑ v ∈ S, #(cl p Fl v) : ℕ) : ℝ) ≤ θ * N
  b1 : ∑ a ∈ S, chi p a * below p ax a ≤ B1
  b2 : ∑ a ∈ S.filter (fun a => a = o ∨ Le p (opp a) a), chi p a ≤ B2
  b3 : #(cross p opp S) ≤ B3
  total : ((6 * K * N * (6 * K ^ 2) + 2 * K ^ 5 * B1 + (K ^ 3 * B2 + B3) * (6 * K * N) : ℕ) : ℝ) ≤
    β * N ^ 2

theorem Axes.orderly {p : V → Option V} {o : V} {opp : V → V} {ax : V → I} {e : W → V}
    {c : W → I → ℤ} (X : Axes p o opp ax e c) {S : Finset V} {Fl : V → Prop} {m : ℕ}
    (Y : Skel p opp S o Fl m) {sg : V → ℤ} (Z : Signs p opp ax e c sg) (hopp : IsPairing opp)
    (hcoef : ∀ w i, |c w i| ≤ 6) (hinj : Function.Injective c) (hroot : ∀ w, c w (ax o) = 1)
    (hcan : ∀ a v u, a ≠ o → ¬ Le p (opp a) a → Le p a (e v) → c v (ax a) + c u (ax a) = 0 →
      Le p (opp a) (e u))
    {N K nc B1 B2 B3 : ℕ} {θ β : ℝ} (hW : Fintype.card W ≤ N)
    (T : Typical N p o opp ax S Fl K m nc B1 B2 B3 θ β) :
    ∃ (s : W × W → ℤ) (CG : Finset (W × W)) (E Cp : List I) (b : ℕ → Finset I),
      Orderly N c s CG E Cp b (6 * K + 1) (6 * K) (48 * K ^ 2) θ β := by
  obtain ⟨E, e1, e2, e3, e4⟩ := X.early_list Y
  obtain ⟨Cp, b, CG, s, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := X.batches Z Y.up T.size T.copies
  have hup : ∀ j, upTo E Cp b j = S.image ax ∪ Cp.toFinset ∪ (range j).biUnion b := fun j => by
    rw [upTo, e2]
  have hCG : #CG ≤ 6 * K * N := f9.trans (Nat.mul_le_mul_left _ hW)
  refine ⟨s, CG, E, Cp, b, ?_⟩
  constructor
  · exact hcoef
  · exact f8
  · exact_mod_cast hCG
  · exact hinj
  · intro w h
    have := hroot w; rw [h] at this; simp at this
  · refine List.nodup_append.2 ⟨e1, f1, fun i hi j hj hij => ?_⟩
    subst hij
    exact Finset.disjoint_left.1 f2 (e2 ▸ List.mem_toFinset.2 hi) (List.mem_toFinset.2 hj)
  · intro l1 i l2 h
    obtain ⟨g1, g2, g3⟩ := e4 l1 i l2 h
    have g1' : (#(grp c l1.toFinset i) : ℝ) ≤ 6 * m := by exact_mod_cast g1
    have g2' : (#(prs c l1.toFinset i) : ℝ) ≤ 48 * m ^ 2 := by exact_mod_cast g2
    refine ⟨g1'.trans T.mlog, le_trans ?_ (T.room _ g1)⟩
    gcongr
  · exact le_trans (by exact_mod_cast e3) T.small
  · rw [e2]; exact f3
  · rw [e2]
    have g1 : (#(placed c (S.image ax ∪ Cp.toFinset)) : ℝ) ≤ #(placed c (S.image ax)) + 6 * K * nc := by
      exact_mod_cast f4
    have g2 : (6 * K * nc : ℝ) ≤ 6 * K * log N := by gcongr; exact T.copies_le
    push_cast; linarith
  · intro j hj; rw [hup]; exact f5 j hj
  · intro j hj A' h1 _ i _ h2
    rw [hup] at h1; exact f6 j hj A' h1 i h2
  · rw [hup]; exact f7
  · refine le_trans (Nat.cast_le.2 ((X.few_eq hopp Y.oS T.size Y.up f10 hinj hroot hcan T.b1 T.b2 T.b3).trans
      ?_)) T.total
    gcongr

end CubeTiling

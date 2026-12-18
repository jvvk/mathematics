import Mathlib
import LeanProofs.InvolutionGrothendieck.IGOp
import LeanProofs.InvolutionGrothendieck.IGThetaPerm

/-!
# The ascent identity

The paper cites two properties of involution Grothendieck polynomials (Marberg and Wen, Thms 3.3 and 3.6): the
dominant product and `𝔇_d Ĝ_v = Ĝ_{θ(v)}` at a descent `d` of `v` (`IsInvGroth`). Section 3 of the paper derives
the third property used in the proof: at an ascent, `𝔇_d Ĝ_v = -β Ĝ_v`. Indeed `θ(v)` descends at `d` and
`θ(θ(v)) = v`, so `Ĝ_v = 𝔇_d Ĝ_{θ(v)}`, and the image of `𝔇_d` is symmetric in `x_d, x_{d+1}`, which is
`𝔇_d^2 = -β 𝔇_d`.
-/

open IGF

set_option maxHeartbeats 5000000

namespace IG

variable {S : Type*} [CommRing S] [IsDomain S]

theorem theta_flip_fwd {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N) :
    (ev y d < ev y (d + 1) → ev (theta N d y) (d + 1) < ev (theta N d y) d) ∧
    (ev y (d + 1) < ev y d → ev (theta N d y) d < ev (theta N d y) (d + 1)) := by
  have s1 : sv d d = d + 1 := by simp [sv]
  have s2 : sv d (d + 1) = d := by simp [sv]
  by_cases h : susL N d y = y
  · have hz : theta N d y = suL d y := by unfold theta; rw [if_pos h]
    rw [hz, ev_suL hd1, ev_suL hd1]
    rcases (susL_fixed_iff hy hd1 hd2).1 h with ⟨p, q⟩ | ⟨p, q⟩
    · constructor
      · intro _
        rw [p, q, s1, s2]; omega
      · intro hh
        rw [p, q] at hh; omega
    · constructor
      · intro hh
        rw [p, q] at hh; omega
      · intro _
        rw [p, q, s1, s2]; omega
  · have hz : theta N d y = susL N d y := by unfold theta; rw [if_neg h]
    rw [hz, ev_susL (by omega) (by omega), ev_susL (by omega) (by omega), s1, s2]
    constructor
    · intro hasc
      refine sv_lt hasc ?_
      intro hh
      exact h ((susL_fixed_iff hy hd1 hd2).2 (Or.inl hh))
    · intro hdesc
      refine sv_lt hdesc ?_
      intro hh
      exact h ((susL_fixed_iff hy hd1 hd2).2 (Or.inr ⟨hh.2, hh.1⟩))

lemma swapP_sub (d : ℕ) (f g : P S) : swapP d (f - g) = swapP d f - swapP d g := by
  simp [swapP]

lemma swapP_neg (d : ℕ) (f : P S) : swapP d (-f) = -swapP d f := by
  simp [swapP]

lemma swapP_one (d : ℕ) : swapP d (1 : P S) = 1 := by
  simp [swapP]

/-- `swapP d` is an involution. -/
lemma swapP_swapP (d : ℕ) (f : P S) : swapP d (swapP d f) = f := by
  unfold swapP
  rw [MvPolynomial.rename_rename]
  have : (⇑(Equiv.swap d (d + 1)) ∘ ⇑(Equiv.swap d (d + 1))) = id := by
    funext i; simp
  rw [this, MvPolynomial.rename_id_apply]

/-- The image of `𝔇_d` is symmetric in `x_d` and `x_{d+1}`. -/
lemma isD_symm {β : S} {d : ℕ} {f g : P S} (h : IsD β d f g) : swapP d g = g := by
  have hs := congrArg (swapP d) h
  unfold IsD at h hs
  simp only [swapP_add, swapP_mul, swapP_C, swapP_X, swapP_sub, swapP_neg, swapP_one, swapP_swapP,
    Equiv.swap_apply_left, Equiv.swap_apply_right] at hs
  have h3 : (MvPolynomial.X d - MvPolynomial.X (d + 1) : P S) * (g - swapP d g) = 0 := by
    linear_combination h + hs
  have hne : (MvPolynomial.X d - MvPolynomial.X (d + 1) : P S) ≠ 0 :=
    sub_ne_zero.2 (X_ne_X_succ d)
  exact (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hne)).symm

/-- **The ascent identity** (the paper, Section 3): at an ascent `d` of `v`, `𝔇_d Ĝ_v = -β Ĝ_v`. -/
theorem IsInvGroth.asc {β : S} {N : ℕ} {G : Inv → P S} (hg : IsInvGroth β N G) (d : ℕ) (h1 : 1 ≤ d)
    (h2 : d < N) (v : Inv) (hv : v ∈ allInvs N) (hasc : ev v d < ev v (d + 1)) :
    IsD β d (G v) (-(MvPolynomial.C β) * G v) := by
  have hu := theta_mem hv h1 h2
  have hdesc := (theta_flip_fwd hv h1 h2).1 hasc
  have h := hg.desc d h1 h2 (theta N d v) hu hdesc
  rw [theta_invol hv h1 h2] at h
  have hs := isD_symm h
  unfold IsD
  rw [hs]
  ring

end IG

#print axioms IG.IsInvGroth.asc

import LeanProofs.Saari.AllButOne
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The corollary: which motions occur

The motions of the main theorem are exactly the uniformly rotating collinear central
configurations. Both directions are proved, as one equivalence about a curve `q`.
-/

open Finset

namespace Saari

variable {B : Type*} [Fintype B] [DecidableEq B] {m : B → ℝ} {s : Set ℝ} {q v a : ℝ → B → ℂ}

/-- A collinear central configuration with multiplier `ω ^ 2`: distinct places `x i` on a line at
which every body is attracted towards the origin in proportion to its place. -/
structure CollinearCentral (m : B → ℝ) (ω : ℝ) (x : B → ℝ) : Prop where
  injective : Function.Injective x
  balance : ∀ i, -(ω ^ 2 * x i) = ∑ j ∈ univ.erase i, m j * (x j - x i) / |x j - x i| ^ 3

/-- The motion that turns the places `x` with angular speed `ω`, starting in the direction `u`. -/
noncomputable def turning (ω : ℝ) (u : ℂ) (x : B → ℝ) (t : ℝ) (i : B) : ℂ :=
  Complex.exp ((ω : ℂ) * Complex.I * (t : ℂ)) * u * (x i : ℂ)

/-- The assumptions of the main theorem, for a curve of positions. -/
def Admissible (m : B → ℝ) (s : Set ℝ) (q : ℝ → B → ℂ) : Prop :=
  (∃ v a, Solution m s q v a) ∧
  (∀ t ∈ s, ∀ r ∈ s, inertia m (q t) = inertia m (q r)) ∧
  (∃ o, ∀ t ∈ s, Collinear ℝ (q t '' {i | i ≠ o})) ∧
  (∃ t ∈ s, Collinear ℝ (Set.range (q t)))

lemma norm_turn (ω t : ℝ) : ‖Complex.exp ((ω : ℂ) * Complex.I * (t : ℂ))‖ = 1 := by
  rw [show (ω : ℂ) * Complex.I * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [Fintype B] [DecidableEq B] in
lemma hasDerivAt_turning (ω : ℝ) (u : ℂ) (x : B → ℝ) (t : ℝ) (i : B) :
    HasDerivAt (fun r ↦ turning ω u x r i) ((ω : ℂ) * Complex.I * turning ω u x t i) t := by
  have h1 : HasDerivAt (fun r : ℝ ↦ (ω : ℂ) * Complex.I * (r : ℂ)) ((ω : ℂ) * Complex.I * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul _
  refine ((h1.cexp.mul_const u).mul_const (x i : ℂ)).congr_deriv ?_
  simp only [turning]; ring

/-- The force on a rotated copy of a real list. -/
lemma sum_force_rotated (m : B → ℝ) {c : ℂ} (hc : ‖c‖ = 1) (x : B → ℝ) (i : B) :
    ∑ j ∈ univ.erase i, (m j : ℂ) * (c * (x j : ℂ) - c * (x i : ℂ))
        / (↑‖c * (x j : ℂ) - c * (x i : ℂ)‖ : ℂ) ^ 3
      = c * ((∑ j ∈ univ.erase i, m j * (x j - x i) / |x j - x i| ^ 3 : ℝ) : ℂ) := by
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sub, norm_mul, hc, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  ring

/-- The attractions cancel in pairs, so a central configuration has its centre of mass at zero. -/
lemma CollinearCentral.centred {ω : ℝ} {x : B → ℝ} (h : CollinearCentral m ω x) (hω : ω ≠ 0) :
    ∑ i, m i * x i = 0 := by
  have e : ∑ i, m i * -(ω ^ 2 * x i) = 0 := by
    have h1 : ∀ i, m i * -(ω ^ 2 * x i)
        = ∑ j, m i * (m j * (x j - x i) / |x j - x i| ^ 3) := fun i ↦ by
      rw [h.balance i, sum_erase _ (by simp), mul_sum]
    have h2 : ∑ i, ∑ j, m i * (m j * (x j - x i) / |x j - x i| ^ 3)
        = -∑ i, ∑ j, m i * (m j * (x j - x i) / |x j - x i| ^ 3) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [abs_sub_comm (x i) (x j)]; ring
    simp only [h1]; linarith
  have e2 : -(ω ^ 2) * ∑ i, m i * x i = 0 := by
    rw [← e, mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
  exact (mul_eq_zero.1 e2).resolve_left (neg_ne_zero.2 (pow_ne_zero 2 hω))

/-- A uniformly turning collinear central configuration solves Newton's equations. -/
lemma CollinearCentral.solution {ω : ℝ} {x : B → ℝ} (h : CollinearCentral m ω x) (hω : ω ≠ 0)
    (hm : ∀ i, 0 < m i) (hs : IsOpen s) (hc : Convex ℝ s) {u : ℂ} (hu : ‖u‖ = 1) :
    Solution m s (turning ω u x) (fun t i ↦ (ω : ℂ) * Complex.I * turning ω u x t i)
      (fun t i ↦ -((ω : ℂ) ^ 2 * turning ω u x t i)) where
  positive := hm
  domain := hs
  interval := hc
  position t _ i := hasDerivAt_turning ω u x t i
  velocity t _ i := by
    refine ((hasDerivAt_turning ω u x t i).const_mul ((ω : ℂ) * Complex.I)).congr_deriv ?_
    linear_combination ((ω : ℂ) ^ 2 * turning ω u x t i) * Complex.I_mul_I
  centered t _ := by
    have h0 : ((∑ i, m i * x i : ℝ) : ℂ) = 0 := by rw [h.centred hω]; simp
    push_cast at h0
    calc ∑ i, (m i : ℂ) * turning ω u x t i
        = Complex.exp ((ω : ℂ) * Complex.I * (t : ℂ)) * u * ∑ i, (m i : ℂ) * (x i : ℂ) := by
          rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by simp only [turning]; ring
      _ = 0 := by rw [h0, mul_zero]
  regular t _ i j e := by
    have h0 : Complex.exp ((ω : ℂ) * Complex.I * (t : ℂ)) * u ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (norm_ne_zero_iff.1 (by rw [hu]; simp))
    exact h.injective (by exact_mod_cast mul_left_cancel₀ h0 e)
  equation t _ i := by
    have hn : ‖Complex.exp ((ω : ℂ) * Complex.I * (t : ℂ)) * u‖ = 1 := by
      rw [norm_mul, norm_turn, hu, one_mul]
    simp only [turning]
    rw [sum_force_rotated m hn x i, ← h.balance i]
    push_cast; ring

omit [Fintype B] [DecidableEq B] in
lemma collinear_turning (ω : ℝ) (u : ℂ) (x : B → ℝ) (t : ℝ) :
    Collinear ℝ (Set.range (turning ω u x t)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, Complex.exp ((ω : ℂ) * Complex.I * (t : ℂ)) * u, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨x i, by simp [turning, mul_comm]⟩

/-- Every uniformly turning collinear central configuration satisfies the assumptions. -/
theorem CollinearCentral.admissible [Nonempty B] {ω : ℝ} {x : B → ℝ} (h : CollinearCentral m ω x)
    (hω : ω ≠ 0) (hm : ∀ i, 0 < m i) (hs : IsOpen s) (hc : Convex ℝ s) (hne : s.Nonempty) {u : ℂ}
    (hu : ‖u‖ = 1) : Admissible m s (turning ω u x) := by
  obtain ⟨t₀, ht₀⟩ := hne
  refine ⟨⟨_, _, h.solution hω hm hs hc hu⟩, fun t _ r _ ↦ ?_,
    ⟨Classical.arbitrary B, fun t _ ↦ (collinear_turning ω u x t).subset
      (Set.image_subset_range _ _)⟩, ⟨t₀, ht₀, collinear_turning ω u x t₀⟩⟩
  simp only [inertia, turning, norm_mul, norm_turn]

omit [DecidableEq B] in
/-- A centred collinear list of complex numbers is a real list times a unit vector. -/
lemma exists_places {p : B → ℂ} (hm : ∀ i, 0 < m i) (hc : ∑ i, (m i : ℂ) * p i = 0)
    (hinj : Function.Injective p) (hcol : Collinear ℝ (Set.range p)) [Nontrivial B] :
    ∃ (u : ℂ) (x : B → ℝ), ‖u‖ = 1 ∧ ∀ i, p i = u * (x i : ℂ) := by
  obtain ⟨k, l, hkl⟩ := exists_pair_ne B
  obtain ⟨p₀, d, hd⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).1 hcol
  choose r hr using fun i ↦ hd (p i) ⟨i, rfl⟩
  simp only [vadd_eq_add, Complex.real_smul] at hr
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hkl (hinj (by rw [hr k, hr l]; simp))
  have hn : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hd0
  have hM : 0 < ∑ i, m i := sum_pos (fun i _ ↦ hm i) ⟨k, mem_univ k⟩
  have hM' : ((∑ i, m i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set g := (∑ i, m i * r i) / ∑ i, m i with hg
  have hp₀ : p₀ = -((g : ℂ) * d) := by
    have h1 : ((∑ i, m i * r i : ℝ) : ℂ) * d + ((∑ i, m i : ℝ) : ℂ) * p₀ = 0 := by
      rw [← hc]; push_cast
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by rw [hr i]; ring
    refine mul_left_cancel₀ hM' ?_
    rw [hg, Complex.ofReal_div]
    field_simp
    linear_combination h1
  refine ⟨d / ‖d‖, fun i ↦ ‖d‖ * (r i - g), ?_, fun i ↦ ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hd0)]
  · rw [hr i, hp₀]; push_cast; field_simp; ring

/-- The motions of the main theorem are exactly the uniformly rotating collinear central
configurations. -/
theorem admissible_iff (hcard : 5 ≤ Fintype.card B) (hm : ∀ i, 0 < m i) (hs : IsOpen s)
    (hc : Convex ℝ s) (hne : s.Nonempty) :
    Admissible m s q ↔ ∃ (ω : ℝ) (u : ℂ) (x : B → ℝ), ω ≠ 0 ∧ ‖u‖ = 1 ∧ CollinearCentral m ω x ∧
      ∀ t ∈ s, ∀ i, q t i = turning ω u x t i := by
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  constructor
  · rintro ⟨⟨v, a, h⟩, hI, ⟨o, hline⟩, hcross⟩
    obtain ⟨ω, hω⟩ := allButOneOnALine o hcard h hI hline hcross
    obtain ⟨r, hr, hcol⟩ := hcross
    obtain ⟨u₀, x, hu₀, hx⟩ := exists_places hm (h.centered r hr) (h.regular r hr) hcol
    set u : ℂ := Complex.exp ((ω : ℂ) * Complex.I * ((-r : ℝ) : ℂ)) * u₀ with hu
    have hu1 : ‖u‖ = 1 := by rw [hu, norm_mul, norm_turn, hu₀, one_mul]
    have hq : ∀ t ∈ s, ∀ i, q t i = turning ω u x t i := fun t ht i ↦ by
      have e : (ω : ℂ) * Complex.I * ((t : ℂ) - (r : ℂ))
          = (ω : ℂ) * Complex.I * (t : ℂ) + (ω : ℂ) * Complex.I * ((-r : ℝ) : ℂ) := by
        push_cast; ring
      rw [hω t ht r hr i, hx i, turning, hu, e, Complex.exp_add]; ring
    -- the acceleration at time `r`, computed twice
    have hv : ∀ t ∈ s, ∀ i, v t i = (ω : ℂ) * Complex.I * turning ω u x t i := fun t ht i ↦
      (h.position t ht i).unique ((hasDerivAt_turning ω u x t i).congr_of_eventuallyEq (by
        filter_upwards [hs.mem_nhds ht] with z hz using hq z hz i))
    have ha : ∀ i, a r i = (ω : ℂ) * Complex.I * ((ω : ℂ) * Complex.I * turning ω u x r i) :=
      fun i ↦ (h.velocity r hr i).unique
        (((hasDerivAt_turning ω u x r i).const_mul _).congr_of_eventuallyEq (by
          filter_upwards [hs.mem_nhds hr] with z hz using hv z hz i))
    have hn : ‖Complex.exp ((ω : ℂ) * Complex.I * (r : ℂ)) * u‖ = 1 := by
      rw [norm_mul, norm_turn, hu1, one_mul]
    have h0 : Complex.exp ((ω : ℂ) * Complex.I * (r : ℂ)) * u ≠ 0 :=
      norm_ne_zero_iff.1 (by rw [hn]; simp)
    have hxinj : Function.Injective x := fun i j e ↦
      h.regular r hr (by rw [hx i, hx j, e])
    have hbal : CollinearCentral m ω x := ⟨hxinj, fun i ↦ by
      have h1 := h.equation r hr i
      simp only [hq r hr, ha i] at h1
      simp only [turning] at h1
      rw [sum_force_rotated m hn x i] at h1
      have h2 := mul_left_cancel₀ h0 (h1.symm.trans (show _ =
        Complex.exp ((ω : ℂ) * Complex.I * (r : ℂ)) * u * ((-(ω ^ 2 * x i) : ℝ) : ℂ) by
          push_cast
          linear_combination (Complex.exp ((ω : ℂ) * Complex.I * (r : ℂ)) * u * (ω : ℂ) ^ 2
            * (x i : ℂ)) * Complex.I_mul_I))
      exact_mod_cast h2.symm⟩
    refine ⟨ω, u, x, ?_, hu1, hbal, hq⟩
    -- without rotation the body furthest to the right would feel no force
    rintro rfl
    obtain ⟨i, hi⟩ := Finite.exists_max x
    have h1 := hbal.balance i
    obtain ⟨j, hj⟩ := exists_ne i
    have h2 : ∑ j ∈ univ.erase i, m j * (x j - x i) / |x j - x i| ^ 3 < 0 := by
      refine sum_neg (fun j hj ↦ ?_) ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩⟩
      have h3 : x j - x i < 0 :=
        sub_neg.2 (lt_of_le_of_ne (hi j) fun e ↦ (mem_erase.1 hj).1 (hxinj e))
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hm j) h3)
        (pow_pos (abs_pos.2 h3.ne) 3)
    rw [← h1] at h2; simp at h2
  · rintro ⟨ω, u, x, hω, hu, hx, hq⟩
    obtain ⟨⟨v, a, h⟩, hI, ⟨o, ho⟩, ⟨r, hr, hcol⟩⟩ := hx.admissible hω hm hs hc hne hu
    have hq' : ∀ t ∈ s, q t = turning ω u x t := fun t ht ↦ funext (hq t ht)
    refine ⟨⟨v, a, ⟨hm, hs, hc, fun t ht i ↦ ?_, h.velocity, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩⟩, fun t ht r hr ↦ ?_, ⟨o, fun t ht ↦ ?_⟩, ⟨r, hr, ?_⟩⟩
    · exact (h.position t ht i).congr_of_eventuallyEq (by
        filter_upwards [hs.mem_nhds ht] with z hz using hq z hz i)
    · rw [hq' t ht]; exact h.centered t ht
    · rw [hq' t ht]; exact h.regular t ht
    · rw [hq' t ht]; exact h.equation t ht
    · rw [hq' t ht, hq' r hr]; exact hI t ht r hr
    · rw [hq' t ht]; exact ho t ht
    · rw [hq' r hr]; exact hcol

/-- In the situation of the main theorem all distances are constant and all bodies, including the
exceptional one, are on one line at every time. -/
theorem Admissible.rigid (hcard : 5 ≤ Fintype.card B) (h : Admissible m s q) :
    (∀ t ∈ s, ∀ r ∈ s, ∀ i j, ‖q t i - q t j‖ = ‖q r i - q r j‖) ∧
      ∀ t ∈ s, Collinear ℝ (Set.range (q t)) := by
  obtain ⟨⟨v, a, hS⟩, -, -, ⟨r₀, hr₀, -⟩⟩ := id h
  obtain ⟨ω, u, x, -, hu, -, hq⟩ :=
    (admissible_iff hcard hS.positive hS.domain hS.interval ⟨r₀, hr₀⟩).1 h
  have hd : ∀ t ∈ s, ∀ i j, ‖q t i - q t j‖ = ‖(x i : ℂ) - x j‖ := fun t ht i j ↦ by
    rw [hq t ht i, hq t ht j]
    simp only [turning]
    rw [← mul_sub, norm_mul, norm_mul, norm_turn, hu, one_mul, one_mul]
  refine ⟨fun t ht r hr i j ↦ by rw [hd t ht, hd r hr], fun t ht ↦ ?_⟩
  rw [show q t = turning ω u x t from funext (hq t ht)]
  exact collinear_turning ω u x t

/-- The case in which all bodies are on a line at every time (Diacu, Perez-Chavela and Santoprete
for every number of bodies and more general potentials). -/
theorem allOnALine (hcard : 5 ≤ Fintype.card B) (hne : s.Nonempty) (h : Solution m s q v a)
    (hI : ∀ t ∈ s, ∀ r ∈ s, inertia m (q t) = inertia m (q r))
    (hline : ∀ t ∈ s, Collinear ℝ (Set.range (q t))) :
    ∃ ω : ℝ, ∀ t ∈ s, ∀ r ∈ s, ∀ i,
      q t i = Complex.exp ((ω : ℂ) * Complex.I * ((t : ℂ) - (r : ℂ))) * q r i := by
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨o⟩ : Nonempty B := Fintype.card_pos_iff.1 (by omega)
  exact allButOneOnALine o hcard h hI
    (fun t ht ↦ (hline t ht).subset (Set.image_subset_range _ _)) ⟨t₀, ht₀, hline t₀ ht₀⟩

end Saari

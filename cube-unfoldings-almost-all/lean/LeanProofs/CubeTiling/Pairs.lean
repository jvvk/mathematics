import LeanProofs.CubeTiling.Clusters
import LeanProofs.CubeTiling.Order4
import LeanProofs.CubeTiling.Inst

/-!
# Copies, crossings and triple copies are rare (Section 11.4)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset RandomTree.Colour
open scoped Classical

variable {V : Type} [Fintype V] {opp : V → V} {p : V → Option V} {o : V} {S : Finset V}

theorem mprob_exists (hopp : IsPairing opp) {J : Type} (s : Finset J) (A : J → (V → V) → Prop)
    {B : (V → V) → Prop} (h : ∀ μ, IsPairing μ → B μ → ∃ j ∈ s, A j μ) :
    mprob opp B ≤ ∑ j ∈ s, mprob opp (A j) := by
  unfold mprob prob mean
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ ((unif _).pos σ)
  dsimp only
  split_ifs with hB
  · obtain ⟨j, hj, hA⟩ := h _ (cj_pairing hopp σ) hB
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => by split_ifs <;> norm_num) hj)
    rw [if_pos hA]
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

/-- The mean of a count is at most a sum of probabilities. -/
theorem mean_count (hopp : IsPairing opp) {X : Type} (s : Finset X) (f : (V → V) → ℕ)
    (A : X → (V → V) → Prop)
    (h : ∀ μ, IsPairing μ → ∃ t ⊆ s, (∀ x ∈ t, A x μ) ∧ f μ ≤ #t) :
    mean (unif (Equiv.Perm V)) (fun σ => (f (cj opp σ) : ℝ)) ≤ ∑ x ∈ s, mprob opp (A x) := by
  rw [← mean_card]
  refine mean_mono' _ fun σ => ?_
  obtain ⟨t, h1, h2, h3⟩ := h _ (cj_pairing hopp σ)
  exact_mod_cast h3.trans (Finset.card_le_card fun x hx => mem_filter.2 ⟨h1 hx, h2 x hx⟩)

/-- Vertices above `v` whose subtrees have at most `K` vertices. -/
theorem chain_le (H : RT p o) {K : ℕ} (P : V → Prop) (v : V) (h : ∀ z, P z → #(desc p z) ≤ K) :
    #(univ.filter fun z => Le p z v ∧ P z) ≤ K := by
  rcases (univ.filter fun z => Le p z v ∧ P z).eq_empty_or_nonempty with e | ne
  · rw [e]; simp
  obtain ⟨t, ht, hmin⟩ := exists_min_image _ (dep p) ne
  obtain ⟨-, t1, t2⟩ := mem_filter.1 ht
  refine (Finset.card_le_card fun z hz => ?_).trans (h t t2)
  obtain ⟨-, z1, z2⟩ := mem_filter.1 hz
  rw [mem_desc]
  rcases t1.total z1 with h | h
  · exact h
  · by_cases e : z = t
    · rw [e]; exact Le.refl _
    · exact absurd (dep_lt H h e) (not_lt.2 (hmin z hz))

/-- The number of vertices whose partner lies in a prescribed set. -/
def nPart (D : V → Finset V) (μ : V → V) : ℕ := #(univ.filter fun v => μ v ∈ D v)

/-- The mean number of vertices whose partner lies in a prescribed small set. -/
theorem partner_mean (hopp : IsPairing opp) (hN : 4 ≤ Fintype.card V) (D : V → Finset V) {d : ℕ}
    (hd : ∀ v, #(D v) ≤ d) :
    mean (unif (Equiv.Perm V)) (fun σ => (nPart D (cj opp σ) : ℝ)) ≤ 2 * d := by
  have hN' : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  refine (mean_count hopp univ (nPart D) (fun v μ => μ v ∈ D v) fun μ _ =>
    ⟨_, Finset.subset_univ _, fun x hx => (mem_filter.1 hx).2, le_rfl⟩).trans ?_
  have h1 : ∀ v : V, mprob opp (fun μ => μ v ∈ D v) ≤ (d : ℝ) * ((Fintype.card V : ℝ) - 2)⁻¹ := by
    intro v
    have := match_sets hopp {v} D (fun x _ => hd x) (n := 1) (by simp) (by omega)
    simp only [Finset.card_singleton, pow_one, Nat.cast_one, mul_one] at this
    refine (mprob_mono (fun μ hμ h => ?_) hopp).trans this
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact ⟨h, by rw [Finset.mem_singleton]; exact hμ.ne x⟩
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => h1 v).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ]
  have h2 : (0 : ℝ) < (Fintype.card V : ℝ) - 2 := by linarith
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ h2]
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  nlinarith

/-- The vertices above `v`. -/
def above (p : V → Option V) (v : V) : Finset V := univ.filter fun z => Le p z v

/-- The parents of the vertices outside `S` that are above `v`. -/
def near (p : V → Option V) (S : Finset V) (v : V) : Finset V :=
  univ.filter fun u => ∃ z, p z = some u ∧ Le p z v ∧ z ∉ S

/-- Copies. -/
theorem copies_mean (hopp : IsPairing opp) (hN : 4 ≤ Fintype.card V) {h : ℕ} (hh : ∀ v, dep p v ≤ h) :
    mean (unif (Equiv.Perm V)) (fun σ => (nPart (above p) (cj opp σ) : ℝ)) ≤ 2 * h :=
  partner_mean hopp hN _ hh

theorem near_mean (hopp : IsPairing opp) (hN : 4 ≤ Fintype.card V) (H : RT p o) {K : ℕ}
    (hK : ∀ v, v ∉ S → #(desc p v) ≤ K) :
    mean (unif (Equiv.Perm V)) (fun σ => (nPart (near p S) (cj opp σ) : ℝ)) ≤ 2 * K := by
  refine partner_mean hopp hN _ fun v => ?_
  refine le_trans ?_ (chain_le H (fun z => z ∉ S) v hK)
  let F : Finset V := univ.filter fun z => Le p z v ∧ z ∉ S
  refine (Finset.card_le_card (t := F.image fun z => (p z).getD z) fun u hu => ?_).trans
    (Finset.card_image_le.trans (Finset.card_le_card fun z hz => by simpa [F] using hz))
  obtain ⟨-, z, h1, h2, h3⟩ := mem_filter.1 hu
  exact mem_image.2 ⟨z, by simp [F, h2, h3], by rw [h1]; rfl⟩

theorem isLast_unique (H : RT p o) {a a' v : V} (h : IsLast p S a v) (h' : IsLast p S a' v) : a = a' := by
  by_contra hne
  rcases h.1.total h'.1 with g | g
  · exact h.2.2 a' g h'.1 (Ne.symm hne) h'.2.1
  · exact h'.2.2 a g h.1 hne h.2.1

/-- `cross` for a pair. -/
def Crs (p : V → Option V) (S : Finset V) (q : V × V) (μ : V → V) : Prop :=
  ∃ a z, IsLast p S a q.1 ∧ z ∉ S ∧ μ z ∉ S ∧ Le p z q.1 ∧ Le p (μ a) q.2 ∧ Le p (μ z) q.2

theorem crs_prob (hopp : IsPairing opp) (hN : 8 ≤ Fintype.card V) (H : RT p o) {K h : ℕ}
    (hK : ∀ v, v ∉ S → #(desc p v) ≤ K) (hh : ∀ v, dep p v ≤ h) (q : V × V) :
    mprob opp (Crs p S q) ≤ (K * K * h : ℕ) * (((Fintype.card V : ℝ) - 4)⁻¹) ^ 2 := by
  have hN' : (8 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  have h2 : (0 : ℝ) < (Fintype.card V : ℝ) - 4 := by linarith
  let J : Finset (V × V × V) := (univ.filter fun z => Le p z q.1 ∧ z ∉ S) ×ˢ
    (univ.filter fun z => Le p z q.2 ∧ z ∉ S) ×ˢ (univ.filter fun z => Le p z q.2)
  have hJ : #J ≤ K * K * h := by
    rw [Finset.card_product, Finset.card_product, mul_assoc]
    have hc : ∀ v, #(univ.filter fun z => Le p z v ∧ z ∉ S) ≤ K := fun v => by
      convert chain_le H (fun z => z ∉ S) v hK
    exact Nat.mul_le_mul (hc _) (Nat.mul_le_mul (hc _) (hh _))
  refine (mprob_exists hopp J (fun j μ => ∃ a, IsLast p S a q.1 ∧ μ a = j.2.2 ∧ μ j.1 = j.2.1)
    ?_).trans ((Finset.sum_le_card_nsmul _ _ ((((Fintype.card V : ℝ) - 4)⁻¹) ^ 2) fun j hj => ?_).trans ?_)
  · rintro μ - ⟨a, z, b1, b2, b3, b4, b5, b6⟩
    exact ⟨(z, μ z, μ a), by simp [J, b2, b3, b4, b5, b6], a, b1, rfl, rfl⟩
  · obtain ⟨z, z', a'⟩ := j
    simp only [J, mem_product, mem_filter, mem_univ, true_and] at hj
    obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5⟩ := hj
    dsimp only
    by_cases hbad : ∃ a, IsLast p S a q.1 ∧ a' ≠ a ∧ a' ≠ z ∧ z' ≠ z
    · obtain ⟨a, d1, d2, d3, d4⟩ := hbad
      have haz : a ≠ z := fun e => c2 (e ▸ d1.2.1)
      have hza : z' ≠ a := fun e => c4 (e ▸ d1.2.1)
      let w : V → V := fun u => if u = a then a' else z'
      have hwz : w z = z' := if_neg (Ne.symm haz)
      have hwa : w a = a' := if_pos rfl
      have := match_prob hopp 2 (by omega) {a, z} w (by rw [Finset.card_pair haz]) (by
        intro u hu u' hu'
        rw [mem_insert, Finset.mem_singleton] at hu hu'
        rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl
        · rw [hwa]; exact d2
        · rw [hwa]; exact d3
        · rw [hwz]; exact hza
        · rw [hwz]; exact d4)
      rw [Finset.card_pair haz] at this
      refine le_trans (mprob_mono (fun μ _ h => ?_) hopp) (this.trans (le_of_eq (by norm_num)))
      obtain ⟨t, t1, t2, t3⟩ := h
      obtain rfl := isLast_unique H t1 d1
      intro u hu
      rw [mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rw [hwa]; exact t2
      · rw [hwz]; exact t3
    · refine le_trans (le_of_eq ?_) (by positivity)
      refine prob_false _ fun σ hσ => ?_
      obtain ⟨a, t1, t2, t3⟩ := hσ
      have hp := cj_pairing hopp σ
      refine hbad ⟨a, t1, by rw [← t2]; exact hp.ne a, fun e => ?_, by rw [← t3]; exact hp.ne z⟩
      rw [e] at t2
      rw [← t2, hp.invol] at t3
      exact c4 (t3 ▸ t1.2.1)
  · rw [nsmul_eq_mul]
    gcongr
/-- Crossings. -/
theorem cross_mean (hopp : IsPairing opp) (hN : 8 ≤ Fintype.card V) (H : RT p o) {K h : ℕ}
    (hK : ∀ v, v ∉ S → #(desc p v) ≤ K) (hh : ∀ v, dep p v ≤ h) :
    mean (unif (Equiv.Perm V)) (fun σ => (#(cross p (cj opp σ) S) : ℝ)) ≤ 4 * (K * K * h : ℕ) := by
  have hN' : (8 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  have h2 : (0 : ℝ) < (Fintype.card V : ℝ) - 4 := by linarith
  refine (mean_count hopp univ (fun μ => #(cross p μ S)) (Crs p S) fun μ _ =>
    ⟨cross p μ S, Finset.subset_univ _, fun x hx => by simpa [cross, Crs] using hx, le_rfl⟩).trans ?_
  have h1 := crs_prob hopp hN H hK hh
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => h1 v).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod]
  have h3 : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 4)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ h2]; linarith
  have h4 : 0 ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 4)⁻¹ := by positivity
  calc _ = (K * K * h : ℕ) * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 4)⁻¹) ^ 2 := by
        push_cast; ring
    _ ≤ (K * K * h : ℕ) * (2 : ℝ) ^ 2 := by gcongr
    _ = _ := by ring

/-- Triple copies. -/
theorem three_prob (hopp : IsPairing opp) (hN : 12 ≤ Fintype.card V) (H : RT p o) {h : ℕ}
    (hh : ∀ v, dep p v ≤ h) :
    mprob opp (fun μ => ¬ NoThree p μ) ≤ (Fintype.card V * (h * (h * h)) : ℕ) *
      (((Fintype.card V : ℝ) - 6)⁻¹) ^ 3 := by
  have hN' : (12 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  have h2 : (0 : ℝ) < (Fintype.card V : ℝ) - 6 := by linarith
  let A : V → Finset V := fun v => univ.filter fun z => Le p z v
  let J : Finset ((_ : V) × (_ : V) × (_ : V) × V) := (univ : Finset V).sigma fun v3 => (A v3).sigma fun v2 =>
    (A v2).sigma fun v1 => A v1
  have hJ : #J ≤ Fintype.card V * (h * (h * h)) := by
    rw [Finset.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ (h * (h * h)) fun v3 _ => ?_).trans (le_of_eq (by simp))
    rw [Finset.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ (h * h) fun v2 _ => ?_).trans ?_
    · rw [Finset.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ h fun v1 _ => hh v1).trans ?_
      rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (hh v2)
    · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (hh v3)
  refine (mprob_exists hopp J (fun j μ => j.2.1 ≠ j.1 ∧ j.2.2.1 ≠ j.2.1 ∧ j.2.2.2 ≠ j.2.2.1 ∧
    p j.2.1 = some (μ j.1) ∧ p j.2.2.1 = some (μ j.2.1) ∧ p j.2.2.2 = some (μ j.2.2.1)) ?_).trans
    ((Finset.sum_le_card_nsmul _ _ ((((Fintype.card V : ℝ) - 6)⁻¹) ^ 3) fun j hj => ?_).trans ?_)
  · intro μ _ hμ
    unfold NoThree at hμ
    push Not at hμ
    obtain ⟨v3, v2, v1, v0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hμ
    exact ⟨⟨v3, v2, v1, v0⟩, by simp [J, A, a1, a2, a3], a4, a5, a6, a7, a8, a9⟩
  · obtain ⟨v3, v2, v1, v0⟩ := j
    simp only [J, A, mem_sigma, mem_filter, mem_univ, true_and] at hj
    obtain ⟨a1, a2, a3⟩ := hj
    dsimp only
    by_cases hgood : v2 ≠ v3 ∧ v1 ≠ v2 ∧ v0 ≠ v1 ∧ ∃ u2 u1 u0, p v2 = some u2 ∧ p v1 = some u1 ∧
        p v0 = some u0 ∧ u2 ≠ v1
    · obtain ⟨b1, b2, b3, u2, u1, u0, c2, c1, c0, c⟩ := hgood
      have l0 := Le.parent c0
      have l1 := Le.parent c1
      have l2 := Le.parent c2
      have n0 := H.ne_parent c0
      have n1 := H.ne_parent c1
      have n2 := H.ne_parent c2
      have hs : ∀ {a b c : V}, Le p a b → a ≠ b → Le p b c → a ≠ c := fun h1 h2 h3 e =>
        h2 (H.antisymm h1 (e ▸ h3))
      have b13 : v1 ≠ v3 := hs a2 b2 a1
      let w : V → V := fun u => if u = v3 then u2 else if u = v2 then u1 else u0
      have w3 : w v3 = u2 := if_pos rfl
      have w2 : w v2 = u1 := by simp [w, b1]
      have w1 : w v1 = u0 := by simp [w, b2, b13]
      have hcard : #({v3, v2, v1} : Finset V) = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm b2)]
        simp [Ne.symm b1, Ne.symm b13]
      have := match_prob hopp 3 (by omega) {v3, v2, v1} w hcard.le (by
        intro u hu u' hu'
        simp only [mem_insert, Finset.mem_singleton] at hu hu'
        rcases hu with rfl | rfl | rfl
        · rw [w3]
          rcases hu' with rfl | rfl | rfl
          · exact hs l2 n2 a1
          · exact n2
          · exact c
        · rw [w2]
          rcases hu' with rfl | rfl | rfl
          · exact hs l1 n1 (a2.trans a1)
          · exact hs l1 n1 a2
          · exact n1
        · rw [w1]
          rcases hu' with rfl | rfl | rfl
          · exact hs l0 n0 (a3.trans (a2.trans a1))
          · exact hs l0 n0 (a3.trans a2)
          · exact hs l0 n0 a3)
      rw [hcard] at this
      refine le_trans (mprob_mono (fun μ _ h => ?_) hopp) (this.trans (le_of_eq (by norm_num)))
      obtain ⟨-, -, -, t1, t2, t3⟩ := h
      rw [c2] at t1; rw [c1] at t2; rw [c0] at t3
      intro u hu
      simp only [mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rw [w3]; exact (Option.some.inj t1).symm
      · rw [w2]; exact (Option.some.inj t2).symm
      · rw [w1]; exact (Option.some.inj t3).symm
    · refine le_trans (le_of_eq ?_) (by positivity)
      refine prob_false _ fun σ hσ => ?_
      obtain ⟨b1, b2, b3, t1, t2, t3⟩ := hσ
      refine hgood ⟨b1, b2, b3, _, _, _, t1, t2, t3, fun e => ?_⟩
      have hp := cj_pairing hopp σ
      rw [← e, hp.invol] at t3
      exact b1 (H.antisymm a1 ((Le.parent t3).trans (a3.trans a2)))
  · rw [nsmul_eq_mul]
    gcongr

end CubeTiling

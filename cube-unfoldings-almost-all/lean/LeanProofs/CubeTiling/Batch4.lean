import LeanProofs.CubeTiling.Batch3

/-!
# One batch (Lemma 10.5)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real RandomTree.Rounding
open scoped Classical

/-- A set of pairs `(i, z)` is a partial assignment. -/
def Functional {I Z : Type} (M : Finset (I × Z)) : Prop := ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q

set_option maxHeartbeats 2000000 in
/-- **Lemma 10.5.** Constants depend only on the bounds `K0, K1` and on `α0, ξ`. `Z` is a cost, for
instance a number of collisions, that grows by at most `R N` when we sum over all ways to extend a
partial assignment by one value. -/
theorem batch (K0 K1 : ℕ) (hK : 1 ≤ K0) {α0 ξ : ℝ} (hα0 : 0 < α0) (hξ : 0 < ξ) :
    ∃ ω > (0 : ℝ), ∃ β > (0 : ℝ), ∃ C > (0 : ℝ), ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N →
      ∀ {I V : Type} [Fintype I] [Fintype V] (D : Batch N I V K0) (Q : Finset (ZMod N)) (α : ℝ)
        (X : I → Finset (ZMod N)), α0 ≤ α → α ≤ 1 → Spread Q α ω (2 * K0) →
        (Fintype.card V : ℝ) ≤ α * N → (∀ i, ∃ v, D.own v = i) → (∀ i, #(X i) ≤ K1) →
        (#D.eqPairs : ℝ) ≤ β * N ^ 2 →
        ∀ (Z : Finset (I × ZMod N) → ℝ) (R : ℝ), 0 ≤ R → Z ∅ = 0 → (∀ M, 0 ≤ Z M) →
          (∀ M p, Z M ≤ Z (insert p M)) →
          (∀ M, Functional M → ∑ p : I × ZMod N,
            (if ∃ z, (p.1, z) ∈ M then 0 else Z (insert p M) - Z M) ≤ R * N) →
          ∃ M : Finset (I × ZMod N), Functional M ∧ (∀ p ∈ M, D.Perm Q X p) ∧
            (∀ p ∈ M, ∀ q ∈ M, ∀ v u, D.own v = p.1 → D.own u = q.1 →
              ev (D.x v) p.2 = ev (D.x u) q.2 → v = u) ∧
            (Fintype.card I : ℝ) - ξ * N ≤ #M ∧ Z M ≤ C * (R + 1) := by
  obtain ⟨lam, hlam, C1, hC1, N1, hround⟩ := round_cost (k := (K0 + 1 : ℕ)) (ε := ξ / 4)
    (by push_cast; linarith [(Nat.cast_nonneg K0 : (0 : ℝ) ≤ K0)]) (by positivity)
  obtain ⟨a1, ha1, ha1', ha11⟩ : ∃ a1 : ℝ, 0 < a1 ∧ a1 ≤ α0 ∧ a1 ≤ 1 :=
    ⟨min α0 1, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨a, haa⟩ : ∃ a, a = a1 ^ K0 := ⟨_, rfl⟩
  have ha : 0 < a := by rw [haa]; positivity
  have ha2 : a ≤ 1 := by rw [haa]; exact pow_le_one₀ ha1.le ha11
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 4 * η ≤ ξ :=
    ⟨min 1 (ξ / 4), by positivity, min_le_left _ _, by linarith [min_le_right 1 (ξ / 4)]⟩
  obtain ⟨τ, hτ0, hτ1, hτ2⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ ξ / 8 * a / 2 ∧ 4 * τ ≤ lam * a :=
    ⟨min (ξ / 8 * a / 2) (lam * a / 4), by positivity, min_le_left _ _,
      by linarith [min_le_right (ξ / 8 * a / 2) (lam * a / 4)]⟩
  obtain ⟨ω, hω0, hω1, hω2⟩ : ∃ ω : ℝ, 0 < ω ∧ 4 * ω ≤ (ξ / 8 * a) ^ 2 / 2 ∧ 4 * ω ≤ a * η :=
    ⟨min ((ξ / 8 * a) ^ 2 / 8) (a * η / 4), by positivity,
      by linarith [min_le_left ((ξ / 8 * a) ^ 2 / 8) (a * η / 4)],
      by linarith [min_le_right ((ξ / 8 * a) ^ 2 / 8) (a * η / 4)]⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = K1 + 12 * K0 ^ 2 := ⟨_, rfl⟩
  have hK2p : 0 ≤ K2 := by rw [hK2]; positivity
  refine ⟨ω, hω0, τ ^ 2, by positivity, C1 * (2 / a + 1), by positivity,
    max (max 1 ⌈N1⌉₊) (max ⌈K2 / ω⌉₊ ⌈2 * K0 / (a * lam)⌉₊), ?_⟩
  intro N _ hN I V _ _ D Q α X hα hα1 hQ hV hown hX hβ Z R hR Z0 Zn Zm hZ
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNa, hNb⟩, hNc, hNd⟩ := hN
  have hN : (0 : ℝ) < N := by exact_mod_cast hNa
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNa
  have hNb' : N1 ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNb)
  have hNc' : K2 ≤ ω * N := by
    have := Nat.ceil_le.1 hNc; rwa [div_le_iff₀ hω0, mul_comm] at this
  have hNd' : 2 * K0 ≤ a * lam * N := by
    have := Nat.ceil_le.1 hNd; rw [div_le_iff₀ (by positivity)] at this; linarith
  have hαp : 0 < α := hα0.trans_le hα
  have haK : ∀ k ≤ K0, a ≤ α ^ k := fun k hk => by
    rw [haa]
    exact (pow_le_pow_of_le_one ha1.le ha11 hk).trans (pow_le_pow_left₀ ha1.le (ha1'.trans hα) k)
  -- the numbers of permitted values
  have hnum : ∀ i, α ^ #(univ.filter fun v => D.own v = i) * N ≤ (1 + η) * D.num Q X i := by
    intro i
    have h1 := D.num_ge Q X hQ hX i
    rw [← hK2] at h1
    have h2 := haK _ (D.size i)
    generalize α ^ #(univ.filter fun v => D.own v = i) = y at *
    have h3 : 4 * (ω * N) ≤ y * N * η := by
      calc _ = 4 * ω * N := by ring
        _ ≤ a * η * N := by gcongr
        _ ≤ y * η * N := by gcongr
        _ = _ := by ring
    have h4 : (1 + η) * (y * N - 2 * (ω * N)) ≤ (1 + η) * D.num Q X i :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h5 : 0 ≤ ω * N := by positivity
    nlinarith
  have hnum2 : ∀ i, a * N / 2 ≤ D.num Q X i := fun i => by
    have h1 := hnum i
    have h2 : a * N ≤ α ^ #(univ.filter fun v => D.own v = i) * N := by
      have := haK _ (D.size i); gcongr
    have h3 : (0 : ℝ) ≤ D.num Q X i := Nat.cast_nonneg _
    nlinarith
  have hnumpos : ∀ i, 0 < D.num Q X i := fun i => by
    have : (0 : ℝ) < D.num Q X i := lt_of_lt_of_le (by positivity) (hnum2 i)
    exact_mod_cast this
  let c := 2 / (a * N)
  have hc : 0 < c := by positivity
  have hw : ∀ e : D.Edge Q X, D.w e ≤ c := fun e => (D.w_mem e).2.trans (by
    unfold Batch.w0
    rw [div_le_div_iff₀ (by exact_mod_cast hnumpos _) (by positivity)]
    linarith [hnum2 e.1.1])
  have hex := D.excess_le (X := X) hαp hα1 hK hQ hη0.le hη1 hV (fun v => by
    rw [D.card_S]; exact hnum (D.own v)) ha (haK K0 le_rfl) hβ (ζ := ξ / 8) (by positivity) (by
      have : τ ^ 2 ≤ (ξ / 8 * a / 2) ^ 2 := pow_le_pow_left₀ hτ0.le hτ1 2
      nlinarith)
  have hsum := D.sum_w (Q := Q) (X := X) hnumpos
  -- sizes
  have hIV : Fintype.card I ≤ Fintype.card V := Fintype.card_le_of_surjective D.own hown
  have hIN : (Fintype.card I : ℝ) ≤ N := by
    have : (Fintype.card I : ℝ) ≤ Fintype.card V := by exact_mod_cast hIV
    nlinarith
  have hlink : ∀ u v, u ≠ v → link D.vert (D.w (Q := Q) (X := X)) u v ≤ lam := by
    have hl : ∀ u v, link D.vert (D.w (Q := Q) (X := X)) u v =
        ∑ e : D.Edge Q X, if u ∈ D.vert e ∧ v ∈ D.vert e then D.w e else 0 := by
      intro u v
      unfold link load inc
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : u ∈ D.vert e <;> by_cases h2 : v ∈ D.vert e <;> simp [h1, h2]
    have hK0c : K0 * c ≤ lam := by
      simp only [c]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
    intro u v huv
    rw [hl]
    rcases u with i | s <;> rcases v with j | s'
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun e _ => if_neg ?_)) hlam.le
      rw [D.inl_vert, D.inl_vert]
      rintro ⟨rfl, h⟩; exact huv (by rw [h])
    · simp only [D.inl_vert, D.inr_vert]
      exact (D.link_vertex hc.le hw i s').trans hK0c
    · simp only [D.inl_vert, D.inr_vert, and_comm]
      exact (D.link_vertex hc.le hw j s).trans hK0c
    · simp only [D.inr_vert]
      refine (D.link_pos hc.le hw (t := τ * N) (by positivity) (by rw [mul_pow]; exact hβ)
        fun h => huv (by rw [h])).trans ?_
      simp only [c]
      calc 2 * (τ * N) * (2 / (a * N)) = 4 * τ / a := by field_simp; ring
        _ ≤ lam := by rw [div_le_iff₀ ha]; linarith
  have hpack : Packing D.vert (D.w (Q := Q) (X := X)) (2 * N) (K0 + 1 : ℕ) (lam * (2 * N)) :=
    { scale := by linarith
      size := by rw [Fintype.card_sum, ZMod.card]; push_cast; linarith
      rank_pos := by push_cast; linarith [(Nat.cast_nonneg K0 : (0 : ℝ) ≤ K0)]
      pair_nn := by positivity
      nonempty := fun e => ⟨_, Finset.mem_insert_self _ _⟩
      rank := fun e => by exact_mod_cast D.card_vert e
      nn := fun e => (D.w_mem e).1
      cap := D.load_w hnumpos
      pair := fun u v h => by
        rw [mul_div_assoc, div_self (by positivity), mul_one]; exact hlink u v h }
  have hfun : ∀ M : Finset (D.Edge Q X), Matching D.vert M → ∀ e ∈ M, ∀ f ∈ M, e.1.1 = f.1.1 → e = f := by
    intro M hM e he f hf h
    by_contra hne
    exact Finset.disjoint_left.1 (hM e he f hf hne) (D.inl_vert.2 h) (D.inl_vert.2 rfl)
  let im : Finset (D.Edge Q X) → Finset (I × ZMod N) := fun M => M.image Subtype.val
  have himF : ∀ M, Matching D.vert M → Functional (im M) := by
    intro M hM p hp q hq h
    obtain ⟨e, he, rfl⟩ := mem_image.1 hp
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hq
    rw [hfun M hM e he f hf h]
  obtain ⟨M, hM, h1, h2⟩ := hround D.vert (D.w (Q := Q) (X := X)) (2 * N) (by linarith) hpack
    (fun M => Z (im M)) (by simpa [im] using Z0) (fun M => Zn _)
    (fun M e => by simp only [im, Finset.image_insert]; exact Zm _ _) (2 / a * R) (by positivity) (by
      intro M hM
      have h3 := hZ (im M) (himF M hM)
      have hnn : ∀ p : I × ZMod N, 0 ≤ if ∃ z, (p.1, z) ∈ im M then 0 else
          Z (insert p (im M)) - Z (im M) := fun p => by
        split_ifs; exacts [le_rfl, sub_nonneg.2 (Zm _ _)]
      calc _ ≤ ∑ e : D.Edge Q X, c * (if ∃ z, (e.1.1, z) ∈ im M then 0 else
            Z (insert e.1 (im M)) - Z (im M)) := by
            refine Finset.sum_le_sum fun e _ => ?_
            simp only [im, Finset.image_insert]
            by_cases hA : Active D.vert M e
            · have : ¬ ∃ z, (e.1.1, z) ∈ M.image Subtype.val := by
                rintro ⟨z, hz⟩
                obtain ⟨f, hf, h⟩ := mem_image.1 hz
                exact Finset.disjoint_left.1 (hA f hf) (D.inl_vert.2 rfl)
                  (D.inl_vert.2 (by rw [h]))
              rw [if_pos hA, if_neg this]
              exact mul_le_mul_of_nonneg_right (hw e) (sub_nonneg.2 (Zm _ _))
            · rw [if_neg hA, zero_mul]
              exact mul_nonneg hc.le (hnn e.1)
        _ = c * ∑ e : D.Edge Q X, (if ∃ z, (e.1.1, z) ∈ im M then 0 else
            Z (insert e.1 (im M)) - Z (im M)) := by rw [Finset.mul_sum]
        _ ≤ c * (R * N) := by
            refine mul_le_mul_of_nonneg_left (le_trans ?_ h3) hc.le
            rw [← Finset.sum_subtype (univ.filter fun p => D.Perm Q X p) (fun p => by simp)
              fun p => if ∃ z, (p.1, z) ∈ im M then 0 else Z (insert p (im M)) - Z (im M)]
            exact Finset.sum_le_univ_sum_of_nonneg hnn
        _ = 2 / a * R := by simp only [c]; field_simp)
  refine ⟨im M, himF M hM, ?_, ?_, ?_, h2.trans ?_⟩
  · intro p hp
    obtain ⟨e, _, rfl⟩ := mem_image.1 hp
    exact e.2
  · intro p hp q hq v u hv hu h
    obtain ⟨e, he, rfl⟩ := mem_image.1 hp
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hq
    by_cases hef : e = f
    · subst hef; exact e.2.2.2 v u hv hu h
    · exact absurd (D.inr_vert.2 (D.mem_pos.2 ⟨u, hu, rfl⟩))
        (Finset.disjoint_left.1 (hM e he f hf hef) (D.inr_vert.2 (D.mem_pos.2 ⟨v, hv, h⟩)))
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    nlinarith
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC1.le
    have : 0 < 2 / a := by positivity
    nlinarith

end CubeTiling

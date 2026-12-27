import LeanProofs.CubeTiling.Almost

/-!
# Proposition 8.1, concluded
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset RandomTree.Rounding

variable {M m : ℕ} [NeZero M]

/-- Bounds for the loads and pair loads of a weighting of the options. -/
theorem link_bound {I : ZMod M → ℝ} {J : Finset (Fin m)} {A B : Fin m → ZMod M}
    (hI : ∀ z, I (-1 - z) = I z) (hJM : (#J : ℝ) ≤ M) {θ c : ℝ} (hc : 0 ≤ c)
    (hθ : ∀ g, (#(J.filter fun i => A i = g) : ℝ) ≤ θ * M)
    {w : Fin m → ZMod M × ZMod M → ℝ}
    (hw : ∀ i, ∀ o ∈ opts I (A i) (B i), 0 ≤ w i o ∧ w i o ≤ c)
    (u v : Fin m ⊕ ZMod M) (huv : u ≠ v) :
    link (verts (I := I) (J := J) (A := A) (B := B)) (fun q => w q.1 q.2) u v ≤
      64 * c * (θ * M * M + M) := by
  classical
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hθ0 : 0 ≤ θ * M := (Nat.cast_nonneg _).trans (hθ 0)
  have hR : 0 ≤ 64 * c * (θ * M * M + M) := by positivity
  have q0 : ∀ q : Edge I J A B, 0 ≤ w q.1 q.2 ∧ w q.1 q.2 ≤ c := fun q => hw _ _ q.2.2
  have hgs : ∀ (i : Fin m) (v : ZMod M), ∑ q : Edge I J A B, w q.1 q.2 *
      (inc verts (Sum.inl i) q * inc verts (Sum.inr v) q) ≤ 64 * c * (θ * M * M + M) := by
    intro i v
    calc _ ≤ ∑ q : Edge I J A B, (if q.1.1 = i then c else 0) *
          ∑ k, ((if lab (A q.1) (B q.1) k q.2.1 = v then (1 : ℝ) else 0) +
            if lab (A q.1) (B q.1) k q.2.1 = -1 - v then 1 else 0) := by
          refine Finset.sum_le_sum fun q _ => ?_
          have h1 := inc_inr_le v q
          have h2 : inc verts (Sum.inl i) q = if q.1.1 = i then 1 else 0 := by
            unfold inc; simp only [inl_mem]
          have h3 := inc_nn verts (Sum.inr v) q
          rw [h2]
          split_ifs with h
          · rw [one_mul]; exact mul_le_mul (q0 q).2 h1 h3 hc
          · simp
      _ = ∑ j ∈ J, L I (A j) (B j) v (fun _ => if j = i then c else 0) :=
          sum_L_eq v fun j _ => if j = i then c else 0
      _ ≤ ∑ j ∈ J, if j = i then c * (8 * M) else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [L_const]
          split_ifs
          · exact mul_le_mul_of_nonneg_left (L_one_mem hI v).2 hc
          · simp
      _ ≤ c * (8 * M) := by
          rw [Finset.sum_ite_eq']; split_ifs
          · exact le_rfl
          · positivity
      _ ≤ _ := by nlinarith [mul_nonneg hc hM.le, mul_nonneg hc (mul_nonneg hθ0 hM.le)]
  have hlink : ∀ u v, link (verts (I := I) (J := J) (A := A) (B := B)) (fun q => w q.1 q.2) u v =
      ∑ q : Edge I J A B, w q.1 q.2 * (inc verts u q * inc verts v q) := fun u v => by
    unfold link load
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hlink]
  rcases u with i | u <;> rcases v with j | v
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun q _ => ?_)) hR
    unfold inc
    simp only [inl_mem]
    by_cases h : q.1.1 = i
    · have : q.1.1 ≠ j := fun h' => huv (by rw [← h, h'])
      simp [this]
    · simp [h]
  · exact hgs i v
  · refine le_trans (le_of_eq ?_) (hgs j u)
    exact Finset.sum_congr rfl fun q _ => by ring
  · have huv' : u ≠ v := fun h => huv (by rw [h])
    let P : Fin 4 → Fin 4 → ZMod M → ZMod M → ℝ := fun k l a b =>
      ∑ i ∈ J, ∑ o ∈ opts I (A i) (B i),
        if lab (A i) (B i) k o = a ∧ lab (A i) (B i) l o = b then (1 : ℝ) else 0
    let K := θ * M * M + M
    have hK : 0 ≤ K := by positivity
    have hP : ∀ k l, k ≠ l → ∀ a b, P k l a b ≤ K := fun k l h a b =>
      Setting.pair_count hθ hJM hI h a b
    calc _ ≤ ∑ q : Edge I J A B, c * ∑ k, ∑ l, if k = l then 0 else
          ∑ a ∈ ({u, -1 - u} : Finset (ZMod M)), ∑ b ∈ ({v, -1 - v} : Finset (ZMod M)),
          if lab (A q.1) (B q.1) k q.2.1 = a ∧ lab (A q.1) (B q.1) l q.2.1 = b then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun q _ => mul_le_mul (q0 q).2 (pair_ind u v huv' q)
            (mul_nonneg (inc_nn _ _ _) (inc_nn _ _ _)) hc
      _ = c * ∑ k, ∑ l, if k = l then 0 else
          ∑ a ∈ ({u, -1 - u} : Finset (ZMod M)), ∑ b ∈ ({v, -1 - v} : Finset (ZMod M)), P k l a b := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs
          · simp
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            exact sum_edge fun i o =>
              if lab (A i) (B i) k o = a ∧ lab (A i) (B i) l o = b then (1 : ℝ) else 0
      _ ≤ c * ∑ _k : Fin 4, ∑ _l : Fin 4, 4 * K := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
            Finset.sum_le_sum fun l _ => ?_) hc
          split_ifs with h
          · positivity
          · have two : ∀ x y : ZMod M, (#({x, y} : Finset (ZMod M)) : ℝ) ≤ 2 := fun x y => by
              exact_mod_cast Finset.card_le_two
            calc _ ≤ ∑ _a ∈ ({u, -1 - u} : Finset (ZMod M)), 2 * K := by
                  refine Finset.sum_le_sum fun a _ => ?_
                  refine (Finset.sum_le_card_nsmul _ _ K fun b _ => hP k l h a b).trans ?_
                  rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (two _ _) hK
              _ ≤ 2 * (2 * K) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (two _ _) (by positivity)
              _ = _ := by ring
      _ = _ := by simp [K]; ring

/-- **Proposition 8.1.** All but `δ M` of the groups can be given options with disjoint slots. -/
theorem almost {r : ℝ} (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ > 0, ∃ M0 : ℕ, ∀ (M m : ℕ) [NeZero M] (I R : ZMod M → ℝ) (e : ℝ) (J : Finset (Fin m))
      (A B : Fin m → ZMod M), Setting I R r e J A B → 20000 * e ≤ r ^ 8 → ∑ z, I z = 8 * #J →
      M0 ≤ M → m ≤ M → (∀ g, (#(J.filter fun i => A i = g) : ℝ) ≤ θ * M) →
      ∃ (J' : Finset (Fin m)) (o : Fin m → ZMod M × ZMod M), J' ⊆ J ∧
        (∀ i ∈ J', o i ∈ opts I (A i) (B i)) ∧
        (∀ i ∈ J', ∀ j ∈ J', i ≠ j → ∀ k l, ¬ Same (lab (A i) (B i) k (o i)) (lab (A j) (B j) l (o j))) ∧
        (#J : ℝ) - δ * M ≤ #J' := by
  classical
  let ε := δ / 2
  have hε : 0 < ε := by positivity
  let t := |threshold 1 5 1 1 (ε / 2)| + 1
  have ht : 0 < t := by positivity
  let b := 1 / (2 * t)
  have hb : 0 < b := by positivity
  let θ := b * ε * r ^ 4 / 3840
  have hθ : 0 < θ := by positivity
  refine ⟨θ, hθ, max ⌈2 * t⌉₊ ⌈1 / θ⌉₊, ?_⟩
  intro M m _ I R e J A B S hs hJ hM0 hmM hA
  have hM := S.Mpos
  have M1 : 2 * t ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hM0)
  have M2 : 1 / θ ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hM0)
  have M2' : 1 ≤ θ * M := by rw [div_le_iff₀ hθ] at M2; linarith
  obtain ⟨w, w1, w2, w3⟩ := S.exact_weights hs hJ
  obtain ⟨c0, c1, -, -, -, -, -, -⟩ := S.num hs
  let W : Edge I J A B → ℝ := fun q => w q.1 q.2
  have hW : ∀ q, 0 ≤ W q := fun q => (w1 _ _ q.2.2).1
  let N : ℝ := m + M
  have hNM : N ≤ 2 * M := by
    have : (m : ℝ) ≤ M := by exact_mod_cast hmM
    simp only [N]; linarith
  have hMN : (M : ℝ) ≤ N := by simp [N]
  let ρ := 64 * (3 * S.cw) * (θ * M * M + M)
  have hl : ∀ u v, u ≠ v → link verts W u v ≤ ρ := fun u v h =>
    link_bound S.Isymm S.Jle (by positivity) hA w1 u v h
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ : ρ ≤ b * ε / 10 := by
    have h1 : ρ ≤ 64 * (3 * S.cw) * (2 * (θ * M * M)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
    refine h1.trans (le_of_eq ?_)
    have : 64 * (3 * S.cw) * (2 * (θ * M * M)) = b * ε / 10 * (S.cw * (M ^ 2 * r ^ 4)) := by
      simp only [θ]; ring
    rw [this, c1, mul_one]
  have hload : ∀ v, load verts W v ≤ 1 := by
    rintro (i | v)
    · have : load verts W (Sum.inl i) = ∑ j ∈ J, ∑ o ∈ opts I (A j) (B j),
          w j o * if j = i then 1 else 0 := by
        rw [← sum_edge fun j o => w j o * if j = i then 1 else 0]
        unfold load inc
        simp only [inl_mem, W]
      rw [this]
      simp only [← Finset.sum_mul, w2, one_mul]
      rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    · calc _ ≤ ∑ j ∈ J, L I (A j) (B j) v (w j) := by
            rw [← sum_L_eq]
            exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (inc_inr_le v q) (hW q)
        _ = I v := w3 v
        _ ≤ 1 := (S.I_mem v).2
  have hcardV : (Fintype.card (Fin m ⊕ ZMod M) : ℝ) = N := by
    simp [N, ZMod.card]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hN0 : 0 < N := hM.trans_le hMN
  have hpack : Packing verts W N 5 (ρ * N) :=
    { scale := hM1.trans hMN
      size := hcardV.le
      rank_pos := by norm_num
      pair_nn := by positivity
      nonempty := fun q => ⟨_, Finset.mem_insert_self _ _⟩
      rank := fun q => by exact_mod_cast card_verts q
      nn := hW
      cap := hload
      pair := fun u v h => by
        rw [mul_div_assoc, div_self hN0.ne', mul_one]; exact hl u v h }
  have hsq : pairSquares verts W ≤ 5 * ρ * N := by
    have hlnn : ∀ u v, 0 ≤ link verts W u v := fun u v =>
      Finset.sum_nonneg fun q _ => mul_nonneg (mul_nonneg (hW q) (inc_nn _ _ _)) (inc_nn _ _ _)
    calc _ ≤ ∑ u, ∑ v, ρ * link verts W u v := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          split_ifs with h
          · exact mul_nonneg hρ0 (hlnn _ _)
          · rw [sq]; exact mul_le_mul_of_nonneg_right (hl u v h) (hlnn _ _)
      _ = ρ * ∑ u, ∑ v, link verts W u v := by simp only [Finset.mul_sum]
      _ ≤ ρ * ∑ u : Fin m ⊕ ZMod M, 5 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) hρ0
          have : ∑ v, link verts W u v = ∑ q, W q * inc verts u q * #(verts q) := by
            unfold link load
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            unfold inc
            rw [Finset.sum_ite_mem, Finset.univ_inter]; simp
          rw [this]
          calc _ ≤ ∑ q, W q * inc verts u q * 5 := Finset.sum_le_sum fun q _ =>
                mul_le_mul_of_nonneg_left (by exact_mod_cast card_verts q)
                  (mul_nonneg (hW q) (inc_nn _ _ _))
            _ = load verts W u * 5 := by unfold load; rw [Finset.sum_mul]
            _ ≤ 5 := by linarith [hload u]
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcardV]; ring
  obtain ⟨Q, hQ, hQ2⟩ := round_average (J := Unit) (C := fun _ _ => (1 : ℝ)) (D := 1) (ε := ε)
    (b := b) hpack one_pos hε hb (fun _ _ => ⟨zero_le_one, le_rfl⟩) (by
      rw [Fintype.card_unit]; push_cast
      have h1 : threshold 1 5 1 1 (ε / 2) ≤ t := (le_abs_self _).trans (by simp [t])
      calc _ ≤ (1 + b * N) * t := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = t + N / 2 := by simp only [b]; field_simp
        _ ≤ N := by linarith) (by
      calc 2 * 1 * pairSquares verts W ≤ 2 * 1 * (5 * ρ * N) := by linarith
        _ = 10 * ρ * N := by ring
        _ ≤ b * ε * N := mul_le_mul_of_nonneg_right (by linarith) hN0.le)
  have hQ3 := hQ2 ()
  have hWsum : ∑ q, W q * 1 = #J := by
    simp only [mul_one, W]
    rw [sum_edge w]; simp [w2]
  rw [hWsum, Finset.sum_const, nsmul_eq_mul, mul_one] at hQ3
  have hinj : Set.InjOn (fun q : Edge I J A B => q.1.1) Q := by
    intro p hp q hq h
    by_contra hne
    exact Finset.disjoint_left.1 (hQ p hp q hq hne) (inl_mem.2 h) (inl_mem.2 rfl)
  let o : Fin m → ZMod M × ZMod M := fun i =>
    if h : ∃ q ∈ Q, q.1.1 = i then h.choose.2.1 else 0
  have ho : ∀ q ∈ Q, o q.1.1 = q.2.1 := by
    intro q hq
    have h : ∃ p ∈ Q, p.1.1 = q.1.1 := ⟨q, hq, rfl⟩
    have : h.choose = q := hinj h.choose_spec.1 hq h.choose_spec.2
    simp only [o, dif_pos h]
    exact congrArg (fun q : Edge I J A B => (q.2.1 : ZMod M × ZMod M)) this
  refine ⟨Q.image fun q => q.1.1, o, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hi
    exact q.1.2
  · intro i hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi
    rw [ho q hq]; exact q.2.2
  · intro i hi j hj hij k l hsame
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hj
    rw [ho p hp, ho q hq] at hsame
    have hpq : p ≠ q := by rintro rfl; exact hij rfl
    exact Finset.disjoint_left.1 (hQ p hp q hq hpq) (inr_mem.2 ⟨k, rfl⟩)
      (inr_mem.2 ⟨l, (rep_eq_iff.2 hsame).symm⟩)
  · rw [Finset.card_image_of_injOn hinj]
    have h1 := (abs_le.1 hQ3).1
    have h2 : ε * N ≤ δ * M := by
      calc _ ≤ ε * (2 * M) := mul_le_mul_of_nonneg_left hNM hε.le
        _ = _ := by simp only [ε]; ring
    linarith

end CubeTiling

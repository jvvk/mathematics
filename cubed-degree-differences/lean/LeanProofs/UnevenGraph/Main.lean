import LeanProofs.UnevenGraph.Reduce
import LeanProofs.UnevenGraph.Word

/-! # The most uneven graph

For `n ≥ 4` and `k = ⌊(n+1)/5⌋`, every graph on `n` vertices has `∑ |d_u - d_w|^3 ≤ 2k(n-k)(n-1-k)^3`, with equality
exactly for the complete split graph with `k` dominating vertices and its complement. -/

namespace UnevenGraph
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` is the complete split graph with `k` dominating vertices. -/
def IsSplit (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Finset V, #S = k ∧ ∀ u w, G.Adj u w ↔ u ≠ w ∧ (u ∈ S ∨ w ∈ S)

/-- Real adjacency matrix. -/
noncomputable def adjR (G : SimpleGraph V) (u w : V) : ℝ := by classical exact if G.Adj u w then 1 else 0
/-- Real degree. -/
noncomputable def degR (G : SimpleGraph V) (u : V) : ℝ := ∑ w, adjR G u w

lemma degR_eq (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : degR G u = G.degree u := by
  unfold degR adjR
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter]
  push_cast
  exact sum_congr rfl fun w _ => by by_cases h : G.Adj u w <;> simp [h]

lemma adjR_symm (G : SimpleGraph V) (u w : V) : adjR G u w = adjR G w u := by
  by_cases h : G.Adj u w
  · simp [adjR, h, h.symm]
  · have h' : ¬ G.Adj w u := fun e => h e.symm
    simp [adjR, h, h']
lemma adjR_self (G : SimpleGraph V) (u : V) : adjR G u u = 0 := by simp [adjR]
lemma adjR_01 (G : SimpleGraph V) (u w : V) : 0 ≤ adjR G u w ∧ adjR G u w ≤ 1 := by
  unfold adjR; split_ifs <;> simp
lemma adjR_le (G : SimpleGraph V) (u w : V) : adjR G u w ≤ 1 - if u = w then 1 else 0 := by
  by_cases h : u = w
  · simp [h, adjR_self]
  · simpa [h] using (adjR_01 G u w).2
lemma adjR_one {G : SimpleGraph V} {u w : V} : adjR G u w = 1 ↔ G.Adj u w := by
  unfold adjR; split_ifs with h <;> simp [h]
lemma adjR_zero {G : SimpleGraph V} {u w : V} : adjR G u w = 0 ↔ ¬ G.Adj u w := by
  unfold adjR; split_ifs with h <;> simp [h]

lemma degR_compl (G : SimpleGraph V) (u : V) : degR Gᶜ u = Fintype.card V - 1 - degR G u := by
  have : ∀ w, adjR Gᶜ u w = (1 - if u = w then 1 else 0) - adjR G u w := by
    intro w
    by_cases h : u = w
    · simp [h, adjR_self]
    · by_cases g : G.Adj u w <;> simp [adjR, h, g]
  unfold degR
  simp only [this, sum_sub_distrib]
  simp

lemma F_compl (G : SimpleGraph V) : F (degR Gᶜ) = F (degR G) := by
  unfold F
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  rw [degR_compl, degR_compl, abs_sub_comm (degR G u)]; congr 2; ring

/-- The score of the split graph. -/
lemma F_split {G : SimpleGraph V} {k : ℕ} (h : IsSplit G k) : F (degR G) = 2*g (Fintype.card V : ℝ) k := by
  obtain ⟨S, hS, hA⟩ := h
  have cS : #S + #Sᶜ = Fintype.card V := card_add_card_compl S
  have cS' : (#Sᶜ : ℝ) = Fintype.card V - k := by rw [← cS, hS]; push_cast; ring
  have kle : (k:ℝ) ≤ Fintype.card V := by rw [← cS, hS]; push_cast; linarith [(Nat.cast_nonneg #Sᶜ : (0:ℝ) ≤ _)]
  have d1 : ∀ u ∈ S, degR G u = Fintype.card V - 1 := by
    intro u hu
    have : ∀ w, adjR G u w = 1 - if u = w then 1 else 0 := by
      intro w
      by_cases h : u = w
      · simp [h, adjR_self]
      · simp [h, adjR_one, hA, hu]
    unfold degR; simp [this, sum_sub_distrib]
  have d2 : ∀ u ∈ Sᶜ, degR G u = k := by
    intro u hu
    have hu' := mem_compl.1 hu
    have : ∀ w, adjR G u w = if w ∈ S then 1 else 0 := by
      intro w
      by_cases h : w ∈ S
      · have : u ≠ w := fun e => hu' (e ▸ h)
        simp [h, adjR_one, hA, this]
      · simp [h, adjR_zero, hA, hu']
    unfold degR; simp [this, hS]
  have e : ∀ f : V → ℝ, ∑ u, f u = ∑ u ∈ S, f u + ∑ u ∈ Sᶜ, f u := fun f => (sum_add_sum_compl S f).symm
  have r1 : ∀ u ∈ S, ∑ w, |degR G u - degR G w|^3 = (Fintype.card V - k)*|(Fintype.card V:ℝ)-1-k|^3 := by
    intro u hu
    rw [e, sum_eq_zero fun w hw => by rw [d1 u hu, d1 w hw]; simp,
      sum_congr rfl fun w hw => by rw [d1 u hu, d2 w hw], sum_const, nsmul_eq_mul, cS', zero_add]
  have r2 : ∀ u ∈ Sᶜ, ∑ w, |degR G u - degR G w|^3 = k*|(Fintype.card V:ℝ)-1-k|^3 := by
    intro u hu
    rw [e, sum_eq_zero (s := Sᶜ) fun w hw => by rw [d2 u hu, d2 w hw]; simp,
      sum_congr rfl fun w hw => by rw [d2 u hu, d1 w hw, abs_sub_comm], sum_const, nsmul_eq_mul, hS, add_zero]
  unfold F
  rw [e, sum_congr rfl r1, sum_congr rfl r2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hS, cS']
  rcases eq_or_lt_of_le kle with h | h
  · rw [← h]; unfold g; ring
  · have : (k:ℝ)+1 ≤ Fintype.card V := by exact_mod_cast (by exact_mod_cast h : k < Fintype.card V)
    rw [abs_of_nonneg (by linarith)]; unfold g; ring

/-- Two degree classes at distance `n-1-k`, the higher one of size `k < n/2`, force the split graph. -/
lemma split_of {G : SimpleGraph V} {S : Finset V} {k : ℕ} (hS : #S = k) (hk : 2*k < Fintype.card V) (hk1 : 1 ≤ k)
    (h : ∀ u ∈ S, ∀ v ∉ S, degR G u - degR G v = Fintype.card V - 1 - k) : IsSplit G k := by
  have cS : #S + #Sᶜ = Fintype.card V := card_add_card_compl S
  have cS' : (#Sᶜ : ℝ) = Fintype.card V - k := by rw [← cS, hS]; push_cast; ring
  have hkr : 2*(k:ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast hk
  have hk1r : (1:ℝ) ≤ k := by exact_mod_cast hk1
  obtain ⟨u0, hu0⟩ : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨v0, hv0⟩ : Sᶜ.Nonempty := card_pos.1 (by omega)
  have hv0' := mem_compl.1 hv0
  set p := degR G u0 with hp
  have dS : ∀ u ∈ S, degR G u = p := fun u hu => by linarith [h u hu v0 hv0', h u0 hu0 v0 hv0']
  have dT : ∀ v ∈ Sᶜ, degR G v = p - (Fintype.card V - 1 - k) := fun v hv => by
    linarith [h u0 hu0 v (mem_compl.1 hv)]
  have e : ∀ f : V → ℝ, ∑ u, f u = ∑ u ∈ S, f u + ∑ u ∈ Sᶜ, f u := fun f => (sum_add_sum_compl S f).symm
  have ple : ∀ u, degR G u ≤ Fintype.card V - 1 := fun u => by
    calc _ ≤ ∑ w, ((1:ℝ) - if u = w then 1 else 0) := sum_le_sum fun w _ => adjR_le G u w
      _ = _ := by simp
  -- count the edges between the classes
  have s1 : ∑ u ∈ S, degR G u ≤ k*(k-1) + ∑ u ∈ S, ∑ w ∈ Sᶜ, adjR G u w := by
    have : ∀ u ∈ S, degR G u ≤ (k-1) + ∑ w ∈ Sᶜ, adjR G u w := by
      intro u hu
      unfold degR
      rw [e]
      have : ∑ w ∈ S, adjR G u w ≤ ∑ w ∈ S, ((1:ℝ) - if u = w then 1 else 0) :=
        sum_le_sum fun w _ => adjR_le G u w
      rw [sum_sub_distrib, sum_ite_eq] at this
      simp only [hu, if_true, sum_const, nsmul_eq_mul, mul_one, hS] at this
      linarith
    calc _ ≤ _ := sum_le_sum this
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, hS]
  have s2 : ∑ u ∈ S, ∑ w ∈ Sᶜ, adjR G u w ≤ ∑ v ∈ Sᶜ, degR G v := by
    rw [sum_comm]
    refine sum_le_sum fun v _ => ?_
    unfold degR
    rw [e]
    have : 0 ≤ ∑ w ∈ Sᶜ, adjR G v w := sum_nonneg fun w _ => (adjR_01 G v w).1
    rw [sum_congr rfl fun u _ => adjR_symm G u v]
    linarith
  rw [sum_congr rfl dS, sum_const, nsmul_eq_mul, hS] at s1
  rw [sum_congr rfl dT, sum_const, nsmul_eq_mul, cS'] at s2
  have pge : (Fintype.card V:ℝ) - 1 ≤ p := by
    have : ((Fintype.card V:ℝ)-2*k)*(Fintype.card V - 1) ≤ (Fintype.card V-2*k)*p := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have peq : p = Fintype.card V - 1 := le_antisymm (ple u0) pge
  have full : ∀ u ∈ S, ∀ w, u ≠ w → G.Adj u w := by
    intro u hu w huw
    have : ∑ w, adjR G u w = ∑ w, ((1:ℝ) - if u = w then 1 else 0) := by
      change degR G u = _
      rw [dS u hu, peq]; simp
    have := (sum_eq_sum_iff_of_le fun w _ => adjR_le G u w).1 this w (mem_univ w)
    rw [← adjR_one, this]; simp [huw]
  refine ⟨S, hS, fun u w => ⟨fun a => ⟨a.ne, ?_⟩, ?_⟩⟩
  · by_contra hc
    push Not at hc
    have d := dT u (mem_compl.2 hc.1)
    have a1 : ∑ w ∈ S, adjR G u w = k := by
      rw [sum_congr rfl (g := fun _ => (1:ℝ)) fun w hw =>
        adjR_one.2 (full w hw u fun e => hc.1 (e ▸ hw)).symm]
      simp [hS]
    have a2 : adjR G u w ≤ ∑ w ∈ Sᶜ, adjR G u w :=
      single_le_sum (fun w _ => (adjR_01 G u w).1) (mem_compl.2 hc.2)
    rw [adjR_one.2 a] at a2
    unfold degR at d
    rw [e, a1] at d
    linarith
  · rintro ⟨a, b | b⟩
    · exact full u b w a
    · exact (full w b u a.symm).symm

/-- The theorem over the reals. -/
theorem main_real (G : SimpleGraph V) (hn : 4 ≤ Fintype.card V) :
    F (degR G) ≤ 2*g (Fintype.card V : ℝ) (((Fintype.card V+1)/5 : ℕ):ℝ) ∧
      (F (degR G) = 2*g (Fintype.card V : ℝ) (((Fintype.card V+1)/5 : ℕ):ℝ) →
        IsSplit G ((Fintype.card V+1)/5) ∨ IsSplit Gᶜ ((Fintype.card V+1)/5)) := by
  obtain ⟨r, hr, hm, h0⟩ := exists_rank (grad (degR G))
  obtain ⟨v0, h0⟩ := h0 (by omega)
  set c := grad (degR G) with hc
  have L := lin_le hr hm (adjR_symm G) (adjR_self G) (adjR_01 G)
  obtain ⟨T1, T2⟩ := F_tangent (degR G) (degW c r) (by
    rw [← hc]
    simp only [mul_sub, sum_sub_distrib]
    exact sub_nonneg.2 L)
  have FW := F_degW (c := c) hr h0
  have cV := card_split c v0
  have dI := fun i hi => degW_one (c := c) hr h0 (i := i) hi
  have dZ := fun j hj => degW_zero (c := c) hr h0 (j := j) hj
  have d0 := degW_first (c := c) hr h0
  have cases : ∀ v, v = v0 ∨ v ∈ ones c v0 ∨ v ∈ zeros c v0 := by
    intro v
    by_cases h : v = v0
    · exact Or.inl h
    · by_cases h' : 0 < c v
      · exact Or.inr (Or.inl (mem_ones.2 ⟨h, h'⟩))
      · exact Or.inr (Or.inr (mem_zeros.2 ⟨h, h'⟩))
  set I := ones c v0
  set Z := zeros c v0
  have hM := mat01 r
  set n := Fintype.card V with hn'
  have gpos : 0 < g (n:ℝ) (((n+1)/5:ℕ):ℝ) := by
    have a1 : (1:ℝ) ≤ (((n+1)/5:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ (n+1)/5)
    have a2 : (((n+1)/5:ℕ):ℝ) + 2 ≤ n := by exact_mod_cast (by omega : (n+1)/5 + 2 ≤ n)
    unfold g
    have := pow_pos (by linarith : (0:ℝ) < n-1-(((n+1)/5:ℕ):ℝ)) 3
    exact mul_pos (mul_pos (by linarith) (by linarith)) this
  rcases Nat.eq_zero_or_pos #I with hI | hI
  · have : F (degW c r) = 0 := by
      rw [FW, card_eq_zero.1 hI]; simp [score, colZ]
    rw [this] at T1
    exact ⟨by linarith, fun h => by linarith⟩
  rcases Nat.eq_zero_or_pos #Z with hZ | hZ
  · have : F (degW c r) = 0 := by
      rw [FW, card_eq_zero.1 hZ]; simp [score, rowS]
    rw [this] at T1
    exact ⟨by linarith, fun h => by linarith⟩
  have B := score_bound (I := I) (Z := Z) hM hZ hI (by omega)
  rw [← FW, ← cV, show #Z+#I+2 = n+1 by omega] at B
  rcases B with B | ⟨B, B'⟩ | ⟨B, B'⟩
  · exact ⟨by linarith, fun h => by linarith⟩
  · -- all zeros before all ones
    have m1 : ∀ i ∈ I, ∀ j ∈ Z, mat r i j = 1 := by
      intro i hi j hj
      have := (sum_eq_zero_iff_of_nonneg fun i _ => by
        rcases hM i j with h | h <;> simp [h]).1 (B j hj) i hi
      linarith
    have x1 : ∀ i ∈ I, rowS Z (mat r) i = #Z := by
      intro i hi
      unfold rowS; rw [sum_congr rfl (m1 i hi)]; simp
    have dW : ∀ u ∈ I, ∀ v ∉ I, degW c r u - degW c r v = n - 1 - ((n+1)/5:ℕ) := by
      intro u hu v hv
      have cc : (n:ℝ) = #Z + #I + 1 := by exact_mod_cast cV
      rw [← B', cc]
      rcases cases v with h | h | h
      · rw [h, dI u hu, d0, x1 u hu]; ring
      · exact absurd h hv
      · rw [dI u hu, dZ v h, B v h, x1 u hu]; ring
    have FE : F (degW c r) = 2*g (n:ℝ) (((n+1)/5 : ℕ):ℝ) := by
      rw [FW]
      have cc : (n:ℝ) = #Z + #I + 1 := by exact_mod_cast cV
      unfold score
      rw [sum_eq_zero fun i hi => sum_eq_zero fun i' hi' => by rw [x1 i hi, x1 i' hi']; simp,
        sum_eq_zero (s := Z) fun i hi => sum_eq_zero fun i' hi' => by rw [B i hi, B i' hi']; simp,
        sum_congr rfl (g := fun _ => ∑ _j ∈ Z, ((#Z:ℝ)+0)^3) fun i hi =>
          sum_congr rfl fun j hj => by rw [x1 i hi, B j hj]]
      simp only [sum_const, nsmul_eq_mul]
      rw [sum_congr rfl (g := fun _ => (#Z:ℝ)^3) fun i hi => by rw [x1 i hi],
        sum_congr (s₁ := Z) rfl (g := fun _ => (0:ℝ)^3) fun j hj => by rw [B j hj]]
      simp only [sum_const, nsmul_eq_mul]
      rw [← B', cc]; unfold g; ring
    refine ⟨by linarith, fun h => Or.inl ?_⟩
    refine split_of (S := I) B' (by omega) (by omega) fun u hu v hv => ?_
    rw [← T2 (h.trans FE.symm) u v]; exact dW u hu v hv
  · -- all ones before all zeros
    have m0 : ∀ i ∈ I, ∀ j ∈ Z, mat r i j = 0 := by
      intro i hi j hj
      exact (sum_eq_zero_iff_of_nonneg fun j _ => by
        rcases hM i j with h | h <;> simp [h]).1 (B i hi) j hj
    have y1 : ∀ j ∈ Z, colZ I (mat r) j = #I := by
      intro j hj
      unfold colZ; rw [sum_congr rfl fun i hi => by rw [m0 i hi j hj]]; simp
    have dW : ∀ u ∈ Z, ∀ v ∉ Z, degW c r v - degW c r u = n - 1 - ((n+1)/5:ℕ) := by
      intro u hu v hv
      have cc : (n:ℝ) = #Z + #I + 1 := by exact_mod_cast cV
      rw [← B', cc]
      rcases cases v with h | h | h
      · rw [h, dZ u hu, d0, y1 u hu]; ring
      · rw [dI v h, dZ u hu, B v h, y1 u hu]; ring
      · exact absurd h hv
    have FE : F (degW c r) = 2*g (n:ℝ) (((n+1)/5 : ℕ):ℝ) := by
      rw [FW]
      have cc : (n:ℝ) = #Z + #I + 1 := by exact_mod_cast cV
      unfold score
      rw [sum_eq_zero fun i hi => sum_eq_zero fun i' hi' => by rw [B i hi, B i' hi']; simp,
        sum_eq_zero (s := Z) fun i hi => sum_eq_zero fun i' hi' => by rw [y1 i hi, y1 i' hi']; simp,
        sum_congr rfl (g := fun _ => ∑ _j ∈ Z, (0+(#I:ℝ))^3) fun i hi =>
          sum_congr rfl fun j hj => by rw [B i hi, y1 j hj]]
      simp only [sum_const, nsmul_eq_mul]
      rw [sum_congr rfl (g := fun _ => (0:ℝ)^3) fun i hi => by rw [B i hi],
        sum_congr (s₁ := Z) rfl (g := fun _ => (#I:ℝ)^3) fun j hj => by rw [y1 j hj]]
      simp only [sum_const, nsmul_eq_mul]
      rw [← B', cc]; unfold g; ring
    refine ⟨by linarith, fun h => Or.inr ?_⟩
    refine split_of (S := Z) B' (by omega) (by omega) fun u hu v hv => ?_
    have := T2 (h.trans FE.symm) v u
    rw [degR_compl, degR_compl]
    linarith [dW u hu v hv]

/-- **Theorem.** For a graph on `n ≥ 4` vertices and `k = ⌊(n+1)/5⌋`,
`∑_{u,w} |d_u - d_w|^3 ≤ 2k(n-k)(n-1-k)^3`. -/
theorem cubed_degree_differences_le (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ}
    (hV : Fintype.card V = n) (hn : 4 ≤ n) (hk : k = (n+1)/5) :
    ∑ u, ∑ w, |(G.degree u : ℤ) - G.degree w|^3 ≤ 2*k*(n-k)*(n-1-k)^3 := by
  subst hV hk
  have h := (main_real G hn).1
  unfold F g at h
  simp only [degR_eq] at h
  have : ((∑ u, ∑ w, |(G.degree u : ℤ) - G.degree w|^3 : ℤ):ℝ)
      ≤ ((2*((Fintype.card V+1)/5:ℕ)*(Fintype.card V-((Fintype.card V+1)/5:ℕ))
        *(Fintype.card V-1-((Fintype.card V+1)/5:ℕ))^3 : ℤ):ℝ) := by
    generalize (Fintype.card V+1)/5 = k at h ⊢
    push_cast
    linarith
  exact_mod_cast this

/-- **Theorem.** Equality holds exactly for the complete split graph with `k` dominating vertices and its
complement. -/
theorem cubed_degree_differences_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ}
    (hV : Fintype.card V = n) (hn : 4 ≤ n) (hk : k = (n+1)/5) :
    ∑ u, ∑ w, |(G.degree u : ℤ) - G.degree w|^3 = 2*k*(n-k)*(n-1-k)^3 ↔ IsSplit G k ∨ IsSplit Gᶜ k := by
  subst hV hk
  have key : ∑ u, ∑ w, |(G.degree u : ℤ) - G.degree w|^3 = 2*((Fintype.card V+1)/5:ℕ)
      *(Fintype.card V-((Fintype.card V+1)/5:ℕ))*(Fintype.card V-1-((Fintype.card V+1)/5:ℕ))^3
      ↔ F (degR G) = 2*g (Fintype.card V : ℝ) (((Fintype.card V+1)/5 : ℕ):ℝ) := by
    generalize (Fintype.card V+1)/5 = k
    unfold F g
    simp only [degR_eq]
    rw [← Int.cast_inj (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  rw [key]
  refine ⟨(main_real G hn).2, ?_⟩
  rintro (h | h)
  · exact F_split h
  · rw [← F_compl]; exact F_split h

/-- The bound is attained. -/
theorem exists_split {n k : ℕ} (hV : Fintype.card V = n) (hk : k ≤ n) : ∃ G : SimpleGraph V, IsSplit G k := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := k) (by rw [card_univ, hV]; exact hk)
  refine ⟨SimpleGraph.fromRel fun u w => u ∈ S ∨ w ∈ S, S, hS, fun u w => ?_⟩
  rw [SimpleGraph.fromRel_adj]
  tauto

end UnevenGraph

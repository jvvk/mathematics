import LeanProofs.CubeTiling.Clusters

/-!
# A constant proportion of all trees is legal (Section 3.1)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

variable {V : Type} [Fintype V] {μ : V → V}

/-- All edges join opposite cells. -/
def Mat (μ : V → V) (p : V → Option V) : Prop := ∀ x y, p x = some y → y = μ x ∧ p y = none

theorem Mat.acyc {p : V → Option V} (h : Mat μ p) : Acyc p := by
  refine ⟨fun a => ⟨a, fun b hb => ⟨b, fun c hc => ?_⟩⟩⟩
  have := (h a b hb).2
  rw [hc] at this; cases this

theorem avoid_count (hμ : IsPairing μ) (J : Finset V) : ∀ p : V → Option V, Mat μ p →
    (∀ v ∈ J, μ v ∉ J) → (∀ v ∈ J, p v = none ∧ p (μ v) = none) → #J + #(edges p) < Fintype.card V →
    (#((rootedTrees V).filter fun q => Ext p q ∧ ∀ v ∈ J, q v ≠ some (μ v) ∧ q (μ v) ≠ some v) : ℝ) =
      (Fintype.card V : ℝ) ^ (Fintype.card V - 1 - #(edges p)) * (1 - 2 / Fintype.card V) ^ #J := by
  induction J using Finset.induction_on with
  | empty =>
    intro p hp _ _ hc
    simp only [Finset.notMem_empty, false_imp_iff, implies_true, and_true, Finset.card_empty, pow_zero, mul_one]
    rw [card_ext hp.acyc (by simpa using hc)]
    push_cast; rfl
  | insert w J hw ih =>
    intro p hp hJ hpJ hc
    rw [Finset.card_insert_of_notMem hw] at hc ⊢
    have hw1 := hpJ w (mem_insert_self _ _)
    have hww := hμ.ne w
    have hJ' : ∀ v ∈ J, μ v ∉ J := fun v hv h => hJ v (mem_insert_of_mem hv) (mem_insert_of_mem h)
    have hne : ∀ v ∈ J, v ≠ w ∧ v ≠ μ w ∧ μ v ≠ w ∧ μ v ≠ μ w := fun v hv => by
      have h1 : v ≠ w := fun e => hw (e ▸ hv)
      have h2 : μ v ≠ w := fun e => hJ v (mem_insert_of_mem hv) (e ▸ mem_insert_self _ _)
      exact ⟨h1, fun e => h2 (by rw [e, hμ.invol]), h2, fun e => h1 (by rw [← hμ.invol v, e, hμ.invol])⟩
    have hbase := ih p hp hJ' (fun v hv => hpJ v (mem_insert_of_mem hv)) (by omega)
    -- adding one edge
    have hadd : ∀ a b, p a = none → p b = none → b = μ a → a ≠ b → (∀ v ∈ J, v ≠ a ∧ μ v ≠ a) →
        (#((rootedTrees V).filter fun q => Ext (Function.update p a (some b)) q ∧
          ∀ v ∈ J, q v ≠ some (μ v) ∧ q (μ v) ≠ some v) : ℝ) =
        (Fintype.card V : ℝ) ^ (Fintype.card V - 1 - (#(edges p) + 1)) * (1 - 2 / Fintype.card V) ^ #J := by
      intro a b ha hb hab hne' hJa
      have he : edges (Function.update p a (some b)) = insert a (edges p) := by
        ext x
        unfold edges
        rw [mem_filter, mem_insert, mem_filter]
        by_cases hx : x = a
        · subst hx; simp
        · simp [Function.update_of_ne hx, hx]
      have hcard : #(edges (Function.update p a (some b))) = #(edges p) + 1 := by
        rw [he, Finset.card_insert_of_notMem]
        unfold edges
        rw [mem_filter]; exact fun h => h.2 ha
      rw [← hcard]
      refine ih _ (fun x y hxy => ?_) hJ' (fun v hv => ?_) (by omega)
      · by_cases hx : x = a
        · subst hx
          rw [Function.update_self] at hxy
          cases hxy
          exact ⟨hab, by rw [Function.update_of_ne (Ne.symm hne')]; exact hb⟩
        · rw [Function.update_of_ne hx] at hxy
          obtain ⟨h1, h2⟩ := hp x y hxy
          have hya : y ≠ a := by
            rintro rfl
            have : x = b := by rw [hab, h1, hμ.invol]
            rw [this, hb] at hxy; cases hxy
          exact ⟨h1, by rw [Function.update_of_ne hya]; exact h2⟩
      · obtain ⟨h1, h2⟩ := hJa v hv
        rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hpJ v (mem_insert_of_mem hv)
    have h1 := hadd w (μ w) hw1.1 hw1.2 rfl (Ne.symm hww) fun v hv => ⟨(hne v hv).1, (hne v hv).2.2.1⟩
    have h2 := hadd (μ w) w hw1.2 hw1.1 (hμ.invol w).symm hww fun v hv => ⟨(hne v hv).2.1, (hne v hv).2.2.2⟩
    let P : (V → Option V) → Prop := fun q => ∀ v ∈ J, q v ≠ some (μ v) ∧ q (μ v) ≠ some v
    let X := (rootedTrees V).filter fun q => Ext p q ∧ P q
    let Y := (rootedTrees V).filter fun q => Ext p q ∧ ∀ v ∈ insert w J, q v ≠ some (μ v) ∧ q (μ v) ≠ some v
    let X1 := (rootedTrees V).filter fun q => Ext (Function.update p w (some (μ w))) q ∧ P q
    let X2 := (rootedTrees V).filter fun q => Ext (Function.update p (μ w) (some w)) q ∧ P q
    have hX : X = Y ∪ (X1 ∪ X2) := by
      ext q
      simp only [X, Y, X1, X2, P, mem_union, mem_filter, Finset.forall_mem_insert, ext_update_iff hw1.1,
        ext_update_iff hw1.2]
      tauto
    have hd1 : Disjoint X1 X2 := by
      rw [Finset.disjoint_left]
      intro q hq hq'
      obtain ⟨a1, a2, -⟩ := mem_filter.1 hq
      obtain ⟨-, b2, -⟩ := mem_filter.1 hq'
      obtain ⟨o, H⟩ := mem_rooted.1 a1
      have c1 := ((ext_update_iff hw1.1).1 a2).2
      have c2 := ((ext_update_iff hw1.2).1 b2).2
      exact H.not_le_parent c1 (Le.parent c2)
    have hd2 : Disjoint Y (X1 ∪ X2) := by
      rw [Finset.disjoint_left]
      intro q hq hq'
      have a := (mem_filter.1 hq).2.2 w (mem_insert_self _ _)
      rcases mem_union.1 hq' with h | h
      · exact a.1 ((ext_update_iff hw1.1).1 (mem_filter.1 h).2.1).2
      · exact a.2 ((ext_update_iff hw1.2).1 (mem_filter.1 h).2.1).2
    have hsum : (#X : ℝ) = #Y + (#X1 + #X2) := by
      rw [hX, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]; push_cast; ring
    have e0 : (#X : ℝ) = _ := hbase
    have e1 : (#X1 : ℝ) = _ := h1
    have e2 : (#X2 : ℝ) = _ := h2
    change (#Y : ℝ) = _
    have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
    have hpow : (Fintype.card V : ℝ) ^ (Fintype.card V - 1 - #(edges p)) =
        (Fintype.card V : ℝ) ^ (Fintype.card V - 1 - (#(edges p) + 1)) * Fintype.card V := by
      rw [← pow_succ]; congr 1; omega
    rw [e0, e1, e2, hpow] at hsum
    rw [hpow, pow_succ]
    have : (Fintype.card V : ℝ) * (1 - 2 / Fintype.card V) = Fintype.card V - 2 := by field_simp
    linear_combination -hsum - (Fintype.card V : ℝ) ^ (Fintype.card V - 1 - (#(edges p) + 1)) *
      (1 - 2 / Fintype.card V) ^ #J * this

/-- No edge of the tree joins opposite cells. -/
def NoOpp (μ : V → V) (q : V → Option V) : Prop := ∀ v, q v ≠ some (μ v)

/-- A set with one cell from each opposite pair. -/
theorem exists_half_set (hμ : IsPairing μ) : ∃ J : Finset V, 2 * #J = Fintype.card V ∧ (∀ v ∈ J, μ v ∉ J) ∧
    ∀ v, v ∈ J ∨ μ v ∈ J := by
  obtain ⟨J, -, h1, h2⟩ := exists_outer hμ (univ : Finset V)
  rw [Finset.card_univ] at h1
  have hinj : Function.Injective μ := fun a b h => by rw [← hμ.invol a, h, hμ.invol]
  have hd : Disjoint J (J.image μ) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv'
    exact h2 u hu hv
  have hc : #(J ∪ J.image μ) = 2 * #J := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hinj]; ring
  have hall : J ∪ J.image μ = univ := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (hc ▸ h1))
  refine ⟨J, by rw [← hc, hall, Finset.card_univ], h2, fun v => ?_⟩
  rcases mem_union.1 (hall ▸ mem_univ v : v ∈ J ∪ J.image μ) with hv | hv
  · exact Or.inl hv
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    exact Or.inr (by rw [hμ.invol]; exact hu)

theorem pairing_even (hμ : IsPairing μ) : ∃ m, Fintype.card V = 2 * m := by
  obtain ⟨J, h, -⟩ := exists_half_set hμ
  exact ⟨#J, h.symm⟩

/-- The exact number of rooted trees without an edge that joins opposite cells. -/
theorem legal_exact (hμ : IsPairing μ) (hN : 2 ≤ Fintype.card V) :
    (#((rootedTrees V).filter (NoOpp μ)) : ℝ) =
      (Fintype.card V : ℝ) ^ (Fintype.card V - 1) * (1 - 2 / Fintype.card V) ^ (Fintype.card V / 2) := by
  obtain ⟨J, hJ, h2, hall⟩ := exists_half_set hμ
  have he : edges (fun _ : V => (none : Option V)) = ∅ := by simp [edges]
  have := avoid_count hμ J (fun _ => none) (fun x y h => by cases h) h2 (fun _ _ => ⟨rfl, rfl⟩)
    (by rw [he, Finset.card_empty]; omega)
  rw [he, Finset.card_empty, Nat.sub_zero] at this
  have hset : ((rootedTrees V).filter fun q => Ext (fun _ => none) q ∧ ∀ v ∈ J, q v ≠ some (μ v) ∧
      q (μ v) ≠ some v) = (rootedTrees V).filter (NoOpp μ) := by
    refine Finset.filter_congr fun q _ => ⟨fun h v => ?_, fun h => ⟨fun v u e => (by cases e), fun v _ =>
      ⟨h v, fun e => h (μ v) (by rw [e, hμ.invol])⟩⟩⟩
    rcases hall v with hv | hv
    · exact (h.2 v hv).1
    · have := (h.2 _ hv).2
      rwa [hμ.invol] at this
  rw [hset] at this
  rw [this, show Fintype.card V / 2 = #J by omega]

theorem legal_many (hμ : IsPairing μ) (hN : 4 ≤ Fintype.card V) :
    exp (-2) * (Fintype.card V : ℝ) ^ (Fintype.card V - 1) ≤ #((rootedTrees V).filter (NoOpp μ)) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = 2 * m := pairing_even hμ
  rw [legal_exact hμ (by omega), mul_comm]
  have hN' : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  gcongr
  have hx : (0 : ℝ) < 1 - 2 / Fintype.card V := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h3 : exp (-(4 / Fintype.card V)) ≤ 1 - 2 / Fintype.card V := by
    rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) hx]
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [← one_div, div_le_iff₀ hx]
    have : (4 : ℝ) / Fintype.card V ≤ 1 := by rw [div_le_one (by linarith)]; exact hN'
    have h0 : (0 : ℝ) < 4 / Fintype.card V := by positivity
    have : (2 : ℝ) / Fintype.card V = 4 / Fintype.card V / 2 := by ring
    rw [this]; nlinarith
  have hJ : 2 * (Fintype.card V / 2) = Fintype.card V := by omega
  calc exp (-2) = exp (-(4 / Fintype.card V)) ^ (Fintype.card V / 2) := by
        rw [← Real.exp_nat_mul]; congr 1
        have : (Fintype.card V : ℝ) = 2 * ((Fintype.card V / 2 : ℕ) : ℝ) := by exact_mod_cast hJ.symm
        have hJ0 : ((Fintype.card V / 2 : ℕ) : ℝ) ≠ 0 := by intro h; rw [h] at this; linarith
        rw [this]; field_simp; ring
    _ ≤ _ := by gcongr

end CubeTiling

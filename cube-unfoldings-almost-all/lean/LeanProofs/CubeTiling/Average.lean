import LeanProofs.CubeTiling.Fixed
import LeanProofs.CubeTiling.Select
import LeanProofs.CubeTiling.ChainMany

/-!
# Groups from pendant chains, and averaging over the hidden partners
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset RandomTree.Colour Real
open scoped Classical

variable {V : Type} [Fintype V]

/-- Averaging over orbits. -/
theorem orbit_avg {Ω G : Type} [Group G] [Fintype G] (Hs : Finset Ω) (g : Ω → G → Ω)
    (h1 : ∀ σ ∈ Hs, ∀ τ, g σ τ ∈ Hs) (h2 : ∀ σ ∈ Hs, ∀ τ τ', g (g σ τ) τ' = g σ (τ * τ'))
    (h3 : ∀ σ ∈ Hs, g σ 1 = σ) (A B : Ω → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (h4 : ∀ σ ∈ Hs, A σ → (#(univ.filter fun τ => B (g σ τ)) : ℝ) ≤ δ * Fintype.card G) :
    (#(Hs.filter fun σ => A σ ∧ B σ) : ℝ) ≤ δ * #Hs := by
  let X := Hs.filter fun σ => A σ ∧ B σ
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have e1 : ∀ τ, #(Hs.filter fun σ => g σ τ ∈ X) = #X := by
    intro τ
    refine Finset.card_bij (fun σ _ => g σ τ) (fun σ hσ => (mem_filter.1 hσ).2) ?_ ?_
    · intro σ hσ σ' hσ' e
      have a := (mem_filter.1 hσ).1
      have b := (mem_filter.1 hσ').1
      rw [← h3 σ a, ← h3 σ' b, ← mul_inv_cancel τ, ← h2 σ a, ← h2 σ' b, e]
    · intro σ hσ
      have a := (mem_filter.1 hσ).1
      have e : g (g σ τ⁻¹) τ = σ := by rw [h2 σ a, inv_mul_cancel, h3 σ a]
      exact ⟨g σ τ⁻¹, mem_filter.2 ⟨h1 σ a _, by rw [e]; exact hσ⟩, e⟩
  have e2 : ∀ σ ∈ Hs, (#(univ.filter fun τ => g σ τ ∈ X) : ℝ) ≤ δ * Fintype.card G := by
    intro σ hσ
    rcases (univ.filter fun τ => g σ τ ∈ X).eq_empty_or_nonempty with h | ⟨τ1, hτ⟩
    · rw [h]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨-, h5⟩ := mem_filter.1 hτ
    obtain ⟨a1, a2, -⟩ := mem_filter.1 h5
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun τ => τ1⁻¹ * τ) ?_ ?_)) (h4 _ a1 a2)
    · intro τ hτ'
      have := (mem_filter.1 (mem_filter.1 (mem_coe.1 hτ')).2).2.2
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [h2 σ hσ, mul_inv_cancel_left]; exact this
    · exact fun a _ b _ e => mul_left_cancel e
  have e3 : ∑ τ : G, #(Hs.filter fun σ => g σ τ ∈ X) = ∑ σ ∈ Hs, #(univ.filter fun τ => g σ τ ∈ X) := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  rw [Finset.sum_congr rfl fun τ _ => e1 τ, Finset.sum_const, Finset.card_univ, smul_eq_mul] at e3
  have e4 : (Fintype.card G : ℝ) * #X ≤ #Hs * (δ * Fintype.card G) := by
    have : (Fintype.card G : ℝ) * #X = ∑ σ ∈ Hs, (#(univ.filter fun τ => g σ τ ∈ X) : ℝ) := by
      exact_mod_cast e3
    rw [this, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ e2
  change (#X : ℝ) ≤ _
  refine le_of_mul_le_mul_left ?_ hG
  linarith

/-- A frame at any facet. -/
theorem exists_frame {μ : V → V} (hμ : IsPairing μ) (o : V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card V = 2 * (Fintype.card ι + 1)) : ∃ f : V → ι → ℤ, IsFrame μ o f := by
  have hinj : Function.Injective μ := fun a b h => by rw [← hμ.invol a, h, hμ.invol]
  obtain ⟨T, -, h1, h2⟩ := exists_outer hμ (univ : Finset V)
  rw [Finset.card_univ] at h1
  have hd : Disjoint T (T.image μ) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv'
    exact h2 u hu hv
  have hc : #(T ∪ T.image μ) = 2 * #T := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hinj]; ring
  have hall : T ∪ T.image μ = univ := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (hc ▸ h1))
  have hor : ∀ v, v ∉ T → μ v ∈ T := fun v hv => by
    rcases mem_union.1 (hall ▸ mem_univ v : v ∈ T ∪ T.image μ) with h | h
    · exact absurd h hv
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 h; rw [hμ.invol]; exact hu
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ T, s = o ∨ s = μ o := by
    by_cases h : o ∈ T
    · exact ⟨o, h, Or.inl rfl⟩
    · exact ⟨μ o, hor o h, Or.inr rfl⟩
  have hT : #T = Fintype.card ι + 1 := by
    have : 2 * #T = Fintype.card V := by rw [← hc, hall, Finset.card_univ]
    omega
  have hcard : Fintype.card ↥(T.erase s) = Fintype.card ι := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hs, hT]; rfl
  let e : ↥(T.erase s) ≃ ι := Fintype.equivOfCardEq hcard
  let f : V → ι → ℤ := fun v => if h : v ∈ T.erase s then Pi.single (e ⟨v, h⟩) 1 else
    if h : μ v ∈ T.erase s then Pi.single (e ⟨μ v, h⟩) (-1) else 0
  have hnot : ∀ v, v ∈ T.erase s → μ v ∉ T.erase s := fun v h h' =>
    h2 v (mem_of_mem_erase h) (mem_of_mem_erase h')
  have hs2 : ∀ v, v = s ∨ v = μ s ↔ v = o ∨ v = μ o := by
    intro v
    rcases hs' with rfl | rfl
    · rfl
    · rw [hμ.invol]; exact or_comm
  have hz : ∀ v, v = o ∨ v = μ o → v ∉ T.erase s ∧ μ v ∉ T.erase s := by
    intro v hv
    rcases (hs2 v).2 hv with rfl | rfl
    · exact ⟨Finset.notMem_erase _ _, fun h => h2 _ hs (mem_of_mem_erase h)⟩
    · rw [hμ.invol]; exact ⟨fun h => h2 _ hs (mem_of_mem_erase h), Finset.notMem_erase _ _⟩
  have hnz : ∀ v, v ≠ o → v ≠ μ o → v ∈ T.erase s ∨ μ v ∈ T.erase s := by
    intro v a b
    have hv : ¬ (v = s ∨ v = μ s) := fun h => ((hs2 v).1 h).elim a b
    push Not at hv
    by_cases h : v ∈ T
    · exact Or.inl (mem_erase.2 ⟨hv.1, h⟩)
    · exact Or.inr (mem_erase.2 ⟨fun e => hv.2 (by rw [← e, hμ.invol]), hor v h⟩)
  refine ⟨f, ?_, fun v => ?_, fun v a b => ?_, fun v w a b h => ?_⟩
  · obtain ⟨a, b⟩ := hz o (Or.inl rfl)
    simp only [f, dif_neg a, dif_neg b]
  · by_cases h : v ∈ T.erase s
    · have h' := hnot v h
      simp only [f, dif_neg h', dif_pos h, hμ.invol]
      rw [← Pi.single_neg]
    · by_cases h' : μ v ∈ T.erase s
      · simp only [f, dif_neg h, dif_pos h']
        rw [← Pi.single_neg, neg_neg]
      · simp only [f, dif_neg h, dif_neg h', hμ.invol, neg_zero]
  · rcases hnz v a b with h | h
    · exact ⟨e ⟨v, h⟩, 1, Or.inl rfl, by simp only [f, dif_pos h]⟩
    · exact ⟨e ⟨μ v, h⟩, -1, Or.inr rfl, by
        simp only [f, dif_neg fun h' => hnot v h' h, dif_pos h]⟩
  · have hval : ∀ u, u ∈ T.erase s ∨ μ u ∈ T.erase s ∨ f u = 0 := fun u => by
      by_cases h1 : u ∈ T.erase s
      · exact Or.inl h1
      by_cases h2 : μ u ∈ T.erase s
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by simp only [f, dif_neg h1, dif_neg h2]))
    have hsing : ∀ (i j : ι) (x y : ℤ), x ≠ 0 → (Pi.single i x : ι → ℤ) = Pi.single j y → i = j ∧ x = y := by
      intro i j x y hx h
      have h1 := congrFun h i
      rw [Pi.single_eq_same] at h1
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same] at h1; exact ⟨rfl, h1⟩
      · rw [Pi.single_eq_of_ne hij] at h1; exact absurd h1 hx
    have hpos : ∀ u (h : u ∈ T.erase s), f u = Pi.single (e ⟨u, h⟩) 1 := fun u h => by simp only [f, dif_pos h]
    have hneg : ∀ u (h : μ u ∈ T.erase s), f u = Pi.single (e ⟨μ u, h⟩) (-1) := fun u h => by
      simp only [f, dif_neg fun h' => hnot u h' h, dif_pos h]
    rcases hnz v a b with hv | hv <;> rcases hval w with hw | hw | hw
    · rw [hpos v hv, hpos w hw] at h
      exact congrArg Subtype.val (e.injective (hsing _ _ _ _ (by norm_num) h).1)
    · rw [hpos v hv, hneg w hw] at h
      exact absurd (hsing _ _ _ _ (by norm_num) h).2 (by norm_num)
    · rw [hpos v hv, hw] at h
      have := congrFun h (e ⟨v, hv⟩); simp at this
    · rw [hneg v hv, hpos w hw] at h
      exact absurd (hsing _ _ _ _ (by norm_num) h).2 (by norm_num)
    · rw [hneg v hv, hneg w hw] at h
      exact hinj (congrArg Subtype.val (e.injective (hsing _ _ _ _ (by norm_num) h).1))
    · rw [hneg v hv, hw] at h
      have := congrFun h (e ⟨μ v, hv⟩); simp at this

/-! ### The groups -/

/-- `m` distinct elements of a set, chosen from the set alone. -/
theorem exists_pick (V : Type) [Nonempty V] (m : ℕ) : ∃ pick : Finset V → Fin m → V, ∀ J, m ≤ #J →
    Function.Injective (pick J) ∧ ∀ i, pick J i ∈ J := by
  have : ∀ J : Finset V, ∃ f : Fin m → V, m ≤ #J → Function.Injective f ∧ ∀ i, f i ∈ J := by
    intro J
    by_cases h : m ≤ #J
    · refine ⟨fun i => (J.equivFin.symm (Fin.castLE h i)).1, fun _ => ⟨fun i j e => ?_, fun i => ?_⟩⟩
      · exact Fin.castLE_injective h (J.equivFin.symm.injective (Subtype.ext e))
      · exact (J.equivFin.symm _).2
    · exact ⟨fun _ => Classical.arbitrary V, fun h' => absurd h' h⟩
  choose pick h using this
  exact ⟨pick, h⟩

/-- Two disjoint sets of chains: middles `U` of the first, ends `E` of the second. -/
structure Split (q : V → Option V) (lf : V → V) (U E : Finset V) (C1 C2 : Finset (V × V × V)) : Prop where
  c1 : ∀ t ∈ C1, Chn q t
  c2 : ∀ t ∈ C2, Chn q t
  disj : Disjoint C1 C2
  u : U = C1.image fun t => t.2.1
  e : E = C2.image fun t => t.2.2
  lf : ∀ t ∈ C1, lf t.2.1 = t.2.2

namespace Split
variable {q : V → Option V} {lf : V → V} {U E : Finset V} {C1 C2 : Finset (V × V × V)}
  (P : Split q lf U E C1 C2)
include P

theorem mid {x : V} (h : x ∈ U) : ∃ a, (a, x, lf x) ∈ C1 := by
  rw [P.u] at h
  obtain ⟨⟨a, x', l⟩, ht, rfl⟩ := mem_image.1 h
  have := P.lf _ ht
  dsimp only at this ⊢
  exact ⟨a, this ▸ ht⟩

theorem fin {y : V} (h : y ∈ E) : ∃ a b, (a, b, y) ∈ C2 := by
  rw [P.e] at h
  obtain ⟨⟨a, b, l⟩, ht, rfl⟩ := mem_image.1 h
  exact ⟨a, b, ht⟩

theorem lf_inj : Set.InjOn lf U := by
  intro x hx y hy e
  obtain ⟨a, h1⟩ := P.mid (mem_coe.1 hx)
  obtain ⟨b, h2⟩ := P.mid (mem_coe.1 hy)
  exact congrArg (fun t => t.2.1) ((P.c1 _ h1).ext_l (P.c1 _ h2) e)

theorem x_ne {x : V} (h : x ∈ U) : x ≠ lf x := by
  obtain ⟨a, h1⟩ := P.mid h
  exact (P.c1 _ h1).x_ne_l (P.c1 _ h1)

theorem lf_ne_mid {x y : V} (h : x ∈ U) (h' : y ∈ U) : lf x ≠ y := by
  obtain ⟨a, h1⟩ := P.mid h
  obtain ⟨b, h2⟩ := P.mid h'
  exact ((P.c1 _ h2).x_ne_l (P.c1 _ h1)).symm

theorem notE {x : V} (h : x ∈ U) : x ∉ E ∧ lf x ∉ E := by
  obtain ⟨a, h1⟩ := P.mid h
  refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> obtain ⟨b, c, h2⟩ := P.fin h'
  · exact (P.c1 _ h1).x_ne_l (P.c2 _ h2) rfl
  · have := (P.c1 _ h1).ext_l (P.c2 _ h2) rfl
    exact Finset.disjoint_left.1 P.disj h1 (this ▸ h2)

/-- **The groups.** -/
theorem grp {μ : V → V} (hμ : IsPairing μ) {m : ℕ} {x : Fin m → V} (hx : Function.Injective x)
    (hU : ∀ i, x i ∈ U) (h1 : ∀ i, μ (x i) ∈ E) (h2 : ∀ i, μ (lf (x i)) ∈ E) :
    ∃ a b c : Fin m → V, Grp q μ x (lf ∘ x) (μ ∘ x) (μ ∘ lf ∘ x) a b c ∧ Function.Injective a ∧
      Function.Injective b ∧ Function.Injective c := by
  have hinj : Function.Injective μ := fun a b h => by rw [← hμ.invol a, h, hμ.invol]
  choose a ha using fun i => P.mid (hU i)
  choose a' b hb using fun i => P.fin (h1 i)
  choose a'' c hc using fun i => P.fin (h2 i)
  have A := fun i => P.c1 _ (ha i)
  have B := fun i => P.c2 _ (hb i)
  have C := fun i => P.c2 _ (hc i)
  have hne : ∀ {t t'}, t ∈ C1 → t' ∈ C2 → t ≠ t' := fun h h' e => Finset.disjoint_left.1 P.disj h (e ▸ h')
  refine ⟨a, b, c, ⟨fun i => (A i).px, fun i => (A i).pl, fun i => (B i).pl, fun i => (C i).pl,
    fun i => (A i).cx, fun i => (A i).cl, fun i => (B i).cl, fun i => (C i).cl, fun i => rfl, fun i => rfl, hx,
    fun i j => (A i).a_ne_x (A j), fun i j e => hne (ha j) (hb i) ((A j).ext_x (B i) e.symm),
    fun i j e => hne (ha j) (hc i) ((A j).ext_x (C i) e.symm)⟩, fun i j e => ?_, fun i j e => ?_, fun i j e => ?_⟩
  · exact hx (congrArg (fun t => t.2.1) ((A i).ext_a (A j) e))
  · exact hx (hinj (congrArg (fun t => t.2.2) ((B i).ext_x (B j) e)))
  · exact hx (P.lf_inj (mem_coe.2 (hU i)) (mem_coe.2 (hU j))
      (hinj (congrArg (fun t => t.2.2) ((C i).ext_x (C j) e))))

end Split

theorem mv_one {m : ℕ} (y : Fin m → V) : mv y 1 = 1 := by
  ext v
  by_cases h : ∃ i, v = y i
  · obtain ⟨i, rfl⟩ := h
    by_cases hy : Function.Injective y
    · rw [mv_y hy]; rfl
    · rw [mv, dif_neg hy]
  · push Not at h
    rw [mv_ne y 1 h]; rfl

theorem mv_mul {m : ℕ} {y : Fin m → V} (hy : Function.Injective y) (τ τ' : Equiv.Perm (Fin m)) :
    mv (y ∘ τ) τ' * mv y τ = mv y (τ * τ') := by
  have hy' : Function.Injective (y ∘ τ) := hy.comp τ.injective
  ext v
  rw [Equiv.Perm.mul_apply]
  by_cases h : ∃ i, v = y i
  · obtain ⟨i, rfl⟩ := h
    rw [mv_y hy, mv_y hy]
    exact mv_y hy' τ' i
  · push Not at h
    rw [mv_ne y τ h, mv_ne y _ h]
    exact mv_ne (y ∘ τ) τ' fun i => h (τ i)

end CubeTiling

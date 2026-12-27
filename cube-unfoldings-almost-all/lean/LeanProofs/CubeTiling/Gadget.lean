import LeanProofs.CubeTiling.Cover
import LeanProofs.CubeTiling.Supply

/-!
# The steps in the construction of the reserve (Section 6)

A position of a gadget needs two groups: one switch between `p` and the neighbour, one between `q`
and the dummy. The near ends of both switches move with one free variable `j`, so that eight
expressions have to be placed. This is shorter than using intermediate slots.
-/

set_option linter.unusedSectionVars false

namespace CubeTiling

open Finset

variable {M m : ℕ} [NeZero M]

/-- What the deterministic part needs to know about the unused slots `H` and the groups. -/
structure Env (R : ZMod M → ℝ) (r ω : ℝ) (H : Finset (ZMod M)) (A B : Fin m → ZMod M)
    (E0 μ : ℝ) : Prop where
  reg : Reg R r ω
  r0 : 0 < r
  r1 : r ≤ 1
  Hrep : ∀ h ∈ H, rep h = h
  far : (#(univ.filter fun z => R z = 1 ∧ rep z ∉ H) : ℝ) ≤ E0
  Ane : ∀ i, A i ≠ -1
  Bout : ∀ i, rep (B i) ∉ H
  multB : ∀ g, (#(univ.filter fun i => B i = g) : ℝ) ≤ μ
  multAB : ∀ g, (#(univ.filter fun i => A i + B i = g) : ℝ) ≤ μ
  even : ∀ z : ZMod M, ∃ f, rep (2 * f) = rep z

namespace Env

variable {R : ZMod M → ℝ} {r ω : ℝ} {H : Finset (ZMod M)} {A B : Fin m → ZMod M} {E0 μ : ℝ}
variable (V : Env R r ω H A B E0 μ)
include V

theorem place {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → ℕ × ZMod M)
    (hφ : Function.Injective φ) (ha : ∀ i, (φ i).1 = 1 ∨ (φ i).1 = 2) (hc : Fintype.card ι ≤ 8)
    (F C : Finset (ZMod M)) (hC : C.Nonempty → Nonempty ι)
    (hF : 16 * (E0 + 2 * #F + #C) + 320 < (r ^ 8 - ω) * M) :
    ∃ z : ZMod M, z ∉ C ∧ (∀ i, rep (((φ i).1 : ZMod M) * z + (φ i).2) ∈ H ∧
        rep (((φ i).1 : ZMod M) * z + (φ i).2) ∉ F) ∧
      Function.Injective fun i => rep (((φ i).1 : ZMod M) * z + (φ i).2) := by
  classical
  let C' : Finset (ZMod M) := if h : Nonempty ι then
    C.image fun z => (φ (Classical.choice h)).1 * z + (φ (Classical.choice h)).2 else ∅
  let F' := (univ.filter fun z => R z = 1 ∧ rep z ∉ H) ∪ (F ∪ F.image (fun z => -1 - z)) ∪ C'
  have hC' : #C' ≤ #C := by
    simp only [C']; split_ifs
    · exact Finset.card_image_le
    · simp
  have h1 : (#F' : ℝ) ≤ E0 + 2 * #F + #C := by
    have h2 : (#F' : ℝ) ≤ #(univ.filter fun z => R z = 1 ∧ rep z ∉ H) + (#F + #F) + #C := by
      have h3 := Finset.card_union_le F (F.image fun z => -1 - z)
      have h4 : #(F.image fun z => -1 - z) ≤ #F := Finset.card_image_le
      have h5 := Finset.card_union_le (univ.filter fun z => R z = 1 ∧ rep z ∉ H)
        (F ∪ F.image (fun z => -1 - z))
      have h6 := Finset.card_union_le ((univ.filter fun z => R z = 1 ∧ rep z ∉ H) ∪
        (F ∪ F.image (fun z => -1 - z))) C'
      have : #F' ≤ #(univ.filter fun z => R z = 1 ∧ rep z ∉ H) + (#F + #F) + #C := by
        simp only [F']; omega
      exact_mod_cast this
    linarith [V.far]
  obtain ⟨z, hz1, hz2⟩ := supply V.reg V.r0.le V.r1 φ hφ ha hc F' (by linarith)
  refine ⟨z, fun hz => ?_, fun i => ?_, fun i j hij => ?_⟩
  · have hι := hC ⟨z, hz⟩
    refine (hz1 (Classical.choice hι)).2 (mem_union_right _ ?_)
    simp only [C', dif_pos hι]
    exact mem_image_of_mem _ hz
  · obtain ⟨a, b⟩ := hz1 i
    simp only [F', mem_union, mem_filter, mem_univ, true_and, not_or, not_and, not_not] at b
    refine ⟨b.1.1 a, fun h => ?_⟩
    rcases rep_or ((φ i).1 * z + (φ i).2 : ZMod M) with e | e
    · rw [e] at h; exact b.1.2.1 h
    · rw [e] at h; exact b.1.2.2 (mem_image.2 ⟨_, h, by ring⟩)
  · by_contra hne
    exact hz2 i j hne (rep_eq_iff.1 hij)

theorem pick (U : Finset (Fin m)) (VB VAB : Finset (ZMod M))
    (h : #U + μ * (#VB + #VAB) < m) : ∃ i, i ∉ U ∧ B i ∉ VB ∧ A i + B i ∉ VAB := by
  classical
  by_contra hcon
  push_neg at hcon
  have h1 : (univ : Finset (Fin m)) ⊆ U ∪ (VB.biUnion fun g => univ.filter fun i => B i = g) ∪
      (VAB.biUnion fun g => univ.filter fun i => A i + B i = g) := by
    intro i _
    simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
    by_cases a : i ∈ U
    · exact Or.inl (Or.inl a)
    · by_cases b : B i ∈ VB
      · exact Or.inl (Or.inr ⟨_, b, rfl⟩)
      · exact Or.inr ⟨_, hcon i a b, rfl⟩
  have h2 : (m : ℝ) ≤ #U + ∑ g ∈ VB, (#(univ.filter fun i => B i = g) : ℝ) +
      ∑ g ∈ VAB, (#(univ.filter fun i => A i + B i = g) : ℝ) := by
    have := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (add_le_add ((Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_biUnion_le))
        Finset.card_biUnion_le))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have h3 := Finset.sum_le_card_nsmul VB _ μ fun g _ => V.multB g
  have h4 := Finset.sum_le_card_nsmul VAB _ μ fun g _ => V.multAB g
  rw [nsmul_eq_mul] at h3 h4
  linarith

/-- The central group: `x = -1 - B - 2c`, with `c` outside a given set. -/
theorem centre (i : Fin m) (F C : Finset (ZMod M))
    (hF : 16 * (E0 + 2 * #F + #C) + 320 < (r ^ 8 - ω) * M) :
    ∃ c, c ∉ C ∧ rep (-1 - B i - 2 * c) ∈ H \ F ∧ rep (A i - (-1 - B i - 2 * c)) ∈ H \ F ∧
      rep (-1 - B i - 2 * c) ≠ rep (A i - (-1 - B i - 2 * c)) := by
  obtain ⟨c, h0, h1, h2⟩ := V.place (ι := Fin 2) ![(2, B i), (2, A i + B i + 1)]
    (by
      intro a b h
      have hne : B i ≠ A i + B i + 1 := fun h => V.Ane i (by linear_combination -h)
      fin_cases a <;> fin_cases b <;> simp_all [eq_comm])
    (by intro a; right; fin_cases a <;> rfl) (by simp) F C (fun _ => inferInstance) hF
  have e0 : rep (-1 - B i - 2 * c) = rep (((2 : ℕ) : ZMod M) * c + B i) := by
    rw [← rep_reflect]; congr 1; push_cast; ring
  have e1 : rep (A i - (-1 - B i - 2 * c)) = rep (((2 : ℕ) : ZMod M) * c + (A i + B i + 1)) := by
    congr 1; push_cast; ring
  refine ⟨c, h0, ?_, ?_, ?_⟩
  · rw [e0]; exact mem_sdiff.2 (h1 0)
  · rw [e1]; exact mem_sdiff.2 (h1 1)
  · rw [e0, e1]; exact fun h => absurd (h2 (a₁ := 0) (a₂ := 1) h) (by decide)

/-- One position of a gadget: two groups which use, besides six private slots, either the two slots
`p, q` of the position or the two slots `2k₁, 2k₂`, as we like. -/
theorem position (i0 : Fin m) (c k1 k2 : ZMod M) (F : Finset (ZMod M)) (U : Finset (Fin m))
    (hx : rep (-1 - B i0 - 2 * c) ∈ H) (hs : rep (2 * k1) ∈ H) (hd : rep (2 * k2) ∈ H)
    (hsF : rep (2 * k1) ∈ F) (hdF : rep (2 * k2) ∈ F) (hsd : rep (2 * k1) ≠ rep (2 * k2))
    (hc : c ≠ k1 - k2)
    (hF : 16 * (E0 + 2 * #F) + 320 < (r ^ 8 - ω) * M) (hU : (#U : ℝ) + 1 + 7 * μ < m) :
    ∃ (G : Finset (Fin m)) (p q : ZMod M) (P : Finset (ZMod M)), #G ≤ 2 ∧ Disjoint G U ∧
      #P ≤ 6 ∧ P ⊆ H \ F ∧ p ∈ H \ F ∧ q ∈ H \ F ∧ p ≠ q ∧ p ∉ P ∧ q ∉ P ∧
      Cov A B G (insert p (insert q P)) ∧
      Cov A B G (insert (rep (2 * k1)) (insert (rep (2 * k2)) P)) ∧
      ∃ t, cells (A i0) (B i0) (-1 - B i0 - 2 * c, t) =
        {rep (-1 - B i0 - 2 * c), rep (A i0 - (-1 - B i0 - 2 * c)), p, q} := by
  classical
  have hμ : 0 ≤ μ := (Nat.cast_nonneg _).trans (V.multB 0)
  have c2 : ∀ x y : ZMod M, (#({x, y} : Finset (ZMod M)) : ℝ) ≤ 2 := fun x y => by
    exact_mod_cast Finset.card_le_two
  have c3 : ∀ x y z : ZMod M, (#({x, y, z} : Finset (ZMod M)) : ℝ) ≤ 3 := fun x y z => by
    exact_mod_cast Finset.card_le_three
  have c4 : ∀ x y z w : ZMod M, (#({x, y, z, w} : Finset (ZMod M)) : ℝ) ≤ 4 := fun x y z w => by
    exact_mod_cast Finset.card_le_four
  obtain ⟨g1, u1, b1, ab1⟩ := V.pick U {-1 - k1 - c - k2} {-2 - 2 * k1, -2 - k1 - c - k2} (by
    have := mul_le_mul_of_nonneg_left (c2 (-2 - 2 * k1) (-2 - k1 - c - k2)) hμ
    rw [Finset.card_singleton]; push_cast; nlinarith)
  obtain ⟨g2, u2, b2, ab2⟩ := V.pick (insert g1 U)
    {c - 1 - k2 - k1, c - k2 + k1 + B g1, c + 1 - k2 + k1 + A g1 + B g1}
    {c - 2 - k2 - k1, c - 1 - k2 + k1 + B g1, c - k2 + k1 + A g1 + B g1, -2 - 2 * k2} (by
    have h1 := mul_le_mul_of_nonneg_left
      (c3 (c - 1 - k2 - k1) (c - k2 + k1 + B g1) (c + 1 - k2 + k1 + A g1 + B g1)) hμ
    have h2 := mul_le_mul_of_nonneg_left (c4 (c - 2 - k2 - k1) (c - 1 - k2 + k1 + B g1)
      (c - k2 + k1 + A g1 + B g1) (-2 - 2 * k2)) hμ
    have h3 : (#(insert g1 U) : ℝ) ≤ #U + 1 := by exact_mod_cast Finset.card_insert_le _ _
    rw [mul_add]; linarith)
  simp only [mem_singleton, mem_insert, not_or] at b1 ab1 u2 b2 ab2
  have nB : ∀ (i : Fin m) (z : ZMod M), rep z ∈ H → B i ≠ z ∧ B i ≠ -1 - z := fun i z hz =>
    ⟨fun h => V.Bout i (h ▸ hz), fun h => V.Bout i (by rw [h, rep_reflect]; exact hz)⟩
  let φ : Fin 8 → ℕ × ZMod M := ![(2, 0), (2, 2 * c), (1, k1), (1, -1 - k1 - B g1),
    (1, -2 - k1 - A g1 - B g1), (1, c + k2), (1, c + (-1 - k2 - B g2)),
    (1, c + (-2 - k2 - A g2 - B g2))]
  have hφ : Function.Injective φ := by
    have n01 : (0 : ZMod M) ≠ 2 * c := fun h => (nB i0 _ hx).2 (by linear_combination h)
    have n23 : k1 ≠ -1 - k1 - B g1 := fun h => (nB g1 _ hs).2 (by linear_combination h)
    have n24 : k1 ≠ -2 - k1 - A g1 - B g1 := fun h => ab1.1 (by linear_combination h)
    have n25 : k1 ≠ c + k2 := fun h => hc (by linear_combination -h)
    have n26 : k1 ≠ c + (-1 - k2 - B g2) := fun h => b2.1 (by linear_combination h)
    have n27 : k1 ≠ c + (-2 - k2 - A g2 - B g2) := fun h => ab2.1 (by linear_combination h)
    have n34 : -1 - k1 - B g1 ≠ -2 - k1 - A g1 - B g1 := fun h => V.Ane g1 (by linear_combination h)
    have n35 : -1 - k1 - B g1 ≠ c + k2 := fun h => b1 (by linear_combination -h)
    have n36 : -1 - k1 - B g1 ≠ c + (-1 - k2 - B g2) := fun h => b2.2.1 (by linear_combination h)
    have n37 : -1 - k1 - B g1 ≠ c + (-2 - k2 - A g2 - B g2) := fun h =>
      ab2.2.1 (by linear_combination h)
    have n45 : -2 - k1 - A g1 - B g1 ≠ c + k2 := fun h => ab1.2 (by linear_combination -h)
    have n46 : -2 - k1 - A g1 - B g1 ≠ c + (-1 - k2 - B g2) := fun h =>
      b2.2.2 (by linear_combination h)
    have n47 : -2 - k1 - A g1 - B g1 ≠ c + (-2 - k2 - A g2 - B g2) := fun h =>
      ab2.2.2.1 (by linear_combination h)
    have n56 : c + k2 ≠ c + (-1 - k2 - B g2) := fun h => (nB g2 _ hd).2 (by linear_combination h)
    have n57 : c + k2 ≠ c + (-2 - k2 - A g2 - B g2) := fun h =>
      ab2.2.2.2 (by linear_combination h)
    have n67 : c + (-1 - k2 - B g2) ≠ c + (-2 - k2 - A g2 - B g2) := fun h =>
      V.Ane g2 (by linear_combination h)
    have key : ∀ a b : Fin 8, a < b → φ a ≠ φ b := by
      intro a b hab h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      fin_cases a <;> fin_cases b <;> first
        | exact absurd hab (by decide)
        | (simp [φ] at h1; done)
        | exact n01 h2 | exact n23 h2 | exact n24 h2 | exact n25 h2 | exact n26 h2 | exact n27 h2
        | exact n34 h2 | exact n35 h2 | exact n36 h2 | exact n37 h2 | exact n45 h2 | exact n46 h2
        | exact n47 h2 | exact n56 h2 | exact n57 h2 | exact n67 h2
    intro a b h
    rcases lt_trichotomy a b with h' | h' | h'
    · exact absurd h (key a b h')
    · exact h'
    · exact absurd h.symm (key b a h')
  obtain ⟨j, -, hj, hinj⟩ := V.place φ hφ (by intro a; fin_cases a <;> simp [φ]) (by simp) F ∅
    (fun h => absurd h (by simp)) (by simpa using hF)
  let σ : Fin 8 → ZMod M := fun a => rep (((φ a).1 : ZMod M) * j + (φ a).2)
  have hσ : Function.Injective σ := hinj
  have e0 : rep (2 * j) = σ 0 := by simp [σ, φ]
  have e1 : rep (2 * (j + c)) = σ 1 := by simp [σ, φ, mul_add]
  have p1 : priv (A g1) (B g1) j k1 = ({2, 3, 4} : Finset (Fin 8)).image σ := by
    simp [σ, φ, priv, Finset.image_insert]
  have p2 : priv (A g2) (B g2) (j + c) k2 = ({5, 6, 7} : Finset (Fin 8)).image σ := by
    simp [σ, φ, priv, Finset.image_insert, add_assoc]
  have hmem : ∀ a, σ a ∈ H \ F := fun a => mem_sdiff.2 (hj a)
  have hout : ∀ s ∈ F, ∀ T : Finset (Fin 8), s ∉ T.image σ := fun s hs T h => by
    obtain ⟨a, _, rfl⟩ := mem_image.1 h
    exact (mem_sdiff.1 (hmem a)).2 hs
  have ne12 : g1 ≠ g2 := fun h => u2.1 h.symm
  have hG : Disjoint ({g1} : Finset (Fin m)) {g2} := by simpa using ne12
  have card3 : ∀ (s : ZMod M) (T : Finset (Fin 8)), #T = 3 → s ∉ T.image σ →
      #(insert s (T.image σ)) = 4 := fun s T hT hs => by
    rw [Finset.card_insert_of_notMem hs, Finset.card_image_of_injective _ hσ, hT]
  have hσT : ∀ a (T : Finset (Fin 8)), a ∉ T → σ a ∉ T.image σ := fun a T h h' => by
    obtain ⟨b, hb, e⟩ := mem_image.1 h'
    exact h (hσ e ▸ hb)
  have hTT : Disjoint (({2, 3, 4} : Finset (Fin 8)).image σ) (({5, 6, 7} : Finset (Fin 8)).image σ) :=
    (Finset.disjoint_image hσ).2 (by decide)
  have cov : ∀ s d : ZMod M, s ≠ d →
      s ∉ ({2, 3, 4} : Finset (Fin 8)).image σ → s ∉ ({5, 6, 7} : Finset (Fin 8)).image σ →
      d ∉ ({2, 3, 4} : Finset (Fin 8)).image σ → d ∉ ({5, 6, 7} : Finset (Fin 8)).image σ →
      (∃ o, cells (A g1) (B g1) o = insert s (({2, 3, 4} : Finset (Fin 8)).image σ)) →
      (∃ o, cells (A g2) (B g2) o = insert d (({5, 6, 7} : Finset (Fin 8)).image σ)) →
      Cov A B {g1, g2} (insert s (insert d (({2, 3, 4} : Finset (Fin 8)).image σ ∪
        ({5, 6, 7} : Finset (Fin 8)).image σ))) := by
    rintro s d hne s1 s2 d1 d2 ⟨o, ho⟩ ⟨o', ho'⟩
    have a1 := Cov.single (A := A) (B := B) g1 o (by rw [ho]; exact card3 _ _ (by decide) s1)
    have a2 := Cov.single (A := A) (B := B) g2 o' (by rw [ho']; exact card3 _ _ (by decide) d2)
    have a3 := a1.union a2 hG (by
      rw [ho, ho']
      simp only [Finset.disjoint_insert_left, Finset.disjoint_insert_right, mem_insert, not_or]
      exact ⟨⟨hne.symm, d1⟩, s2, hTT⟩)
    rw [ho, ho'] at a3
    have e : ({g1} ∪ {g2} : Finset (Fin m)) = {g1, g2} := rfl
    rw [e] at a3
    convert a3 using 1
    ext v; simp only [mem_insert, mem_union]; tauto
  refine ⟨{g1, g2}, σ 0, σ 1, ({2, 3, 4} : Finset (Fin 8)).image σ ∪
    ({5, 6, 7} : Finset (Fin 8)).image σ, Finset.card_le_two, ?_, ?_, ?_, hmem 0, hmem 1,
    hσ.ne (by decide), ?_, ?_, ?_, ?_, 2 * j, ?_⟩
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨u1, u2.2⟩
  · refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_image_of_injective _ hσ, Finset.card_image_of_injective _ hσ]; decide
  · intro v hv
    rcases mem_union.1 hv with h | h <;> obtain ⟨a, _, rfl⟩ := mem_image.1 h <;> exact hmem a
  · rw [mem_union, not_or]; exact ⟨hσT _ _ (by decide), hσT _ _ (by decide)⟩
  · rw [mem_union, not_or]; exact ⟨hσT _ _ (by decide), hσT _ _ (by decide)⟩
  · refine cov _ _ (hσ.ne (by decide)) (hσT _ _ (by decide)) (hσT _ _ (by decide))
      (hσT _ _ (by decide)) (hσT _ _ (by decide)) ⟨(j - k1 - 1 - B g1, 2 * j), ?_⟩
      ⟨(j + c - k2 - 1 - B g2, 2 * (j + c)), ?_⟩
    · rw [switch_left, p1, e0]
    · rw [switch_left, p2, e1]
  · refine cov _ _ hsd (hout _ hsF _) (hout _ hsF _) (hout _ hdF _) (hout _ hdF _)
      ⟨(j - k1 - 1 - B g1, -1 - 2 * k1), ?_⟩ ⟨(j + c - k2 - 1 - B g2, -1 - 2 * k2), ?_⟩
    · rw [switch_right, p1]
    · rw [switch_right, p2]
  · rw [cells_eq, e0]
    congr 3
    rw [← e1, ← rep_reflect]
    congr 2; ring

end Env

end CubeTiling

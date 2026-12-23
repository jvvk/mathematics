/-
Lemma 6.1: with high probability every exception of a successful labelling of the shape of
Proposition 5.2 is a vertex of `Y` with a number at most `W`.
-/
import LeanProofs.SlaterSeq.ShapeRandom
import LeanProofs.SlaterSeq.Split

namespace SlaterSeq

open Finset Classical

variable {X Y H U : Finset ℤ} {N g : ℤ} {q : ℕ} {c C : ℝ}

/-- The slot whose clean random edge would repeat the length of the pair `z`. -/
def dst (f : ℤ → ℤ) (u : ℤ) (z : ℤ × ℤ) : ℤ := len f z + u

/-- The pair `z` conflicts with a clean edge in row `dst f u z`. -/
structure Conf (X Y H : Finset ℤ) (N : ℤ) (M : Finset ℤ) (f : ℤ → ℤ) (u : ℤ) (z : ℤ × ℤ) :
    Prop where
  src : z.2 - z.1 ∈ slots H N
  rng : N ≤ 1000 * (z.2 - z.1) ∧ N ≤ 1000 * (2 * N - (z.2 - z.1))
  tgt : dst f u z ∈ slots H N
  ne : z.2 - z.1 ≠ dst f u z
  half : 2 * #(beta X Y M (dst f u z)) < #(row X Y (dst f u z))

/-- What a bad vertex contributes: many conflicting pairs with a good partner, whose targets are
distinct. -/
structure Supply (X Y H : Finset ℤ) (N : ℤ) (M : Finset ℤ) (f : ℤ → ℤ) (u : ℤ) (t : ℝ)
    (E : Finset (ℤ × ℤ)) : Prop where
  many : t ≤ #E
  conf : ∀ z ∈ E, Conf X Y H N M f u z
  inj : Set.InjOn (dst f u) E

/-- The numbers of a successful labelling of the right shape are below `402 q ^ 20`. -/
lemma label_lt (h : Good X Y H U N g q c C) (hq : 1 ≤ q) {f : ℤ → ℤ} {k u : ℤ}
    {ω : Outcome X Y H N} (hs : Success X Y H N f k ω) {M : Finset ℤ}
    (hf : Aff X Y M f 1 0 (-u)) (hM : (#(X ∩ M) : ℝ) + #(Y ∩ M) < 200 * c * (q : ℝ) ^ 18)
    {z : ℤ} (hz : z ∈ X ∪ Y) : 1 ≤ f z ∧ f z < 402 * (q : ℤ) ^ 20 := by
  have hN := h.hN
  have hQ : 0 < (q : ℤ) ^ 20 := by positivity
  have g1 : (0 : ℝ) ≤ #(Y ∩ M) := Nat.cast_nonneg _
  obtain ⟨x, hx, ⟨_, lx⟩, mx⟩ := exists_good (M := M)
    (h.intX hq 0 (2 * (q : ℤ) ^ 20) (by omega) (by omega) (by omega)) (by linarith)
  have h1 := hs.range x (mem_union_left _ hx)
  rw [hf.onX x hx mx] at h1
  have h2 := hs.range z hz
  have h3 := hs.k1
  omega

lemma supply_X (h : Good X Y H U N g q c C) (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (hq : Big q c C) {f : ℤ → ℤ} {u : ℤ} (hu : |u| ≤ (q : ℤ) ^ 20) {M : Finset ℤ}
    (hf : Aff X Y M f 1 0 (-u))
    (hM : (#(X ∩ M) : ℝ) + #(Y ∩ M) ≤ c ^ 2 / (4 * C) * (q : ℝ) ^ 18)
    {x : ℤ} (hx : x ∈ X) (hbad : f x ≠ x) (hv : 1 ≤ f x) (hv' : f x < 402 * (q : ℤ) ^ 20) :
    ∃ E : Finset (ℤ × ℤ), (∀ z ∈ E, z.1 = x ∧ z.2 ∈ Y ∧ z.2 ∉ M) ∧
      Supply X Y H N M f u (c * (q : ℝ) ^ 18) E := by
  have hN := h.hN
  have hQ : 0 < (q : ℤ) ^ 20 := by have := hq.1; positivity
  obtain ⟨hq1, f1, f2, f3⟩ := hq.facts hc hc1 hC
  have hXY := h.ne hc hq.1
  have hxI := mem_Icc.1 (h.subX hx)
  have hu' := abs_le.1 hu
  set v := f x with hvdef
  set Q := (q : ℤ) ^ 20 with hQdef
  -- an interval of partners and the sign of the difference
  obtain ⟨p, σ, b, hp1, hp2, hσ, hb, hσb, hd⟩ : ∃ p σ b : ℤ, 250 * Q ≤ p ∧ p + 10 * Q ≤ 350 * Q ∧
      (σ = 1 ∨ σ = -1) ∧ ¬(σ = 1 ∧ b = 0) ∧ (σ = 1 → b = -v) ∧
      ∀ y, p ≤ y → y < p + 10 * Q → |y - u - v| + u = σ * y + b ∧ Q ≤ σ * y + b ∧
        σ * y + b ≤ 399 * Q := by
    by_cases h1 : v ≤ 300 * Q
    · refine ⟨330 * Q, 1, -v, by omega, by omega, .inl rfl, by omega, fun _ ↦ rfl, fun y h2 h3 ↦ ?_⟩
      rw [abs_of_nonneg (by omega)]
      constructor <;> omega
    · refine ⟨260 * Q, -1, v + 2 * u, by omega, by omega, .inr rfl, by omega, by omega, fun y h2 h3 ↦ ?_⟩
      rw [abs_of_nonpos (by omega)]
      constructor <;> omega
  set A' := Y.filter fun y ↦ p ≤ y ∧ y < p + 10 * Q with hA'
  have hA'c : 200 * c * (q : ℝ) ^ 18 ≤ #A' :=
    h.intY hq.1 p (10 * Q) (by omega) (by omega) (by omega)
  have hA'u : (#A' : ℝ) ≤ 200 * C * (q : ℝ) ^ 18 :=
    (Nat.cast_le.2 (card_le_card (filter_subset _ _))).trans (h.cardY hq.1)
  have mA : ∀ y ∈ A', y ∈ Y ∧ p ≤ y ∧ y < p + 10 * Q := fun y hy ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hy; exact ⟨h1, h2, h3⟩
  have k1 := h.partners_ge hc hc1 hC hq M hM (.inr rfl) (A' := A') (filter_subset _ _)
    (σ := 1) (.inl rfl) (-x) (by rintro ⟨-, -, h⟩; omega) (by rintro ⟨-, h, -⟩; exact hXY h.symm)
    (fun y hy ↦ by have := mA y hy; constructor <;> omega) hA'u
  have k2 := h.partners_ge hc hc1 hC hq M hM (.inr rfl) (A' := A') (filter_subset _ _)
    hσ b (fun h ↦ hb ⟨h.1, h.2.2⟩) (by rintro ⟨-, h, -⟩; exact hXY h.symm)
    (fun y hy ↦ by have := mA y hy; have := hd y this.2.1 this.2.2; constructor <;> omega) hA'u
  set S₁ := A'.filter fun a ↦ a ∉ M ∧ 1 * a + -x ∉ H ∧
      2 * #(beta X Y M (1 * a + -x)) < #(row X Y (1 * a + -x)) with hS₁
  set S₂ := A'.filter fun a ↦ a ∉ M ∧ σ * a + b ∉ H ∧
      2 * #(beta X Y M (σ * a + b)) < #(row X Y (σ * a + b)) with hS₂
  have hdst : ∀ y ∈ A', y ∉ M → dst f u (x, y) = σ * y + b := by
    intro y hy hyM
    obtain ⟨h1, h2, h3⟩ := mA y hy
    rw [dst, len, hf.onY y h1 hyM, ← (hd y h2 h3).1]
    congr 2; ring
  set S := (S₁ ∩ S₂).filter fun y ↦ y - x ≠ σ * y + b with hS
  have hS1 : #((S₁ ∩ S₂).filter fun y ↦ ¬y - x ≠ σ * y + b) ≤ 1 := by
    rw [card_le_one]
    intro y hy y' hy'
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    obtain ⟨h3, h4⟩ := mem_filter.1 hy'
    rw [not_not] at h2 h4
    have h5 := mA y (mem_filter.1 (mem_inter.1 h1).1).1
    have h6 := hd y h5.2.1 h5.2.2
    rcases hσ with rfl | rfl
    · -- the number of `x` would be `x`
      exfalso
      apply hbad
      have := hσb rfl
      omega
    · omega
  have hcount : (c * (q : ℝ) ^ 18) ≤ #S := by
    have h1 : #S₁ + #S₂ ≤ #A' + #(S₁ ∩ S₂) := by
      have h2 := card_union_add_card_inter S₁ S₂
      have h3 : #(S₁ ∪ S₂) ≤ #A' :=
        card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      omega
    have h2 : #S + #((S₁ ∩ S₂).filter fun y ↦ ¬y - x ≠ σ * y + b) = #(S₁ ∩ S₂) :=
      card_filter_add_card_filter_not _
    have h3 : (#S₁ : ℝ) + #S₂ ≤ #A' + (#S + 1) := by
      have : #S₁ + #S₂ ≤ #A' + (#S + 1) := by omega
      exact_mod_cast this
    linarith
  refine ⟨S.image fun y ↦ (x, y), ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    have h1 := mem_filter.1 (mem_inter.1 (mem_filter.1 hy).1).1
    exact ⟨rfl, (mA y h1.1).1, h1.2.1⟩
  · rw [card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).2]; exact hcount
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    obtain ⟨h3, h4⟩ := mem_inter.1 h1
    obtain ⟨m1, m2, m3, m4⟩ := mem_filter.1 h3
    obtain ⟨-, -, n3, n4⟩ := mem_filter.1 h4
    have h5 := mA y m1
    have h6 := hd y h5.2.1 h5.2.2
    have e := hdst y m1 m2
    refine ⟨mem_sdiff.2 ⟨mem_Icc.2 (by constructor <;> simp only <;> omega), ?_⟩,
      by constructor <;> simp only <;> omega, ?_, ?_, ?_⟩
    · simp only; rwa [show y - x = 1 * y + -x by ring]
    · rw [e]; exact mem_sdiff.2 ⟨mem_Icc.2 (by constructor <;> omega), n3⟩
    · rw [e]; exact h2
    · rw [e]; exact n4
  · intro z hz z' hz' he
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hz)
    obtain ⟨y', hy', rfl⟩ := mem_image.1 (mem_coe.1 hz')
    have h1 := mem_filter.1 (mem_inter.1 (mem_filter.1 hy).1).1
    have h2 := mem_filter.1 (mem_inter.1 (mem_filter.1 hy').1).1
    rw [hdst y h1.1 h1.2.1, hdst y' h2.1 h2.2.1] at he
    have : y = y' := by rcases hσ with rfl | rfl <;> omega
    rw [this]

lemma supply_Y (h : Good X Y H U N g q c C) (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (hq : Big q c C) {f : ℤ → ℤ} {u : ℤ} (hu : |u| ≤ (q : ℤ) ^ 20) {M : Finset ℤ}
    (hf : Aff X Y M f 1 0 (-u))
    (hM : (#(X ∩ M) : ℝ) + #(Y ∩ M) ≤ c ^ 2 / (4 * C) * (q : ℝ) ^ 18)
    {y : ℤ} (hy : y ∈ Y) (hbad : f y ≠ y - u) (hvU : u - f y ∉ U) (hv : 1 ≤ f y)
    (hv' : f y < 402 * (q : ℤ) ^ 20) :
    ∃ E : Finset (ℤ × ℤ), (∀ z ∈ E, z.2 = y ∧ z.1 ∈ X ∧ z.1 ∉ M) ∧
      Supply X Y H N M f u (c * (q : ℝ) ^ 18) E := by
  have hN := h.hN
  have hQ : 0 < (q : ℤ) ^ 20 := by have := hq.1; positivity
  obtain ⟨hq1, f1, f2, f3⟩ := hq.facts hc hc1 hC
  have hXY := h.ne hc hq.1
  have hyI := mem_Icc.1 (h.subY hy)
  have hu' := abs_le.1 hu
  set v := f y with hvdef
  set Q := (q : ℤ) ^ 20 with hQdef
  obtain ⟨p, σ, b, hp1, hp2, hσ, hb, hσb, hd⟩ : ∃ p σ b : ℤ, 50 * Q ≤ p ∧ p + 10 * Q ≤ 150 * Q ∧
      (σ = 1 ∨ σ = -1) ∧ ¬(σ = 1 ∧ b ∈ U) ∧ (σ = -1 → b = v + u) ∧
      ∀ x, p ≤ x → x < p + 10 * Q → |v - x| + u = σ * x + b ∧ Q ≤ σ * x + b ∧
        σ * x + b ≤ 399 * Q := by
    by_cases h1 : v ≤ 100 * Q
    · refine ⟨130 * Q, 1, u - v, by omega, by omega, .inl rfl, fun h ↦ hvU h.2, by omega, fun y h2 h3 ↦ ?_⟩
      rw [abs_of_nonpos (by omega)]
      constructor <;> omega
    · refine ⟨60 * Q, -1, v + u, by omega, by omega, .inr rfl, by omega, fun _ ↦ rfl, fun y h2 h3 ↦ ?_⟩
      rw [abs_of_nonneg (by omega)]
      constructor <;> omega
  set A' := X.filter fun x ↦ p ≤ x ∧ x < p + 10 * Q with hA'
  have hA'c : 200 * c * (q : ℝ) ^ 18 ≤ #A' :=
    h.intX hq.1 p (10 * Q) (by omega) (by omega) (by omega)
  have hA'u : (#A' : ℝ) ≤ 200 * C * (q : ℝ) ^ 18 :=
    (Nat.cast_le.2 (card_le_card (filter_subset _ _))).trans (h.cardX hq.1)
  have mA : ∀ x ∈ A', x ∈ X ∧ p ≤ x ∧ x < p + 10 * Q := fun x hx ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx; exact ⟨h1, h2, h3⟩
  have k1 := h.partners_ge hc hc1 hC hq M hM (.inl rfl) (A' := A') (filter_subset _ _)
    (σ := -1) (.inr rfl) y (by rintro ⟨h, -⟩; norm_num at h) (by rintro ⟨h, -⟩; norm_num at h)
    (fun x hx ↦ by have := mA x hx; constructor <;> omega) hA'u
  have k2 := h.partners_ge hc hc1 hC hq M hM (.inl rfl) (A' := A') (filter_subset _ _)
    hσ b (by rintro ⟨-, h, -⟩; exact hXY h) (fun h ↦ hb ⟨h.1, h.2.2⟩)
    (fun x hx ↦ by have := mA x hx; have := hd x this.2.1 this.2.2; constructor <;> omega) hA'u
  set S₁ := A'.filter fun a ↦ a ∉ M ∧ -1 * a + y ∉ H ∧
      2 * #(beta X Y M (-1 * a + y)) < #(row X Y (-1 * a + y)) with hS₁
  set S₂ := A'.filter fun a ↦ a ∉ M ∧ σ * a + b ∉ H ∧
      2 * #(beta X Y M (σ * a + b)) < #(row X Y (σ * a + b)) with hS₂
  have hdst : ∀ x ∈ A', x ∉ M → dst f u (x, y) = σ * x + b := by
    intro x hx hxM
    obtain ⟨h1, h2, h3⟩ := mA x hx
    rw [dst, len, hf.onX x h1 hxM, ← (hd x h2 h3).1]
    congr 2; simp only; ring
  set S := (S₁ ∩ S₂).filter fun x ↦ y - x ≠ σ * x + b with hS
  have hS1 : #((S₁ ∩ S₂).filter fun x ↦ ¬y - x ≠ σ * x + b) ≤ 1 := by
    rw [card_le_one]
    intro x hx x' hx'
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨h3, h4⟩ := mem_filter.1 hx'
    rw [not_not] at h2 h4
    have h5 := mA x (mem_filter.1 (mem_inter.1 h1).1).1
    have h6 := hd x h5.2.1 h5.2.2
    rcases hσ with rfl | rfl
    · omega
    · exfalso
      apply hbad
      have := hσb rfl
      omega
  have hcount : (c * (q : ℝ) ^ 18) ≤ #S := by
    have h1 : #S₁ + #S₂ ≤ #A' + #(S₁ ∩ S₂) := by
      have h2 := card_union_add_card_inter S₁ S₂
      have h3 : #(S₁ ∪ S₂) ≤ #A' :=
        card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      omega
    have h2 : #S + #((S₁ ∩ S₂).filter fun x ↦ ¬y - x ≠ σ * x + b) = #(S₁ ∩ S₂) :=
      card_filter_add_card_filter_not _
    have h3 : (#S₁ : ℝ) + #S₂ ≤ #A' + (#S + 1) := by
      have : #S₁ + #S₂ ≤ #A' + (#S + 1) := by omega
      exact_mod_cast this
    linarith
  refine ⟨S.image fun x ↦ (x, y), ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have h1 := mem_filter.1 (mem_inter.1 (mem_filter.1 hx).1).1
    exact ⟨rfl, (mA x h1.1).1, h1.2.1⟩
  · rw [card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1]; exact hcount
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨h3, h4⟩ := mem_inter.1 h1
    obtain ⟨m1, m2, m3, m4⟩ := mem_filter.1 h3
    obtain ⟨-, -, n3, n4⟩ := mem_filter.1 h4
    have h5 := mA x m1
    have h6 := hd x h5.2.1 h5.2.2
    have e := hdst x m1 m2
    refine ⟨mem_sdiff.2 ⟨mem_Icc.2 (by constructor <;> simp only <;> omega), ?_⟩,
      by constructor <;> simp only <;> omega, ?_, ?_, ?_⟩
    · simp only; rwa [show y - x = -1 * x + y by ring]
    · rw [e]; exact mem_sdiff.2 ⟨mem_Icc.2 (by constructor <;> omega), n3⟩
    · rw [e]; exact h2
    · rw [e]; exact n4
  · intro z hz z' hz' he
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hz)
    obtain ⟨x', hx', rfl⟩ := mem_image.1 (mem_coe.1 hz')
    have h1 := mem_filter.1 (mem_inter.1 (mem_filter.1 hx).1).1
    have h2 := mem_filter.1 (mem_inter.1 (mem_filter.1 hx').1).1
    rw [hdst x h1.1 h1.2.1, hdst x' h2.1 h2.2.1] at he
    have : x = x' := by rcases hσ with rfl | rfl <;> omega
    rw [this]

/-- The exceptions that are not small vertices of `Y`. -/
noncomputable def big (X : Finset ℤ) (W : ℤ) (f : ℤ → ℤ) (M : Finset ℤ) : Finset ℤ :=
  M.filter fun w ↦ w ∈ X ∨ W < f w

/-- Two rows are compatible with success: a chosen pair and a clean edge do not repeat a length. -/
lemma Success.not_clean {f : ℤ → ℤ} {k u : ℤ} {ω : Outcome X Y H N} (hs : Success X Y H N f k ω)
    {M : Finset ℤ} (hf : Aff X Y M f 1 0 (-u)) (d d' : slots H N) (hne : d ≠ d')
    (he : (d' : ℤ) = dst f u (ω d)) (hpos : 0 ≤ len f (ω d)) : InB M d' (ω d') := by
  by_contra hn
  have h1 := len_of_clean hf ω d' hn
  have h2 : len f (ω d') = len f (ω d) := by
    rw [h1, he, dst, show 1 * (len f (ω d : ℤ × ℤ) + u) + (-u - 0) = len f (ω d : ℤ × ℤ) by ring,
      abs_of_nonneg hpos]
  exact hne (hs.injE h2).symm

/-- One candidate with `p` large exceptions is successful with small probability. -/
lemma success_few (h : Good X Y H U N g q c C) (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (hq : Big q c C) {f : ℤ → ℤ} {u : ℤ} {M P : Finset ℤ} (hPM : P ⊆ M) (hPXY : P ⊆ X ∪ Y)
    (hf : Aff X Y M f 1 0 (-u)) (hP : (#P : ℝ) ≤ C / c * (q : ℝ) ^ 17)
    (E : ℤ → Finset (ℤ × ℤ))
    (hEX : ∀ w ∈ P, w ∈ X → ∀ z ∈ E w, z.1 = w ∧ z.2 ∈ Y ∧ z.2 ∉ M)
    (hEY : ∀ w ∈ P, w ∈ Y → ∀ z ∈ E w, z.2 = w ∧ z.1 ∈ X ∧ z.1 ∉ M)
    (hE : ∀ w ∈ P, Supply X Y H N M f u (c * (q : ℝ) ^ 18) (E w)) :
    (#{ω : Outcome X Y H N | ∃ k, Success X Y H N f k ω} : ℝ) ≤
      Real.exp (-(c ^ 3 / (16 * C ^ 2) * (#P * q))) * Fintype.card (Outcome X Y H N) := by
  obtain ⟨hq1, -, -, -⟩ := hq.facts hc hc1 hC
  have hC0 : 0 < C := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hXY := h.ne hc hq.1
  have hne : ∀ d : slots H N, Nonempty (row X Y d) := fun d ↦
    (h.row_pos d (mem_sdiff.1 d.2).1 (mem_sdiff.1 d.2).2).coe_sort
  have hrow : ∀ z ∈ P.biUnion E, z ∈ X ×ˢ Y := by
    intro z hz
    obtain ⟨w, hw, hz⟩ := mem_biUnion.1 hz
    rcases mem_union.1 (hPXY hw) with h1 | h1
    · obtain ⟨h2, h3, -⟩ := hEX w hw h1 z hz
      exact mem_product.2 ⟨h2 ▸ h1, h3⟩
    · obtain ⟨h2, h3, -⟩ := hEY w hw h1 z hz
      exact mem_product.2 ⟨h3, h2 ▸ h1⟩
  have hdisj : (P : Set ℤ).PairwiseDisjoint E := by
    intro w hw w' hw' hww
    refine disjoint_left.2 fun z hz hz' ↦ hww ?_
    rcases mem_union.1 (hPXY hw) with h1 | h1 <;> rcases mem_union.1 (hPXY hw') with h2 | h2
    · rw [← (hEX w hw h1 z hz).1, ← (hEX w' hw' h2 z hz').1]
    · exact absurd (hPM hw) ((hEX w hw h1 z hz).1 ▸ (hEY w' hw' h2 z hz').2.2)
    · exact absurd (hPM hw') ((hEX w' hw' h2 z hz').1 ▸ (hEY w hw h1 z hz).2.2)
    · rw [← (hEY w hw h1 z hz).1, ← (hEY w' hw' h2 z hz').1]
  have hconf : ∀ z ∈ P.biUnion E, Conf X Y H N M f u z := fun z hz ↦ by
    obtain ⟨w, hw, hz⟩ := mem_biUnion.1 hz
    exact (hE w hw).conf z hz
  -- the choices in rows
  let toS : {z // z ∈ P.biUnion E} → Σ d : slots H N, row X Y d := fun z ↦
    ⟨⟨z.1.2 - z.1.1, (hconf z.1 z.2).src⟩, ⟨z.1, mem_filter.2 ⟨hrow z.1 z.2, rfl⟩⟩⟩
  have toS_inj : Function.Injective toS := fun z z' he ↦ by
    have h1 : ((toS z).2 : ℤ × ℤ) = (toS z').2 := by rw [he]
    exact Subtype.ext h1
  let Z : Finset (Σ d : slots H N, row X Y d) := (P.biUnion E).attach.image toS
  let t : (Σ d : slots H N, row X Y d) → slots H N := fun z ↦
    if hz : dst f u z.2 ∈ slots H N then ⟨dst f u z.2, hz⟩ else z.1
  have ht : ∀ z : {z // z ∈ P.biUnion E}, (t (toS z) : ℤ) = dst f u z.1 := fun z ↦ by
    have h1 : dst f u ((toS z).2 : ℤ × ℤ) ∈ slots H N := (hconf z.1 z.2).tgt
    simp only [t, dite_eq_left h1]
    rfl
  have hsum : ∀ (F : (Σ d : slots H N, row X Y d) → ℝ), ∑ z ∈ Z, F z =
      ∑ z ∈ (P.biUnion E).attach, F (toS z) := fun F ↦ sum_image fun _ _ _ _ he ↦ toS_inj he
  have hRle : ∀ d : slots H N, 1 / (C * (q : ℝ) ^ 16) ≤ (1 : ℝ) / Fintype.card (row X Y d) := by
    intro d
    have h1 : (0 : ℝ) < #(row X Y d) := by
      exact_mod_cast card_pos.2 (h.row_pos d (mem_sdiff.1 d.2).1 (mem_sdiff.1 d.2).2)
    rw [Fintype.card_coe]
    exact one_div_le_one_div_of_le h1 (h.row_le d hXY)
  have hZc : #Z = ∑ w ∈ P, #(E w) := by
    rw [card_image_of_injective _ toS_inj, card_attach, card_biUnion hdisj]
  have hq16 : 0 < c * (q : ℝ) ^ 16 := by positivity
  have key := card_blocked_le Z t (fun d z ↦ InB M d z) (B := #P / (c * (q : ℝ) ^ 16))
    (Wt := #P * (c * (q : ℝ) ^ 18) * (1 / (C * (q : ℝ) ^ 16))) ?_ ?_ (by positivity) ?_ ?_
  · have hsub : ∀ ω : Outcome X Y H N, (∃ k, Success X Y H N f k ω) →
        Blocked Z t (fun d z ↦ InB M d z) ω := by
      rintro ω ⟨k, hs⟩ z hz he
      obtain ⟨z₀, -, rfl⟩ := mem_image.1 hz
      have h1 := hconf z₀.1 z₀.2
      have h2 := ht z₀
      have h3 : ((ω (toS z₀).1 : row X Y (toS z₀).1) : ℤ × ℤ) = z₀.1 := by rw [he]
      refine hs.not_clean hf (toS z₀).1 (t (toS z₀)) (fun h4 ↦ h1.ne ?_) (by rw [h2, h3])
        (abs_nonneg _)
      rw [← h2, ← h4]
    have h5 := card_le_card (monotone_filter_right (univ : Finset (Outcome X Y H N))
      fun ω _ hω ↦ hsub ω hω)
    refine (Nat.cast_le.2 h5).trans (key.trans ?_)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (Nat.cast_nonneg _)
    have hB : 1 + #P / (c * (q : ℝ) ^ 16) ≤ 2 * (C * q / c ^ 2) := by
      have h1 : 1 ≤ C * q / c ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : c ^ 2 ≤ 1 := pow_le_one₀ hc.le hc1
        nlinarith
      have h2 : #P / (c * (q : ℝ) ^ 16) ≤ C * q / c ^ 2 := by
        rw [div_le_iff₀ hq16]
        refine hP.trans (le_of_eq ?_)
        field_simp
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc c ^ 3 / (16 * C ^ 2) * (#P * q) * (8 * (1 + #P / (c * (q : ℝ) ^ 16))) ≤
          c ^ 3 / (16 * C ^ 2) * (#P * q) * (8 * (2 * (C * q / c ^ 2))) := by gcongr
      _ = _ := by field_simp; ring
  · intro z hz he
    obtain ⟨z₀, -, rfl⟩ := mem_image.1 hz
    apply (hconf z₀.1 z₀.2).ne
    rw [← ht z₀, ← he]
  · intro z hz
    obtain ⟨z₀, -, rfl⟩ := mem_image.1 hz
    rw [card_InB, Fintype.card_coe, ht z₀]
    exact (hconf z₀.1 z₀.2).half.le
  · have h1 : (#P : ℝ) * (c * (q : ℝ) ^ 18) ≤ #Z := by
      rw [hZc, ← nsmul_eq_mul, ← sum_const]
      push_cast
      exact sum_le_sum fun w hw ↦ (hE w hw).many
    calc _ ≤ (#Z : ℝ) * (1 / (C * (q : ℝ) ^ 16)) := by gcongr
      _ = ∑ z ∈ Z, 1 / (C * (q : ℝ) ^ 16) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun z _ ↦ hRle z.1
  · intro j
    have h1 : #(Z.filter fun z ↦ t z = j) ≤ #P := by
      have h2 : #(Z.filter fun z ↦ t z = j) ≤ #((P.biUnion E).filter fun z ↦ dst f u z = j) := by
        refine card_le_card_of_injOn (fun z ↦ (z.2 : ℤ × ℤ)) ?_ ?_
        · intro z hz
          obtain ⟨h3, h4⟩ := mem_filter.1 hz
          obtain ⟨z₀, -, rfl⟩ := mem_image.1 h3
          exact mem_filter.2 ⟨z₀.2, by rw [← h4]; exact (ht z₀).symm⟩
        · intro z hz z' hz' he
          obtain ⟨z₀, -, rfl⟩ := mem_image.1 (mem_filter.1 hz).1
          obtain ⟨z₁, -, rfl⟩ := mem_image.1 (mem_filter.1 hz').1
          exact congrArg toS (Subtype.ext he)
      refine h2.trans ?_
      rw [filter_biUnion]
      refine card_biUnion_le.trans ?_
      rw [card_eq_sum_ones]
      refine sum_le_sum fun w hw ↦ card_le_one.2 fun z hz z' hz' ↦ ?_
      obtain ⟨h3, h4⟩ := mem_filter.1 hz
      obtain ⟨h5, h6⟩ := mem_filter.1 hz'
      exact (hE w hw).inj h3 h5 (h4.trans h6.symm)
    calc _ ≤ ∑ _z ∈ Z.filter fun z ↦ t z = j, 1 / (c * (q : ℝ) ^ 16) := by
          refine sum_le_sum fun z hz ↦ ?_
          obtain ⟨z₀, -, rfl⟩ := mem_image.1 (mem_filter.1 hz).1
          have h3 := (hconf z₀.1 z₀.2).rng
          rw [Fintype.card_coe]
          exact one_div_le_one_div_of_le hq16 (h.row_ge _ h3.1 h3.2)
      _ = #(Z.filter fun z ↦ t z = j) * (1 / (c * (q : ℝ) ^ 16)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ #P * (1 / (c * (q : ℝ) ^ 16)) := by gcongr
      _ = _ := by ring

set_option maxHeartbeats 1000000 in
-- one long union bound with many real estimates
/-- **Lemma 6.1.** With high probability every exception of a successful labelling of the right shape
is a vertex of `Y` with a number at most `W`. -/
theorem small_random {c C : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ (X Y H U : Finset ℤ) (N g W : ℤ), Good X Y H U N g q c C →
      0 ≤ W → (W : ℝ) ≤ C → (∀ u ∈ U, ∀ u' ∈ U, u - u' ≤ W) →
      (#{ω : Outcome X Y H N | ∃ f k u, u ∈ U ∧ Success X Y H N f k ω ∧
        (#(X ∩ bad X Y f 1 0 (-u)) : ℝ) + #(Y ∩ bad X Y f 1 0 (-u)) ≤ C / c * (q : ℝ) ^ 17 ∧
        (big X W f (bad X Y f 1 0 (-u))).Nonempty} : ℝ) ≤
          1 / 10 * Fintype.card (Outcome X Y H N) := by
  have hC0 : 0 < C := by linarith
  set κ := c ^ 3 / (16 * C ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨q₁, hq₁⟩ := log_small (15 + 4 * C) (half_pos hκ0)
  obtain ⟨q₂, hq₂⟩ := exists_nat_ge (20 / κ + 4000 * C ^ 2 / c ^ 3 + 1000 * C + 1)
  refine ⟨max q₁ q₂, fun q hq X Y H U N g W h hW0 hWC hWU ↦ ?_⟩
  have hlog := hq₁ q ((le_max_left _ _).trans hq)
  have hqr : 20 / κ + 4000 * C ^ 2 / c ^ 3 + 1000 * C + 1 ≤ q :=
    hq₂.trans (by exact_mod_cast (le_max_right _ _).trans hq)
  have p1 : 0 < 20 / κ := by positivity
  have p2 : 0 < 4000 * C ^ 2 / c ^ 3 := by positivity
  have q1 : (1 : ℝ) ≤ q := by linarith
  have hq1 : 1 ≤ q := by exact_mod_cast q1
  have b1 : 20 ≤ κ * q := by
    have : 20 / κ ≤ q := by linarith
    rw [div_le_iff₀ hκ0] at this; linarith
  have b2 : 4000 * C ^ 2 ≤ c ^ 3 * q := by
    have : 4000 * C ^ 2 / c ^ 3 ≤ q := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have c3 : c ^ 3 ≤ c ^ 2 := pow_le_pow_of_le_one hc.le hc1 (by norm_num)
  have CC : C ≤ C ^ 2 := le_self_pow₀ hC (by norm_num)
  have b3 : 4000 * C ^ 2 ≤ c ^ 2 * q := b2.trans (by gcongr)
  have hbig : Big q c C := ⟨hq1, by linarith⟩
  have hN1 : 1 ≤ N := by have : 0 < N := by rw [h.hN]; positivity
                         omega
  have hNr : (N : ℝ) = 200 * (q : ℝ) ^ 20 := by rw [h.hN]; push_cast; ring
  have pw : ∀ k : ℕ, k ≠ 0 → (q : ℝ) ≤ (q : ℝ) ^ k := fun k hk ↦ le_self_pow₀ q1 hk
  have hU : ∀ u ∈ U, |u| ≤ (q : ℤ) ^ 20 := by
    intro u hu
    have h1 := h.subU u hu
    have h2 : |(u : ℝ)| ≤ (q : ℝ) ^ 20 := by have := pw 20 (by norm_num); linarith
    exact_mod_cast h2
  have small : C / c * (q : ℝ) ^ 17 ≤ c ^ 2 / (4 * C) * (q : ℝ) ^ 18 := by
    have h1 : C / c ≤ c ^ 2 / (4 * C) * q := by
      rw [div_le_iff₀ hc, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc C * (4 * C) = 4 * C ^ 2 := by ring
        _ ≤ 4000 * C ^ 2 := by gcongr; norm_num
        _ ≤ _ := b2
        _ = _ := by ring
    calc _ ≤ c ^ 2 / (4 * C) * q * (q : ℝ) ^ 17 := by gcongr
      _ = _ := by ring
  have small' : c ^ 2 / (4 * C) * (q : ℝ) ^ 18 < 200 * c * (q : ℝ) ^ 18 := by
    have : c ^ 2 / (4 * C) < 200 * c := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hc hC0, mul_pos hc hc]
    gcongr
  set pm := ⌊C / c * (q : ℝ) ^ 17⌋₊ with hpm
  let Bd : (ℤ → ℤ) × ℤ × ℤ × ℤ → Finset ℤ := fun p ↦ bad X Y p.1 p.2.1 p.2.2.1 p.2.2.2
  let 𝒞 : ℕ → Finset ((ℤ → ℤ) × ℤ × ℤ × ℤ) := fun p ↦ (cands X Y N (p + W.toNat)).filter fun r ↦
    r.2.1 = 1 ∧ r.2.2.1 = 0 ∧ -r.2.2.2 ∈ U ∧ #(big X W r.1 (Bd r)) = p ∧
      (#(X ∩ Bd r) : ℝ) + #(Y ∩ Bd r) ≤ C / c * (q : ℝ) ^ 17
  let Ev : (ℤ → ℤ) × ℤ × ℤ × ℤ → Finset (Outcome X Y H N) := fun r ↦
    {ω | ∃ k, Success X Y H N r.1 k ω}
  have hbigcut : ∀ f (M : Finset ℤ), M ⊆ X ∪ Y → big X W (cut X Y f) M = big X W f M :=
    fun f M hM ↦ filter_congr fun w hw ↦ by rw [cut_eq (hM hw)]
  have hcov : ({ω : Outcome X Y H N | ∃ f k u, u ∈ U ∧ Success X Y H N f k ω ∧
        (#(X ∩ bad X Y f 1 0 (-u)) : ℝ) + #(Y ∩ bad X Y f 1 0 (-u)) ≤ C / c * (q : ℝ) ^ 17 ∧
        (big X W f (bad X Y f 1 0 (-u))).Nonempty} : Finset _) ⊆
      (Icc 1 pm).biUnion fun p ↦ (𝒞 p).biUnion Ev := by
    intro ω hω
    obtain ⟨f, k, u, hu, hs, hM, hne⟩ := (mem_filter.1 hω).2
    set M := bad X Y f 1 0 (-u) with hMdef
    have hMs : #M ≤ pm := by
      refine Nat.le_floor ?_
      rw [hMdef, card_bad_le h]; push_cast; exact hM
    have hp : #M ≤ #(big X W f M) + W.toNat := by
      have h1 := card_filter_add_card_filter_not (s := M) fun w ↦ w ∈ X ∨ W < f w
      have h2 : #(M.filter fun w ↦ ¬(w ∈ X ∨ W < f w)) ≤ #(Icc 1 W) := by
        refine card_le_card_of_injOn f (fun w hw ↦ ?_) (hs.inj.mono fun w hw ↦ ?_)
        · obtain ⟨h3, h4⟩ := mem_filter.1 hw
          rw [not_or, not_lt] at h4
          exact mem_Icc.2 ⟨hs.k1.trans (hs.range w (bad_sub _ _ _ _ _ _ h3)).1, h4.2⟩
        · exact bad_sub _ _ _ _ _ _ (mem_filter.1 hw).1
      rw [Int.card_Icc, add_sub_cancel_right] at h2
      have h3 : #(big X W f M) = #(M.filter fun w ↦ w ∈ X ∨ W < f w) := rfl
      omega
    have hcand := success_mem_cands h hq1 hs hp (by rw [← hMdef]; linarith)
    refine mem_biUnion.2 ⟨#(big X W f M), mem_Icc.2 ⟨card_pos.2 hne,
      (card_le_card (filter_subset _ _)).trans hMs⟩, mem_biUnion.2 ⟨_, mem_filter.2 ⟨hcand, rfl, rfl,
        by simpa using hu, ?_, ?_⟩, mem_filter.2 ⟨mem_univ _, k, hs.cut⟩⟩⟩
    · simp only [Bd, bad_cut]
      rw [hbigcut f _ (bad_sub _ _ _ _ _ _)]
    · simp only [Bd, bad_cut]; exact hM
  set Ω : ℝ := (Fintype.card (Outcome X Y H N) : ℝ) with hΩ
  have hEv : ∀ p, ∀ r ∈ 𝒞 p, (#(Ev r) : ℝ) ≤ Real.exp (-(κ * (p * q))) * Ω := by
    rintro p ⟨f, a, b, b'⟩ hr
    obtain ⟨-, ha, hb, hu, hpc, hM⟩ := mem_filter.1 hr
    simp only at ha hb hu hpc hM
    subst ha hb
    obtain ⟨u, rfl⟩ : ∃ u, b' = -u := ⟨-b', by ring⟩
    rw [neg_neg] at hu
    simp only [Bd] at hpc hM
    set M := bad X Y f 1 0 (-u) with hMdef
    rcases (Ev (f, 1, 0, -u)).eq_empty_or_nonempty with h0 | ⟨ω, hω⟩
    · rw [h0, card_empty, Nat.cast_zero]; positivity
    obtain ⟨k, hs⟩ := (mem_filter.1 hω).2
    simp only at hs
    have hf := aff_bad X Y f 1 0 (-u)
    rw [← hMdef] at hf
    have hlab := fun z hz ↦ label_lt h hq1 hs hf (by linarith) (z := z) hz
    have hsup : ∀ w ∈ big X W f M, ∃ E : Finset (ℤ × ℤ),
        (w ∈ X → ∀ z ∈ E, z.1 = w ∧ z.2 ∈ Y ∧ z.2 ∉ M) ∧
        (w ∈ Y → ∀ z ∈ E, z.2 = w ∧ z.1 ∈ X ∧ z.1 ∉ M) ∧
        Supply X Y H N M f u (c * (q : ℝ) ^ 18) E := by
      intro w hw
      obtain ⟨hwM, hw'⟩ := mem_filter.1 hw
      have hwXY := bad_sub _ _ _ _ _ _ hwM
      have hl := hlab w hwXY
      by_cases hX : w ∈ X
      · have hnY : w ∉ Y := fun hY ↦ by
          have := mem_Icc.1 (h.subX hX); have := mem_Icc.1 (h.subY hY); omega
        have hb : f w ≠ w := by
          rcases mem_union.1 hwM with h1 | h1
          · have := (mem_filter.1 h1).2; intro h2; apply this; rw [h2]; ring
          · exact absurd (mem_filter.1 h1).1 hnY
        obtain ⟨E, h1, h2⟩ := supply_X h hc hc1 hC hbig (hU u hu) hf (hM.trans small) hX hb hl.1 hl.2
        exact ⟨E, fun _ ↦ h1, fun hY ↦ absurd hY hnY, h2⟩
      · have hY : w ∈ Y := (mem_union.1 hwXY).resolve_left hX
        have hb : f w ≠ w - u := by
          rcases mem_union.1 hwM with h1 | h1
          · exact absurd (mem_filter.1 h1).1 hX
          · have := (mem_filter.1 h1).2; intro h2; apply this; rw [h2]; ring
        have hv : u - f w ∉ U := fun h1 ↦ by
          have := hWU u hu _ h1
          have := hw'.resolve_left hX
          omega
        obtain ⟨E, h1, h2⟩ := supply_Y h hc hc1 hC hbig (hU u hu) hf (hM.trans small) hY hb hv
          hl.1 hl.2
        exact ⟨E, fun hX' ↦ absurd hX' hX, fun _ ↦ h1, h2⟩
    choose! E hE1 hE2 hE3 using hsup
    have hPM : big X W f M ⊆ M := filter_subset _ _
    have hPc : (#(big X W f M) : ℝ) ≤ C / c * (q : ℝ) ^ 17 := by
      refine (Nat.cast_le.2 (card_le_card hPM)).trans ?_
      rw [hMdef, card_bad_le h]; push_cast; exact hM
    have := success_few h hc hc1 hC hbig hPM (hPM.trans (bad_sub _ _ _ _ _ _)) hf hPc E hE1 hE2 hE3
    rw [hpc] at this
    exact this
  have h5N : 0 < 5 * (N : ℝ) := by rw [hNr]; positivity
  have h20 : (1 : ℝ) ≤ (q : ℝ) ^ 20 := one_le_pow₀ q1
  set L := Real.log (5 * (N : ℝ)) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [hNr]; linarith)
  have hLs : (15 + 4 * C) * L ≤ κ / 2 * q := by
    have : 5 * (N : ℝ) = 1000 * (q : ℝ) ^ 20 := by rw [hNr]; ring
    rw [hL, this]; exact hlog
  have hWt : (W.toNat : ℝ) ≤ C := by
    have : ((W.toNat : ℤ) : ℝ) = W := by rw [Int.toNat_of_nonneg hW0]
    have h1 : ((W.toNat : ℕ) : ℝ) = W := by exact_mod_cast this
    rw [h1]; exact hWC
  have hterm : ∀ p ∈ Icc 1 pm, (#((𝒞 p).biUnion Ev) : ℝ) ≤ Real.exp (-10 - L) * Ω := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.1 hp).1
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    push_cast
    refine (sum_le_card_nsmul _ _ _ (hEv p)).trans ?_
    rw [nsmul_eq_mul]
    have h1 : (#(𝒞 p) : ℝ) ≤ (5 * (N : ℝ)) ^ (10 + 4 * (p + W.toNat)) :=
      (Nat.cast_le.2 (card_le_card (filter_subset _ _))).trans (card_cands_le X Y hN1 _)
    calc _ ≤ (5 * (N : ℝ)) ^ (10 + 4 * (p + W.toNat)) * (Real.exp (-(κ * (p * q))) * Ω) := by gcongr
      _ = Real.exp ((10 + 4 * (p + W.toNat) : ℕ) * L + -(κ * (p * q))) * Ω := by
          rw [pow_eq_exp h5N, Real.exp_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _)
          push_cast
          have h2 : (10 + 4 * ((p : ℝ) + W.toNat)) + 1 ≤ p * (15 + 4 * C) := by nlinarith
          have h3 := mul_le_mul_of_nonneg_right h2 hL0
          have h4 : p * ((15 + 4 * C) * L) ≤ p * (κ / 2 * q) := by gcongr
          have h5 : 20 ≤ p * (κ * q) := by nlinarith
          nlinarith
  have hpmN : (pm : ℝ) ≤ 5 * N := by
    have h1 : (pm : ℝ) ≤ C / c * (q : ℝ) ^ 17 := Nat.floor_le (by positivity)
    have h2 : c ^ 2 / (4 * C) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : c ^ 2 ≤ 1 := pow_le_one₀ hc.le hc1
      linarith
    calc (pm : ℝ) ≤ c ^ 2 / (4 * C) * (q : ℝ) ^ 18 := h1.trans small
      _ ≤ 1 * (q : ℝ) ^ 20 := by gcongr; norm_num
      _ ≤ _ := by rw [hNr]; linarith
  calc _ ≤ ∑ p ∈ Icc 1 pm, (#((𝒞 p).biUnion Ev) : ℝ) := by
        exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    _ ≤ (pm : ℝ) * (Real.exp (-10 - L) * Ω) := by
        refine (sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
        rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ 5 * N * (Real.exp (-10 - L) * Ω) := by gcongr
    _ = Real.exp (-10) * Ω := by
        rw [Real.exp_sub, hL, Real.exp_log h5N]; field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [Real.exp_neg, inv_eq_one_div]
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have := Real.add_one_le_exp (10 : ℝ); linarith

end SlaterSeq

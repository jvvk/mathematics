/-
Section 5, deterministic part: a successful, nearly affine labelling with few deviating rows has slope 1,
is the identity on `X` and a shift by `-u`, `u ∈ U`, on `Y`, unless a long list of rows deviates.
-/
import LeanProofs.SlaterSeq.Cand

namespace SlaterSeq

open Finset Classical

variable {X Y H U : Finset ℤ} {N g : ℤ} {q : ℕ} {c C : ℝ}

/-- The rows whose random edge has a marked end. -/
noncomputable def devs (M : Finset ℤ) (ω : Outcome X Y H N) : Finset (slots H N) :=
  {d | (ω d : ℤ × ℤ) ∈ beta X Y M d}

/-- All rows of the list `σ z + b₀` that come from unmarked `z ∈ A'` deviate. -/
def AllDev (M : Finset ℤ) (ω : Outcome X Y H N) (A' : Finset ℤ) (σ b₀ : ℤ) : Prop :=
  ∀ z ∈ A', z ∉ M → ∀ h : σ * z + b₀ ∈ slots H N, (ω ⟨_, h⟩ : ℤ × ℤ) ∈ beta X Y M (σ * z + b₀)

/-- The lists to which the counting lemmas apply. -/
structure ListOK (X Y U : Finset ℤ) (N : ℤ) (q : ℕ) (A' : Finset ℤ) (σ b₀ : ℤ) : Prop where
  mid : A' = midX X q ∨ A' = midY Y q
  sgn : σ = 1 ∨ σ = -1
  size : |b₀| ≤ 4 * N
  exY : ¬(σ = 1 ∧ A' = midY Y q ∧ b₀ = 0)
  exX : ¬(σ = 1 ∧ A' = midX X q ∧ b₀ ∈ U)
  rows : ∀ z ∈ A', N ≤ 1000 * (σ * z + b₀) ∧ N ≤ 1000 * (2 * N - (σ * z + b₀))

lemma len_of_clean {M : Finset ℤ} {f : ℤ → ℤ} {a b b' : ℤ} (hf : Aff X Y M f a b b')
    (ω : Outcome X Y H N) (d : slots H N) (hd : (ω d : ℤ × ℤ) ∉ beta X Y M d) :
    len f (ω d) = |a * d + (b' - b)| := by
  have h1 := (ω d).2
  obtain ⟨h2, h3⟩ := mem_filter.1 h1
  obtain ⟨hx, hy⟩ := mem_product.1 h2
  have h4 : ¬((ω d : ℤ × ℤ).1 ∈ M ∨ (ω d : ℤ × ℤ).2 ∈ M) := fun h ↦ hd (mem_filter.2 ⟨h1, h⟩)
  rw [not_or] at h4
  rw [len, hf.onX _ hx h4.1, hf.onY _ hy h4.2]
  congr 1
  linear_combination a * h3

/-- If a clean row of the list would repeat the number of `z`, all rows of the list deviate. -/
lemma allDev_of {M : Finset ℤ} {f : ℤ → ℤ} {a b b' k : ℤ} (hf : Aff X Y M f a b b')
    {ω : Outcome X Y H N} (hs : Success X Y H N f k ω) {A' : Finset ℤ} (hA : A' ⊆ X ∪ Y) {σ b₀ : ℤ}
    (h : ∀ z ∈ A', z ∉ M → |a * (σ * z + b₀) + (b' - b)| = f z) : AllDev M ω A' σ b₀ := by
  intro z hz hzM hd
  by_contra hn
  exact hs.ne ⟨_, hd⟩ z (hA hz) ((len_of_clean hf ω ⟨_, hd⟩ hn).trans (h z hz hzM))

lemma exists_good {A M : Finset ℤ} {t : ℝ} {p : ℤ → Prop} [DecidablePred p]
    (h1 : t ≤ #(A.filter p)) (h2 : (#(A ∩ M) : ℝ) < t) : ∃ z ∈ A, p z ∧ z ∉ M := by
  by_contra! hcon
  have : #(A.filter p) ≤ #(A ∩ M) := card_le_card fun z hz ↦ by
    obtain ⟨h3, h4⟩ := mem_filter.1 hz
    exact mem_inter.2 ⟨h3, hcon z h3 h4⟩
  have : (#(A.filter p) : ℝ) ≤ #(A ∩ M) := by exact_mod_cast this
  linarith

/-- **Proposition 5.2**, deterministic part. -/
theorem shape_det (h : Good X Y H U N g q c C) (hq : 1 ≤ q)
    (hHs : 100 * (#H + 1 : ℤ) ≤ N) (hU : ∀ u ∈ U, 2 * |u| < N)
    {M : Finset ℤ} {f : ℤ → ℤ} {a b b' k : ℤ} (hf : Aff X Y M f a b b') {ω : Outcome X Y H N}
    (hs : Success X Y H N f k ω) (hMs : (#(X ∩ M) : ℝ) + #(Y ∩ M) < 200 * c * (q : ℝ) ^ 18)
    (hdev : 100 * (#(devs M ω) : ℤ) ≤ N)
    (hno : ∀ A' σ b₀, ListOK X Y U N q A' σ b₀ → ¬AllDev M ω A' σ b₀) :
    a = 1 ∧ b = 0 ∧ -b' ∈ U := by
  have hN := h.hN
  have hQ : 0 < (q : ℤ) ^ 20 := by positivity
  set Q := (q : ℤ) ^ 20 with hQdef
  have hk1 := hs.k1
  -- clean rows
  set G : Finset ℤ := ({d | d ∉ devs M ω} : Finset (slots H N)).image Subtype.val with hG
  have hGmem : ∀ d ∈ G, 1 ≤ d ∧ d ≤ 2 * N - 1 ∧ k ≤ |a * d + (b' - b)| ∧
      |a * d + (b' - b)| ≤ 2 * N - 2 := by
    intro d hd
    obtain ⟨d, hdd, rfl⟩ := mem_image.1 hd
    have hc' : (ω d : ℤ × ℤ) ∉ beta X Y M d := fun h ↦
      (mem_filter.1 hdd).2 (mem_filter.2 ⟨mem_univ _, h⟩)
    have h1 := mem_Icc.1 (mem_sdiff.1 d.2).1
    have h2 := (hs.rangeE d).1
    rw [← len_of_clean hf ω d hc']
    refine ⟨h1.1, h1.2, h2, ?_⟩
    obtain ⟨hx, hy⟩ := mem_product.1 (mem_filter.1 (ω d).2).1
    have r1 := hs.range _ (mem_union_left _ hx)
    have r2 := hs.range _ (mem_union_right _ hy)
    rw [len, abs_le]; constructor <;> omega
  have hGinj : Set.InjOn (fun d : ℤ ↦ |a * d + (b' - b)|) G := by
    intro d hd d' hd' he
    obtain ⟨d, hdd, rfl⟩ := mem_image.1 hd
    obtain ⟨d', hdd', rfl⟩ := mem_image.1 hd'
    have hc1 : (ω d : ℤ × ℤ) ∉ beta X Y M d := fun h ↦
      (mem_filter.1 hdd).2 (mem_filter.2 ⟨mem_univ _, h⟩)
    have hc2 : (ω d' : ℤ × ℤ) ∉ beta X Y M d' := fun h ↦
      (mem_filter.1 hdd').2 (mem_filter.2 ⟨mem_univ _, h⟩)
    simp only at he
    rw [← len_of_clean hf ω d hc1, ← len_of_clean hf ω d' hc2] at he
    rw [hs.injE he]
  have hGc : 198 * N ≤ 100 * (#G : ℤ) := by
    rw [hG, card_image_of_injective _ Subtype.val_injective]
    have h1 : #(devs M ω) + #({d | d ∉ devs M ω} : Finset (slots H N)) = #(slots H N) := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (slots H N)))
        fun d ↦ d ∈ devs M ω
      rw [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_coe] at this
      exact this
    have h2 : (#(slots H N) : ℤ) = 2 * N - 1 - #H := by
      have h3 := card_le_card h.subH
      rw [slots, card_sdiff_of_subset h.subH, Nat.cast_sub h3, Int.card_Icc]
      omega
    omega
  have hcardle : ∀ (φ : ℤ → ℤ) (r t : ℤ), Set.InjOn φ G → (∀ d ∈ G, r ≤ φ d ∧ φ d ≤ t) →
      (#G : ℤ) ≤ max (t + 1 - r) 0 := by
    intro φ r t h1 h2
    have := card_le_card_of_injOn φ (s := G) (t := Icc r t) (fun d hd ↦ mem_Icc.2 (h2 d hd)) h1
    rw [Int.card_Icc] at this
    omega
  have hk : 100 * k ≤ 2 * N := by
    have := hcardle _ k (2 * N - 2) hGinj fun d hd ↦ (hGmem d hd).2.2
    omega
  -- a long length
  obtain ⟨d₀, hd₀, hlong⟩ : ∃ d ∈ G, 198 * N ≤ 100 * |a * d + (b' - b)| := by
    by_contra! hcon
    have := hcardle _ 1 ((198 * N - 1) / 100) hGinj fun d hd ↦
      ⟨hk1.trans (hGmem d hd).2.2.1, by have := hcon d hd; omega⟩
    omega
  have hd₀' := hGmem d₀ hd₀
  -- the slope
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := hcardle _ (|b' - b|) (|b' - b|) hGinj fun d _ ↦ by simp
    omega
  have hne : G.Nonempty := ⟨d₀, hd₀⟩
  have ha3 : |a| < 3 := by
    by_contra! h3
    have hmin := hGmem _ (min'_mem G hne)
    have hmax := hGmem _ (max'_mem G hne)
    have h1 := hcardle id (G.min' hne) (G.max' hne) Function.injective_id.injOn fun d hd ↦
      ⟨min'_le _ _ hd, le_max' _ _ hd⟩
    set u := G.min' hne
    set v := G.max' hne
    have h2 : |a * (v - u)| ≤ 4 * N - 4 := by
      have e : a * (v - u) = (a * v + (b' - b)) - (a * u + (b' - b)) := by ring
      rw [e]
      have a1 := abs_le.1 hmin.2.2.2
      have a2 := abs_le.1 hmax.2.2.2
      rw [abs_le]; constructor <;> omega
    rw [abs_mul] at h2
    have h4 : 0 ≤ v - u := by omega
    rw [abs_of_nonneg h4] at h2
    have h5 : 3 * (v - u) ≤ |a| * (v - u) := by gcongr
    omega
  have ha2 : a = 1 ∨ a = -1 := by
    rw [abs_lt] at ha3
    by_contra hcon
    have h2 : a = 2 ∨ a = -2 := by omega
    have := hcardle (fun d ↦ |a * d + (b' - b)| / 2) 0 (N - 1) (by
      intro d hd d' hd' he
      refine hGinj hd hd' ?_
      simp only at he ⊢
      rcases abs_cases (a * d + (b' - b)) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
        rcases abs_cases (a * d' + (b' - b)) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
          rw [e1, e2] at he ⊢ <;> rcases h2 with rfl | rfl <;> omega) fun d hd ↦ by
      have := hGmem d hd
      constructor
      · positivity
      · omega
    omega
  -- good vertices near the ends
  have g0 : (0 : ℝ) ≤ #(X ∩ M) := Nat.cast_nonneg _
  have g1 : (0 : ℝ) ≤ #(Y ∩ M) := Nat.cast_nonneg _
  obtain ⟨x₁, hx₁, ⟨_, lx₁⟩, mx₁⟩ := exists_good (M := M)
    (h.intX hq 0 (2 * Q) (by omega) (by omega) (by omega)) (by linarith)
  obtain ⟨x₂, hx₂, ⟨lx₂, _⟩, mx₂⟩ := exists_good (M := M)
    (h.intX hq (N - 2 * Q) (2 * Q) (by omega) (by omega) (by omega)) (by linarith)
  obtain ⟨y₁, hy₁, ⟨_, ly₁⟩, my₁⟩ := exists_good (M := M)
    (h.intY hq N (2 * Q) (by omega) (by omega) (by omega)) (by linarith)
  obtain ⟨y₂, hy₂, ⟨ly₂, _⟩, my₂⟩ := exists_good (M := M)
    (h.intY hq (2 * N - 2 * Q) (2 * Q) (by omega) (by omega) (by omega)) (by linarith)
  have ix₁ := mem_Icc.1 (h.subX hx₁)
  have ix₂ := mem_Icc.1 (h.subX hx₂)
  have iy₁ := mem_Icc.1 (h.subY hy₁)
  have iy₂ := mem_Icc.1 (h.subY hy₂)
  have rx₁ := hs.range _ (mem_union_left _ hx₁)
  have rx₂ := hs.range _ (mem_union_left _ hx₂)
  have ry₁ := hs.range _ (mem_union_right _ hy₁)
  have ry₂ := hs.range _ (mem_union_right _ hy₂)
  rw [hf.onX _ hx₁ mx₁] at rx₁
  rw [hf.onX _ hx₂ mx₂] at rx₂
  rw [hf.onY _ hy₁ my₁] at ry₁
  rw [hf.onY _ hy₂ my₂] at ry₂
  have sX : midX X q ⊆ X ∪ Y := (filter_subset _ _).trans subset_union_left
  have sY : midY Y q ⊆ X ∪ Y := (filter_subset _ _).trans subset_union_right
  have mX : ∀ z ∈ midX X q, z ∈ X ∧ 50 * Q ≤ z ∧ z < 150 * Q := fun z hz ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hz; exact ⟨h1, h2, h3⟩
  have mY : ∀ z ∈ midY Y q, z ∈ Y ∧ 250 * Q ≤ z ∧ z < 350 * Q := fun z hz ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hz; exact ⟨h1, h2, h3⟩
  have hmid : midX X q ≠ midY Y q := by
    intro he
    have h1 := h.intX hq (50 * Q) (100 * Q) (by omega) (by omega) (by omega)
    obtain ⟨z, hz, ⟨hz1, hz2⟩, -⟩ := exists_good (M := M) h1 (by linarith)
    have hz' : z ∈ midX X q := mem_filter.2 ⟨hz, hz1, by omega⟩
    have := mX z hz'
    have := mY z (he ▸ hz')
    omega
  rcases ha2 with rfl | rfl
  · rcases abs_cases (1 * d₀ + (b' - b)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hlong
    · -- `X` is lower
      have hb : b = 0 := by
        by_contra hb
        refine hno (midY Y q) 1 b ⟨.inr rfl, .inl rfl, by rw [abs_le]; omega,
          fun h ↦ hb h.2.2, fun h ↦ hmid h.2.1.symm, fun z hz ↦ by
            have := mY z hz; omega⟩ (allDev_of hf hs sY fun z hz hzM ↦ ?_)
        have := mY z hz
        rw [hf.onY z this.1 hzM, abs_of_nonneg (by omega)]; ring
      refine ⟨rfl, hb, ?_⟩
      by_contra hu
      refine hno (midX X q) 1 (-b') ⟨.inl rfl, .inl rfl, by rw [abs_le]; omega,
        fun h ↦ hmid h.2.1, fun h ↦ hu h.2.2, fun z hz ↦ by
          have := mX z hz; omega⟩ (allDev_of hf hs sX fun z hz hzM ↦ ?_)
      have := mX z hz
      rw [hf.onX z this.1 hzM, abs_of_nonneg (by omega)]; omega
    · -- `Y` is lower
      exfalso
      refine hno (midX X q) (-1) (-b') ⟨.inl rfl, .inr rfl, by rw [abs_le]; omega,
        fun h ↦ by have := h.1; omega, fun h ↦ by have := h.1; omega, fun z hz ↦ by
          have := mX z hz; omega⟩ (allDev_of hf hs sX fun z hz hzM ↦ ?_)
      have := mX z hz
      rw [hf.onX z this.1 hzM, abs_of_nonpos (by omega)]; ring
  · exfalso
    rcases abs_cases (-1 * d₀ + (b' - b)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hlong
    · -- `X` is lower
      refine hno (midX X q) 1 (b' - b - b) ⟨.inl rfl, .inl rfl, by rw [abs_le]; omega,
        fun h ↦ hmid h.2.1, fun h ↦ ?_, fun z hz ↦ by
          have := mX z hz; omega⟩ (allDev_of hf hs sX fun z hz hzM ↦ ?_)
      · have := hU _ h.2.2
        have := le_abs_self (b' - b - b)
        omega
      · have := mX z hz
        rw [hf.onX z this.1 hzM, abs_of_nonneg (by omega)]; ring
    · -- `Y` is lower
      refine hno (midY Y q) (-1) (b' + (b' - b)) ⟨.inr rfl, .inr rfl, by rw [abs_le]; omega,
        fun h ↦ by have := h.1; omega, fun h ↦ by have := h.1; omega, fun z hz ↦ by
          have := mY z hz; omega⟩ (allDev_of hf hs sY fun z hz hzM ↦ ?_)
      have := mY z hz
      rw [hf.onY z this.1 hzM, abs_of_nonpos (by omega)]; ring

end SlaterSeq

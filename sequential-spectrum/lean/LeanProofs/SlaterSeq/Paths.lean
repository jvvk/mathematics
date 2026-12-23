/-
Section 2: the frame of the graph for given sets `X` and `Y`. The bases are the hubs, the bases `mid a`
in the middle of `[1, N - 1]`, the vertex `N - 1`, and one mate for each of them.
-/
import LeanProofs.SlaterSeq.Frame
import LeanProofs.SlaterSeq.Hubs

namespace SlaterSeq

open Finset Classical

variable {n : ℕ} {s : ℕ → ℤ} {T R : ℤ}

/-- The hubs together with their group. -/
noncomputable def hubs (n : ℕ) (s : ℕ → ℤ) (R : ℤ) : Finset (Fin 3 × ℤ) :=
  univ.image fun x : Fin 3 × (Fin n × Fin 4) ↦ (x.1, hub s (Ks R x.1) x.2)

/-- The bases that are not mates. -/
abbrev Fix (n : ℕ) (s : ℕ → ℤ) (R : ℤ) (Mid : Type) : Type := hubs n s R ⊕ (Mid ⊕ Unit)

/-- Their numbers. -/
def fx {Mid : Type} (mid : Mid → ℤ) (N : ℤ) : Fix n s R Mid → ℤ
  | .inl u => (u : Fin 3 × ℤ).2
  | .inr (.inl a) => mid a
  | .inr (.inr _) => N - 1

/-- Their directions. -/
def dir {Mid : Type} : Fix n s R Mid → Bool
  | .inl _ => false
  | .inr (.inl _) => false
  | .inr (.inr _) => true

/-- The sizes of the hubs they use. -/
def fam {Mid : Type} : Fix n s R Mid → Fin 3
  | .inl u => (u : Fin 3 × ℤ).1 + 1
  | .inr (.inl _) => 0
  | .inr (.inr _) => 0

/-- The slots on the paths of the hubs and of `N - 1`. -/
noncomputable def ends (n : ℕ) (s : ℕ → ℤ) (R N : ℤ) : Finset ℤ :=
  (univ.image fun x : (Fin 3 × (Fin n × Fin 4)) × Pos n ↦
    hub s (Ks R x.1.1) x.1.2 + off s (Ks R (x.1.1 + 1)) false x.2) ∪
  univ.image fun x : Pos n ↦ N - 1 + off s (Ks R 0) true x

lemma card_ends (n : ℕ) (s : ℕ → ℤ) (R N : ℤ) :
    #(ends n s R N) ≤ (12 * n + 1) * Fintype.card (Pos n) := by
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_univ, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  exact le_of_eq (by ring)

lemma off_true_nonpos (h : Vals n s T R) (p : Pos n) : off s (Ks R 0) true p ≤ 0 := by
  rw [off_eq]
  have h1 := h.pos _ (idx_le true p)
  have h2 := (coef_bound true p).2.2 rfl
  have h3 := h.Ks_ge 0
  have h4 := h.big
  have h5 := h.T1
  nlinarith

lemma off_false_ge (h : Vals n s T R) (j : Fin 3) (p : Pos n) : 1 - T ≤ off s (Ks R j) false p := by
  rw [off_eq]
  have h1 := h.le _ (idx_le false p)
  have h2 := (coef_bound false p).2.1 rfl
  have h3 := h.Ks_ge j
  have h4 := h.big
  have h5 := h.T1
  nlinarith

/-- **Lemma 2.1.** The paths of the bases that are not mates are disjoint. -/
lemma fix_inj (h : Vals n s T R) {Mid : Type} {mid : Mid → ℤ} {N : ℤ}
    (hsep : ∀ a b, a ≠ b → 2 * R ^ 4 < |mid a - mid b|) (hlo : ∀ a, 3 * R ^ 4 < mid a)
    (hhi : ∀ a, mid a < N - 1 - 2 * R ^ 4) (hN : 3 * R ^ 4 + 1 < N) {c c' : Fix n s R Mid} {p p' : Pos n}
    (he : fx mid N c + off s (Ks R (fam c)) (dir c) p = fx mid N c' + off s (Ks R (fam c')) (dir c') p') :
    c = c' ∧ p = p' := by
  have o := fun (c : Fix n s R Mid) p ↦ abs_le.1 (h.off_abs (fam c) (dir c) p)
  have hub1 : ∀ u : hubs n s R, ∃ q : Fin n × Fin 4, (u : Fin 3 × ℤ).2 = hub s (Ks R (u : Fin 3 × ℤ).1) q := by
    rintro ⟨u, hu⟩
    obtain ⟨⟨j, q⟩, -, rfl⟩ := mem_image.1 hu
    exact ⟨q, rfl⟩
  have hub2 : ∀ u : hubs n s R, (u : Fin 3 × ℤ).2 ≤ R ^ 4 := fun u ↦ by
    obtain ⟨q, hq⟩ := hub1 u
    rw [hq]; exact (h.hub_bounds _ q).2
  have o1 := o c p
  have o2 := o c' p'
  rcases c with u | (a | x) <;> rcases c' with u' | (a' | x') <;> simp only [fx, fam, dir] at he o1 o2
  · obtain ⟨q, hq⟩ := hub1 u
    obtain ⟨q', hq'⟩ := hub1 u'
    rw [hq, hq'] at he
    obtain ⟨h1, h2, h3⟩ := h.hub_paths he
    refine ⟨?_, h3⟩
    congr 1
    exact Subtype.ext (Prod.ext h1 (by rw [hq, hq', h2]))
  · have := hub2 u; have := hlo a'; omega
  · have := hub2 u; omega
  · have := hub2 u'; have := hlo a; omega
  · by_cases haa : a = a'
    · subst haa
      exact ⟨rfl, off_injective h (h.Ks_ge 0) false (by linarith)⟩
    · have h1 := hsep a a' haa
      have : |mid a - mid a'| ≤ 2 * R ^ 4 := abs_le.2 ⟨by omega, by omega⟩
      omega
  · have := hhi a; omega
  · have := hub2 u'; omega
  · have := hhi a'; omega
  · exact ⟨rfl, off_injective h (h.Ks_ge 0) true (by linarith)⟩

/-- **The frame.** -/
theorem exists_frame (h : Vals n s T R) {X Y : Finset ℤ} {N : ℤ} {Mid : Type} [Fintype Mid]
    (mid a₁ a₂ : Mid → ℤ) (j L : ℤ) (subX : X ⊆ Icc 1 (N - 1)) (subY : Y ⊆ Icc N (2 * N - 1))
    (hsep : ∀ a b, a ≠ b → 2 * R ^ 4 < |mid a - mid b|) (hlo : ∀ a, 3 * R ^ 4 < mid a)
    (hhi : ∀ a, mid a < N - 1 - 2 * R ^ 4) (hN : 3 * R ^ 4 + 1 < N)
    (hX : ∀ x ∈ X, (∃ j p, x = hub (n := n) s (Ks R j) p) ∨ (∃ a, mid a = x) ∨ x = N - 1)
    (hubX : ∀ j (p : Fin n × Fin 4), hub s (Ks R j) p ∈ X) (hNX : N - 1 ∈ X)
    (hends : ∀ a, mid a ∉ X → a₁ a ∈ Y ∧ a₂ a ∈ Y ∧ |a₂ a - a₁ a| = mid a)
    (hmate : ∀ t, j ≤ t → t < j + L → ∃ y ∈ Y, y + t ∈ Y) (hj : R ^ 4 + 2 ≤ j)
    (hjL : j + L + R ^ 4 ≤ N - 1)
    (hL : 2 * (Fintype.card (Pos n) : ℤ) ^ 2 * (12 * n + 1 + Fintype.card Mid) < L) :
    ∃ (C : Type) (_ : Fintype C) (F : Frame n s X Y N C),
      (∀ a, mid a ∉ X → ∃ b, F.val b = mid a ∧ F.e₁ b = a₁ a ∧ F.e₂ b = a₂ a) ∧
      (∀ x, (∃ a, ∃ u ∈ Uset n s R, F.slot x = mid a + u) ∨
        F.slot x ∈ Icc (j - R ^ 4) (j + L + R ^ 4) ∨ F.slot x ∈ ends n s R N) ∧
      (#(univ.image F.slot) : ℤ) ≤ L := by
  let Cc := Fix n s R Mid
  let o : Cc → Pos n → ℤ := fun c p ↦ off s (Ks R (fam c)) (!dir c) p
  let fs : Cc × Pos n → ℤ := fun x ↦ fx mid N x.1 + off s (Ks R (fam x.1)) (dir x.1) x.2
  have hcC : Fintype.card Cc ≤ 12 * n + 1 + Fintype.card Mid := by
    have h1 : #(hubs n s R) ≤ 12 * n := card_image_le.trans (le_of_eq (by
      rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin]; ring))
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]
    omega
  have hcC' : (Fintype.card Cc : ℤ) ≤ 12 * n + 1 + Fintype.card Mid := by exact_mod_cast hcC
  have hfb : (#(univ.image fs) : ℤ) ≤ Fintype.card Cc * Fintype.card (Pos n) := by
    have : #(univ.image fs) ≤ Fintype.card Cc * Fintype.card (Pos n) :=
      card_image_le.trans (by rw [card_univ, Fintype.card_prod])
    exact_mod_cast this
  obtain ⟨t, ht1, ht2, ht3⟩ := exists_places o (fun c ↦ off_injective h (h.Ks_ge _) _)
    (univ.image fs) j L univ (by
      rw [card_univ]
      refine lt_of_le_of_lt ?_ hL
      calc _ ≤ (Fintype.card (Pos n) : ℤ) * (Fintype.card Cc * Fintype.card (Pos n) +
            Fintype.card Cc * Fintype.card (Pos n)) := by gcongr
        _ = 2 * (Fintype.card (Pos n) : ℤ) ^ 2 * Fintype.card Cc := by ring
        _ ≤ _ := by gcongr)
  have ht1' := fun c ↦ ht1 c (mem_univ _)
  choose! y hy1 hy2 using hmate
  let val : Cc × Bool → ℤ := fun x ↦ if x.2 = dir x.1 then fx mid N x.1 else t x.1
  let e₁ : Cc × Bool → ℤ := fun x ↦ if x.2 = dir x.1 then
    (match x.1 with | .inr (.inl a) => a₁ a | _ => 0) else y (t x.1)
  let e₂ : Cc × Bool → ℤ := fun x ↦ if x.2 = dir x.1 then
    (match x.1 with | .inr (.inl a) => a₂ a | _ => 0) else y (t x.1) + t x.1
  have hvt : ∀ c, val (c, dir c) = fx mid N c := fun c ↦ if_pos rfl
  have hvf : ∀ c, val (c, !dir c) = t c := fun c ↦ if_neg (by simp)
  have hbool : ∀ (c : Cc) (b : Bool), b = dir c ∨ b = !dir c := fun c b ↦ by
    cases b <;> cases dir c <;> simp
  have hslot1 : ∀ c p, val (c, dir c) + off s (Ks R (fam c)) (dir c) p = fs (c, p) := fun c p ↦ by
    rw [hvt]
  have hslot2 : ∀ c p, val (c, !dir c) + off s (Ks R (fam c)) (!dir c) p = t c + o c p := fun c p ↦ by
    rw [hvf]
  have hfixX : ∀ c : Cc, fx mid N c ∉ X → ∃ a : Mid, c = (.inr (.inl a) : Fix n s R Mid) := by
    rintro (⟨u, hu⟩ | (a | x)) hc
    · obtain ⟨⟨i, q⟩, -, rfl⟩ := mem_image.1 hu
      exact absurd (hubX i q) hc
    · exact ⟨a, rfl⟩
    · exact absurd hNX hc
  have hRpos : 0 ≤ R ^ 4 := by have := h.big; positivity
  have hR1 : R ≤ R ^ 4 := by
    have h1 : 1 ≤ R := by have := h.big; have := h.T1; omega
    exact le_self_pow₀ h1 (by norm_num)
  have hfr : ∀ (c : Cc) p, 2 ≤ fs (c, p) ∧ fs (c, p) ≤ N - 1 := by
    rintro (⟨u, hu⟩ | (a | x)) p
    · obtain ⟨⟨i, q⟩, -, rfl⟩ := mem_image.1 hu
      have h1 := h.hub_bounds i q
      have h2 := off_false_ge h (i + 1) p
      have h3 := abs_le.1 (h.off_abs (i + 1) false p)
      have h4 := h.big
      have h5 := h.T1
      simp only [fs, fx, fam, dir]
      constructor <;> omega
    · have h3 := abs_le.1 (h.off_abs 0 false p)
      have := hlo a
      have := hhi a
      have h4 := h.big
      have h5 := h.T1
      simp only [fs, fx, fam, dir]
      constructor <;> omega
    · have h3 := abs_le.1 (h.off_abs 0 true p)
      have h2 := off_true_nonpos h p
      have h4 := h.big
      have h5 := h.T1
      simp only [fs, fx, fam, dir]
      constructor <;> omega
  have htr : ∀ (c : Cc) p, j - R ^ 4 ≤ t c + o c p ∧ t c + o c p ≤ j + L + R ^ 4 := fun c p ↦ by
    have h3 := abs_le.1 (h.off_abs (fam c) (!dir c) p)
    have := ht1' c
    simp only [o]
    constructor <;> omega
  let F : Frame n s X Y N Cc :=
    { val := val
      K := fun c ↦ Ks R (fam c)
      e₁ := e₁
      e₂ := e₂
      subX := subX
      subY := subY
      mem := by
        intro x hx
        rcases hX x hx with ⟨i, p, rfl⟩ | ⟨a, rfl⟩ | rfl
        · exact ⟨(.inl ⟨(i, hub s (Ks R i) p), mem_image.2 ⟨(i, p), mem_univ _, rfl⟩⟩, false), rfl⟩
        · exact ⟨(.inr (.inl a), false), rfl⟩
        · exact ⟨(.inr (.inr ()), true), rfl⟩
      mem₁ := by
        rintro ⟨c, b⟩ hb
        rcases hbool c b with rfl | rfl
        · rw [hvt] at hb
          obtain ⟨a, rfl⟩ := hfixX c hb
          exact (hends a hb).1
        · simp only [e₁, Bool.not_eq_eq_eq_not, Bool.eq_not_self, if_false]
          exact hy1 _ (ht1' c).1 (ht1' c).2
      mem₂ := by
        rintro ⟨c, b⟩ hb
        rcases hbool c b with rfl | rfl
        · rw [hvt] at hb
          obtain ⟨a, rfl⟩ := hfixX c hb
          exact (hends a hb).2.1
        · simp only [e₂, Bool.not_eq_eq_eq_not, Bool.eq_not_self, if_false]
          exact hy2 _ (ht1' c).1 (ht1' c).2
      diff := by
        rintro ⟨c, b⟩ hb
        rcases hbool c b with rfl | rfl
        · rw [hvt] at hb ⊢
          obtain ⟨a, rfl⟩ := hfixX c hb
          exact (hends a hb).2.2
        · rw [hvf]
          simp only [e₁, e₂, Bool.not_eq_eq_eq_not, Bool.eq_not_self, if_false]
          rw [add_sub_cancel_left, abs_of_nonneg]
          have := ht1' c; omega
      hubX := fun c p ↦ hubX _ p
      inj := by
        rintro ⟨⟨c, b⟩, p⟩ ⟨⟨c', b'⟩, p'⟩ he
        dsimp only at he
        rcases hbool c b with rfl | rfl <;> rcases hbool c' b' with rfl | rfl
        · rw [hslot1, hslot1] at he
          obtain ⟨rfl, rfl⟩ := fix_inj h hsep hlo hhi hN he
          rfl
        · rw [hslot1, hslot2] at he
          exact absurd (he ▸ mem_image_of_mem fs (mem_univ (c, p))) (ht2 c' (mem_univ _) p')
        · rw [hslot1, hslot2] at he
          exact absurd (he ▸ mem_image_of_mem fs (mem_univ (c', p'))) (ht2 c (mem_univ _) p)
        · rw [hslot2, hslot2] at he
          obtain ⟨rfl, rfl⟩ := ht3 c (mem_univ _) c' (mem_univ _) p p' he
          rfl
      range := by
        rintro ⟨⟨c, b⟩, p⟩
        dsimp only
        rcases hbool c b with rfl | rfl
        · rw [hslot1]; exact hfr c p
        · rw [hslot2]
          have := htr c p
          constructor <;> omega }
  refine ⟨Cc, inferInstance, F, fun a _ ↦ ⟨(.inr (.inl a), false), rfl, rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨⟨c, b⟩, p⟩
    change (∃ a, ∃ u ∈ _, val (c, b) + off s (Ks R (fam c)) b p = _) ∨
      val (c, b) + off s (Ks R (fam c)) b p ∈ _ ∨ val (c, b) + off s (Ks R (fam c)) b p ∈ _
    rcases hbool c b with rfl | rfl
    · rw [hslot1]
      rcases c with ⟨u, hu⟩ | (a | x)
      · obtain ⟨⟨i, q⟩, -, rfl⟩ := mem_image.1 hu
        exact .inr (.inr (mem_union_left _ (mem_image.2 ⟨((i, q), p), mem_univ _, rfl⟩)))
      · exact .inl ⟨a, _, mem_image_of_mem _ (mem_univ p), rfl⟩
      · exact .inr (.inr (mem_union_right _ (mem_image.2 ⟨p, mem_univ _, rfl⟩)))
    · rw [hslot2]
      exact .inr (.inl (mem_Icc.2 (htr c p)))
  · have h1 : #(univ.image F.slot) ≤ Fintype.card Cc * 2 * Fintype.card (Pos n) :=
      card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool])
    have h2 : (#(univ.image F.slot) : ℤ) ≤ Fintype.card Cc * 2 * Fintype.card (Pos n) := by
      exact_mod_cast h1
    have h3 : (1 : ℤ) ≤ Fintype.card (Pos n) := by
      have : 0 < Fintype.card (Pos n) := Fintype.card_pos_iff.2 ⟨.inl 0⟩
      omega
    refine h2.trans (le_trans ?_ hL.le)
    calc (Fintype.card Cc : ℤ) * 2 * Fintype.card (Pos n)
        ≤ (12 * n + 1 + Fintype.card Mid) * 2 * (Fintype.card (Pos n) * Fintype.card (Pos n)) := by
          gcongr; nlinarith
      _ = _ := by ring

end SlaterSeq

/-
Lemma 2.1: slots on one path are distinct, paths of different hubs are disjoint, and the set `U`.
-/
import LeanProofs.SlaterSeq.Layout

namespace SlaterSeq

open Finset

/-- The prescribed values `s 0, …, s n`, distinct and in `[1, T]`, and the base `R` of the digits. -/
structure Vals (n : ℕ) (s : ℕ → ℤ) (T R : ℤ) : Prop where
  pos : ∀ i ≤ n, 1 ≤ s i
  le : ∀ i ≤ n, s i ≤ T
  inj : ∀ i ≤ n, ∀ j ≤ n, s i = s j → i = j
  lt : ∀ i < n, s i < s (i + 1)
  big : 8 * (T + n + 2) ≤ R

/-- The multiple of `K` in an offset. -/
def coef {n : ℕ} : Bool → Pos n → ℤ
  | _, .inl _ => 0
  | false, .inr (_, 0) => 1
  | false, .inr (i, 1) => 2 * i + 5
  | false, .inr (_, 2) => 2
  | true, .inr (_, 0) => -2
  | true, .inr (i, 1) => -(2 * i + 5)
  | true, .inr (_, 2) => -1

/-- The index `i` of the remainder `1 - s i` of an offset. -/
def idx {n : ℕ} : Bool → Pos n → ℕ
  | _, .inl i => i
  | false, .inr (i, 0) => i
  | false, .inr (i, 1) => i
  | false, .inr (i, 2) => i + 1
  | true, .inr (i, 0) => i
  | true, .inr (i, 1) => i + 1
  | true, .inr (i, 2) => i + 1

lemma off_eq {n : ℕ} (s : ℕ → ℤ) (K : ℤ) (b : Bool) (p : Pos n) :
    off s K b p = coef b p * K + 1 - s (idx b p) := by
  rcases p with i | ⟨i, e⟩
  · cases b <;> simp [off, coef, idx]
  · cases b <;> fin_cases e <;> simp [off, coef, idx] <;> ring

lemma idx_le {n : ℕ} (b : Bool) (p : Pos n) : idx b p ≤ n := by
  rcases p with i | ⟨i, e⟩
  · cases b <;> simp only [idx] <;> omega
  · cases b <;> fin_cases e <;> simp only [idx] <;> omega

lemma coef_bound {n : ℕ} (b : Bool) (p : Pos n) :
    |coef b p| ≤ 2 * n + 5 ∧ (b = false → 0 ≤ coef b p) ∧ (b = true → coef b p ≤ 0) := by
  rcases p with i | ⟨i, e⟩
  · cases b <;> simp only [coef, abs_zero] <;> refine ⟨by omega, by simp, by simp⟩
  · have := i.2
    cases b <;> fin_cases e <;> simp only [coef] <;>
      refine ⟨abs_le.2 ⟨by omega, by omega⟩, fun h ↦ ?_, fun h ↦ ?_⟩ <;> first | omega | simp at h

lemma pos_ext {n : ℕ} (b : Bool) {p p' : Pos n} (h1 : coef b p = coef b p') (h2 : idx b p = idx b p') :
    p = p' := by
  rcases p with i | ⟨i, e⟩ <;> rcases p' with i' | ⟨i', e'⟩
  · cases b <;> simp only [idx] at h2 <;> rw [Fin.ext h2]
  · cases b <;> fin_cases e' <;> simp only [coef] at h1 <;> omega
  · cases b <;> fin_cases e <;> simp only [coef] at h1 <;> omega
  · cases b <;> fin_cases e <;> fin_cases e' <;> simp only [coef, idx] at h1 h2 <;>
      first
      | omega
      | (obtain rfl : i = i' := Fin.ext (by omega)
         rfl)

/-- Comparing one digit. -/
lemma digit {R a b a' b' : ℤ} (ha : 2 * |a| < R) (ha' : 2 * |a'| < R) (h : a + R * b = a' + R * b') :
    a = a' ∧ b = b' := by
  have h1 := abs_le.1 (le_refl |a|)
  have h2 := abs_le.1 (le_refl |a'|)
  have h3 : a - a' = R * (b' - b) := by linarith
  have h4 : b' - b = 0 := by
    by_contra h5
    have h6 : 1 ≤ |b' - b| := Int.one_le_abs h5
    have h7 : |a - a'| = R * |b' - b| := by
      rw [h3, abs_mul, abs_of_pos (by linarith [abs_nonneg a])]
    have h8 : |a - a'| < R := by rw [abs_lt]; constructor <;> linarith
    nlinarith [abs_nonneg a]
  rw [h4, mul_zero] at h3
  exact ⟨by linarith, by linarith⟩

variable {n : ℕ} {s : ℕ → ℤ} {T R : ℤ}

lemma Vals.T1 (h : Vals n s T R) : 1 ≤ T := (h.pos 0 (Nat.zero_le _)).trans (h.le 0 (Nat.zero_le _))

/-- The slots of one path are distinct. -/
lemma off_injective (h : Vals n s T R) {K : ℤ} (hK : R ≤ K) (b : Bool) :
    Function.Injective (off (n := n) s K b) := by
  intro p p' he
  rw [off_eq, off_eq] at he
  have h1 := h.pos _ (idx_le b p)
  have h2 := h.le _ (idx_le b p)
  have h3 := h.pos _ (idx_le b p')
  have h4 := h.le _ (idx_le b p')
  have h5 := h.big
  have h6 := h.T1
  obtain ⟨h7, h8⟩ := digit (R := K) (a := 1 - s (idx b p)) (b := coef b p) (a' := 1 - s (idx b p'))
    (b' := coef b p')
    (by have : |1 - s (idx b p)| ≤ T := abs_le.2 ⟨by omega, by omega⟩
        omega)
    (by have : |1 - s (idx b p')| ≤ T := abs_le.2 ⟨by omega, by omega⟩
        omega) (by linarith)
  exact pos_ext b h8 (h.inj _ (idx_le _ _) _ (idx_le _ _) (by linarith))

/-- The three hub sizes. -/
def Ks (R : ℤ) (j : Fin 3) : ℤ := R ^ ((j : ℕ) + 1)

lemma Vals.Ks_ge (h : Vals n s T R) (j : Fin 3) : R ≤ Ks R j := by
  have h1 : 1 ≤ R := by have := h.big; have := h.T1; omega
  calc R = R ^ 1 := (pow_one R).symm
    _ ≤ R ^ ((j : ℕ) + 1) := pow_le_pow_right₀ h1 (by omega)

lemma Vals.Ks_le (h : Vals n s T R) (j : Fin 3) : Ks R j ≤ R ^ 3 := by
  have h1 : 1 ≤ R := by have := h.big; have := h.T1; omega
  exact pow_le_pow_right₀ h1 (by omega)

/-- All offsets are bounded. -/
lemma Vals.off_abs (h : Vals n s T R) (j : Fin 3) (b : Bool) (p : Pos n) :
    |off s (Ks R j) b p| ≤ R ^ 4 := by
  rw [off_eq]
  have h1 := h.pos _ (idx_le b p)
  have h2 := h.le _ (idx_le b p)
  have h3 := (coef_bound b p).1
  have h4 := h.Ks_ge j
  have h5 := h.Ks_le j
  have h6 := h.big
  have h7 := h.T1
  have h8 : |coef b p * Ks R j| ≤ (2 * n + 5) * R ^ 3 := by
    rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ Ks R j by omega)]
    gcongr
    omega
  have h9 : |1 - s (idx b p)| ≤ T := abs_le.2 ⟨by omega, by omega⟩
  have h10 : T ≤ R ^ 3 := by
    have : R ≤ R ^ 3 := by simpa [Ks] using h.Ks_le 0
    omega
  calc |coef b p * Ks R j + 1 - s (idx b p)| = |coef b p * Ks R j + (1 - s (idx b p))| := by
        congr 1; ring
    _ ≤ (2 * n + 5) * R ^ 3 + R ^ 3 := (abs_add_le _ _).trans (add_le_add h8 (h9.trans h10))
    _ = (2 * n + 6) * R ^ 3 := by ring
    _ ≤ R * R ^ 3 := by
        have : 0 ≤ R ^ 3 := by omega
        gcongr; omega
    _ = R ^ 4 := by ring

/-- The offsets of upward paths that use the smallest hubs. -/
noncomputable def Uset (n : ℕ) (s : ℕ → ℤ) (R : ℤ) : Finset ℤ := univ.image (off (n := n) s (Ks R 0) false)

lemma Vals.U_nonpos (h : Vals n s T R) {u : ℤ} (hu : u ∈ Uset n s R) (h0 : u ≤ 0) :
    ∃ i ≤ n, u = 1 - s i := by
  obtain ⟨p, -, rfl⟩ := mem_image.1 hu
  rw [off_eq] at h0 ⊢
  have h1 := h.le _ (idx_le false p)
  have h2 := (coef_bound false p).2.1 rfl
  have h3 := h.Ks_ge 0
  have h4 := h.big
  have h5 := h.T1
  have h6 : coef false p = 0 := by
    by_contra h7
    have : 1 ≤ coef false p := by omega
    nlinarith
  exact ⟨_, idx_le false p, by rw [h6]; ring⟩

/-- The multiple of `K` in a hub. -/
def hcoef {n : ℕ} : Fin n × Fin 4 → ℤ
  | (_, 0) => 1
  | (_, 1) => 2
  | (i, 2) => 2 * i + 4
  | (i, 3) => 2 * i + 3

lemma hcoef_bound (p : Fin n × Fin 4) : 1 ≤ hcoef p ∧ hcoef p ≤ 2 * n + 2 := by
  obtain ⟨i, e⟩ := p
  have := i.2
  fin_cases e <;> simp only [hcoef] <;> omega

lemma Vals.hub_eq (h : Vals n s T R) (K : ℤ) (p : Fin n × Fin 4) :
    0 ≤ hub s K p - hcoef p * K ∧ hub s K p - hcoef p * K ≤ T := by
  obtain ⟨i, e⟩ := p
  have h1 := h.lt i i.2
  have h2 := h.pos i i.2.le
  have h3 := h.le (i + 1) i.2
  have h4 := h.T1
  fin_cases e <;> simp only [hub, hcoef] <;> constructor <;> linarith

/-- The multiple determines the hub. -/
lemma hub_of_hcoef (K : ℤ) {p p' : Fin n × Fin 4} (he : hcoef p = hcoef p') : hub s K p = hub s K p' := by
  obtain ⟨i, e⟩ := p
  obtain ⟨i', e'⟩ := p'
  fin_cases e <;> fin_cases e' <;> simp only [hcoef] at he <;>
    first
    | rfl
    | omega
    | (obtain rfl : i = i' := Fin.ext (by omega)
       rfl)

/-- **Paths of hubs are disjoint.** The hubs of size `Ks R j` use paths with steps of size
`Ks R (j + 1)`. -/
lemma Vals.hub_paths (h : Vals n s T R) {j j' : Fin 3} {p p' : Fin n × Fin 4} {x x' : Pos n}
    (he : hub s (Ks R j) p + off s (Ks R (j + 1)) false x =
      hub s (Ks R j') p' + off s (Ks R (j' + 1)) false x') :
    j = j' ∧ hub s (Ks R j) p = hub s (Ks R j') p' ∧ x = x' := by
  obtain ⟨a1, a2⟩ := h.hub_eq (Ks R j) p
  obtain ⟨a3, a4⟩ := h.hub_eq (Ks R j') p'
  obtain ⟨b1, b2⟩ := hcoef_bound p
  obtain ⟨b3, b4⟩ := hcoef_bound p'
  have c1 := h.pos _ (idx_le false x)
  have c2 := h.le _ (idx_le false x)
  have c3 := h.pos _ (idx_le false x')
  have c4 := h.le _ (idx_le false x')
  have d1 := (coef_bound false x).1
  have d2 := (coef_bound false x).2.1 rfl
  have d3 := (coef_bound false x').1
  have d4 := (coef_bound false x').2.1 rfl
  rw [abs_of_nonneg d2] at d1
  rw [abs_of_nonneg d4] at d3
  have hb := h.big
  have hT := h.T1
  have he' := he
  rw [off_eq, off_eq] at he
  have hjj : j = j' ∧ hcoef p = hcoef p' := by
    set δ := hub s (Ks R j) p - hcoef p * Ks R j with hδ
    set δ' := hub s (Ks R j') p' - hcoef p' * Ks R j' with hδ'
    have e1 : hub s (Ks R j) p = hcoef p * Ks R j + δ := by rw [hδ]; ring
    have e2 : hub s (Ks R j') p' = hcoef p' * Ks R j' + δ' := by rw [hδ']; ring
    rw [e1, e2] at he
    have key : ∀ e e' α β γ α' β' γ' : ℤ, |e| ≤ T → |e'| ≤ T → 0 ≤ α → α ≤ 2 * n + 5 → 0 ≤ β →
        β ≤ 2 * n + 5 → 0 ≤ α' → α' ≤ 2 * n + 5 → 0 ≤ β' → β' ≤ 2 * n + 5 →
        e + R * (α + R * (β + R * γ)) = e' + R * (α' + R * (β' + R * γ')) →
        α = α' ∧ β = β' ∧ γ = γ' := by
      intro e e' α β γ α' β' γ' g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 hg
      obtain ⟨-, k1⟩ := digit (by omega) (by omega) hg
      obtain ⟨k2, k3⟩ := digit (by rw [abs_of_nonneg g3]; omega) (by rw [abs_of_nonneg g7]; omega) k1
      obtain ⟨k4, k5⟩ := digit (by rw [abs_of_nonneg g5]; omega) (by rw [abs_of_nonneg g9]; omega) k3
      exact ⟨k2, k4, k5⟩
    have f1 : |δ + 1 - s (idx false x)| ≤ T := abs_le.2 ⟨by omega, by omega⟩
    have f2 : |δ' + 1 - s (idx false x')| ≤ T := abs_le.2 ⟨by omega, by omega⟩
    have k0 : Ks R 0 = R := by simp [Ks]
    have k1 : Ks R 1 = R * R := by simp [Ks]; ring
    have k2 : Ks R 2 = R * R * R := by simp [Ks]; ring
    have z01 : (0 : Fin 3) + 1 = 1 := rfl
    have z12 : (1 : Fin 3) + 1 = 2 := rfl
    have z20 : (2 : Fin 3) + 1 = 0 := rfl
    have hcases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hcases j with rfl | rfl | rfl <;> rcases hcases j' with rfl | rfl | rfl <;>
      simp only [z01, z12, z20, k0, k1, k2] at he
    · have := key _ _ (hcoef p) (coef false x) 0 (hcoef p') (coef false x') 0 f1 f2 (by omega)
        (by omega) d2 d1 (by omega) (by omega) d4 d3 (by linarith)
      exact ⟨rfl, this.1⟩
    · have := key _ _ (hcoef p) (coef false x) 0 0 (hcoef p') (coef false x') f1 f2 (by omega)
        (by omega) d2 d1 (by omega) (by omega) (by omega) (by omega) (by linarith)
      omega
    · have := key _ _ (hcoef p) (coef false x) 0 (coef false x') 0 (hcoef p') f1 f2 (by omega)
        (by omega) d2 d1 d4 d3 (by omega) (by omega) (by linarith)
      omega
    · have := key _ _ 0 (hcoef p) (coef false x) (hcoef p') (coef false x') 0 f1 f2 (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) d4 d3 (by linarith)
      omega
    · have := key _ _ 0 (hcoef p) (coef false x) 0 (hcoef p') (coef false x') f1 f2 (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by linarith)
      exact ⟨rfl, this.2.1⟩
    · have := key _ _ 0 (hcoef p) (coef false x) (coef false x') 0 (hcoef p') f1 f2 (by omega)
        (by omega) (by omega) (by omega) d4 d3 (by omega) (by omega) (by linarith)
      omega
    · have := key _ _ (coef false x) 0 (hcoef p) (hcoef p') (coef false x') 0 f1 f2 d2 d1
        (by omega) (by omega) (by omega) (by omega) d4 d3 (by linarith)
      omega
    · have := key _ _ (coef false x) 0 (hcoef p) 0 (hcoef p') (coef false x') f1 f2 d2 d1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by linarith)
      omega
    · have := key _ _ (coef false x) 0 (hcoef p) (coef false x') 0 (hcoef p') f1 f2 d2 d1
        (by omega) (by omega) d4 d3 (by omega) (by omega) (by linarith)
      exact ⟨rfl, this.2.2⟩
  obtain ⟨rfl, h2⟩ := hjj
  have h3 := hub_of_hcoef (s := s) (Ks R j) h2
  refine ⟨rfl, h3, off_injective h (h.Ks_ge (j + 1)) false ?_⟩
  rw [h3] at he'
  linarith

/-- Hubs are positive and bounded. -/
lemma Vals.hub_bounds (h : Vals n s T R) (j : Fin 3) (p : Fin n × Fin 4) :
    R ≤ hub s (Ks R j) p ∧ hub s (Ks R j) p ≤ R ^ 4 := by
  obtain ⟨a1, a2⟩ := h.hub_eq (Ks R j) p
  obtain ⟨b1, b2⟩ := hcoef_bound p
  have h4 := h.Ks_ge j
  have h5 := h.Ks_le j
  have h6 := h.big
  have h7 := h.T1
  have hR : R ≤ R ^ 3 := h4.trans h5
  constructor
  · nlinarith
  · have : hcoef p * Ks R j ≤ (2 * n + 2) * R ^ 3 := by gcongr; omega
    calc _ ≤ (2 * n + 2) * R ^ 3 + R ^ 3 := by linarith
      _ = (2 * n + 3) * R ^ 3 := by ring
      _ ≤ R * R ^ 3 := by
          have : 0 ≤ R ^ 3 := by omega
          gcongr; omega
      _ = R ^ 4 := by ring

end SlaterSeq

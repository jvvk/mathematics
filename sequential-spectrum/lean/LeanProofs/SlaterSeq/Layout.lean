/-
Section 2: the paths of withheld slots and the pendant edges.

Deviation from the paper, which makes the construction shorter: every base whose path runs upwards is
coupled with one whose path runs downwards and uses the same hubs. For every `k` the two paths together
need exactly one pendant edge at each of the four hubs of every segment, so no reservoirs and no parity
conditions are needed.
-/
import Mathlib

namespace SlaterSeq

open Finset

/-- Positions on a path: the `n + 1` places a base can occupy, and three more in each segment. -/
abbrev Pos (n : ℕ) : Type := Fin (n + 1) ⊕ Fin n × Fin 3

/-- Offsets of the positions from the base. The path of `(K, false)` runs upwards, that of `(K, true)`
downwards. -/
def off {n : ℕ} (s : ℕ → ℤ) (K : ℤ) : Bool → Pos n → ℤ
  | _, .inl i => 1 - s i
  | false, .inr (i, 0) => 1 - s i + K
  | false, .inr (i, 1) => 1 - s i + (2 * i + 5) * K
  | false, .inr (i, 2) => 1 - s (i + 1) + 2 * K
  | true, .inr (i, 0) => 1 - s i - 2 * K
  | true, .inr (i, 1) => 1 - s (i + 1) - (2 * i + 5) * K
  | true, .inr (i, 2) => 1 - s (i + 1) - K

/-- The four hubs `A, A', B, B'` of a segment. -/
def hub {n : ℕ} (s : ℕ → ℤ) (K : ℤ) : Fin n × Fin 4 → ℤ
  | (_, 0) => K
  | (_, 1) => 2 * K
  | (i, 2) => (2 * i + 4) * K
  | (i, 3) => (2 * i + 3) * K + s (i + 1) - s i

/-- The lower slot filled by the pendant edge at a given hub, when the bases occupy position `j`. -/
def loP {n : ℕ} (j : Fin (n + 1)) (p : Fin n × Fin 4) : Bool × Pos n :=
  if (p.1 : ℕ) < j then
    match p with
    | (i, 0) => (false, .inl i.castSucc)
    | (i, 1) => (true, .inr (i, 0))
    | (i, 2) => (true, .inr (i, 1))
    | (i, 3) => (false, .inr (i, 2))
  else
    match p with
    | (i, 0) => (true, .inr (i, 2))
    | (i, 1) => (false, .inl i.succ)
    | (i, 2) => (false, .inr (i, 0))
    | (i, 3) => (true, .inr (i, 1))

/-- The upper slot. -/
def hiP {n : ℕ} (j : Fin (n + 1)) (p : Fin n × Fin 4) : Bool × Pos n :=
  if (p.1 : ℕ) < j then
    match p with
    | (i, 0) => (false, .inr (i, 0))
    | (i, 1) => (true, .inl i.castSucc)
    | (i, 2) => (true, .inr (i, 2))
    | (i, 3) => (false, .inr (i, 1))
  else
    match p with
    | (i, 0) => (true, .inl i.succ)
    | (i, 1) => (false, .inr (i, 2))
    | (i, 2) => (false, .inr (i, 1))
    | (i, 3) => (true, .inr (i, 0))

/-- The two slots of a pendant edge differ by its hub. -/
lemma off_hiP {n : ℕ} (s : ℕ → ℤ) (K : ℤ) (j : Fin (n + 1)) (p : Fin n × Fin 4) :
    (hiP j p).1 = (loP j p).1 ∧
      off s K (hiP j p).1 (hiP j p).2 = off s K (loP j p).1 (loP j p).2 + hub s K p := by
  obtain ⟨i, e⟩ := p
  unfold hiP loP
  split_ifs <;> fin_cases e <;> refine ⟨rfl, ?_⟩ <;>
    simp only [off, hub, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] <;> ring

/-- Bases at position `j`, lower slots and upper slots of pendant edges. -/
def place {C : Type} {n : ℕ} (j : Fin (n + 1)) :
    (C × Bool) ⊕ ((C × Fin n × Fin 4) ⊕ (C × Fin n × Fin 4)) → (C × Bool) × Pos n
  | .inl b => (b, .inl j)
  | .inr (.inl (c, p)) => ((c, (loP j p).1), (loP j p).2)
  | .inr (.inr (c, p)) => ((c, (hiP j p).1), (hiP j p).2)

lemma place_surjective {C : Type} {n : ℕ} (j : Fin (n + 1)) :
    Function.Surjective (place (C := C) j) := by
  rintro ⟨⟨c, b⟩, i | ⟨i, e⟩⟩
  · rcases lt_trichotomy (i : ℕ) j with h | h | h
    · have hi : (i : ℕ) < n := by omega
      cases b
      · exact ⟨.inr (.inl (c, (⟨i, hi⟩, 0))), by simp [place, loP, h]⟩
      · exact ⟨.inr (.inr (c, (⟨i, hi⟩, 1))), by simp [place, hiP, h]⟩
    · obtain rfl : i = j := Fin.ext h
      exact ⟨.inl (c, b), rfl⟩
    · have hi : (i : ℕ) - 1 < n := by omega
      have h' : (⟨(i : ℕ) - 1, hi⟩ : Fin n).succ = i := Fin.ext (by simp; omega)
      have h2 : ¬ ((i : ℕ) - 1 < j) := by omega
      cases b
      · exact ⟨.inr (.inl (c, (⟨(i : ℕ) - 1, hi⟩, 1))), by simp only [place, loP, h2, if_false, h']⟩
      · exact ⟨.inr (.inr (c, (⟨(i : ℕ) - 1, hi⟩, 0))), by simp only [place, hiP, h2, if_false, h']⟩
  · by_cases h : (i : ℕ) < j <;> cases b <;> fin_cases e
    · exact ⟨.inr (.inr (c, (i, 0))), by simp [place, hiP, h]⟩
    · exact ⟨.inr (.inr (c, (i, 3))), by simp [place, hiP, h]⟩
    · exact ⟨.inr (.inl (c, (i, 3))), by simp [place, loP, h]⟩
    · exact ⟨.inr (.inl (c, (i, 1))), by simp [place, loP, h]⟩
    · exact ⟨.inr (.inl (c, (i, 2))), by simp [place, loP, h]⟩
    · exact ⟨.inr (.inr (c, (i, 2))), by simp [place, hiP, h]⟩
    · exact ⟨.inr (.inl (c, (i, 2))), by simp [place, loP, h]⟩
    · exact ⟨.inr (.inr (c, (i, 2))), by simp [place, hiP, h]⟩
    · exact ⟨.inr (.inr (c, (i, 1))), by simp [place, hiP, h]⟩
    · exact ⟨.inr (.inr (c, (i, 3))), by simp [place, hiP, h]⟩
    · exact ⟨.inr (.inl (c, (i, 3))), by simp [place, loP, h]⟩
    · exact ⟨.inr (.inl (c, (i, 0))), by simp [place, loP, h]⟩

/-- The bases and the pendant edges fill every slot of the paths exactly once. -/
lemma place_bijective {C : Type} [Fintype C] {n : ℕ} (j : Fin (n + 1)) :
    Function.Bijective (place (C := C) j) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨place_surjective j, ?_⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- Greedy choice of the places of the coupled bases. -/
lemma exists_places {C P : Type} [Fintype P] [DecidableEq C] (o : C → P → ℤ)
    (ho : ∀ c, Function.Injective (o c)) (Fb : Finset ℤ) (a L : ℤ) (D : Finset C)
    (hL : (Fintype.card P : ℤ) * (#Fb + #D * Fintype.card P) < L) :
    ∃ t : C → ℤ, (∀ c ∈ D, a ≤ t c ∧ t c < a + L) ∧ (∀ c ∈ D, ∀ p, t c + o c p ∉ Fb) ∧
      ∀ c ∈ D, ∀ c' ∈ D, ∀ p p', t c + o c p = t c' + o c' p' → c = c' ∧ p = p' := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp, by simp, by simp⟩
  | insert x D hx ih =>
    rw [card_insert_of_notMem hx] at hL
    have hL' : (Fintype.card P : ℤ) * (#Fb + #D * Fintype.card P) < L := by
      refine lt_of_le_of_lt ?_ hL
      gcongr; omega
    obtain ⟨t, h1, h2, h3⟩ := ih hL'
    let Bad : Finset ℤ := Fb ∪ (D ×ˢ univ).image fun p : C × P ↦ t p.1 + o p.1 p.2
    have hBad : #Bad ≤ #Fb + #D * Fintype.card P := (card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le.trans (by rw [card_product, card_univ])) _)
    let Bad' : Finset ℤ := (Bad ×ˢ univ).image fun p : ℤ × P ↦ p.1 - o x p.2
    have hBad' : (#Bad' : ℤ) < L := by
      have h4 : #Bad' ≤ (#Fb + #D * Fintype.card P) * Fintype.card P :=
        (card_image_le.trans (by rw [card_product, card_univ])).trans (Nat.mul_le_mul_right _ hBad)
      have h5 : (#Bad' : ℤ) ≤ (#Fb + #D * Fintype.card P) * Fintype.card P := by exact_mod_cast h4
      linarith
    obtain ⟨y, hy, hyn⟩ : ∃ y ∈ Ico a (a + L), y ∉ Bad' := by
      by_contra! hcon
      have := card_le_card (s := Ico a (a + L)) (t := Bad') hcon
      rw [Int.card_Ico] at this
      omega
    have hyB : ∀ e, y + o x e ∉ Bad := fun e he ↦ hyn (mem_image.2
      ⟨(y + o x e, e), mem_product.2 ⟨he, mem_univ _⟩, by simp⟩)
    have hold : ∀ c ∈ D, Function.update t x y c = t c := fun c hc ↦
      Function.update_of_ne (ne_of_mem_of_not_mem hc hx) _ _
    refine ⟨Function.update t x y, fun c hc ↦ ?_, fun c hc e ↦ ?_, fun c hc c' hc' e e' he ↦ ?_⟩
    · rcases mem_insert.1 hc with rfl | hc
      · rw [Function.update_self]; exact mem_Ico.1 hy
      · rw [hold c hc]; exact h1 c hc
    · rcases mem_insert.1 hc with rfl | hc
      · rw [Function.update_self]; exact fun h ↦ hyB e (mem_union_left _ h)
      · rw [hold c hc]; exact h2 c hc e
    · rcases mem_insert.1 hc with h5 | h5 <;> rcases mem_insert.1 hc' with h6 | h6
      · subst h5; subst h6; exact ⟨rfl, ho _ (by linarith)⟩
      · subst h5
        rw [hold c' h6, Function.update_self] at he
        exact absurd (mem_union_right _ (mem_image.2 ⟨(c', e'), mem_product.2
          ⟨h6, mem_univ _⟩, he.symm⟩)) (hyB e)
      · subst h6
        rw [hold c h5, Function.update_self] at he
        exact absurd (mem_union_right _ (mem_image.2 ⟨(c, e), mem_product.2
          ⟨h5, mem_univ _⟩, he⟩)) (hyB e')
      · rw [hold c h5, hold c' h6] at he; exact h3 c h5 c' h6 e e' he

end SlaterSeq

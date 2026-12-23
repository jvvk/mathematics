/-
Slater's Conjecture 17 (k-sequential graphs): definitions, the bound k ≤ |V|, and the empty spectrum.
Follows Section 1 and the opening of Section 2 of "Every finite set is the sequential spectrum of a
connected graph".
-/
import Mathlib

namespace SlaterSeq

open Finset

variable {V : Type*}

/-- The number of vertices and edges in total. -/
noncomputable def size (G : SimpleGraph V) : ℕ := Nat.card V + Nat.card G.edgeSet

/-- `G` is `k`-sequential: `k, …, k + n - 1` are placed bijectively on the vertices and edges, and each
edge carries the difference of the numbers at its ends. -/
def IsSequential (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V ⊕ G.edgeSet → ℕ, Function.Injective f ∧ Set.range f = Set.Ico k (k + size G) ∧
    ∀ (u v : V) (h : G.Adj u v),
      (f (Sum.inr ⟨s(u, v), h⟩) : ℤ) = |(f (Sum.inl u) : ℤ) - f (Sum.inl v)|

/-- The target of the formalisation (Theorem 1.2 without the bound on the size). -/
def MainStatement : Prop :=
  ∀ S : Finset ℕ, (∀ s ∈ S, 0 < s) →
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧
      ∀ k : ℕ, 0 < k → (IsSequential G k ↔ k ∈ S)

/-- An edge never carries one of the `k` largest numbers. -/
lemma edge_lt {G : SimpleGraph V} {k : ℕ} {f : V ⊕ G.edgeSet → ℕ}
    (hr : Set.range f = Set.Ico k (k + size G))
    (hf : ∀ (u v : V) (h : G.Adj u v),
      (f (Sum.inr ⟨s(u, v), h⟩) : ℤ) = |(f (Sum.inl u) : ℤ) - f (Sum.inl v)|)
    (e : G.edgeSet) : f (Sum.inr e) < size G := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    have hu : f (Sum.inl u) ∈ Set.Ico k (k + size G) := hr ▸ Set.mem_range_self _
    have hv : f (Sum.inl v) ∈ Set.Ico k (k + size G) := hr ▸ Set.mem_range_self _
    have h := hf u v he
    simp only [Set.mem_Ico] at hu hv
    have : |(f (Sum.inl u) : ℤ) - f (Sum.inl v)| < size G := by
      rw [abs_lt]; constructor <;> push_cast [size] at * <;> omega
    have h' : (f (Sum.inr ⟨s(u, v), he⟩) : ℤ) < size G := by rw [h]; exact this
    exact_mod_cast h'

/-- Two numbers of size at least `n` differing by less than `k` sit on non-adjacent vertices; in
`K₄` this leaves only `k = 1`, which would give a graceful `K₅`. -/
theorem K4_empty (k : ℕ) (hk : 0 < k) : ¬ IsSequential (⊤ : SimpleGraph (Fin 4)) k := by
  rintro ⟨f, hinj, hr, hf⟩
  have huniv : (univ : Finset (⊤ : SimpleGraph (Fin 4)).edgeSet) =
      {⟨s(0, 1), by simp⟩, ⟨s(0, 2), by simp⟩, ⟨s(0, 3), by simp⟩, ⟨s(1, 2), by simp⟩,
        ⟨s(1, 3), by simp⟩, ⟨s(2, 3), by simp⟩} := by decide
  have hsize : size (⊤ : SimpleGraph (Fin 4)) = 10 := by
    have : Nat.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv]; rfl
    rw [size, this, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hlt := edge_lt hr hf
  rw [hsize] at hr hlt
  have hval : ∀ m, k ≤ m → m < k + 10 → ∃ z, f z = m := fun m h1 h2 ↦ by
    have : m ∈ Set.range f := by rw [hr]; exact ⟨h1, h2⟩
    exact this
  have hedge : ∀ (u v : Fin 4) (h : u ≠ v), ∃ e, (f (Sum.inr e) : ℤ) =
      |(f (Sum.inl u) : ℤ) - f (Sum.inl v)| := fun u v h ↦ ⟨⟨s(u, v), h⟩, hf u v h⟩
  have hmem : ∀ z, k ≤ f z := fun z ↦ by
    have : f z ∈ Set.range f := ⟨z, rfl⟩
    rw [hr] at this; exact this.1
  rcases Nat.lt_or_ge 1 k with h2 | h1
  · obtain ⟨z1, h1⟩ := hval (k + 9) (by omega) (by omega)
    obtain ⟨z2, h2'⟩ := hval (k + 8) (by omega) (by omega)
    rcases z1 with u | e
    · rcases z2 with v | e
      · have huv : u ≠ v := by rintro rfl; omega
        obtain ⟨e, he⟩ := hedge u v huv
        rw [h1, h2'] at he
        have := hmem (Sum.inr e)
        have h9 : |((k + 9 : ℕ) : ℤ) - (k + 8 : ℕ)| = 1 := by push_cast; norm_num
        rw [h9] at he
        omega
      · have := hlt e; omega
    · have := hlt e; omega
  · -- `k = 1`: count odd numbers.  The ten numbers `1..10` contain five odd ones.
    obtain rfl : k = 1 := by omega
    have hbij : (univ : Finset (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).edgeSet)).image f = Ico 1 11 := by
      ext m
      have := Set.ext_iff.1 hr m
      simpa using this
    have hsum : ∑ z, (f z % 2) = 5 := by
      have h := Finset.sum_image (s := univ) (g := f) (f := fun m ↦ m % 2)
        (fun a _ b _ h ↦ hinj h)
      rw [hbij] at h
      rw [← h]; decide
    rw [Fintype.sum_sum_type] at hsum
    have par : ∀ (u v : Fin 4) (h : (⊤ : SimpleGraph (Fin 4)).Adj u v),
        f (Sum.inr ⟨s(u, v), h⟩) % 2 = (f (Sum.inl u) + f (Sum.inl v)) % 2 := fun u v h ↦ by
      have h := hf u v h
      rcases abs_cases ((f (Sum.inl u) : ℤ) - f (Sum.inl v)) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        rw [h'] at h <;> omega
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, par 0 1 (by simp), par 0 2 (by simp), par 0 3 (by simp),
      par 1 2 (by simp), par 1 3 (by simp), par 2 3 (by simp)] at hsum
    simp only [Fin.sum_univ_four] at hsum
    omega

/-- The case `S = ∅` of the main statement. -/
theorem main_empty : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧
    ∀ k : ℕ, 0 < k → (IsSequential G k ↔ k ∈ (∅ : Finset ℕ)) :=
  ⟨Fin 4, inferInstance, ⊤, SimpleGraph.connected_top, fun k hk ↦ by
    simpa using K4_empty k hk⟩

end SlaterSeq

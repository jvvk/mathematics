import LeanProofs.SortTime.Times

/-! Transport of stable sorting through a projection onto selected rows. -/
namespace SortTime
noncomputable section
variable {m n b a d k : ℕ}

def slice (A : Mat m n) (f : Fin b → Fin m) (g : Fin a → Fin n) : Mat b a :=
  fun i j => A (f i) (g j)

def Shift (f : Fin b → Fin m) (d : ℕ) := ∀ i, (f i).val = d + i.val

theorem Shift.mono {f : Fin b → Fin m} (h : Shift f d) : StrictMono f :=
  fun i j hij => by have := h i; have := h j; omega

theorem Shift.cover {f : Fin b → Fin m} (h : Shift f d) {i : Fin m}
    (hi : d ≤ i.val) (hi' : i.val < d + b) : ∃ j, f j = i := by
  let j : Fin b := ⟨i.val - d, by omega⟩
  refine ⟨j, Fin.ext ?_⟩
  rw [h]
  dsimp [j]; omega

def ZeroOn (x : Fin n → Bool) (k : ℕ) := ∀ j : Fin n, j.val < k → x j = false

theorem zero_down {x y : Fin n → Bool} (h : toLex x ≤ toLex y) (hy : ZeroOn y k) :
    ZeroOn x k := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hj
    have he : ∀ l < j, x l = y l :=
      fun l hl => (ih l hl (by omega)).trans (hy l (by omega)).symm
    exact le_bot_iff.mp ((Pi.apply_le_of_toLex h he).trans (hy j hj).le)

def Selects (A : Mat m n) (f : Fin b → Fin m) (d k : ℕ) : Prop :=
  ∀ i, (∃ j, f j = i) ↔ d ≤ i.val ∧ ZeroOn (A i) k

def Sees (A : Mat m n) (f : Fin b → Fin m) (g : Fin a → Fin n) : Prop :=
  ∀ i j, slice A f g i = slice A f g j → A (f i) = A (f j)

theorem lex_window {x y : Fin n → Bool} {g : Fin a → Fin n}
    (hg : Shift g k) (hx : ZeroOn x k) (hy : ZeroOn y k)
    (h : toLex (x ∘ g) < toLex (y ∘ g)) : toLex x < toLex y := by
  obtain ⟨i, hi, hl⟩ := h
  refine ⟨g i, ?_, hl⟩
  intro j hj
  by_cases hj' : j.val < k
  · exact (hx _ hj').trans (hy _ hj').symm
  have := hg i
  obtain ⟨l, rfl⟩ := hg.cover (i := j) (by omega) (by omega)
  exact hi l (hg.mono.lt_iff_lt.mp hj)

theorem rank_strict {A : Mat m n} {i j : Fin m}
    (h : toLex (A i) < toLex (A j) ∨ A i = A j ∧ i < j) :
    (perm A).symm i < (perm A).symm j := by
  by_contra! hle
  let σ := perm A
  have e : σ (σ.symm j) = j := σ.apply_symm_apply _
  have e' : σ (σ.symm i) = i := σ.apply_symm_apply _
  have hs : toLex (A (σ (σ.symm j))) ≤ toLex (A (σ (σ.symm i))) := sorted A hle
  rw [e, e'] at hs
  rcases h with h|⟨h, hij⟩
  · exact h.not_ge hs
  have stable := (Tuple.eq_sort_iff.mp (show σ = Tuple.sort (fun i => toLex (A i)) from rfl)).2
  have ht : σ (σ.symm j) ≤ σ (σ.symm i) :=
    stable hle (by change toLex (A (σ (σ.symm j))) = toLex (A (σ (σ.symm i))); rw [e, e', h])
  rw [e, e'] at ht
  exact hij.not_ge ht

theorem rank_mono {A : Mat m n} {f : Fin b → Fin m} {g : Fin a → Fin n}
    (hf : StrictMono f) (hg : Shift g k) (hs : Selects A f d k) (he : Sees A f g) :
    StrictMono (fun i => (perm A).symm (f (perm (slice A f g) i))) := by
  let B := slice A f g
  have hz (i) := ((hs (f i)).mp ⟨i, rfl⟩).2
  intro i j hij
  apply rank_strict
  have h : toLex (B (perm B i)) ≤ toLex (B (perm B j)) := sorted B hij.le
  rcases h.eq_or_lt with eq|lt
  · have ht := (Tuple.eq_sort_iff.mp
      (show perm B = Tuple.sort (fun i => toLex (B i)) from rfl)).2
    exact Or.inr ⟨he _ _ (congrArg ofLex eq), hf (lt_of_le_of_ne (ht hij.le eq)
      ((perm B).injective.ne hij.ne))⟩
  · exact Or.inl (lex_window hg (hz _) (hz _) lt)

theorem Holds.tail {A : Mat m n} (h : Holds A d) {i : Fin m} (hi : d ≤ i.val) :
    d ≤ (perm A i).val := by
  by_contra! hlt
  have he := (perm A).injective (h _ hlt)
  omega

theorem fill_interval {f u : Fin b → Fin m} (hf : Shift f d)
    (hu : StrictMono u) (hlo : ∀ i, d ≤ (u i).val)
    (hfull : ∀ i j, d ≤ j.val → j < u i → ∃ l, u l = j) : ∀ i, u i = f i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hd := hf i
    rcases lt_trichotomy (u i) (f i) with lt|eq|gt
    · obtain ⟨l, e⟩ := hf.cover (hlo i) (by omega)
      have hl : l < i := hf.mono.lt_iff_lt.mp (e.trans_lt lt)
      exact False.elim (hl.ne (hu.injective ((ih l hl).trans e)))
    · exact eq
    · obtain ⟨l, e⟩ := hfull i (f i) (by omega) gt
      have hl : l < i := hu.lt_iff_lt.mp (e.trans_lt gt)
      exact False.elim (hl.ne (hf.mono.injective ((ih l hl).symm.trans e)))

theorem block_perm {A : Mat m n} {f u : Fin b → Fin m} {g : Fin a → Fin n}
    (hh : Holds A d) (hf : StrictMono f) (hu : Shift u d)
    (hg : Shift g k) (hs : Selects A f d k) (he : Sees A f g) :
    ∀ i, perm A (u i) = f (perm (slice A f g) i) := by
  let τ := perm (slice A f g)
  let σ := perm A
  let v := fun i => σ.symm (f (τ i))
  have ev (i) : σ (v i) = f (τ i) := σ.apply_symm_apply _
  have hv (i) : d ≤ (v i).val := by
    by_contra! hl
    have h1 := ((hs _).mp ⟨τ i, rfl⟩).1
    have h2 : σ (v i) = v i := hh _ hl
    rw [ev] at h2
    omega
  have hfull : ∀ i (j : Fin m), d ≤ j.val → j < v i → ∃ l, v l = j := by
    intro i j hj hji
    have hle : toLex (A (σ j)) ≤ toLex (A (σ (v i))) := sorted A hji.le
    rw [ev] at hle
    have hz := zero_down hle (((hs _).mp ⟨τ i, rfl⟩).2)
    obtain ⟨l, hl⟩ := (hs _).mpr ⟨hh.tail hj, hz⟩
    obtain ⟨a, rfl⟩ := τ.surjective l
    exact ⟨a, σ.injective ((ev a).trans hl)⟩
  intro i
  have eq : v i = u i := fill_interval hu (rank_mono hf hg hs he) hv hfull i
  exact (congrArg σ eq.symm).trans (ev i)

end
end SortTime

import LeanProofs.Slit236.Rotations

/-!
# Stanley's Problems 236–237: the canonical reading of a labelled cycle (Lemma 3(i), the reading convention)

A *canonical reading* is a balanced word whose first label is the least among the labels of its atoms at height `0`
(the note: "read each cycle from a position where its running increment is minimal, choosing among such positions
the one whose next atom has the least label"). `exists_unique_canon`: a labelled word of increment `0` with distinct
labels has exactly one canonical rotation. So each labelled cycle of increment `0` has exactly one canonical reading.
-/

namespace Slit236

variable {γ : Type*} {f : γ → ℤ} (lab : γ → ℕ)

/-- A canonical reading. -/
def Canon (f : γ → ℤ) (c : List γ) : Prop :=
  ∃ h : 0 < c.length, Bal f c ∧ ∀ i (hi : i < c.length), inc f (c.take i) = 0 → lab (c.get ⟨0, h⟩) ≤ lab (c.get ⟨i, hi⟩)

lemma canon_rotate_iff {v : List γ} (hv : inc f v = 0) {r : ℕ} (hr : r < v.length) :
    Canon lab f (v.rotate r) ↔ (∀ i < v.length, ps f v r ≤ ps f v i) ∧
      ∀ i (hi : i < v.length), ps f v i = ps f v r → lab (v[r]) ≤ lab (v[i]) := by
  have hk : 0 < v.length := by omega
  constructor
  · rintro ⟨h0, hb, hlab⟩
    have hmin := (bal_rotate_iff hv hr).1 hb
    refine ⟨hmin, fun i hi e => ?_⟩
    set t := (i + v.length - r) % v.length with ht
    have htlt : t < v.length := Nat.mod_lt _ hk
    have hti : (r + t) % v.length = i := by
      rw [ht, Nat.add_mod_mod, show r + (i + v.length - r) = i + v.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    have := hlab t (by rw [List.length_rotate]; exact htlt) (by rw [ps_rotate hv hr htlt.le, hti, e]; ring)
    simp only [List.get_eq_getElem, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hr] at this
    simp only [show (t + r) % v.length = i by rw [add_comm]; exact hti] at this
    exact this
  · rintro ⟨hmin, hlab⟩
    refine ⟨by rw [List.length_rotate]; exact hk, (bal_rotate_iff hv hr).2 hmin, fun t ht e => ?_⟩
    rw [List.length_rotate] at ht
    rw [ps_rotate hv hr ht.le] at e
    simp only [List.get_eq_getElem, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hr]
    exact hlab _ (Nat.mod_lt _ hk) (by rw [add_comm]; linarith)

/-- **Each labelled cycle of increment `0` has exactly one canonical reading.** -/
theorem exists_unique_canon {v : List γ} (hv : inc f v = 0) (hne : v ≠ []) (hnd : (v.map lab).Nodup) :
    ∃! r, r < v.length ∧ Canon lab f (v.rotate r) := by
  have hk : 0 < v.length := List.length_pos_of_ne_nil hne
  -- the minima of the running increment
  obtain ⟨i0, hi0, hmin0⟩ := (Finset.range v.length).exists_min_image (ps f v) ⟨0, by simp [hk]⟩
  classical
  set M := (Finset.range v.length).filter fun i => ps f v i = ps f v i0
  have hM : M.Nonempty := ⟨i0, by simp [M, Finset.mem_range.1 hi0]⟩
  let g : ℕ → ℕ := fun i => if h : i < v.length then lab v[i] else 0
  obtain ⟨r, hrM, hrmin⟩ := M.exists_min_image g hM
  simp only [M, Finset.mem_filter, Finset.mem_range] at hrM
  have hcan : ∀ r' (hr' : r' < v.length), (Canon lab f (v.rotate r') ↔ ps f v r' = ps f v i0 ∧
      ∀ i (hi : i < v.length), ps f v i = ps f v i0 → lab v[r'] ≤ lab v[i]) := by
    intro r' hr'
    rw [canon_rotate_iff lab hv hr']
    constructor
    · rintro ⟨h1, h2⟩
      have e : ps f v r' = ps f v i0 := le_antisymm (h1 i0 (Finset.mem_range.1 hi0)) (hmin0 r' (by simpa using hr'))
      exact ⟨e, fun i hi hi' => h2 i hi (hi'.trans e.symm)⟩
    · rintro ⟨e, h2⟩
      exact ⟨fun i hi => e ▸ hmin0 i (by simpa using hi), fun i hi hi' => h2 i hi (hi'.trans e)⟩
  refine ⟨r, ⟨hrM.1, (hcan r hrM.1).2 ⟨hrM.2, fun i hi hi' => ?_⟩⟩, ?_⟩
  · have := hrmin i (by simp [M, hi, hi'])
    simpa [g, hi, hrM.1] using this
  · rintro r' ⟨hr', hc'⟩
    obtain ⟨e', h'⟩ := (hcan r' hr').1 hc'
    have h1 := h' r hrM.1 hrM.2
    have h2 := hrmin r' (by simp [M, hr', e'])
    simp only [g, dif_pos hr', dif_pos hrM.1] at h2
    have heq : lab v[r'] = lab v[r] := le_antisymm h1 h2
    have := (List.Nodup.getElem_inj_iff hnd (i := r') (j := r) (hi := by simpa using hr')
      (hj := by simpa using hrM.1)).1 (by simpa using heq)
    exact this

end Slit236

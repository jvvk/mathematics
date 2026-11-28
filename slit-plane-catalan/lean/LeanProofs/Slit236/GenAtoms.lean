import LeanProofs.Slit236.SlitPlane

/-!
# Stanley's Problems 236–237: atoms and the slit plane for any step set

The constructions of `Atoms.lean` and `SlitPlane.lean` for steps of any finite type `α` with vertical and horizontal
displacements `vh`, `hh`: zero-free pieces of the height (atoms, size = length, increment = horizontal
displacement), their words and walks (`gsum_atoms`, `gsum_atoms_one`), and the slit and barred slit conditions
(`gonSlit_flat`, `gonBarred_flat`). Used for the diagonal walks of Problem 237.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] (vh hh : α → ℤ)

/-- On the slit plane, for steps `α`. -/
def GOnSlit (w : List α) : Prop :=
  ∀ t, 0 < t → t ≤ w.length → inc vh (w.take t) = 0 → 0 < inc hh (w.take t)

/-- On the barred slit plane, for steps `α`. -/
def GOnBarred (w : List α) : Prop :=
  ∀ t, t ≤ w.length → inc vh (w.take t) = 0 → 0 ≤ inc hh (w.take t)


open Classical in
/-- Zero-free pieces of length `≤ N`. -/
noncomputable def GBAset (N : ℕ) : Finset (List α) :=
  ((range (N + 1)).biUnion fun n => AW α n).filter (ZP vh)

lemma gmem_BAset {N : ℕ} {w : List α} : w ∈ GBAset vh N ↔ w.length ≤ N ∧ ZP vh w := by
  classical
  simp only [GBAset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_AW]
  constructor
  · rintro ⟨⟨n, hn, rfl⟩, h⟩; exact ⟨by omega, h⟩
  · rintro ⟨hl, h⟩; exact ⟨⟨w.length, by omega, rfl⟩, h⟩

/-- The zero-free pieces of length `≤ N`, as a finite type. -/
abbrev GBA (N : ℕ) := {w : List α // w ∈ GBAset vh N}

variable {vh}

/-- Size of an atom: its length. -/
def gsz {N : ℕ} (a : GBA vh N) : ℕ := a.1.length

/-- Increment of an atom: its horizontal displacement. -/
def ginc {N : ℕ} (a : GBA vh N) : ℤ := inc hh a.1

/-- The walk of a word of atoms. -/
def gflat {N : ℕ} (u : List (GBA vh N)) : List α := (u.map Subtype.val).flatten

lemma gzp_of_mem {N : ℕ} (a : GBA vh N) : ZP vh a.1 := ((gmem_BAset vh).1 a.2).2

lemma gszB_pos {N : ℕ} (a : GBA vh N) : 1 ≤ gsz a :=
  List.length_pos_of_ne_nil (gzp_of_mem a).1

lemma gsz_flat {N : ℕ} (u : List (GBA vh N)) : sz gsz u = (gflat u).length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [sz, gflat, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append] at ih ⊢
                   rw [ih]; rfl

lemma ginc_flat {N : ℕ} (u : List (GBA vh N)) : inc (ginc hh) u = inc hh (gflat u) := by
  induction u with
  | nil => simp [inc, gflat]
  | cons a u ih =>
    simp only [gflat, List.map_cons, List.flatten_cons, inc_append] at ih ⊢
    rw [inc_cons, ih]; rfl

lemma gflat_zp {N : ℕ} (u : List (GBA vh N)) : ∀ p ∈ u.map Subtype.val, ZP vh p := by
  intro p hp
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hp
  exact gzp_of_mem a

lemma gflat_closed {N : ℕ} (u : List (GBA vh N)) : inc vh (gflat u) = 0 := inc_flatten_zp _ (gflat_zp u)

lemma gzeros_flat {N : ℕ} (u : List (GBA vh N)) : zeros vh (gflat u) = u.length := by
  rw [gflat, zeros_flatten _ (gflat_zp u), List.length_map]

lemma gflat_injective {N : ℕ} : Function.Injective (gflat (vh := vh) (N := N)) := by
  intro u u' h
  have := zpieces_unique _ _ (gflat_zp u) (gflat_zp u') h
  exact List.map_injective_iff.2 Subtype.val_injective this

/-- Every walk of length `m ≤ N` returning to the axis is a word of atoms of size `≤ N`. -/
lemma gexists_flat {N : ℕ} {w : List α} (hl : w.length ≤ N) (hw : inc vh w = 0) :
    ∃ u : List (GBA vh N), gflat u = w := by
  obtain ⟨ps, hps, rfl⟩ := exists_zpieces _ w rfl hw
  have hmem : ∀ p ∈ ps, p ∈ GBAset vh N := by
    intro p hp
    refine (gmem_BAset vh).2 ⟨le_trans ?_ hl, hps p hp⟩
    rw [List.length_flatten]
    exact List.le_sum_of_mem (List.mem_map_of_mem hp)
  refine ⟨ps.attach.map fun p => ⟨p.1, hmem p.1 p.2⟩, ?_⟩
  simp only [gflat, List.map_map]
  congr 1
  conv_rhs => rw [← List.attach_map_subtype_val ps]
  rfl

/-- **Words of atoms and walks**: `∑_k (1/k) ∑_{u, k atoms, size m} g(walk u) = ∑_{walks w} g(w)/zeros(w)`. -/
theorem gsum_atoms (N m : ℕ) (hm : m ≤ N) (g : List α → ℚ) :
    ∑ k ∈ range (m + 1), (k : ℚ)⁻¹ * ∑ u ∈ AW (GBA vh N) k, (if sz gsz u = m then g (gflat u) else 0) =
      ∑ w ∈ CW vh m, g w / zeros vh w := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := zeros vh) (t := range (m + 1))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun u _ => gflat u) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter, mem_AW] at hu
      rw [Finset.mem_filter, mem_CW, ← gsz_flat, hu.2, gzeros_flat, hu.1]
      exact ⟨⟨rfl, gflat_closed u⟩, rfl⟩
    · intro u _ u' _ h; exact gflat_injective h
    · intro w hw
      rw [Finset.mem_filter, mem_CW] at hw
      obtain ⟨u, rfl⟩ := gexists_flat (N := N) (by rw [hw.1.1]; exact hm) hw.1.2
      refine ⟨u, ?_, rfl⟩
      rw [Finset.mem_filter, mem_AW, gsz_flat, hw.1.1, ← gzeros_flat, hw.2]
      exact ⟨rfl, rfl⟩
    · intro u hu
      rw [Finset.mem_filter, mem_AW] at hu
      rw [gzeros_flat, hu.1]; ring
  · intro w hw
    rw [Finset.mem_range, Nat.lt_succ_iff, ← (mem_CW.1 hw).1, zeros_eq_zc]
    exact zc_le_length 0 w


lemma gaxis_flat {N : ℕ} (C : ℤ → Prop) : ∀ (v : List (GBA vh N)) (x0 : ℤ),
    (∀ t, 0 < t → t ≤ (gflat v).length → inc vh ((gflat v).take t) = 0 → C (x0 + inc hh ((gflat v).take t))) ↔
      (∀ k, 0 < k → k ≤ v.length → C (x0 + inc (ginc hh) (v.take k)))
  | [], x0 => by
    simp only [gflat, List.map_nil, List.flatten_nil, List.length_nil]
    exact ⟨fun _ k hk hkl => (by omega : False).elim, fun _ t ht htl => (by omega : False).elim⟩
  | a :: v, x0 => by
    have ha := gzp_of_mem a
    have hL : 0 < a.1.length := List.length_pos_of_ne_nil ha.1
    have hfl : gflat (a :: v) = a.1 ++ gflat v := rfl
    have ih := gaxis_flat C v (x0 + ginc hh a)
    rw [hfl]
    constructor
    · intro H k hk hkl
      rcases k with _ | k
      · omega
      · rw [List.take_succ_cons, inc_cons]
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · have := H a.1.length hL (by simp) (by rw [List.take_left' rfl]; exact ha.2.1)
          rw [List.take_left' rfl] at this
          rw [List.take_zero, inc_nil, add_zero]; exact this
        · have := ih.1 (fun t ht htl h0 => by
            have h := H (a.1.length + t) (by omega) (by simp; omega)
              (by rw [take_append_add, inc_append, ha.2.1, h0]; ring)
            rw [take_append_add, inc_append] at h
            rw [add_assoc]; exact h) k hk0 (by simp at hkl; omega)
          rw [← add_assoc]; exact this
    · intro R t ht htl h0
      by_cases htL : t ≤ a.1.length
      · rw [List.take_append, show t - a.1.length = 0 by omega, List.take_zero, List.append_nil] at h0 ⊢
        have htL' : t = a.1.length := by
          by_contra hne; exact ha.2.2 t ht (by omega) h0
        subst htL'
        rw [List.take_length]
        have := R 1 (by omega) (by simp)
        rw [List.take_succ_cons, List.take_zero, inc_cons, inc_nil, add_zero] at this; exact this
      · obtain ⟨t', rfl⟩ : ∃ t', t = a.1.length + t' := ⟨t - a.1.length, by omega⟩
        rw [take_append_add, inc_append, ha.2.1, zero_add] at h0
        rw [take_append_add, inc_append, ← add_assoc]
        refine ih.2 (fun k hk hkl => ?_) t' (by omega) (by simp at htl; omega) h0
        have := R (k + 1) (by omega) (by simp; omega)
        rw [List.take_succ_cons, inc_cons, ← add_assoc] at this; exact this

lemma gtake_flat_length {N : ℕ} (v : List (GBA vh N)) : (gflat v).take (gflat v).length = gflat v := List.take_length

/-- **On the slit plane = positive partial increments.** -/
theorem gonSlit_flat {N : ℕ} (v : List (GBA vh N)) : GOnSlit vh hh (gflat v) ↔ PosA (ginc hh) v := by
  have h := gaxis_flat hh (fun x => 0 < x) v 0
  simp only [zero_add] at h
  exact h

/-- **On the barred slit plane = partial increments `≥ 0`.** -/
theorem gonBarred_flat {N : ℕ} (v : List (GBA vh N)) : GOnBarred vh hh (gflat v) ↔ ∀ k, 0 ≤ inc (ginc hh) (v.take k) := by
  have h := gaxis_flat hh (fun x => 0 ≤ x) v 0
  simp only [zero_add] at h
  constructor
  · intro H k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [inc]
    · by_cases hkl : k ≤ v.length
      · exact h.1 (fun t ht htl h0 => H t htl h0) k hk hkl
      · rw [List.take_of_length_le (by omega)]
        rcases Nat.eq_zero_or_pos v.length with h0 | h0
        · rw [List.length_eq_zero_iff.1 h0]; simp [inc]
        · have := h.1 (fun t ht htl h0 => H t htl h0) v.length h0 le_rfl
          rwa [List.take_length] at this
  · intro H t htl h0
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [inc]
    · exact h.2 (fun k _ _ => H k) t ht htl h0

/-! ### Walks and words of atoms -/

/-- Unweighted version of `gsum_atoms`. -/
theorem gsum_atoms_one (N m : ℕ) (hm : m ≤ N) (hm1 : 1 ≤ m) (g : List α → ℚ) :
    ∑ k ∈ range (m + 1), ∑ u ∈ AW (GBA vh N) k, (if sz gsz u = m then g (gflat u) else 0) =
      ∑ w ∈ CW vh m, g w := by
  have h := gsum_atoms (vh := vh) N m hm (fun w => g w * zeros vh w)
  have hR : ∑ w ∈ CW vh m, g w * zeros vh w / zeros vh w = ∑ w ∈ CW vh m, g w := by
    refine Finset.sum_congr rfl fun w hw => ?_
    have hz : (zeros vh w : ℚ) ≠ 0 := by
      have : 0 < zeros vh w := by
        unfold zeros
        refine Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, by simp [inc]⟩⟩
        rw [(mem_CW.1 hw).1]; omega
      exact_mod_cast this.ne'
    field_simp
  rw [hR] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [sum_AW_zero, sum_AW_zero]
    rw [if_neg (by simp [sz]; omega), if_neg (by simp [sz]; omega)]; simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [gzeros_flat, mem_AW.1 hu]
    have : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    split_ifs
    · field_simp
    · simp

/-! ### One positive rotation (Corollary 7) -/

end Slit236

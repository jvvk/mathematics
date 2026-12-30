import LeanProofs.SortTime.SquareLimit

/-! Retained rectangular fibres. An index is an initial key matrix X and
a set B of remaining columns, with only size and support constraints. -/
namespace SortTime
noncomputable section
open Finset
open scoped Classical
variable {m n h r : ℕ}

def initial (hh : h ≤ n) (M : Mat m n) : Mat m h := fun i => M i ∘ Fin.castLE hh

def surviving (r h : ℕ) (A : Mat m n) :=
  univ.filter fun j : Fin n => h ≤ j.val ∧ ZeroOn (tr A j) r

def exposed (hh : h ≤ n) (r : ℕ) (M : Mat m n) : Mat m h × Finset (Fin n) :=
  let X := initial hh M
  (X, surviving r h (M ∘ perm X))

def retain (a : Mat m h → ℕ) (r : ℕ) (t : Mat m h × Finset (Fin n)) : Prop :=
  0 < a t.1 ∧ r + a t.1 ≤ m ∧ Admissible t.2.card (a t.1) ∧ ∀ j ∈ t.2, h ≤ j.val

abbrev Fibres (n : ℕ) (a : Mat m h → ℕ) (r : ℕ) :=
  {t : Mat m h × Finset (Fin n) // retain a r t}

def picked {a : Mat m h → ℕ} (t : Fibres n a r) : Fin (a t.val.1) → Fin m :=
  fun i => ⟨r + i.val, by have := t.property.2.1; omega⟩

def pickedRows {a : Mat m h → ℕ} (t : Fibres n a r) :=
  perm t.val.1 ∘ picked t

def topRows (r : ℕ) (X : Mat m h) : Set (Fin m) :=
  {i | ∃ j : Fin m, j.val < r ∧ perm X j = i}

def fibreWeight (hh : h ≤ n) {a : Mat m h → ℕ} (t : Fibres n a r) (M : Mat m n) : ℝ :=
  if exposed hh r M = t.val then 1 else 0

theorem picked_shift {a : Mat m h → ℕ} (t : Fibres n a r) : Shift (picked t) r :=
  fun _ => rfl

theorem picked_outside {a : Mat m h → ℕ} (t : Fibres n a r) (i : Fin (a t.val.1)) :
    pickedRows t i ∉ topRows r t.val.1 := by
  rintro ⟨j, hj, he⟩
  have h : j = picked t i := (perm t.val.1).injective he
  have := picked_shift t i
  omega

theorem fibre_measurable (hh : h ≤ n) {a : Mat m h → ℕ} (t : Fibres n a r)
    (A B : Mat m n) (he : ∀ i j, j.val < h ∨ i ∈ topRows r t.val.1 → A i j = B i j) :
    fibreWeight hh t A = fibreWeight hh t B := by
  have hx : initial hh A = initial hh B :=
    funext fun i => funext fun j => he _ _ (Or.inl j.isLt)
  unfold fibreWeight exposed
  dsimp only
  by_cases hX : initial hh A = t.val.1
  · rw [← hx, hX]
    have hS : surviving r h (A ∘ perm t.val.1) = surviving r h (B ∘ perm t.val.1) := by
      ext j
      simp only [surviving, mem_filter, mem_univ, true_and]
      apply and_congr_right
      intro _
      unfold ZeroOn
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      change A (perm t.val.1 i) j = false ↔ B (perm t.val.1 i) j = false
      rw [he _ _ (Or.inr ⟨i, hi, rfl⟩)]
    simp only [hS]
  · have ha : exposed hh r A ≠ t.val := fun h => hX (congrArg Prod.fst h)
    have hb : exposed hh r B ≠ t.val := fun h => hX (hx.trans (congrArg Prod.fst h))
    exact (ite_eq_right ha).trans (ite_eq_right hb).symm

theorem fibre_sum (hh : h ≤ n) {a : Mat m h → ℕ} {α : Type} [Fintype α]
    (e : α ≃ Fibres n a r) (M : Mat m n) : ∑ i, fibreWeight hh (e i) M ≤ 1 := by
  unfold fibreWeight
  by_cases h : ∃ i, exposed hh r M = (e i).val
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i]
    · rw [ite_eq_left hi]
    · exact fun j _ hj => ite_eq_right (fun he => hj (e.injective (Subtype.ext (he.symm.trans hi))))
    · simp
  · push Not at h
    rw [sum_eq_zero (fun i _ => ite_eq_right (h i))]
    norm_num

theorem surviving_map (A : Mat m n) (r h : ℕ) :
    Selects (tr A) (sqMap (surviving r h A)) h r := by
  intro j
  change j ∈ Set.range ((surviving r h A).orderEmbOfFin rfl) ↔ _
  rw [range_orderEmbOfFin]
  simp [surviving]

theorem basic_time {M : Mat m n} (hr : r ≤ m) (hh : h ≤ n)
    (hP : Witness (rowSort M) r)
    (hw : Wide (tr (rowSort M)) (sqMap (surviving r h (rowSort M))) r) :
    T M ≤ 2 * (h + (surviving r h (rowSort M)).card) + 5 := by
  let J := surviving r 0 (rowSort M)
  let B := surviving r h (rowSort M)
  have hcard : J.card ≤ h + B.card := by
    let x := (univ : Finset (Fin h)).image (Fin.castLE hh)
    have hx : x.card ≤ h := card_image_le.trans (by simp)
    have hs : J ⊆ x ∪ B := by
      intro j hj
      by_cases he : j.val < h
      · exact mem_union_left _ (mem_image.mpr ⟨⟨j.val, he⟩, mem_univ _, rfl⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, le_of_not_gt he, (mem_filter.mp hj).2.2⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))
  have hj : Wide (tr (rowSort M)) (sqMap J) r := by
    intro i j hi hj he
    apply hw i j hi hj
    intro l
    have hl := ((surviving_map (rowSort M) r h) _).mp ⟨l, rfl⟩
    obtain ⟨t, ht⟩ := ((surviving_map (rowSort M) r 0) _).mpr ⟨Nat.zero_le _, hl.2⟩
    rw [← ht]
    exact he t
  let g : Fin (m - r) → Fin m := fun i => ⟨r + i.val, by omega⟩
  let u := Fin.castLE (show J.card ≤ n by simpa using card_le_univ J)
  have ht := basic_bound hP (J.orderEmbOfFin rfl).strictMono (u := u)
    (fun i => (Nat.zero_add _).symm) (g := g) (fun _ => rfl) (by omega)
    (surviving_map _ r 0) hj
  exact ht.trans (by change 2 * J.card + 5 ≤ 2 * (h + B.card) + 5; omega)

theorem true_exposure {M : Mat m n} (hh : h ≤ n) (hd : Function.Injective (initial hh M))
    (r : ℕ) : exposed hh r M = (initial hh M, surviving r h (rowSort M)) := by
  have hp : perm (initial hh M) = perm M :=
    first_order M (x := Fin.castLE hh) (fun i => (Nat.zero_add _).symm) hd
  unfold exposed
  dsimp only
  rw [hp]; rfl

theorem child_eq {a : Mat m h → ℕ} (hh : h ≤ n) {M : Mat m n}
    (hd : Function.Injective (initial hh M)) (t : Fibres n a r)
    (he : exposed hh r M = t.val) :
    tr (slice M (pickedRows t) (sqMap t.val.2)) =
      slice (tr (rowSort M)) (sqMap t.val.2) (picked t) := by
  have hp : perm t.val.1 = perm M := by
    have hx : initial hh M = t.val.1 := congrArg Prod.fst he
    rw [← hx]
    exact first_order M (x := Fin.castLE hh) (fun i => (Nat.zero_add _).symm) hd
  unfold pickedRows
  rw [hp]; rfl

end
end SortTime

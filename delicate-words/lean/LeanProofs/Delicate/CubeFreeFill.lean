/-
# Filling a gap without cubes

`S` is the context to the left of a gap, `T` the context to the right read backwards. Among the
fillings without a cube of period up to 13 at most half contain another cube.
-/
import LeanProofs.Delicate.CubeFreeEst

namespace Delicate.Binary

open Finset

/-- Number of letters that a cube of period `p = lo h + r` must use before it is charged. -/
def dd (h : ℕ) : ℕ := 22 + 3 * h

/-- Lower ends of the period bands. -/
def lo : ℕ → ℕ
  | 0 => 24
  | h + 1 => 2 * lo h - (dd h + 1) / 2 + 1

theorem lo_values : lo 13 = 101066 ∧ ∀ h < 13, lo h < lo (h + 1) ∧ dd h ≤ lo h ∧ 24 ≤ lo h ∧ dd h ≤ 60 := by
  decide +kernel

/-- `S` ends with `3 p - D + 1` letters of period `p`. -/
def Tail (S : Word) (p D : ℕ) : Prop :=
  ∃ s, 3 * p < S.length - s + D ∧ s + p < S.length ∧ ∀ k, s ≤ k → k + p < S.length → S[k]? = S[k + p]?

/-- What is needed of the context at one end of the gap: it is empty, or it is a good context that
ends with a changed letter after a cube-free word and has no long periodic tail. -/
structure Side (E : CEst) (S : Word) : Prop where
  good : S = [] ∨ E.Good S
  free : CubeFree S.dropLast
  tail : ∀ h < 13, ∀ p, lo h ≤ p → p < lo (h + 1) → ¬ Tail S p (dd h)

/-- The filled word. -/
def fill (S T x : Word) : Word := S ++ x ++ T.reverse

theorem fill_reverse (S T x : Word) : (fill S T x).reverse = fill T S x.reverse := by simp [fill]

open Classical in
/-- The fillings without a cube of period up to 13. -/
noncomputable def fills (S T : Word) (g : ℕ) : Finset Word :=
  (words g).filter fun x => Legal 13 (fill S T x)

theorem mem_fills {S T x : Word} {g : ℕ} : x ∈ fills S T g ↔ x.length = g ∧ Legal 13 (fill S T x) := by
  classical
  simp [fills]

theorem fill_getElem?_left {S T x : Word} {k : ℕ} (hk : k < S.length) : (fill S T x)[k]? = S[k]? := by
  rw [fill, List.append_assoc, List.getElem?_append_left hk]

theorem fill_getElem?_mid {S T x : Word} {m : ℕ} (hm : m < x.length) :
    (fill S T x)[S.length + m]? = x[m]? := by
  rw [fill, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hm]

theorem fill_getElem?_right {S T x : Word} {m : ℕ} :
    (fill S T x)[S.length + x.length + m]? = T.reverse[m]? := by
  rw [fill, List.getElem?_append_right (by simp), List.length_append, Nat.add_sub_cancel_left]

/-- A cube is determined by its letters outside any `2 p` consecutive places. -/
theorem cube_determined {y y' : Word} {s p a : ℕ} (h : CubeAt y s p) (h' : CubeAt y' s p)
    (hout : ∀ k, s ≤ k → k < s + 3 * p → k < a ∨ a + 2 * p ≤ k → y[k]? = y'[k]?) :
    ∀ k, s ≤ k → k < s + 3 * p → y[k]? = y'[k]? := by
  obtain ⟨hp, -, h1⟩ := h
  obtain ⟨-, -, h2⟩ := h'
  have key : ∀ k, s ≤ k → k < s + p → y[k]? = y'[k]? ∧ y[k + p]? = y'[k + p]? ∧
      y[k + p + p]? = y'[k + p + p]? := by
    intro k hk hk'
    have a1 := h1 k hk (by omega)
    have a2 := h1 (k + p) (by omega) (by omega)
    have b1 := h2 k hk (by omega)
    have b2 := h2 (k + p) (by omega) (by omega)
    have : y[k]? = y'[k]? ∨ y[k + p + p]? = y'[k + p + p]? := by
      by_cases c : k < a
      · exact Or.inl (hout k hk (by omega) (Or.inl c))
      · by_cases c' : a + 2 * p ≤ k + p + p
        · exact Or.inr (hout _ (by omega) (by omega) (Or.inr c'))
        · omega
    rcases this with h | h
    · exact ⟨h, by rw [← a1, ← b1, h], by rw [← a2, ← b2, ← a1, ← b1, h]⟩
    · exact ⟨by rw [a1, a2, b1, b2, h], by rw [a2, b2, h], h⟩
  intro k hk hk'
  rcases lt_or_ge k (s + p) with c | c
  · exact (key k hk c).1
  rcases lt_or_ge k (s + 2 * p) with c' | c'
  · have := (key (k - p) (by omega) (by omega)).2.1
    rwa [show k - p + p = k by omega] at this
  · have := (key (k - p - p) (by omega) (by omega)).2.2
    rwa [show k - p - p + p + p = k by omega] at this

/-- Fillings that are determined by their first `l` and last `h` letters. -/
theorem card_split {S T : Word} {g l h : ℕ} (hlh : l + h ≤ g) (X : Finset Word)
    (hX : X ⊆ fills S T g)
    (hdet : ∀ x ∈ X, ∀ x' ∈ X, x.take l = x'.take l → x.drop (g - h) = x'.drop (g - h) → x = x') :
    X.card ≤ ext S l * ext T h := by
  classical
  rw [ext, ext, ← card_product]
  refine card_le_card_of_injOn (fun x => (x.take l, (x.drop (g - h)).reverse)) ?_ ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_fills.1 (hX hx)
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_words, List.length_take,
      List.length_reverse, List.length_drop]
    refine ⟨⟨by omega, h2.infix ?_⟩, by omega, ?_⟩
    · refine ⟨[], x.drop l ++ T.reverse, ?_⟩
      simp only [List.nil_append, fill, List.append_assoc]
      rw [← List.append_assoc (x.take l), List.take_append_drop]
    · rw [← legal_reverse]
      refine h2.infix ⟨S ++ x.take (g - h), [], ?_⟩
      simp only [List.append_nil, fill, List.reverse_append, List.reverse_reverse, List.append_assoc]
      rw [← List.append_assoc (x.take (g - h)), List.take_append_drop]
  · intro x hx x' hx' hxx
    simp only [Prod.mk.injEq, List.reverse_inj] at hxx
    exact hdet x hx x' hx' hxx.1 hxx.2

theorem ext_zero (S : Word) : ext S 0 ≤ 1 := by
  classical
  exact (card_filter_le _ _).trans (by simp [words])

/-! ### The four kinds of cubes -/

open Classical in
/-- A cube with its last `2 p` letters in the gap, after `l` letters of the gap. -/
noncomputable def badB (S T : Word) (g p l : ℕ) : Finset Word :=
  (fills S T g).filter fun x => ∃ s, s + p = S.length + l ∧ CubeAt (fill S T x) s p

theorem card_badB (S T : Word) {g p l : ℕ} (h : l + 2 * p ≤ g) :
    (badB S T g p l).card ≤ ext S l * ext T (g - 2 * p - l) := by
  classical
  refine card_split (by omega) _ (filter_subset _ _) fun x hx x' hx' h1 h2 => ?_
  obtain ⟨hx1, s, hs, hc⟩ := mem_filter.1 hx
  obtain ⟨hx1', s', hs', hc'⟩ := mem_filter.1 hx'
  obtain rfl : s = s' := by omega
  have hl := (mem_fills.1 hx1).1
  have hl' := (mem_fills.1 hx1').1
  have hout : ∀ m, m < l ∨ l + 2 * p ≤ m → x[m]? = x'[m]? := by
    rintro m (hm | hm)
    · have := congrArg (fun z : Word => z[m]?) h1
      simpa [List.getElem?_take, hm] using this
    · have := congrArg (fun z : Word => z[m - (l + 2 * p)]?) h2
      rw [show g - (g - 2 * p - l) = l + 2 * p by omega] at this
      simpa [List.getElem?_drop, show l + 2 * p + (m - (l + 2 * p)) = m by omega] using this
  have key := cube_determined (a := S.length + l) hc hc' (fun k hk hk' ho => by
    rcases lt_or_ge k S.length with c | c
    · rw [fill_getElem?_left c, fill_getElem?_left c]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le c
      rw [fill_getElem?_mid (by omega), fill_getElem?_mid (by omega)]
      exact hout m (by omega))
  refine List.ext_getElem? fun m => ?_
  by_cases c : m < l ∨ l + 2 * p ≤ m
  · exact hout m c
  · have := key (S.length + m) (by omega) (by omega)
    rwa [fill_getElem?_mid (by omega), fill_getElem?_mid (by omega)] at this

open Classical in
/-- The first `D` letters of the gap continue `S` with period `p`. -/
noncomputable def badC (S T : Word) (g p D : ℕ) : Finset Word :=
  (fills S T g).filter fun x => ∀ m < D, x[m]? = S[S.length + m - p]?

theorem card_badC (S T : Word) {g p D : ℕ} (h : D ≤ g) :
    (badC S T g p D).card ≤ ext T (g - D) := by
  classical
  refine (card_split (l := 0) (h := g - D) (by omega) _ (filter_subset _ _)
    fun x hx x' hx' _ h2 => ?_).trans ?_
  · obtain ⟨-, hx1⟩ := mem_filter.1 hx
    obtain ⟨-, hx1'⟩ := mem_filter.1 hx'
    refine List.ext_getElem? fun m => ?_
    rcases lt_or_ge m D with c | c
    · rw [hx1 m c, hx1' m c]
    · have := congrArg (fun z : Word => z[m - D]?) h2
      rw [show g - (g - D) = D by omega] at this
      simpa [List.getElem?_drop, show D + (m - D) = m by omega] using this
  · calc _ ≤ 1 * ext T (g - D) := Nat.mul_le_mul_right _ (ext_zero S)
      _ = _ := one_mul _

open Classical in
/-- A cube that contains the gap and a letter on each side of it. -/
noncomputable def badD (S T : Word) (g p s : ℕ) : Finset Word :=
  (fills S T g).filter fun x => CubeAt (fill S T x) s p ∧ s < S.length ∧ S.length + g < s + 3 * p

theorem card_badD (S T : Word) {g p s : ℕ} (hg : 240 ≤ g) (h : g + 2 ≤ 3 * p) :
    (badD S T g p s).card ≤ ext S (g - 160) := by
  classical
  refine (card_split (l := g - 160) (h := 0) (by omega) _ (filter_subset _ _)
    fun x hx x' hx' h1 _ => ?_).trans ?_
  · obtain ⟨hx1, hc, h3, h4⟩ := mem_filter.1 hx
    obtain ⟨hx1', hc', -, -⟩ := mem_filter.1 hx'
    have hl := (mem_fills.1 hx1).1
    have hl' := (mem_fills.1 hx1').1
    have hout : ∀ m, m < g - 160 → x[m]? = x'[m]? := by
      intro m hm
      have := congrArg (fun z : Word => z[m]?) h1
      simpa [List.getElem?_take, hm] using this
    have key := cube_determined (a := S.length + (g - 160)) hc hc' (fun k hk hk' ho => by
      rcases lt_or_ge k S.length with c | c
      · rw [fill_getElem?_left c, fill_getElem?_left c]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le c
        rcases lt_or_ge m g with c' | c'
        · rw [fill_getElem?_mid (by omega), fill_getElem?_mid (by omega)]
          exact hout m (by omega)
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le c'
          have e1 := fill_getElem?_right (S := S) (T := T) (x := x) (m := r)
          have e2 := fill_getElem?_right (S := S) (T := T) (x := x') (m := r)
          rw [hl] at e1
          rw [hl'] at e2
          rw [← add_assoc, e1, e2])
    refine List.ext_getElem? fun m => ?_
    rcases lt_or_ge m g with c | c
    · have := key (S.length + m) (by omega) (by omega)
      rwa [fill_getElem?_mid (by omega), fill_getElem?_mid (by omega)] at this
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · calc _ ≤ ext S (g - 160) * 1 := Nat.mul_le_mul_left _ (ext_zero T)
      _ = _ := mul_one _

open Classical in
/-- The first `m` letters of the gap make a cube of period up to 23 with a nonempty `S`. -/
noncomputable def badA (S T : Word) (g m : ℕ) : Finset Word :=
  (fills S T g).filter fun x => S ≠ [] ∧ ¬ Legal 23 (S ++ x.take m)

open Classical in
theorem card_badA (S T : Word) {g m : ℕ} (hg : m ≤ g) : (badA S T g m).card ≤
    (((words m).filter fun x => Legal 13 (S ++ x) ∧ ¬ Legal 23 (S ++ x)).card) * ext T (g - m) := by
  rw [ext, ← card_product]
  refine card_le_card_of_injOn (fun x => (x.take m, (x.drop m).reverse)) ?_ ?_
  · intro x hx
    obtain ⟨hx1, -, h3⟩ := mem_filter.1 hx
    obtain ⟨h1, h2⟩ := mem_fills.1 hx1
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_words, List.length_take,
      List.length_reverse, List.length_drop]
    refine ⟨⟨by omega, h2.infix ?_, h3⟩, by omega, ?_⟩
    · refine ⟨[], x.drop m ++ T.reverse, ?_⟩
      simp only [List.nil_append, fill, List.append_assoc]
      rw [← List.append_assoc (x.take m), List.take_append_drop]
    · rw [← legal_reverse]
      refine h2.infix ⟨S ++ x.take m, [], ?_⟩
      simp only [List.append_nil, fill, List.reverse_append, List.reverse_reverse, List.append_assoc]
      rw [← List.append_assoc (x.take m), List.take_append_drop]
  · intro x _ x' _ hxx
    simp only [Prod.mk.injEq, List.reverse_inj] at hxx
    rw [← List.take_append_drop m x, hxx.1, hxx.2, List.take_append_drop]

/-- Everything charged to the left end. -/
noncomputable def bad (S T : Word) (g : ℕ) : Finset Word :=
  badA S T g 100 ∪ ((Ico 14 241).biUnion fun p => (range (g - 2 * p + 1)).biUnion fun l =>
    if l + 2 * p ≤ g then badB S T g p l else ∅) ∪
  if S = [] then ∅ else (range 13).biUnion fun h => (Ico (lo h) (lo (h + 1))).biUnion fun p =>
    badC S T g p (dd h)

theorem exists_band {p : ℕ} (h1 : 24 ≤ p) (h2 : p < 100000) :
    ∃ h < 13, lo h ≤ p ∧ p < lo (h + 1) := by
  by_contra hc
  push Not at hc
  have : ∀ h ≤ 13, lo h ≤ p := by
    intro h
    induction h with
    | zero => intro _; exact h1
    | succ h ih => intro hh; exact hc h (by omega) (ih (by omega))
  have := this 13 le_rfl
  rw [lo_values.1] at this
  omega

/-- **Every cube that ends in the gap is charged.** -/
theorem mem_bad {E : CEst} {S T x : Word} {g s p : ℕ} (hS : Side E S) (hg : 240 ≤ g) (hg' : g ≤ 480)
    (hx : x ∈ fills S T g) (hc : CubeAt (fill S T x) s p) (hp : p < 100000)
    (he : s + 3 * p ≤ S.length + g) : x ∈ bad S T g := by
  classical
  obtain ⟨hxl, hxL⟩ := mem_fills.1 hx
  have hp14 : 14 ≤ p := by
    by_contra h; exact legal_iff.1 hxL s p (by omega) hc
  obtain ⟨hp1, hc1, hc2⟩ := id hc
  -- a cube with `2 p` letters in the gap
  have hB : S.length + 2 * p ≤ s + 3 * p → x ∈ bad S T g := by
    intro h
    refine mem_union_left _ (mem_union_right _ ?_)
    refine mem_biUnion.2 ⟨p, mem_Ico.2 ⟨hp14, by omega⟩, ?_⟩
    refine mem_biUnion.2 ⟨s + p - S.length, mem_range.2 (by omega), ?_⟩
    rw [ite_eq_left (by omega)]
    exact mem_filter.2 ⟨hx, s, by omega, hc⟩
  rcases le_or_gt S.length s with hs | hs
  · exact hB (by omega)
  have hS0 : S ≠ [] := by rintro rfl; simp at hs
  -- the cube reaches the last letter of `S`
  have hend : S.length ≤ s + 3 * p := by
    by_contra h
    refine cubeFree_iff.1 hS.free s p ⟨hp1, by simp; omega, fun k h1 h2 => ?_⟩
    have := hc2 k h1 h2
    rw [fill_getElem?_left (by omega), fill_getElem?_left (by omega)] at this
    rw [List.getElem?_dropLast, List.getElem?_dropLast, ite_eq_left (by omega),
      ite_eq_left (by omega), this]
  rcases le_or_gt p 23 with h23 | h23
  · refine mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, hS0, fun hL => ?_⟩))
    refine legal_iff.1 hL s p h23 ⟨hp1, by simp; omega, fun k h1 h2 => ?_⟩
    have e : ∀ k < S.length + 100, (S ++ x.take 100)[k]? = (fill S T x)[k]? := by
      intro k hk
      have : S ++ x.take 100 = (fill S T x).take (S.length + 100) := by
        rw [fill, List.append_assoc, List.take_length_add_append, List.take_append_of_le_length (by omega)]
      rw [this, List.getElem?_take, ite_eq_left hk]
    rw [e k (by omega), e (k + p) (by omega)]
    exact hc2 k h1 h2
  by_cases h2p : S.length + 2 * p ≤ s + 3 * p
  · exact hB h2p
  obtain ⟨h, hh, hlo, hhi⟩ := exists_band h23 hp
  obtain ⟨-, hdlo, -, hd60⟩ := lo_values.2 h hh
  have hD : S.length + dd h ≤ s + 3 * p := by
    by_contra hcon
    refine hS.tail h hh p hlo hhi ⟨s, by omega, by omega, fun k h1 h2 => ?_⟩
    have := hc2 k h1 (by omega)
    rwa [fill_getElem?_left (by omega), fill_getElem?_left (by omega)] at this
  refine mem_union_right _ ?_
  rw [ite_eq_right hS0]
  refine mem_biUnion.2 ⟨h, mem_range.2 hh, mem_biUnion.2 ⟨p, mem_Ico.2 ⟨hlo, hhi⟩, ?_⟩⟩
  refine mem_filter.2 ⟨hx, fun m hm => ?_⟩
  have := hc2 (S.length + m - p) (by omega) (by omega)
  rw [show S.length + m - p + p = S.length + m by omega, fill_getElem?_mid (by omega),
    fill_getElem?_left (by omega)] at this
  exact this.symm

end Delicate.Binary

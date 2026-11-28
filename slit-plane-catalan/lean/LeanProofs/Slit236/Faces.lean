import LeanProofs.Slit236.Lemma4i

/-!
# Stanley's Problems 236–237: the faces of the convex minorant (Lemma 3(ii), the geometry)

For a cycle of `k` atoms and increment `d`, the note subtracts `d/k` from every atom; we scale by `k` to stay in `ℤ`:
the *adjusted* increment of an atom is `k · inc - d` (`adj`). A cycle read canonically for the adjusted increments
lies on or above its own chord (`above_of_bal_adj`).

The inverse map of Lemma 3(ii) cuts a word at the faces of the greatest convex function below its partial increments.
We use only the first face: a *split* of `w` at slope `p` and length `n` says that every prefix of `w` lies on or above
the line of slope `p`, the prefix of length `n` lies on it, and every longer prefix lies strictly above it. So `p` is the
least slope of a prefix and `n` the longest prefix attaining it. Every nonempty word has a split (`exists_split`) and
it is unique (`split_unique`); this is the face of the note's convex minorant through the origin.
-/

namespace Slit236

section Geometry

variable {γ : Type*} (f : γ → ℤ)

/-- The slope of a word: its increment per atom. -/
noncomputable def slope (c : List γ) : ℚ := (inc f c : ℚ) / c.length

/-- The increment of an atom adjusted by the slope of `c`, scaled by `c.length` to stay in `ℤ`. -/
def adj (c : List γ) (x : γ) : ℤ := c.length * f x - inc f c

/-- Every prefix lies on or above the line of slope `p`. -/
def Above (p : ℚ) (u : List γ) : Prop := ∀ i, p * (u.take i).length ≤ inc f (u.take i)

/-- Every nonempty prefix lies strictly above the line of slope `p`. -/
def SAbove (p : ℚ) (u : List γ) : Prop := ∀ i, 0 < i → i ≤ u.length → p * i < inc f (u.take i)

/-- A nonempty word lying on or above its own chord. -/
def Lin (c : List γ) : Prop := c ≠ [] ∧ Above f (slope f c) c

/-- The first face of the convex minorant: slope `p`, length `n`. -/
def Split (p : ℚ) (n : ℕ) (w : List γ) : Prop :=
  0 < n ∧ n ≤ w.length ∧ Above f p w ∧ (inc f (w.take n) : ℚ) = p * n ∧ SAbove f p (w.drop n)

variable {f}

lemma inc_adj (c u : List γ) : inc (adj f c) u = c.length * inc f u - inc f c * u.length := by
  induction u with
  | nil => simp [inc]
  | cons x u ih =>
    simp only [inc, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]; simp only [adj, inc]; push_cast; ring

lemma len_pos {c : List γ} (h : c ≠ []) : (0 : ℚ) < c.length := by
  exact_mod_cast List.length_pos_of_ne_nil h

lemma inc_eq_slope_mul {c : List γ} (h : c ≠ []) : (inc f c : ℚ) = slope f c * c.length := by
  rw [slope, div_mul_cancel₀ _ (len_pos h).ne']

lemma slope_eq_iff {c u : List γ} (hc : c ≠ []) (hu : u ≠ []) :
    slope f c = slope f u ↔ inc f c * u.length = inc f u * c.length := by
  rw [slope, slope, div_eq_div_iff (len_pos hc).ne' (len_pos hu).ne']
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma above_of_bal_adj {c : List γ} (hc : c ≠ []) (hb : Bal (adj f c) c) : Above f (slope f c) c := by
  intro i
  have h := hb.1 i
  rw [inc_adj] at h
  have h' : ((inc f c : ℤ) : ℚ) * ((c.take i).length : ℚ) ≤ (c.length : ℚ) * (inc f (c.take i) : ℚ) := by
    exact_mod_cast (by linarith : inc f c * ((c.take i).length : ℤ) ≤ (c.length : ℤ) * inc f (c.take i))
  rw [slope, div_mul_eq_mul_div, div_le_iff₀ (len_pos hc)]
  linarith

lemma sign_iff {a b x y : ℤ} (ha : 0 < a) (hb : 0 < b) (e : a * x = b * y) :
    (0 ≤ x ↔ 0 ≤ y) ∧ (x = 0 ↔ y = 0) := by
  refine ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · subst h
    rcases mul_eq_zero.1 (by rw [← e]; simp : b * y = 0) with h | h
    · omega
    · exact h
  · subst h
    rcases mul_eq_zero.1 (by rw [e]; simp : a * x = 0) with h | h
    · omega
    · exact h

/-- Canonical readings depend only on the signs of the running increments. -/
lemma canon_scale (lab : γ → ℕ) {g h : γ → ℤ} {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (e : ∀ t : List γ, a * inc g t = b * inc h t) (c : List γ) : Canon lab g c ↔ Canon lab h c := by
  have h1 : ∀ t, 0 ≤ inc g t ↔ 0 ≤ inc h t := fun t => (sign_iff ha hb (e t)).1
  have h2 : ∀ t, inc g t = 0 ↔ inc h t = 0 := fun t => (sign_iff ha hb (e t)).2
  simp only [Canon, Bal, h1, h2]

/-- Two words of the same slope give the same canonical readings. -/
lemma canon_adj_iff (lab : γ → ℕ) {c u : List γ} (hc : c ≠ []) (hu : u ≠ []) (e : slope f c = slope f u)
    (t : List γ) : Canon lab (adj f c) t ↔ Canon lab (adj f u) t := by
  have e' := (slope_eq_iff hc hu).1 e
  refine canon_scale lab (a := u.length) (b := c.length) (by exact_mod_cast List.length_pos_of_ne_nil hu)
    (by exact_mod_cast List.length_pos_of_ne_nil hc) (fun s => ?_) t
  rw [inc_adj, inc_adj]
  linear_combination (-(s.length : ℤ)) * e'

lemma above_flatten {p : ℚ} : ∀ L : List (List γ), (∀ c ∈ L, Lin f c ∧ p ≤ slope f c) → Above f p L.flatten
  | [], _ => fun i => by simp [inc]
  | c :: L, h => by
    intro i
    have hc := h c (by simp)
    have ih := above_flatten L (fun d hd => h d (by simp [hd])) (i - c.length)
    rw [List.flatten_cons, List.take_append, inc_append, List.length_append]
    have h1 := hc.1.2 i
    have h2 : p * ((c.take i).length : ℚ) ≤ slope f c * (c.take i).length :=
      mul_le_mul_of_nonneg_right hc.2 (by positivity)
    push_cast
    linarith

lemma sabove_flatten {p : ℚ} (L : List (List γ)) (h : ∀ c ∈ L, Lin f c ∧ p < slope f c) :
    SAbove f p L.flatten := by
  intro i hi hil
  cases L with
  | nil => simp at hil; omega
  | cons c L =>
    have hc := h c (by simp)
    have hrest := above_flatten (p := p) L (fun d hd => ⟨(h d (by simp [hd])).1, (h d (by simp [hd])).2.le⟩)
      (i - c.length)
    have hlen : ((c :: L).flatten.take i).length = i := List.length_take_of_le hil
    rw [List.flatten_cons, List.take_append, List.length_append] at hlen
    rw [List.flatten_cons, List.take_append, inc_append]
    have hpos : 0 < (c.take i).length := by
      rw [List.length_take]; have := List.length_pos_of_ne_nil hc.1.1; omega
    have h1 := hc.1.2 i
    have h2 : p * ((c.take i).length : ℚ) < slope f c * (c.take i).length :=
      mul_lt_mul_of_pos_right hc.2 (by exact_mod_cast hpos)
    have hcast : (i : ℚ) = ((c.take i).length : ℚ) + ((L.flatten.take (i - c.length)).length : ℚ) := by
      exact_mod_cast hlen.symm
    push_cast
    rw [hcast]
    linarith

lemma inc_flatten_of_slope {p : ℚ} : ∀ B : List (List γ), (∀ c ∈ B, c ≠ [] ∧ slope f c = p) →
    (inc f B.flatten : ℚ) = p * B.flatten.length
  | [], _ => by simp [inc]
  | c :: B, h => by
    have hc := h c (by simp)
    rw [List.flatten_cons, inc_append, List.length_append, Int.cast_add,
      inc_flatten_of_slope B (fun d hd => h d (by simp [hd])), inc_eq_slope_mul hc.1, hc.2]
    push_cast; ring

/-- Prefixes longer than the first face lie strictly above its line. -/
lemma lt_of_split {p : ℚ} {n : ℕ} {w : List γ} (h : Split f p n w) {m : ℕ} (hnm : n < m) (hm : m ≤ w.length) :
    p * m < inc f (w.take m) := by
  obtain ⟨-, hn, -, hinc, hs⟩ := h
  have e : w.take m = w.take n ++ (w.drop n).take (m - n) := by
    rw [← List.take_add, Nat.add_sub_cancel' hnm.le]
  have := hs (m - n) (by omega) (by rw [List.length_drop]; omega)
  rw [e, inc_append, Int.cast_add, hinc]
  have hc : (m : ℚ) = n + ((m - n : ℕ) : ℚ) := by push_cast [Nat.cast_sub hnm.le]; ring
  rw [hc]; linarith

lemma slope_le_of_split {p q : ℚ} {n : ℕ} {w : List γ} (h : Split f p n w) (hq : Above f q w) : q ≤ p := by
  obtain ⟨hn0, hn, -, hinc, -⟩ := h
  have := hq n
  rw [List.length_take, min_eq_left hn, hinc] at this
  exact le_of_mul_le_mul_right this (by exact_mod_cast hn0)

/-- **The first face is unique.** -/
theorem split_unique {p p' : ℚ} {n n' : ℕ} {w : List γ} (h : Split f p n w) (h' : Split f p' n' w) :
    p = p' ∧ n = n' := by
  have hp : p = p' := le_antisymm (slope_le_of_split h' h.2.2.1) (slope_le_of_split h h'.2.2.1)
  subst hp
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy n n' with hlt | heq | hgt
  · have := lt_of_split h hlt h'.2.1
    rw [h'.2.2.2.1] at this; exact absurd this (lt_irrefl _)
  · exact heq
  · have := lt_of_split h' hgt h.2.1
    rw [h.2.2.2.1] at this; exact absurd this (lt_irrefl _)

/-- **Every nonempty word has a first face**: the least prefix slope, attained by a longest prefix. -/
theorem exists_split {w : List γ} (hw : w ≠ []) : ∃ p n, Split f p n w := by
  classical
  have hL := List.length_pos_of_ne_nil hw
  set S := Finset.Icc 1 w.length
  have hS : S.Nonempty := ⟨1, by simp [S]; omega⟩
  let F : ℕ → ℚ := fun i => (inc f (w.take i) : ℚ) / i
  obtain ⟨i0, hi0, hmin⟩ := S.exists_min_image F hS
  set p := F i0
  set T := S.filter fun i => F i = p
  have hT : T.Nonempty := ⟨i0, by simp [T, hi0, p]⟩
  set n := T.max' hT
  have hnT : n ∈ T := T.max'_mem hT
  simp only [T, Finset.mem_filter, S, Finset.mem_Icc] at hnT
  have hge : ∀ i, 1 ≤ i → i ≤ w.length → p * i ≤ inc f (w.take i) := fun i h1 h2 => by
    have := hmin i (by simp [S]; omega)
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < i by omega))] at this
    linarith
  refine ⟨p, n, by omega, hnT.1.2, fun i => ?_, ?_, fun j hj hjl => ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [inc]
    · by_cases hiw : i ≤ w.length
      · rw [List.length_take, min_eq_left hiw]; exact hge i hi hiw
      · rw [List.take_of_length_le (by omega)]
        have := hge w.length hL le_rfl
        rwa [List.take_of_length_le le_rfl] at this
  · have := hnT.2
    simp only [F] at this
    rw [div_eq_iff (by exact_mod_cast (show n ≠ 0 by omega))] at this
    linarith
  · rw [List.length_drop] at hjl
    have hm : n + j ∈ S := by simp [S]; omega
    have hne : F (n + j) ≠ p := by
      intro e
      have := T.le_max' (n + j) (by simp [T, hm, e])
      omega
    have hgt : p < F (n + j) := lt_of_le_of_ne (hmin _ hm) (Ne.symm hne)
    have h1 : p * ((n + j : ℕ) : ℚ) < inc f (w.take (n + j)) := by
      rw [lt_div_iff₀ (by exact_mod_cast (show 0 < n + j by omega))] at hgt
      linarith
    have hn : (inc f (w.take n) : ℚ) = p * n := by
      have := hnT.2
      simp only [F] at this
      rw [div_eq_iff (by exact_mod_cast (show n ≠ 0 by omega))] at this
      linarith
    rw [List.take_add, inc_append, Int.cast_add, hn] at h1
    push_cast at h1
    linarith

end Geometry

end Slit236

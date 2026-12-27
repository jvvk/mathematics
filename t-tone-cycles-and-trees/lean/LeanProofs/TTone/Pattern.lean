import Mathlib

/-!
# Constant patterns on the integers and the closing-up argument

A *pattern* is a finite set of slots. A colour present at a vertex sits in a slot `s`: it arrived
there by a gap `arr s`, it leaves by the gap `arr (dual s)`, and it is then in slot `dual s`.
A colour is a pair `(s, j)` with `j < arr s`: "arrives in slot `s` after `j` more steps".
`rot` moves one step along the line, and `X v` is the set of colours present at the vertex `v`.

The main result `eventually_reach` says that, when the overlaps of `X` have slack 1 beyond
distance `w` and there is a slot `h` (the hub) whose gap makes every exchange with it harmless,
the pattern can be steered into any permutation of itself on every long enough segment.
-/

open Finset Equiv

namespace TTone

/-- Slots, the slot after the next hop, and the gap by which a colour arrives. -/
structure Pattern (S : Type) where
  dual : S → S
  dual_dual : ∀ s, dual (dual s) = s
  arr : S → ℕ
  arr_pos : ∀ s, 0 < arr s

namespace Pattern

variable {S : Type} (P : Pattern S)

/-- The colours of a pattern. -/
abbrev Colour := Σ s : S, Fin (P.arr s)

variable {P}

/-- The colour which arrives in slot `s` after `j` steps. -/
def col (s : S) (j : ℕ) (h : j < P.arr s) : P.Colour := ⟨s, ⟨j, h⟩⟩

lemma col_inj {s s' : S} {j j' : ℕ} {h : j < P.arr s} {h' : j' < P.arr s'} :
    col s j h = col s' j' h' ↔ s = s' ∧ j = j' := by
  constructor
  · intro e
    have e1 : s = s' := congrArg Sigma.fst e
    subst e1
    simpa [col] using e
  · rintro ⟨rfl, rfl⟩; rfl

lemma eta (c : P.Colour) : c = col c.1 c.2.1 c.2.2 := rfl

/-- The colour which is in slot `s` now. -/
def top (s : S) : P.Colour := col s 0 (P.arr_pos s)

lemma top_inj {s s' : S} : (top s : P.Colour) = top s' ↔ s = s' := by simp [top, col_inj]

lemma eq_top {c : P.Colour} (h : c.2.1 = 0) : c = top c.1 := by
  rw [eta c, top, col_inj]; exact ⟨rfl, h⟩

/-- One step along the line. -/
def step (c : P.Colour) : P.Colour :=
  if c.2.1 = 0 then col (P.dual c.1) (P.arr (P.dual c.1) - 1) (Nat.sub_lt (P.arr_pos _) one_pos)
  else col c.1 (c.2.1 - 1) (lt_of_le_of_lt (Nat.sub_le _ _) c.2.2)

lemma step_injective : Function.Injective (step (P := P)) := by
  intro c c' h
  have h1 := P.arr_pos (P.dual c.1)
  have h2 := P.arr_pos (P.dual c'.1)
  have l1 := c.2.2
  have l2 := c'.2.2
  unfold step at h
  rw [eta c, eta c', col_inj]
  split_ifs at h with a b b <;> rw [col_inj] at h
  · refine ⟨?_, by omega⟩
    rw [← P.dual_dual c.1, h.1, P.dual_dual]
  · obtain ⟨e, f⟩ := h
    rw [e] at f; omega
  · obtain ⟨e, f⟩ := h
    rw [← e] at f; omega
  · exact ⟨h.1, by omega⟩

variable [Fintype S]

/-- One step along the line, as a permutation of the colours. -/
noncomputable def rot : Perm P.Colour :=
  Equiv.ofBijective step (Finite.injective_iff_bijective.1 step_injective)

lemma rot_col_succ (s : S) (j : ℕ) (h : j + 1 < P.arr s) :
    rot (col s (j + 1) h) = col s j (by omega) := by
  simp [rot, step, col]

lemma rot_top (s : S) :
    rot (top s : P.Colour) = col (P.dual s) (P.arr (P.dual s) - 1)
      (Nat.sub_lt (P.arr_pos _) one_pos) := by
  simp [rot, step, col, top]

lemma rot_pow_col (s : S) (i j : ℕ) (h : i + j < P.arr s) :
    (rot ^ j) (col s (i + j) h) = col s i (by omega) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, Perm.mul_apply, ← ih (by omega)]; exact congrArg _ (rot_col_succ s _ h)

lemma rot_pow_top (s : S) (k : ℕ) (h : k < P.arr (P.dual s)) :
    (rot ^ (k + 1)) (top s : P.Colour) = col (P.dual s) (P.arr (P.dual s) - 1 - k) (by omega) := by
  rw [pow_succ, Perm.mul_apply, rot_top]
  have := rot_pow_col (P := P) (P.dual s) (P.arr (P.dual s) - 1 - k) k (by omega)
  rw [← this]; congr 1; rw [col_inj]; exact ⟨rfl, by omega⟩

/-- A colour leaves its slot by the gap `arr (dual s)`. -/
lemma rot_pow_leave (s : S) : (rot ^ P.arr (P.dual s)) (top s : P.Colour) = top (P.dual s) := by
  have h := P.arr_pos (P.dual s)
  have := rot_pow_top (P := P) s (P.arr (P.dual s) - 1) (by omega)
  rw [Nat.sub_add_cancel h] at this
  rw [this, top, col_inj]; exact ⟨rfl, by omega⟩

/-- The next visit after slot `s` is not before the leaving gap. -/
lemma leave_le {s s' : S} {d : ℕ} (hd : 0 < d) (h : (rot ^ d) (top s : P.Colour) = top s') :
    P.arr (P.dual s) ≤ d := by
  by_contra hlt
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [rot_pow_top s k (by omega), top, col_inj] at h
  omega

/-- The visit before slot `s'` is not after the arriving gap. -/
lemma arr_le {s s' : S} {d : ℕ} (hd : 0 < d) (h : (rot ^ d) (top s : P.Colour) = top s') :
    P.arr s' ≤ d := by
  by_contra hlt
  have h2 := rot_pow_col (P := P) s' 0 d (by omega)
  have h3 : (top s : P.Colour) = col s' (0 + d) (by omega) := (rot ^ d).injective (h.trans h2.symm)
  rw [top, col_inj] at h3
  omega

/-- Slot `s` is occupied again, by the same colour, `d` steps later. -/
def Hit (P : Pattern S) (d : ℕ) (s : S) : Prop := ∃ s', (rot ^ d) (top s : P.Colour) = top s'

/-- A colour returns after whole periods `arr s + arr (dual s)`, or after one more hop. -/
lemma Hit.exists {d : ℕ} : ∀ {s : S}, P.Hit d s → ∃ q,
    d = q * (P.arr s + P.arr (P.dual s)) ∨
    d = q * (P.arr s + P.arr (P.dual s)) + P.arr (P.dual s) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rintro s ⟨s', h⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, by simp⟩
    have hle := leave_le hd h
    have hp := P.arr_pos (P.dual s)
    have h2 : P.Hit (d - P.arr (P.dual s)) (P.dual s) := by
      refine ⟨s', ?_⟩
      rw [← rot_pow_leave, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, h]
    obtain ⟨q, hq | hq⟩ := ih _ (by omega) h2 <;> rw [P.dual_dual] at hq
    · exact ⟨q, Or.inr (by rw [add_comm (P.arr s)]; omega)⟩
    · refine ⟨q + 1, Or.inl ?_⟩
      rw [add_comm (P.arr s), add_mul]; omega

open Classical in
/-- The colours present at the vertex `v`. -/
noncomputable def X (P : Pattern S) (v : ℤ) : Finset P.Colour :=
  univ.filter fun c ↦ ∃ s, (rot ^ v) c = top s

lemma mem_X {v : ℤ} {c : P.Colour} : c ∈ P.X v ↔ ∃ s, (rot ^ v) c = top s := by simp [X]

lemma mem_X_iff {v : ℤ} {c : P.Colour} : c ∈ P.X v ↔ ∃ s, c = (rot ^ (-v)) (top s) := by
  rw [mem_X]
  refine exists_congr fun s ↦ ?_
  rw [zpow_neg, Perm.eq_inv_iff_eq]

lemma card_X (v : ℤ) : (P.X v).card = Fintype.card S := by
  classical
  have : P.X v = univ.image fun s ↦ (rot ^ (-v)) (top s : P.Colour) := by
    ext c; simp [mem_X_iff, eq_comm]
  rw [this, card_image_of_injective, card_univ]
  intro s s' h
  exact top_inj.1 ((rot ^ (-v)).injective h)

lemma X_rot (n v : ℤ) : (P.X v).map (rot ^ n).toEmbedding = P.X (v - n) := by
  ext c
  simp only [mem_map_equiv, mem_X, ← Perm.inv_def, ← zpow_neg, ← Perm.mul_apply, ← zpow_add,
    sub_eq_add_neg]

open Classical in
/-- The number of colours common to two vertices at distance `d`. -/
noncomputable def T (P : Pattern S) (d : ℕ) : ℕ := (univ.filter fun s ↦ P.Hit d s).card

variable [DecidableEq S]

lemma card_inter (u : ℤ) (d : ℕ) : (P.X u ∩ P.X (u + d)).card ≤ P.T d := by
  classical
  have : P.X u ∩ P.X (u + d) ⊆
      (univ.filter fun s ↦ P.Hit d s).image fun s ↦ (rot ^ (-u)) (top s : P.Colour) := by
    intro c hc
    rw [mem_inter] at hc
    obtain ⟨s, rfl⟩ := mem_X_iff.1 hc.1
    obtain ⟨s', h⟩ := mem_X.1 hc.2
    refine mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ _, s', ?_⟩, rfl⟩
    rw [← Perm.mul_apply, ← zpow_add] at h
    rw [← h, ← zpow_natCast]; congr 2; ring
  exact (card_le_card this).trans card_image_le

/-- What the closing-up argument needs from a pattern: overlaps small enough for a colouring, one
less than that from distance `w` on, and a hub slot `h`. -/
structure Good (P : Pattern S) (w : ℕ) (h : S) : Prop where
  lt : ∀ d, 1 ≤ d → P.T d < d
  slack : ∀ d, w ≤ d → P.T d + 2 ≤ d
  hub : P.dual h = h
  far : ∀ s, w ≤ P.arr s + P.arr h
  conn : ∃ e p, (rot ^ p) (top e : P.Colour) = top e ∧
    (P.arr h ∣ p + 1 ∨ ∃ a, p = a * P.arr h + 1)

variable {w : ℕ} {h : S}

lemma Good.inter_lt (G : P.Good w h) {u v : ℤ} (huv : u < v) :
    ((P.X u ∩ P.X v).card : ℤ) < v - u := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, v = u + d := ⟨(v - u).toNat, by omega⟩
  have := card_inter (P := P) u d
  have := G.lt d (by omega)
  omega

lemma Good.inter_slack (G : P.Good w h) {u v : ℤ} (huv : u + w ≤ v) :
    ((P.X u ∩ P.X v).card : ℤ) + 2 ≤ v - u := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, v = u + d := ⟨(v - u).toNat, by omega⟩
  have := card_inter (P := P) u d
  have := G.slack d (by omega)
  omega

omit [DecidableEq S] in
/-- If `c` is in slot `s` at `i` and present at an earlier vertex, that vertex is `arr s` away. -/
lemma gap_before {c : P.Colour} {s : S} {u i : ℤ} (hi : (rot ^ i) c = top s) (hu : c ∈ P.X u)
    (hui : u < i) : (P.arr s : ℤ) ≤ i - u := by
  obtain ⟨s', hs'⟩ := mem_X.1 hu
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = d + u := ⟨(i - u).toNat, by omega⟩
  rw [zpow_add, Perm.mul_apply, hs', zpow_natCast] at hi
  have := arr_le (by omega) hi
  omega

omit [DecidableEq S] in
/-- If `c` is in slot `s` at `i` and present later, that vertex is `arr (dual s)` away. -/
lemma gap_after {c : P.Colour} {s : S} {i v : ℤ} (hi : (rot ^ i) c = top s) (hv : c ∈ P.X v)
    (hiv : i < v) : (P.arr (P.dual s) : ℤ) ≤ v - i := by
  obtain ⟨s', hs'⟩ := mem_X.1 hv
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, v = d + i := ⟨(v - i).toNat, by omega⟩
  rw [zpow_add, Perm.mul_apply, hi, zpow_natCast] at hs'
  have := leave_le (by omega) hs'
  omega

omit [DecidableEq S] in
/-- Two colours that meet at `i`, one present before `i` and the other after `i`, are far apart
when one of them is a hub colour. -/
lemma Good.far_apart (G : P.Good w h) {x y : P.Colour} {s s' : S} {u i v : ℤ}
    (hs : s = h ∨ s' = h)
    (hx : (rot ^ i) x = top s) (hy : (rot ^ i) y = top s') (hxu : x ∈ P.X u) (hyv : y ∈ P.X v)
    (hui : u < i) (hiv : i < v) : u + w ≤ v := by
  have h1 := gap_before hx hxu hui
  have h2 := gap_after hy hyv hiv
  rcases hs with rfl | rfl
  · have := G.far (P.dual s'); omega
  · have := G.far s; rw [G.hub] at h2; omega

/-- **Exchange lemma.** Exchanging a hub colour with another colour of the vertex `i`, in
everything after `i`, keeps all overlaps across the cut below the distance. -/
lemma Good.swap_lt (G : P.Good w h) {x y : P.Colour} {s : S} {u i v : ℤ}
    (hx : (rot ^ i) x = top h) (hy : (rot ^ i) y = top s) (hui : u ≤ i) (hiv : i < v) :
    ((P.X u ∩ (P.X v).map (swap x y).toEmbedding).card : ℤ) < v - u := by
  classical
  set Z := P.X u ∩ (P.X v).map (swap x y).toEmbedding with hZ
  have hlt := G.inter_lt (show u < v by omega)
  have memZ : ∀ c, c ∈ Z ↔ c ∈ P.X u ∧ swap x y c ∈ P.X v := by
    intro c; rw [hZ, mem_inter, mem_map_equiv, symm_swap]
  have hxi : x ∈ P.X i := mem_X.2 ⟨h, hx⟩
  have hyi : y ∈ P.X i := mem_X.2 ⟨s, hy⟩
  by_cases hsub : Z ⊆ P.X u ∩ P.X v
  · have := card_le_card hsub; omega
  -- some colour of `Z` is `x` or `y`, and is missing at `v`
  obtain ⟨c, hcZ, hc⟩ := not_subset.1 hsub
  have hcu := ((memZ c).1 hcZ).1
  have hcv := ((memZ c).1 hcZ).2
  have hcv' : c ∉ P.X v := fun hh ↦ hc (mem_inter.2 ⟨hcu, hh⟩)
  -- `c'` is the other one of the two
  have key : ∀ c' : P.Colour, swap x y c = c' → (∀ b, b ≠ c → b ≠ c' → swap x y b = b) →
      swap x y c' = c → (u < i → c' ∉ P.X u → u + w ≤ v) → (c' ∈ P.X i) →
      (Z.card : ℤ) < v - u := by
    intro c' e1 e2 e3 hfar hc'i
    rw [e1] at hcv
    have hc'Z : c' ∉ Z := fun hh ↦ hcv' (e3 ▸ ((memZ c').1 hh).2)
    have hsub2 : Z.erase c ⊆ P.X u ∩ P.X v := by
      intro b hb
      obtain ⟨hbc, hbZ⟩ := mem_erase.1 hb
      have hbc' : b ≠ c' := fun hh ↦ hc'Z (hh ▸ hbZ)
      have := (memZ b).1 hbZ
      rw [e2 b hbc hbc'] at this
      exact mem_inter.2 this
    have hcard := card_erase_add_one hcZ
    by_cases hc'u : c' ∈ P.X u
    · have : (Z.erase c) ⊆ (P.X u ∩ P.X v).erase c' := fun b hb ↦
        mem_erase.2 ⟨fun hh ↦ hc'Z (hh ▸ mem_of_mem_erase hb), hsub2 hb⟩
      have h1 := card_le_card this
      have h2 := card_erase_add_one (mem_inter.2 ⟨hc'u, hcv⟩)
      omega
    · have hui' : u < i := lt_of_le_of_ne hui fun hh ↦ hc'u (hh ▸ hc'i)
      have h1 := card_le_card hsub2
      have h2 := G.inter_slack (hfar hui' hc'u)
      omega
  by_cases hcx : c = x
  · subst hcx
    refine key y (swap_apply_left _ _) (fun b ↦ swap_apply_of_ne_of_ne) (swap_apply_right _ _)
      (fun h1 _ ↦ ?_) hyi
    rw [swap_apply_left] at hcv
    exact G.far_apart (Or.inl rfl) hx hy hcu hcv h1 hiv
  by_cases hcy : c = y
  · subst hcy
    refine key x (swap_apply_right _ _) (fun b h1 h2 ↦ swap_apply_of_ne_of_ne h2 h1)
      (swap_apply_left _ _) (fun h1 _ ↦ ?_) hxi
    rw [swap_apply_right] at hcv
    exact G.far_apart (Or.inr rfl) hy hx hcu hcv h1 hiv
  · rw [swap_apply_of_ne_of_ne hcx hcy] at hcv
    exact absurd hcv hcv'

/-! ### Exchanges generate every permutation -/

/-- The exchanges used: a hub colour with a colour it meets. -/
def swaps (P : Pattern S) (h : S) : Set (Perm P.Colour) :=
  {σ | ∃ (k : ℤ) (s : S), s ≠ h ∧ σ = swap ((rot ^ k) (top h)) ((rot ^ k) (top s))}

lemma Good.closure_swaps (G : P.Good w h) : Subgroup.closure (P.swaps h) = ⊤ := by
  let R : P.Colour → P.Colour → Prop := fun a b ↦ ∃ g ∈ Subgroup.closure (P.swaps h), g a = b
  have Rrefl : ∀ a, R a a := fun a ↦ ⟨1, one_mem _, rfl⟩
  have Rsymm : ∀ {a b}, R a b → R b a := by
    rintro a b ⟨g, hg, rfl⟩; exact ⟨g⁻¹, inv_mem hg, by simp⟩
  have Rtrans : ∀ {a b c}, R a b → R b c → R a c := by
    rintro a b c ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩; exact ⟨g' * g, mul_mem hg' hg, rfl⟩
  have meet : ∀ (k : ℤ) (s : S), R ((rot ^ k) (top h)) ((rot ^ k) (top s)) := by
    intro k s
    by_cases hs : s = h
    · subst hs; exact Rrefl _
    · exact ⟨_, Subgroup.subset_closure ⟨k, s, hs, rfl⟩, swap_apply_left _ _⟩
  -- the hub colours are linked to each other
  have hper : ∀ (k : ℤ) (a : ℕ), (rot ^ (k + a * P.arr h)) (top h : P.Colour) =
      (rot ^ k) (top h) := by
    intro k a
    have h1 : (rot ^ P.arr h) (top h : P.Colour) = top h := by
      have := rot_pow_leave (P := P) h; rwa [G.hub] at this
    induction a with
    | zero => simp
    | succ a ih =>
      rw [← ih, show k + ((a + 1 : ℕ) : ℤ) * P.arr h = (k + a * P.arr h) + (P.arr h : ℕ) by
        push_cast; ring, zpow_add _ _ ((P.arr h : ℕ) : ℤ), Perm.mul_apply, zpow_natCast, h1]
  have hnext : ∀ k : ℤ, R ((rot ^ k) (top h)) ((rot ^ (k + 1)) (top h)) := by
    obtain ⟨e, p, hp, hcase⟩ := G.conn
    have hop : ∀ k : ℤ, R ((rot ^ k) (top h)) ((rot ^ (k + p)) (top h)) := by
      intro k
      refine Rtrans (meet k e) ?_
      have := Rsymm (meet (k + p) e)
      rwa [zpow_add, Perm.mul_apply, Perm.mul_apply, zpow_natCast, hp, ← Perm.mul_apply,
        ← zpow_natCast, ← zpow_add] at this
    intro k
    rcases hcase with ⟨a, ha⟩ | ⟨a, ha⟩
    · have h1 := hop (k + 1)
      rw [show k + 1 + (p : ℤ) = k + a * P.arr h by
        have : ((p + 1 : ℕ) : ℤ) = ((P.arr h * a : ℕ) : ℤ) := by rw [ha]
        push_cast at this; linarith, hper] at h1
      exact Rsymm h1
    · have h1 := hop k
      rwa [show k + (p : ℤ) = k + 1 + a * P.arr h by rw [ha]; push_cast; ring, hper] at h1
  have hall : ∀ k : ℤ, R (top h) ((rot ^ k) (top h)) := by
    intro k
    induction k using Int.induction_on with
    | zero => exact Rrefl _
    | succ k ih => exact Rtrans ih (hnext _)
    | pred k ih =>
      have := hnext (-(k : ℤ) - 1)
      rw [sub_add_cancel] at this
      exact Rtrans ih (Rsymm this)
  have base : ∀ c, R (top h) c := by
    intro c
    have hc := rot_pow_col (P := P) c.1 0 c.2.1 (by simp)
    have hc' : c = (rot ^ (-(c.2.1 : ℤ))) (top c.1) := by
      rw [zpow_neg, Perm.eq_inv_iff_eq, zpow_natCast]
      refine Eq.trans ?_ hc
      exact congrArg _ ((eta c).trans (col_inj.2 ⟨rfl, (zero_add _).symm⟩))
    rw [hc']
    exact Rtrans (hall _) (meet _ _)
  have : MulAction.IsPretransitive (Subgroup.closure (P.swaps h)) P.Colour :=
    ⟨fun a b ↦ by
      obtain ⟨g, hg, e⟩ := Rtrans (Rsymm (base a)) (base b)
      exact ⟨⟨g, hg⟩, e⟩⟩
  refine closure_of_isSwap_of_isPretransitive ?_
  rintro σ ⟨k, s, hs, rfl⟩
  exact ⟨_, _, fun e ↦ hs (top_inj.1 ((rot ^ k).injective e)).symm, rfl⟩

/-! ### Steering along a segment -/

/-- There is a good colouring of the segment `0, …, n - 1` which is `X` on the first `|S|`
vertices and `ρ X` on the last `|S|`. -/
def Reach (P : Pattern S) (n : ℕ) (ρ : Perm P.Colour) : Prop :=
  Fintype.card S ≤ n ∧ ∃ f : ℕ → Finset P.Colour,
    (∀ v, (f v).card = Fintype.card S) ∧
    (∀ v < Fintype.card S, f v = P.X v) ∧
    (∀ v < n, n ≤ v + Fintype.card S → f v = (P.X v).map ρ.toEmbedding) ∧
    ∀ u v, u < v → v < n → v ≤ u + Fintype.card S → ((f u ∩ f v).card : ℤ) < v - u

lemma Good.reach_one (G : P.Good w h) : P.Reach (Fintype.card S) 1 := by
  refine ⟨le_rfl, fun v ↦ P.X v, fun v ↦ card_X _, fun _ _ ↦ rfl, fun v _ _ ↦ ?_, fun u v h _ _ ↦
    G.inter_lt (by omega)⟩
  ext c; rw [mem_map_equiv]; rfl

/-- Extending a segment: the new vertices `n, …, n + l - 1` get `ρ' X`, provided this is good
against the last `|S|` old vertices. -/
lemma Reach.extend {n l : ℕ} {ρ ρ' : Perm P.Colour} (G : P.Good w h) (H : P.Reach n ρ)
    (hl : l = 1 ∧ ρ' = ρ ∨ l = Fintype.card S)
    (hcut : ∀ u v : ℤ, u ≤ (n : ℤ) - 1 → (n : ℤ) - 1 < v →
      (((P.X u).map ρ.toEmbedding ∩ (P.X v).map ρ'.toEmbedding).card : ℤ) < v - u) :
    P.Reach (n + l) ρ' := by
  classical
  obtain ⟨hn, f, h1, h2, h3, h4⟩ := H
  refine ⟨by omega, fun v ↦ if v < n then f v else (P.X v).map ρ'.toEmbedding, fun v ↦ ?_,
    fun v hv ↦ ?_, fun v hv hv' ↦ ?_, fun u v huv hv hd ↦ ?_⟩
  · dsimp only; split_ifs
    · exact h1 v
    · rw [card_map, card_X]
  · dsimp only; rw [ite_eq_left (by omega), h2 v hv]
  · dsimp only; split_ifs with hvn
    · rcases hl with ⟨rfl, rfl⟩ | rfl
      · exact h3 v hvn (by omega)
      · omega
    · rfl
  · dsimp only
    by_cases hvn : v < n
    · rw [ite_eq_left hvn, ite_eq_left (by omega)]; exact h4 u v huv hvn hd
    · rw [ite_eq_right hvn]
      split_ifs with hun
      · rw [h3 u hun (by omega)]; exact hcut u v (by omega) (by omega)
      · rw [← map_inter, card_map]; exact G.inter_lt (by omega)

lemma Reach.mono (G : P.Good w h) {n n' : ℕ} {ρ : Perm P.Colour} (H : P.Reach n ρ)
    (hn : n ≤ n') : P.Reach n' ρ := by
  induction n', hn using Nat.le_induction with
  | base => exact H
  | succ k _ ih =>
    refine ih.extend G (Or.inl ⟨rfl, rfl⟩) fun u v hu hv ↦ ?_
    rw [← map_inter, card_map]; exact G.inter_lt (by omega)

/-- After an exchange at the last vertex the pattern continues as `ρ σ X`. -/
lemma Reach.swap (G : P.Good w h) {n : ℕ} {ρ σ : Perm P.Colour} (H : P.Reach n ρ)
    (hσ : σ ∈ P.swaps h) : ∃ n', P.Reach n' (ρ * σ) := by
  obtain ⟨k, s, -, rfl⟩ := hσ
  -- choose a later end `n'` with `rot ^ (n' - 1) = rot ^ (-k)`
  have hord : 0 < orderOf (rot (P := P)) := orderOf_pos _
  obtain ⟨n', hn', hk⟩ : ∃ n' : ℕ, n ≤ n' ∧ (rot (P := P)) ^ ((n' : ℤ) - 1) = rot ^ (-k) := by
    refine ⟨((orderOf (rot (P := P)) : ℤ) * (n + k.natAbs + 1) - k + 1).toNat, ?_, ?_⟩
    · have : (n + k.natAbs + 1 : ℤ) ≤ (orderOf (rot (P := P)) : ℤ) * (n + k.natAbs + 1) :=
        le_mul_of_one_le_left (by omega) (by omega)
      omega
    · have : (n + k.natAbs + 1 : ℤ) ≤ (orderOf (rot (P := P)) : ℤ) * (n + k.natAbs + 1) :=
        le_mul_of_one_le_left (by omega) (by omega)
      rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right, sub_eq_add_neg, zpow_add, zpow_mul,
        zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
  refine ⟨n' + Fintype.card S, (H.mono G hn').extend G (Or.inr rfl) fun u v hu hv ↦ ?_⟩
  have e : ∀ s, (rot ^ ((n' : ℤ) - 1)) ((rot ^ k) (top s : P.Colour)) = top s := by
    intro s; rw [hk, ← Perm.mul_apply, ← zpow_add]; simp
  have := G.swap_lt (u := u) (v := v) (e h) (e s) hu hv
  have hm : ∀ (A : Finset P.Colour) (τ : Perm P.Colour),
      A.map (ρ * τ).toEmbedding = (A.map τ.toEmbedding).map ρ.toEmbedding := by
    intro A τ; ext c; rw [mem_map_equiv, mem_map_equiv, mem_map_equiv]; rfl
  rwa [hm, ← map_inter, card_map]

/-- **Steering.** Every permutation of the colours is reached on all long enough segments. -/
theorem Good.eventually_reach (G : P.Good w h) : ∃ N, ∀ n ≥ N, ∀ ρ, P.Reach n ρ := by
  classical
  have each : ∀ ρ : Perm P.Colour, ∃ n, P.Reach n ρ := by
    intro ρ
    have hρ : ρ ∈ Subgroup.closure (P.swaps h) := by rw [G.closure_swaps]; trivial
    induction hρ using Subgroup.closure_induction_right with
    | one => exact ⟨_, G.reach_one⟩
    | mul_right x _ y hy ih => obtain ⟨n, hn⟩ := ih; exact hn.swap G hy
    | mul_inv_cancel x _ y hy ih =>
      obtain ⟨n, hn⟩ := ih
      have : y⁻¹ = y := by obtain ⟨k, s, -, rfl⟩ := hy; exact swap_inv _ _
      rw [this]; exact hn.swap G hy
  choose N hN using each
  exact ⟨univ.sup N, fun n hn ρ ↦ (hN ρ).mono G ((le_sup (mem_univ ρ)).trans hn)⟩

/-- **Closing up.** For all large `n` there is a colouring of `0, …, n - 1` which is good for the
cyclic distance. -/
theorem Good.eventually_cyclic (G : P.Good w h) : ∃ N, ∀ n ≥ N, ∃ f : ℕ → Finset P.Colour,
    (∀ v, (f v).card = Fintype.card S) ∧
    ∀ u v, u < v → v < n → ((f u ∩ f v).card : ℤ) < v - u ∧
      ((f u ∩ f v).card : ℤ) < n - (v - u) := by
  obtain ⟨N, hN⟩ := G.eventually_reach
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn, f, h1, h2, h3, h4⟩ := hN n hn (rot ^ (n : ℤ))
  refine ⟨f, h1, fun u v huv hv ↦ ?_⟩
  have hle : (f u ∩ f v).card ≤ Fintype.card S := (card_le_card inter_subset_left).trans (h1 u).le
  constructor
  · by_cases hd : v ≤ u + Fintype.card S
    · exact h4 u v huv hv hd
    · omega
  · by_cases hd : n ≤ v - u + Fintype.card S
    · rw [h2 u (by omega), h3 v hv (by omega), X_rot, inter_comm]
      have := G.inter_lt (show (v : ℤ) - n < u by omega)
      omega
    · omega

end Pattern

end TTone

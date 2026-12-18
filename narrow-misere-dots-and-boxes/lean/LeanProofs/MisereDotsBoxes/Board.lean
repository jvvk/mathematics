import LeanProofs.MisereDotsBoxes.Game
import LeanProofs.MisereDotsBoxes.Runs

/-!
# Board quantities: the invariant, pending and attackable boxes, the potential

Notation of Sections 3 and 4 of the note. `hz D b` is `h_b`, the number of drawn horizontal edges of
box `b`. `Inv n D` is part 1 of Lemma 4: every box with `h_b ≥ 1` has a drawn interior side,
and every box with `h_b = 2` has all its interior sides drawn. `pend n D` is `P`,
`runs n D` is `∑_s ⌈a_s/2⌉`
(see `Runs.lean`), `Q = P + ∑_s ⌈a_s/2⌉` and `Phi = ⌈Q/2⌉`.

The lemmas here say how one edge changes these quantities; `Strategy.lean` puts them together.
-/

namespace MisereDotsBoxes

open Edge Finset

/-- `h_b`: the number of drawn horizontal edges of box `b`. -/
def hz (D : Finset Edge) (b : ℕ) : ℕ :=
  (if top b ∈ D then 1 else 0) + (if bot b ∈ D then 1 else 0)

/-- Part 1 of Lemma 4 at one box `b` of the `1 × n` board. -/
def InvAt (n : ℕ) (D : Finset Edge) (b : ℕ) : Prop :=
  (1 ≤ hz D b → (1 ≤ b ∧ vert b ∈ D) ∨ (b + 2 ≤ n ∧ vert (b + 1) ∈ D)) ∧
  (hz D b = 2 → (1 ≤ b → vert b ∈ D) ∧ (b + 2 ≤ n → vert (b + 1) ∈ D))

/-- Part 1 of Lemma 4. -/
def Inv (n : ℕ) (D : Finset Edge) : Prop := ∀ b < n, InvAt n D b

/-- A pending box: `1 ≤ b ≤ n-2`, `h_b = 1` and exactly one of its sides drawn. -/
def Pending (n : ℕ) (D : Finset Edge) (b : ℕ) : Prop :=
  1 ≤ b ∧ b + 2 ≤ n ∧ hz D b = 1 ∧ (vert b ∈ D ↔ vert (b + 1) ∉ D)

/-- An attackable box: `1 ≤ b ≤ n-2`, `h_b = 0` and both sides undrawn. -/
def Attackable (n : ℕ) (D : Finset Edge) (b : ℕ) : Prop :=
  1 ≤ b ∧ b + 2 ≤ n ∧ hz D b = 0 ∧ vert b ∉ D ∧ vert (b + 1) ∉ D

instance (n : ℕ) (D : Finset Edge) : DecidablePred (Pending n D) := fun _ => by
  unfold Pending; infer_instance

instance (n : ℕ) (D : Finset Edge) : DecidablePred (Attackable n D) := fun _ => by
  unfold Attackable; infer_instance

/-- `P`, the number of pending boxes. -/
def pend (n : ℕ) (D : Finset Edge) : ℕ := ((range n).filter (Pending n D)).card

/-- The interior edges `v_1, …, v_{n-1}`, `true` when undrawn. -/
def ulist (n : ℕ) (D : Finset Edge) : List Bool :=
  (List.range (n - 1)).map (fun i => decide (vert (i + 1) ∉ D))

/-- `∑_s ⌈a_s/2⌉` over the segments `s` (see `Runs.lean`). -/
def runs (n : ℕ) (D : Finset Edge) : ℕ := runPairs false (ulist n D)

/-- The paper's `Q = P + ∑_s ⌈a_s/2⌉`. -/
def Q (n : ℕ) (D : Finset Edge) : ℕ := pend n D + runs n D

/-- The paper's potential `Φ = ⌈Q/2⌉`. -/
def Phi (n : ℕ) (D : Finset Edge) : ℕ := (Q n D + 1) / 2

/-- Phase I: some interior edge is undrawn. -/
def PhaseI (n : ℕ) (D : Finset Edge) : Prop := ∃ j, 1 ≤ j ∧ j < n ∧ vert j ∉ D

/-! ### Horizontal counts -/

lemma hz_le_two (D : Finset Edge) (b : ℕ) : hz D b ≤ 2 := by
  unfold hz; split_ifs <;> omega

lemma hz_eq_two_iff (D : Finset Edge) (b : ℕ) : hz D b = 2 ↔ top b ∈ D ∧ bot b ∈ D := by
  unfold hz; split_ifs <;> simp_all

lemma hz_insert_vert (D : Finset Edge) (j b : ℕ) : hz (insert (vert j) D) b = hz D b := by
  simp [hz]

/-- A horizontal edge of box `b`. -/
def IsHor (e : Edge) (b : ℕ) : Prop := e = top b ∨ e = bot b

lemma hz_insert_hor {D : Finset Edge} {e : Edge} {b : ℕ} (he : IsHor e b) (hD : e ∉ D) :
    hz (insert e D) b = hz D b + 1 := by
  rcases he with rfl | rfl
  · simp_all [hz]; omega
  · simp_all [hz]

lemma hz_insert_hor_ne {D : Finset Edge} {e : Edge} {b c : ℕ} (he : IsHor e b) (hc : c ≠ b) :
    hz (insert e D) c = hz D c := by
  rcases he with rfl | rfl <;> simp [hz, hc]

lemma mem_insert_hor_vert {D : Finset Edge} {e : Edge} {b j : ℕ} (he : IsHor e b) :
    vert j ∈ insert e D ↔ vert j ∈ D := by
  rcases he with rfl | rfl <;> simp

/-! ### The list of undrawn interior edges -/

lemma ulist_length (n : ℕ) (D : Finset Edge) : (ulist n D).length = n - 1 := by
  simp [ulist]

lemma ulist_getElem? {n j : ℕ} (D : Finset Edge) (h1 : 1 ≤ j) (hn : j < n) :
    (ulist n D)[j - 1]? = some (decide (vert j ∉ D)) := by
  have : j - 1 < n - 1 := by omega
  simp [ulist, this, show j - 1 + 1 = j by omega]

lemma ulist_insert_int {n j : ℕ} (D : Finset Edge) (h1 : 1 ≤ j) (_hn : j < n) :
    ulist n (insert (vert j) D) = (ulist n D).set (j - 1) false := by
  apply List.ext_getElem
  · simp [ulist]
  · intro i h₁ h₂
    simp only [ulist, List.getElem_map, List.getElem_range, List.getElem_set]
    by_cases hi : j - 1 = i
    · subst hi; simp [show j - 1 + 1 = j by omega]
    · have : i + 1 ≠ j := by omega
      simp [hi, this]

lemma ulist_insert_of {n : ℕ} {D : Finset Edge} {e : Edge}
    (he : ∀ j, e = vert j → j = 0 ∨ n ≤ j) : ulist n (insert e D) = ulist n D := by
  apply List.ext_getElem
  · simp [ulist]
  · intro i h₁ h₂
    simp only [ulist, List.getElem_map, List.getElem_range, mem_insert, decide_eq_decide]
    have hi : i < n - 1 := by simpa [ulist] using h₁
    constructor
    · intro h h'; exact h (Or.inr h')
    · intro h h'
      rcases h' with h' | h'
      · rcases he (i + 1) h'.symm with h'' | h'' <;> omega
      · exact h h'

lemma runs_insert_of {n : ℕ} {D : Finset Edge} {e : Edge}
    (he : ∀ j, e = vert j → j = 0 ∨ n ≤ j) : runs n (insert e D) = runs n D := by
  simp [runs, ulist_insert_of he]

lemma runs_insert_int_le {n j : ℕ} (D : Finset Edge) (h1 : 1 ≤ j) (hn : j < n) :
    runs n (insert (vert j) D) ≤ runs n D := by
  rw [runs, ulist_insert_int D h1 hn]; exact runPairs_set_le _ _ _

lemma runs_insert_int_lt {n j : ℕ} (D : Finset Edge) (h1 : 1 ≤ j) (hn : j < n)
    (hj : vert j ∉ D) (he : rankEven false (ulist n D) (j - 1) = true) :
    runs n (insert (vert j) D) + 1 ≤ runs n D := by
  rw [runs, ulist_insert_int D h1 hn]
  exact runPairs_set_lt _ _ _ (by simp [ulist_getElem? D h1 hn, hj]) he

/-- The flag on reaching an interior edge whose left neighbour is drawn (or is `v_0`) is `false`. -/
lemma rankEven_after_drawn {n b : ℕ} (D : Finset Edge) (h1 : 1 ≤ b) (hn : b < n)
    (hb : b = 1 ∨ vert (b - 1) ∈ D) : rankEven false (ulist n D) (b - 1) = false := by
  by_cases h1' : b = 1
  · subst h1'; simp [rankEven_zero]
  · have hb : vert (b - 1) ∈ D := hb.resolve_left h1'
    have := rankEven_succ (ulist n D) false (b - 2) false
      (by simpa [show b - 1 - 1 = b - 2 by omega, hb] using
        ulist_getElem? (n := n) (j := b - 1) D (by omega) (by omega))
    simpa [show b - 2 + 1 = b - 1 by omega] using this

/-- An undrawn interior edge `v_{b+1}` whose left neighbour `v_b` is undrawn and the edge before
that drawn (or `b = 1`) has even rank. -/
lemma rankEven_second {n b : ℕ} (D : Finset Edge) (h1 : 1 ≤ b) (hn : b + 1 < n)
    (hb' : vert b ∉ D) (hb : b = 1 ∨ vert (b - 1) ∈ D) :
    rankEven false (ulist n D) (b + 1 - 1) = true := by
  have h0 := rankEven_after_drawn (n := n) D h1 (by omega) hb
  have := rankEven_succ (ulist n D) false (b - 1) true
    (by simpa [hb'] using ulist_getElem? (n := n) (j := b) D h1 (by omega))
  rw [show b + 1 - 1 = b - 1 + 1 by omega, this, h0]; rfl

/-! ### Completed boxes -/

lemma newly_side {D : Finset Edge} {e : Edge} {b : ℕ}
    (h : Complete (insert e D) b ∧ ¬ Complete D b) :
    e = vert b ∨ e = vert (b + 1) ∨ e = top b ∨ e = bot b := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  simp only [mem_insert] at h1 h2 h3 h4
  by_contra hc
  simp only [not_or] at hc
  exact h5 ⟨h1.resolve_left (fun h => hc.1 h.symm), h2.resolve_left (fun h => hc.2.1 h.symm),
    h3.resolve_left (fun h => hc.2.2.1 h.symm), h4.resolve_left (fun h => hc.2.2.2 h.symm)⟩

lemma newBoxes_le_one {n : ℕ} {D : Finset Edge} {e : Edge}
    (hu : ∀ b b', (Complete (insert e D) b ∧ ¬ Complete D b) →
      (Complete (insert e D) b' ∧ ¬ Complete D b') → b = b') : newBoxes n D e ≤ 1 := by
  unfold newBoxes
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [mem_filter] at ha hb
  exact hu a b ha.2 hb.2

lemma newBoxes_eq_zero {n : ℕ} {D : Finset Edge} {e : Edge}
    (h : ∀ b < n, ¬ (Complete (insert e D) b ∧ ¬ Complete D b)) : newBoxes n D e = 0 := by
  unfold newBoxes
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb; exact h b (by simpa using hb)

/-- A boundary edge (a horizontal edge, `v_0` or `v_n`) completes at most one box. -/
lemma newBoxes_boundary {n : ℕ} {D : Finset Edge} {e : Edge}
    (he : ∀ j, e = vert j → j = 0 ∨ n ≤ j) : newBoxes n D e ≤ 1 := by
  unfold newBoxes
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [mem_filter, mem_range] at ha hb
  have sa := newly_side ha.2
  have sb := newly_side hb.2
  cases e with
  | vert j =>
    rcases he j rfl with h | h
    · subst h; simp at sa sb; omega
    · simp at sa sb; omega
  | top c => simp at sa sb; omega
  | bot c => simp at sa sb; omega

/-- Drawing an interior edge completes nothing when neither neighbouring box has `h = 2`. -/
lemma newBoxes_vert_zero {n j : ℕ} {D : Finset Edge}
    (h : ∀ c, (c = j ∨ c + 1 = j) → c < n → hz D c ≠ 2) : newBoxes n D (vert j) = 0 := by
  apply newBoxes_eq_zero
  intro c hc hnew
  have hs := newly_side hnew
  obtain ⟨⟨-, -, h3, h4⟩, -⟩ := hnew
  simp only [mem_insert, reduceCtorEq, false_or] at h3 h4
  have h2 : hz D c = 2 := (hz_eq_two_iff D c).2 ⟨h3, h4⟩
  simp only [vert.injEq, reduceCtorEq, or_false] at hs
  exact h c (by omega) hc h2

/-- Under the invariant, drawing an undrawn interior edge completes nothing (Lemma 4, part 3). -/
lemma newBoxes_int_zero {n j : ℕ} {D : Finset Edge} (hI : Inv n D) (h1 : 1 ≤ j) (hn : j < n)
    (hj : vert j ∉ D) : newBoxes n D (vert j) = 0 := by
  apply newBoxes_vert_zero
  intro c hc hcn h2
  have := (hI c hcn).2 h2
  rcases hc with rfl | rfl
  · exact hj (this.1 h1)
  · exact hj (this.2 (by omega))

/-! ### Drawing a vertical edge -/

lemma inv_insert_vert {n j : ℕ} {D : Finset Edge} (hI : Inv n D) : Inv n (insert (vert j) D) := by
  intro b hb
  obtain ⟨h1, h2⟩ := hI b hb
  rw [InvAt, hz_insert_vert]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h1 h with ⟨a, b'⟩ | ⟨a, b'⟩
    · exact Or.inl ⟨a, mem_insert_of_mem b'⟩
    · exact Or.inr ⟨a, mem_insert_of_mem b'⟩
  · exact ⟨fun a => mem_insert_of_mem ((h2 h).1 a), fun a => mem_insert_of_mem ((h2 h).2 a)⟩

/-- Drawing an undrawn interior edge never creates a pending box (proof of Lemma 6). -/
lemma pending_of_insert_int {n j b : ℕ} {D : Finset Edge} (hI : Inv n D) (hj : vert j ∉ D)
    (hp : Pending n (insert (vert j) D) b) : Pending n D b := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  rw [hz_insert_vert] at h3
  refine ⟨h1, h2, h3, ?_⟩
  simp only [mem_insert, vert.injEq] at h4
  have hinv := (hI b (by omega)).1 (by omega)
  by_cases hb : b = j
  · subst hb
    have : vert (b + 1) ∉ D := by
      intro h; exact (h4.1 (Or.inl rfl)) (Or.inr h)
    rcases hinv with ⟨_, h⟩ | ⟨_, h⟩ <;> contradiction
  · by_cases hb' : b + 1 = j
    · subst hb'
      have : vert b ∉ D := fun h => h4.1 (Or.inr h) (Or.inl rfl)
      rcases hinv with ⟨_, h⟩ | ⟨_, h⟩ <;> contradiction
    · have e1 : (b = j ∨ vert b ∈ D) ↔ vert b ∈ D := by simp [hb]
      have e2 : (b + 1 = j ∨ vert (b + 1) ∈ D) ↔ vert (b + 1) ∈ D := by simp [hb']
      rw [e1, e2] at h4; exact h4

lemma pend_insert_int_le {n j : ℕ} {D : Finset Edge} (hI : Inv n D) (hj : vert j ∉ D) :
    pend n (insert (vert j) D) ≤ pend n D := by
  unfold pend
  exact Finset.card_le_card (Finset.monotone_filter_right _
    (fun b _ hb => pending_of_insert_int hI hj hb))

/-- Drawing the undrawn side of a pending box lowers `P` by at least one. -/
lemma pend_insert_int_lt {n j b : ℕ} {D : Finset Edge} (hI : Inv n D) (hj : vert j ∉ D)
    (hp : Pending n D b) (hb : j = b ∨ j = b + 1) :
    pend n (insert (vert j) D) + 1 ≤ pend n D := by
  unfold pend
  apply Finset.card_lt_card
  refine ⟨Finset.monotone_filter_right _ (fun c _ hc => pending_of_insert_int hI hj hc), ?_⟩
  intro hsub
  have hbn : b < n := by have := hp.2.1; omega
  have := hsub (by simp [hbn, hp] : b ∈ (range n).filter (Pending n D))
  simp only [mem_filter] at this
  obtain ⟨-, -, -, -, h4⟩ := this
  obtain ⟨-, -, -, h4'⟩ := hp
  rcases hb with rfl | rfl
  · have : vert (j + 1) ∈ D := by
      by_contra h; exact hj (h4'.2 h)
    exact (h4.1 (mem_insert_self _ _)) (mem_insert_of_mem this)
  · have : vert b ∈ D := h4'.2 hj
    exact (h4.1 (mem_insert_of_mem this)) (mem_insert_self _ _)

lemma pend_insert_of {n : ℕ} {D : Finset Edge} {e : Edge}
    (he : ∀ j, e = vert j → j = 0 ∨ n ≤ j) (hh : ∀ b, ¬ IsHor e b) :
    pend n (insert e D) = pend n D := by
  unfold pend
  congr 1
  apply Finset.filter_congr
  intro b hb
  have hhz : hz (insert e D) b = hz D b := by
    cases e with
    | vert j => exact hz_insert_vert D j b
    | top c => exact absurd (Or.inl rfl) (hh c)
    | bot c => exact absurd (Or.inr rfl) (hh c)
  unfold Pending
  rw [hhz]
  cases e with
  | vert j =>
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      have a : vert b ∈ insert (vert j) D ↔ vert b ∈ D := by
        have : b ≠ j := by rcases he j rfl with h | h <;> omega
        simp [this]
      have c : vert (b + 1) ∈ insert (vert j) D ↔ vert (b + 1) ∈ D := by
        have : b + 1 ≠ j := by rcases he j rfl with h | h <;> omega
        simp [this]
      rwa [a, c] at h4
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      have a : vert b ∈ insert (vert j) D ↔ vert b ∈ D := by
        have : b ≠ j := by rcases he j rfl with h | h <;> omega
        simp [this]
      have c : vert (b + 1) ∈ insert (vert j) D ↔ vert (b + 1) ∈ D := by
        have : b + 1 ≠ j := by rcases he j rfl with h | h <;> omega
        simp [this]
      rwa [a, c]
  | top c => exact absurd (Or.inl rfl) (hh c)
  | bot c => exact absurd (Or.inr rfl) (hh c)

/-! ### Drawing a horizontal edge -/

lemma pending_insert_hor_ne {n b c : ℕ} {D : Finset Edge} {e : Edge} (he : IsHor e b)
    (hc : c ≠ b) : Pending n (insert e D) c ↔ Pending n D c := by
  unfold Pending
  rw [hz_insert_hor_ne he hc, mem_insert_hor_vert he, mem_insert_hor_vert he]

/-- A horizontal edge of `b` changes `P` only at `b`. -/
lemma pend_insert_hor_le {n b : ℕ} {D : Finset Edge} {e : Edge} (he : IsHor e b) :
    pend n (insert e D) ≤ pend n D + 1 := by
  unfold pend
  calc ((range n).filter (Pending n (insert e D))).card
      ≤ (insert b ((range n).filter (Pending n D))).card := by
        apply Finset.card_le_card
        intro c hc
        simp only [mem_filter, mem_insert] at hc ⊢
        by_cases h : c = b
        · exact Or.inl h
        · exact Or.inr ⟨hc.1, (pending_insert_hor_ne he h).1 hc.2⟩
    _ ≤ _ := Finset.card_insert_le _ _

lemma pend_insert_hor_le' {n b : ℕ} {D : Finset Edge} {e : Edge} (he : IsHor e b)
    (hb : ¬ Pending n (insert e D) b) : pend n (insert e D) ≤ pend n D := by
  unfold pend
  apply Finset.card_le_card
  intro c hc
  simp only [mem_filter] at hc ⊢
  by_cases h : c = b
  · subst h; exact absurd hc.2 hb
  · exact ⟨hc.1, (pending_insert_hor_ne he h).1 hc.2⟩

lemma runs_insert_hor {n b : ℕ} {D : Finset Edge} {e : Edge} (he : IsHor e b) :
    runs n (insert e D) = runs n D := by
  apply runs_insert_of
  intro j hj; rcases he with rfl | rfl <;> simp at hj

lemma inv_insert_hor {n b : ℕ} {D : Finset Edge} {e : Edge} (hI : Inv n D) (he : IsHor e b)
    (hb : InvAt n (insert e D) b) : Inv n (insert e D) := by
  intro c hc
  by_cases h : c = b
  · subst h; exact hb
  · obtain ⟨h1, h2⟩ := hI c hc
    unfold InvAt
    rw [hz_insert_hor_ne he h, mem_insert_hor_vert he, mem_insert_hor_vert he]
    exact ⟨h1, h2⟩

lemma inv_insert_of {n : ℕ} {D : Finset Edge} {e : Edge} (hI : Inv n D)
    (he : ∀ b, ¬ IsHor e b) : Inv n (insert e D) := by
  cases e with
  | vert j => exact inv_insert_vert hI
  | top c => exact absurd (Or.inl rfl) (he c)
  | bot c => exact absurd (Or.inr rfl) (he c)

end MisereDotsBoxes

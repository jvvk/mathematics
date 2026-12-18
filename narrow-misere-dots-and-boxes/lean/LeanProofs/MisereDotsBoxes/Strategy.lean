import LeanProofs.MisereDotsBoxes.Phase2

/-!
# The strategy and the potential (Sections 3 and 4 of the note)

`Good n k st` is a position with P2 to move after a reply of P1, satisfying Lemma 4 (part 1, as
`Inv`; parts 2 and 3 follow, see below), the parity rule of `Phase2.lean`, and
`s1 + Φ ≤ k`. `good_guar` shows that from such a position P1 can keep `s1 ≤ k`: P2 makes one move
`e`, and P1 answers with the rules of Section 3:

* (R1) after a horizontal edge of an attackable box, the side of that box whose rank in its run of
  undrawn interior edges is even (`rankEven`). This is the paper's rule: if the box is the `i`-th
  of its run of attackable boxes, its sides are the `i`-th and `(i+1)`-th undrawn interior edges of
  the run, and the even one is `v_{b+1}` for odd `i` and `v_b` for even `i`;
* (R2) after a boundary edge of a box with exactly one undrawn interior side, that side
  (this includes cashing a pending box, after which P1 moves again);
* (F) otherwise, and after a cash, the free move `freeMove`: (F1) the undrawn side of a pending
  box; (F2) the edge between the first two boxes of a run of at least two attackable boxes;
  (F3) the right side of the first attackable box; (F4) any undrawn interior edge. Where the paper
  leaves a choice (which pending box, which run), the proof takes any.

Lemma 6 is the bookkeeping in each case: `Q` never increases, and on a cash it falls by one with
P1's completing edge and by one more with her free move unless it reaches zero.

Lemma 4, part 2 (the attackable boxes of a segment are its non-end, non-first, non-last boxes) is
not used separately: under `Inv` a non-end box with both sides undrawn has `h_b = 0`
(`hz_zero_of_inv`), which is all the proof needs. Part 3 (no edge completes two boxes; P1 completes
a box only by a cash) is `newBoxes_int_zero` and the case analysis below.
-/

namespace MisereDotsBoxes

open Edge Finset

/-- P2 to move, after a reply of P1, with `s1 + Φ ≤ k`. -/
def Good (n k : ℕ) (st : St) : Prop :=
  st.p1 = false ∧ st.D ⊆ allEdges n ∧ Par n st ∧ Inv n st.D ∧ st.s1 + Phi n st.D ≤ k

/-! ### Small facts under the invariant -/

lemma hz_zero_of_inv {n b : ℕ} {D : Finset Edge} (hI : Inv n D) (hb : b < n)
    (h1 : vert b ∉ D ∨ b = 0) (h2 : vert (b + 1) ∉ D ∨ n ≤ b + 1) : hz D b = 0 := by
  by_contra h
  rcases (hI b hb).1 (by omega) with ⟨a, c⟩ | ⟨a, c⟩
  · rcases h1 with h1 | h1
    · exact h1 c
    · omega
  · rcases h2 with h2 | h2
    · exact h2 c
    · omega

lemma ulist_some_true {n i : ℕ} {D : Finset Edge} (h : (ulist n D)[i]? = some true) :
    i + 1 < n ∧ vert (i + 1) ∉ D := by
  simp only [ulist, List.getElem?_map] at h
  by_cases hi : i < n - 1
  · simp [hi] at h; exact ⟨by omega, h⟩
  · simp [hi] at h

lemma Q_insert_int_le {n j : ℕ} {D : Finset Edge} (hI : Inv n D) (h1 : 1 ≤ j) (hn : j < n)
    (hj : vert j ∉ D) : Q n (insert (vert j) D) ≤ Q n D := by
  have := pend_insert_int_le (n := n) hI hj
  have := runs_insert_int_le (n := n) D h1 hn
  unfold Q; omega

lemma newBoxes_int_after_hor {n b j : ℕ} {D : Finset Edge} {e : Edge} (hI : Inv n D)
    (he : IsHor e b) (hD : e ∉ D) (hb : hz D b = 0) (h1 : 1 ≤ j) (hn : j < n)
    (hj : vert j ∉ D) : newBoxes n (insert e D) (vert j) = 0 := by
  apply newBoxes_vert_zero
  intro c hc hcn h2
  by_cases hcb : c = b
  · subst hcb; rw [hz_insert_hor he hD] at h2; omega
  · rw [hz_insert_hor_ne he hcb] at h2
    have := (hI c hcn).2 h2
    rcases hc with rfl | rfl
    · exact hj (this.1 h1)
    · exact hj (this.2 (by omega))

/-! ### The free move (F) -/

/-- The free move: an undrawn interior edge that does not increase `Q`, and lowers it by one
unless `Q = 0` (rules F1 to F4, proof of Lemma 6). -/
lemma freeMove {n : ℕ} {D : Finset Edge} (hI : Inv n D) (hPh : PhaseI n D) :
    ∃ j, 1 ≤ j ∧ j < n ∧ vert j ∉ D ∧ Q n (insert (vert j) D) ≤ Q n D ∧
      (Q n D ≠ 0 → Q n (insert (vert j) D) + 1 ≤ Q n D) := by
  classical
  -- the first box of a run whose left neighbour is not attackable: its right side has even rank
  have evenRight : ∀ b, Attackable n D b → (b = 1 ∨ vert (b - 1) ∈ D) →
      ∃ j, 1 ≤ j ∧ j < n ∧ vert j ∉ D ∧ Q n (insert (vert j) D) ≤ Q n D ∧
        (Q n D ≠ 0 → Q n (insert (vert j) D) + 1 ≤ Q n D) := by
    intro b hb hleft
    obtain ⟨h1, h2, -, hl, hr⟩ := hb
    have hpe := pend_insert_int_le (n := n) hI hr
    have hru := runs_insert_int_lt (n := n) D (j := b + 1) (by omega) (by omega) hr
      (rankEven_second D h1 (by omega) hl hleft)
    refine ⟨b + 1, by omega, by omega, hr, ?_, fun _ => ?_⟩ <;> unfold Q <;> omega
  -- a minimal attackable box has an attackable-free left neighbour
  have leftOf : ∀ b, Attackable n D b → ¬ Attackable n D (b - 1) → b = 1 ∨ vert (b - 1) ∈ D := by
    intro b hb hnot
    by_contra h
    push Not at h
    obtain ⟨h1, h2, -, hl, hr⟩ := hb
    exact hnot ⟨by omega, by omega,
      hz_zero_of_inv hI (by omega) (Or.inl h.2) (Or.inl (by rwa [show b - 1 + 1 = b by omega])),
      h.2, by rwa [show b - 1 + 1 = b by omega]⟩
  by_cases hF1 : ∃ c < n, Pending n D c
  · -- (F1) the undrawn side of a pending box
    obtain ⟨c, hc, hp⟩ := hF1
    obtain ⟨h1, h2, h3, h4⟩ := hp
    by_cases hl : vert c ∈ D
    · have hr : vert (c + 1) ∉ D := h4.1 hl
      have := pend_insert_int_lt (n := n) hI hr ⟨h1, h2, h3, h4⟩ (Or.inr rfl)
      have := runs_insert_int_le (n := n) D (j := c + 1) (by omega) (by omega)
      refine ⟨c + 1, by omega, by omega, hr, ?_, fun _ => ?_⟩ <;> unfold Q <;> omega
    · have := pend_insert_int_lt (n := n) hI hl ⟨h1, h2, h3, h4⟩ (Or.inl rfl)
      have := runs_insert_int_le (n := n) D (j := c) h1 (by omega)
      refine ⟨c, h1, by omega, hl, ?_, fun _ => ?_⟩ <;> unfold Q <;> omega
  by_cases hF2 : ∃ b, Attackable n D b ∧ Attackable n D (b + 1)
  · -- (F2) the edge between the first two boxes of a run of length at least two
    let b := Nat.find hF2
    have hb := Nat.find_spec hF2
    have hmin : ¬ (Attackable n D (b - 1) ∧ Attackable n D (b - 1 + 1)) :=
      Nat.find_min hF2 (by have := hb.1.1; omega)
    apply evenRight b hb.1 (leftOf b hb.1 ?_)
    intro h; exact hmin ⟨h, by rw [show b - 1 + 1 = b by have := hb.1.1; omega]; exact hb.1⟩
  by_cases hF3 : ∃ b, Attackable n D b
  · -- (F3) the right side of the first attackable box
    let b := Nat.find hF3
    have hb := Nat.find_spec hF3
    have hmin : ¬ Attackable n D (b - 1) := Nat.find_min hF3 (by have := hb.1; omega)
    exact evenRight b hb (leftOf b hb hmin)
  · -- (F4) any undrawn interior edge; here `Q = 0`
    obtain ⟨j, h1, hn, hj⟩ := hPh
    have hpend : pend n D = 0 := by
      unfold pend; rw [card_eq_zero, filter_eq_empty_iff]
      intro c hc hp; exact hF1 ⟨c, by simpa using hc, hp⟩
    have hruns : runs n D = 0 := by
      by_contra h
      rcases runPairs_pos _ _ (Nat.pos_of_ne_zero h) with ⟨h, -⟩ | ⟨i, hi, hi'⟩
      · simp at h
      · obtain ⟨a1, a2⟩ := ulist_some_true hi
        obtain ⟨b1, b2⟩ := ulist_some_true hi'
        exact hF3 ⟨i + 1, by omega, by omega,
          hz_zero_of_inv hI (by omega) (Or.inl a2) (Or.inl b2), a2, b2⟩
    refine ⟨j, h1, hn, hj, Q_insert_int_le hI h1 hn hj, fun h => ?_⟩
    exact absurd (by unfold Q; omega) h

/-! ### The induction -/

/-- From a position with P1 to move, after a P2 move or a cash, the free move leads to a good
position (or into Phase II). `H` is the bound the caller needs on the potential afterwards. -/
lemma free_reply {n k m : ℕ}
    (IH : ∀ st : St, ((allEdges n) \ st.D).card < m → Good n k st →
      Guar n (fun st : St => st.s1 ≤ k) st)
    (st : St) (hp : st.p1 = true) (hsub : st.D ⊆ allEdges n) (hP : Par n st) (hI : Inv n st.D)
    (hm : ((allEdges n) \ st.D).card ≤ m)
    (H : ∀ q, q ≤ Q n st.D → (Q n st.D ≠ 0 → q + 1 ≤ Q n st.D) → st.s1 + (q + 1) / 2 ≤ k) :
    Guar n (fun st : St => st.s1 ≤ k) st := by
  by_cases hPh : PhaseI n st.D
  · obtain ⟨j, h1, hn, hj, hQ, hQ'⟩ := freeMove hI hPh
    have he : vert j ∈ allEdges n := by simp; omega
    have h0 := newBoxes_int_zero hI h1 hn hj
    refine Guar.p1 _ _ hp he hj (IH _ ?_ ⟨?_, ?_, ?_, ?_, ?_⟩)
    · have := card_sdiff_insert he hj; simp only [play]; omega
    · simp [play, h0, hp]
    · simp only [play]; exact insert_subset he hsub
    · exact par_play hP he hj (by omega)
    · exact inv_insert_vert hI
    · simp only [play, h0, hp, ↓reduceIte]
      exact H _ hQ hQ'
  · have hII : PhaseII n st.D := by
      intro j h1 h2; by_contra h; exact hPh ⟨j, h1, h2, h⟩
    refine phase2 n k _ (fun _ h => h) _ st rfl hsub hP hII ?_
    have := H (Q n st.D - 1) (by omega) (by omega)
    omega


lemma edge_cases (e : Edge) : (∃ j, e = vert j) ∨ ∃ b, IsHor e b := by
  cases e with
  | vert j => exact Or.inl ⟨j, rfl⟩
  | top b => exact Or.inr ⟨b, Or.inl rfl⟩
  | bot b => exact Or.inr ⟨b, Or.inr rfl⟩

lemma play_of {n : ℕ} {st : St} {e : Edge} {c : ℕ} (hc : newBoxes n st.D e = c) :
    play n st e = ⟨insert e st.D, if c = 0 then !st.p1 else st.p1,
      if st.p1 then st.s1 + c else st.s1, if st.p1 then st.s2 else st.s2 + c⟩ := by
  subst hc; rfl

section Answers

variable {n k m : ℕ}
  (IH : ∀ st' : St, ((allEdges n) \ st'.D).card < m → Good n k st' →
    Guar n (fun st : St => st.s1 ≤ k) st')

include IH

/-- P1 draws an interior edge `x` that completes nothing and reaches a good position. -/
lemma reply_good (D0 D1 : Finset Edge) (s1 s2 : ℕ) (hsub1 : D1 ⊆ allEdges n)
    (hP1 : Par n ⟨D1, true, s1, s2⟩) (hm1 : ((allEdges n) \ D1).card ≤ m)
    (hk : s1 + Phi n D0 ≤ k) (x : ℕ) (hn : x < n) (hx : vert x ∉ D1)
    (h0 : newBoxes n D1 (vert x) = 0) (hI2 : Inv n (insert (vert x) D1))
    (hQ : Q n (insert (vert x) D1) ≤ Q n D0) :
    Guar n (fun st : St => st.s1 ≤ k) ⟨D1, true, s1, s2⟩ := by
  have hxe : vert x ∈ allEdges n := by simp; omega
  have hplay : play n ⟨D1, true, s1, s2⟩ (vert x) = ⟨insert (vert x) D1, false, s1, s2⟩ := by
    simp [play, h0]
  have hpar := par_play hP1 hxe hx (by show newBoxes n D1 (vert x) ≤ 1; omega)
  rw [hplay] at hpar
  refine Guar.p1 _ _ rfl hxe hx ?_
  rw [hplay]
  have hcard := card_sdiff_insert hxe hx
  refine IH _ (by simp only; omega) ⟨rfl, insert_subset hxe hsub1, hpar, hI2, ?_⟩
  simp only; unfold Phi at hk ⊢
  have := Nat.div_le_div_right (c := 2) (Nat.add_le_add_right hQ 1); omega

/-- P1 makes the free move from a position whose potential is at most the old one. -/
lemma free_good (D0 D1 : Finset Edge) (s1 s2 : ℕ) (hsub1 : D1 ⊆ allEdges n)
    (hP1 : Par n ⟨D1, true, s1, s2⟩) (hm1 : ((allEdges n) \ D1).card ≤ m)
    (hk : s1 + Phi n D0 ≤ k) (hI1 : Inv n D1) (hQ1 : Q n D1 ≤ Q n D0) :
    Guar n (fun st : St => st.s1 ≤ k) ⟨D1, true, s1, s2⟩ := by
  apply free_reply IH _ rfl hsub1 hP1 hI1 hm1
  intro q hq _
  simp only; unfold Phi at hk
  have := Nat.div_le_div_right (c := 2) (Nat.add_le_add_right (hq.trans hQ1) 1); omega

/-- P1's answer to a vertical edge of P2 that completed nothing. -/
lemma answer_vert (D : Finset Edge) (s1 s2 j : ℕ) (hn2 : 2 ≤ n)
    (hsub1 : insert (vert j) D ⊆ allEdges n) (hP1 : Par n ⟨insert (vert j) D, true, s1, s2⟩)
    (hm1 : ((allEdges n) \ insert (vert j) D).card ≤ m) (hI : Inv n D) (hk : s1 + Phi n D ≤ k)
    (hD : vert j ∉ D) :
    Guar n (fun st : St => st.s1 ≤ k) ⟨insert (vert j) D, true, s1, s2⟩ := by
  have hnh : ∀ b, ¬ IsHor (vert j) b := fun b h => by rcases h with h | h <;> cases h
  by_cases hint : 1 ≤ j ∧ j < n
  · -- an interior edge: free move
    exact free_good IH D _ s1 s2 hsub1 hP1 hm1 hk (inv_insert_vert hI)
      (Q_insert_int_le hI hint.1 hint.2 hD)
  · -- `v_0` or `v_n`: (R2) draws the interior side of the end box if it is undrawn
    have hb : ∀ j', vert j = vert j' → j' = 0 ∨ n ≤ j' := by
      intro j' h; cases h; omega
    have hQ1 : Q n (insert (vert j) D) = Q n D := by
      unfold Q; rw [pend_insert_of hb hnh, runs_insert_of hb]
    have hI1 : Inv n (insert (vert j) D) := inv_insert_vert hI
    have hx1 : 1 ≤ (if j = 0 then 1 else n - 1) := by split_ifs <;> omega
    have hxn : (if j = 0 then 1 else n - 1) < n := by split_ifs <;> omega
    by_cases hx : vert (if j = 0 then 1 else n - 1) ∈ insert (vert j) D
    · exact free_good IH D _ s1 s2 hsub1 hP1 hm1 hk hI1 hQ1.le
    · exact reply_good IH D _ s1 s2 hsub1 hP1 hm1 hk _ hxn hx
        (newBoxes_int_zero hI1 hx1 hxn hx) (inv_insert_vert hI1)
        ((Q_insert_int_le hI1 hx1 hxn hx).trans hQ1.le)

/-- (R2) on a pending box: P1 cashes it, completing exactly that box, and makes the free move. -/
lemma answer_cash (D : Finset Edge) (s1 s2 b : ℕ) (e : Edge) (hhor : IsHor e b) (hbn : b < n)
    (hsub1 : insert e D ⊆ allEdges n) (hP1 : Par n ⟨insert e D, true, s1, s2⟩)
    (hm1 : ((allEdges n) \ insert e D).card ≤ m) (hI : Inv n D) (hk : s1 + Phi n D ≤ k)
    (hD : e ∉ D) (hzb1 : hz D b = 1) (hpend : Pending n D b) :
    Guar n (fun st : St => st.s1 ≤ k) ⟨insert e D, true, s1, s2⟩ := by
  have hzI := hz_insert_hor (D := D) hhor hD
  have hvert : ∀ j, vert j ∈ insert e D ↔ vert j ∈ D := fun j => mem_insert_hor_vert hhor
  have hDv : ∀ j, e ∉ insert (vert j) D := by
    intro j h; rw [mem_insert] at h
    rcases h with h | h
    · rcases hhor with h' | h' <;> rw [h'] at h <;> cases h
    · exact hD h
  obtain ⟨h1, h2, -, h4⟩ := hpend
  -- `x` is the undrawn side, `y` the drawn one
  obtain ⟨x, y, hxy, hxD, hyD⟩ : ∃ x y, ((x = b ∧ y = b + 1) ∨ (x = b + 1 ∧ y = b)) ∧
      vert x ∉ D ∧ vert y ∈ D := by
    by_cases h : vert b ∈ D
    · exact ⟨b + 1, b, Or.inr ⟨rfl, rfl⟩, h4.1 h, h⟩
    · exact ⟨b, b + 1, Or.inl ⟨rfl, rfl⟩, h, by by_contra h'; exact h (h4.2 h')⟩
  have hx : x = b ∨ x = b + 1 := by rcases hxy with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hx1 : 1 ≤ x := by rcases hx with h | h <;> omega
  have hxn : x < n := by rcases hx with h | h <;> omega
  have hxx : vert x ∉ insert e D := by rw [hvert]; exact hxD
  have hxe : vert x ∈ allEdges n := by simp; omega
  have hbD : vert b ∈ insert (vert x) D := by
    rcases hxy with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · simp
    · exact mem_insert_of_mem hyD
  have hb1D : vert (b + 1) ∈ insert (vert x) D := by
    rcases hxy with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact mem_insert_of_mem hyD
    · simp
  -- the cash completes exactly box `b`
  have hnew : newBoxes n (insert e D) (vert x) = 1 := by
    apply le_antisymm
    · apply newBoxes_le_one
      have key : ∀ c, Complete (insert (vert x) (insert e D)) c ∧
          ¬ Complete (insert e D) c → c = b := by
        intro c hc
        by_contra hcb
        have hs := newly_side hc
        obtain ⟨⟨-, -, a3, a4⟩, -⟩ := hc
        rw [mem_insert] at a3 a4
        simp only [reduceCtorEq, false_or] at a3 a4
        have h2' : hz (insert e D) c = 2 := (hz_eq_two_iff _ _).2 ⟨a3, a4⟩
        rw [hz_insert_hor_ne hhor hcb] at h2'
        simp only [vert.injEq, reduceCtorEq, or_false] at hs
        have hcn : c < n := by omega
        have hinv := (hI c hcn).2 h2'
        rcases hs with h | h
        · exact hxD (h ▸ hinv.1 (by omega))
        · exact hxD (h ▸ hinv.2 (by omega))
      intro c c' hc hc'
      rw [key c hc, key c' hc']
    · unfold newBoxes
      apply card_pos.2
      refine ⟨b, ?_⟩
      simp only [mem_filter, mem_range]
      have hz2 : hz (insert e D) b = 2 := by omega
      have hbD' : vert b ∈ insert (vert x) (insert e D) := by
        rw [insert_comm, mem_insert_hor_vert hhor]; exact hbD
      have hb1D' : vert (b + 1) ∈ insert (vert x) (insert e D) := by
        rw [insert_comm, mem_insert_hor_vert hhor]; exact hb1D
      refine ⟨hbn, ⟨hbD', hb1D', mem_insert_of_mem ((hz_eq_two_iff _ _).1 hz2).1,
        mem_insert_of_mem ((hz_eq_two_iff _ _).1 hz2).2⟩, fun h => hxx ?_⟩
      rcases hx with h' | h'
      · rw [h']; exact h.1
      · rw [h']; exact h.2.1
  have hplay : play n ⟨insert e D, true, s1, s2⟩ (vert x) =
      ⟨insert (vert x) (insert e D), true, s1 + 1, s2⟩ := by
    simp [play, hnew]
  refine Guar.p1 _ _ rfl hxe hxx ?_
  rw [hplay]
  have hI2 : Inv n (insert (vert x) (insert e D)) := by
    rw [insert_comm]
    apply inv_insert_hor (inv_insert_vert hI) hhor
    have hz2 : hz (insert e (insert (vert x) D)) b = 2 := by
      rw [hz_insert_hor hhor (hDv x), hz_insert_vert]; omega
    have a : vert b ∈ insert e (insert (vert x) D) := by rw [mem_insert_hor_vert hhor]; exact hbD
    have c : vert (b + 1) ∈ insert e (insert (vert x) D) := by
      rw [mem_insert_hor_vert hhor]; exact hb1D
    exact ⟨fun _ => Or.inl ⟨h1, a⟩, fun _ => ⟨fun _ => a, fun _ => c⟩⟩
  have hQ2 : Q n (insert (vert x) (insert e D)) + 1 ≤ Q n D := by
    rw [insert_comm]
    have a := pend_insert_hor_le' (n := n) (D := insert (vert x) D) hhor
      (fun h => by
        have := h.2.2.1
        rw [hz_insert_hor hhor (hDv x), hz_insert_vert] at this; omega)
    have c := pend_insert_int_lt (n := n) hI hxD ⟨h1, h2, hzb1, h4⟩ hx
    have d := runs_insert_int_le (n := n) D hx1 hxn
    have e' := runs_insert_hor (n := n) (D := insert (vert x) D) hhor
    unfold Q; omega
  have hP2 : Par n ⟨insert (vert x) (insert e D), true, s1 + 1, s2⟩ := by
    have := par_play hP1 hxe hxx (by show newBoxes n (insert e D) (vert x) ≤ 1; omega)
    rwa [hplay] at this
  have hcard := card_sdiff_insert hxe hxx
  apply free_reply IH _ rfl (insert_subset hxe hsub1) hP2 hI2 (by simp only; omega)
  intro q hq hq'
  dsimp only at hq hq' ⊢; unfold Phi at hk
  by_cases h0 : Q n (insert (vert x) (insert e D)) = 0
  · have : q = 0 := by omega
    subst this; omega
  · have := hq' h0; omega

/-- P1's answer to a horizontal edge `e` of box `b` that completed nothing. -/
lemma answer_hor (D : Finset Edge) (s1 s2 b : ℕ) (e : Edge) (hhor : IsHor e b) (hbn : b < n)
    (hn2 : 2 ≤ n)
    (hsub1 : insert e D ⊆ allEdges n) (hP1 : Par n ⟨insert e D, true, s1, s2⟩)
    (hm1 : ((allEdges n) \ insert e D).card ≤ m) (hI : Inv n D) (hk : s1 + Phi n D ≤ k)
    (hD : e ∉ D) (hc : newBoxes n D e = 0) :
    Guar n (fun st : St => st.s1 ≤ k) ⟨insert e D, true, s1, s2⟩ := by
  have hz1 : hz D b ≤ 1 := by
    have := hz_le_two D b
    by_contra h
    have := (hz_eq_two_iff D b).1 (by omega)
    rcases hhor with h' | h' <;> rw [h'] at hD <;> simp_all
  have hzI := hz_insert_hor (D := D) hhor hD
  have hvert : ∀ j, vert j ∈ insert e D ↔ vert j ∈ D := fun j => mem_insert_hor_vert hhor
  have hruns1 := runs_insert_hor (n := n) (D := D) hhor
  have hDv : ∀ j, e ∉ insert (vert j) D := by
    intro j h; rw [mem_insert] at h
    rcases h with h | h
    · rcases hhor with h' | h' <;> rw [h'] at h <;> cases h
    · exact hD h
  by_cases hz0 : hz D b = 0
  · by_cases hL : 1 ≤ b ∧ vert b ∉ D
    · by_cases hR : b + 2 ≤ n ∧ vert (b + 1) ∉ D
      · ---------- (R1) an attack on box `b`: draw its side of even rank
        have hb1 : (ulist n D)[b - 1]? = some true := by
          simpa [hL.2] using ulist_getElem? (n := n) (j := b) D hL.1 (by omega)
        obtain ⟨w, hw, hrank⟩ : ∃ w, (w = b ∨ w = b + 1) ∧
            rankEven false (ulist n D) (w - 1) = true := by
          by_cases hr : rankEven false (ulist n D) (b - 1) = true
          · exact ⟨b, Or.inl rfl, hr⟩
          · refine ⟨b + 1, Or.inr rfl, ?_⟩
            rw [show b + 1 - 1 = b - 1 + 1 by omega, rankEven_succ _ _ _ _ hb1]
            simpa using hr
        have hw1 : 1 ≤ w := by rcases hw with h | h <;> omega
        have hwn : w < n := by rcases hw with h | h <;> omega
        have hwD : vert w ∉ D := by rcases hw with h | h <;> rw [h] <;> simp [hL.2, hR.2]
        have hwx : vert w ∉ insert e D := by rw [hvert]; exact hwD
        apply reply_good IH D _ s1 s2 hsub1 hP1 hm1 hk w hwn hwx
          (newBoxes_int_after_hor hI hhor hD hz0 hw1 hwn hwD)
        · rw [insert_comm]
          apply inv_insert_hor (inv_insert_vert hI) hhor
          have hz' : hz (insert e (insert (vert w) D)) b = 1 := by
            rw [hz_insert_hor hhor (hDv w), hz_insert_vert, hz0]
          refine ⟨fun _ => ?_, fun h => by omega⟩
          rcases hw with h | h
          · exact Or.inl ⟨hL.1, by rw [← h]; simp⟩
          · exact Or.inr ⟨hR.1, by rw [← h]; simp⟩
        · rw [insert_comm]
          have a := pend_insert_hor_le (n := n) (D := insert (vert w) D) hhor
          have b' := runs_insert_hor (n := n) (D := insert (vert w) D) hhor
          have c := pend_insert_int_le (n := n) hI hwD
          have d := runs_insert_int_lt (n := n) D hw1 hwn hwD hrank
          unfold Q; omega
      · ---------- (R2) the one undrawn interior side `v_b`
        have hxx : vert b ∉ insert e D := by rw [hvert]; exact hL.2
        apply reply_good IH D _ s1 s2 hsub1 hP1 hm1 hk b (by omega) hxx
          (newBoxes_int_after_hor hI hhor hD hz0 hL.1 (by omega) hL.2)
        · rw [insert_comm]
          apply inv_insert_hor (inv_insert_vert hI) hhor
          refine ⟨fun _ => Or.inl ⟨hL.1, by simp⟩, fun h => ?_⟩
          rw [hz_insert_hor hhor (hDv b), hz_insert_vert] at h; omega
        · rw [insert_comm]
          have a := pend_insert_hor_le' (n := n) (D := insert (vert b) D) hhor ?_
          · have c := pend_insert_int_le (n := n) hI hL.2
            have d := runs_insert_int_le (n := n) D hL.1 (by omega : b < n)
            have e' := runs_insert_hor (n := n) (D := insert (vert b) D) hhor
            unfold Q; omega
          · rintro ⟨-, h2, -, h4⟩
            have : vert (b + 1) ∈ D := by
              by_contra h; exact hR ⟨h2, h⟩
            simp [this] at h4
    · by_cases hR : b + 2 ≤ n ∧ vert (b + 1) ∉ D
      · ---------- (R2) the one undrawn interior side `v_{b+1}`
        have hxx : vert (b + 1) ∉ insert e D := by rw [hvert]; exact hR.2
        apply reply_good IH D _ s1 s2 hsub1 hP1 hm1 hk (b + 1) (by omega) hxx
          (newBoxes_int_after_hor hI hhor hD hz0 (by omega) (by omega) hR.2)
        · rw [insert_comm]
          apply inv_insert_hor (inv_insert_vert hI) hhor
          refine ⟨fun _ => Or.inr ⟨hR.1, by simp⟩, fun h => ?_⟩
          rw [hz_insert_hor hhor (hDv (b + 1)), hz_insert_vert] at h; omega
        · rw [insert_comm]
          have a := pend_insert_hor_le' (n := n) (D := insert (vert (b + 1)) D) hhor ?_
          · have c := pend_insert_int_le (n := n) hI hR.2
            have d := runs_insert_int_le (n := n) D (j := b + 1) (by omega) (by omega)
            have e' := runs_insert_hor (n := n) (D := insert (vert (b + 1)) D) hhor
            unfold Q; omega
          · rintro ⟨h1, -, -, h4⟩
            have : vert b ∈ D := by
              by_contra h; exact hL ⟨h1, h⟩
            simp [this] at h4
      · ---------- no undrawn interior side: free move
        apply free_good IH D _ s1 s2 hsub1 hP1 hm1 hk
        · apply inv_insert_hor hI hhor
          refine ⟨fun _ => ?_, fun h => by omega⟩
          by_cases hb0 : 1 ≤ b
          · exact Or.inl ⟨hb0, by rw [hvert]; by_contra h; exact hL ⟨hb0, h⟩⟩
          · exact Or.inr ⟨by omega, by rw [hvert]; by_contra h; exact hR ⟨by omega, h⟩⟩
        · have a := pend_insert_hor_le' (n := n) (D := D) hhor ?_
          · unfold Q; rw [hruns1]; omega
          · rintro ⟨h1, h2, -, h4⟩
            have l : vert b ∈ D := by by_contra h; exact hL ⟨h1, h⟩
            have r : vert (b + 1) ∈ D := by by_contra h; exact hR ⟨h2, h⟩
            rw [hvert, hvert] at h4; exact h4.1 l r
  · have hzb1 : hz D b = 1 := by omega
    by_cases hpend : Pending n D b
    · exact answer_cash IH D s1 s2 b e hhor hbn hsub1 hP1 hm1 hI hk hD hzb1 hpend
    · ---------- the second horizontal of an end box: free move
      have hboth : ¬ (1 ≤ b ∧ b + 2 ≤ n) := by
        rintro ⟨h1, h2⟩
        have hd := (hI b hbn).1 (by omega)
        have hl : vert b ∈ D := by
          rcases hd with ⟨-, h⟩ | ⟨-, h⟩
          · exact h
          · by_contra h'; exact hpend ⟨h1, h2, hzb1, by simp [h, h']⟩
        have hr : vert (b + 1) ∈ D := by
          rcases hd with ⟨-, h⟩ | ⟨-, h⟩
          · by_contra h'; exact hpend ⟨h1, h2, hzb1, by simp [h, h']⟩
          · exact h
        -- then `e` would complete `b`
        have : 0 < newBoxes n D e := by
          unfold newBoxes
          apply card_pos.2
          refine ⟨b, ?_⟩
          simp only [mem_filter, mem_range]
          have hz2 : hz (insert e D) b = 2 := by omega
          refine ⟨hbn, ⟨mem_insert_of_mem hl, mem_insert_of_mem hr,
            ((hz_eq_two_iff _ _).1 hz2).1, ((hz_eq_two_iff _ _).1 hz2).2⟩, fun h => ?_⟩
          have := (hz_eq_two_iff _ _).2 ⟨h.2.2.1, h.2.2.2⟩; omega
        omega
      apply free_good IH D _ s1 s2 hsub1 hP1 hm1 hk
      · apply inv_insert_hor hI hhor
        have hd := (hI b hbn).1 (by omega)
        refine ⟨fun _ => ?_, fun _ => ⟨fun hb1 => ?_, fun hb2 => ?_⟩⟩
        · rcases hd with ⟨a, c⟩ | ⟨a, c⟩
          · exact Or.inl ⟨a, by rw [hvert]; exact c⟩
          · exact Or.inr ⟨a, by rw [hvert]; exact c⟩
        · rcases hd with ⟨a, c⟩ | ⟨a, c⟩
          · rw [hvert]; exact c
          · exact absurd ⟨hb1, a⟩ hboth
        · rcases hd with ⟨a, c⟩ | ⟨a, c⟩
          · exact absurd ⟨a, hb2⟩ hboth
          · rw [hvert]; exact c
      · have a := pend_insert_hor_le' (n := n) (D := D) hhor
          (fun h => by have := h.2.2.1; omega)
        unfold Q; rw [hruns1]; omega

end Answers


/-- P2 completes a box: the position stays good (Lemma 4, part 3: a boundary edge completes at
most one box; an interior edge completes none). -/
lemma complete_good {n k : ℕ} (st : St) (hG : Good n k st) (hn2 : 2 ≤ n) (e : Edge)
    (he : e ∈ allEdges n) (hD : e ∉ st.D) (hc : newBoxes n st.D e ≠ 0) :
    Good n k (play n st e) := by
  obtain ⟨hp2, hsub, hP, hI, hk⟩ := hG
  have hnotint : ∀ j, e = vert j → j = 0 ∨ n ≤ j := by
    intro j hj; subst hj
    by_contra h; push Not at h
    exact hc (newBoxes_int_zero hI (by omega) h.2 hD)
  have hc1 : newBoxes n st.D e = 1 := by
    have := newBoxes_boundary (n := n) (D := st.D) hnotint; omega
  have hplay : play n st e = ⟨insert e st.D, false, st.s1, st.s2 + 1⟩ := by
    simp [play, hc1, hp2]
  have hpar := par_play hP he hD (by omega)
  rw [hplay] at hpar ⊢
  refine ⟨rfl, insert_subset he hsub, hpar, ?_, ?_⟩
  · rcases edge_cases e with ⟨j, rfl⟩ | ⟨b, hhor⟩
    · exact inv_insert_vert hI
    · apply inv_insert_hor hI hhor
      obtain ⟨c, hcmem⟩ := card_pos.1 (by unfold newBoxes at hc1; omega :
        0 < ((range n).filter (fun b => Complete (insert e st.D) b ∧ ¬ Complete st.D b)).card)
      simp only [mem_filter, mem_range] at hcmem
      have hs := newly_side hcmem.2
      have hcb : c = b := by rcases hhor with rfl | rfl <;> simpa [eq_comm] using hs
      subst hcb
      obtain ⟨-, ⟨a1, a2, -, -⟩, -⟩ := hcmem
      refine ⟨fun _ => ?_, fun _ => ⟨fun _ => a1, fun _ => a2⟩⟩
      by_cases hb0 : 1 ≤ c
      · exact Or.inl ⟨hb0, a1⟩
      · exact Or.inr ⟨by omega, a2⟩
  · have hQ : Q n (insert e st.D) ≤ Q n st.D := by
      rcases edge_cases e with ⟨j, rfl⟩ | ⟨b, hhor⟩
      · have hh : ∀ b, ¬ IsHor (vert j) b := fun b h => by rcases h with h | h <;> cases h
        unfold Q; rw [pend_insert_of hnotint hh, runs_insert_of hnotint]
      · obtain ⟨c, hcmem⟩ := card_pos.1 (by unfold newBoxes at hc1; omega :
          0 < ((range n).filter (fun b => Complete (insert e st.D) b ∧ ¬ Complete st.D b)).card)
        simp only [mem_filter, mem_range] at hcmem
        have hs := newly_side hcmem.2
        have hcb : c = b := by rcases hhor with rfl | rfl <;> simpa [eq_comm] using hs
        subst hcb
        obtain ⟨-, ⟨-, -, a3, a4⟩, -⟩ := hcmem
        have hz2 := (hz_eq_two_iff _ _).2 ⟨a3, a4⟩
        have := pend_insert_hor_le' (n := n) (D := st.D) hhor
          (fun h => by have := h.2.2.1; omega)
        unfold Q; rw [runs_insert_hor hhor]; omega
    dsimp only; unfold Phi at hk ⊢
    have := Nat.div_le_div_right (c := 2) (Nat.add_le_add_right hQ 1); omega

/-- Lemmas 2 and 4: from a good position, P1 keeps `s1 ≤ k` to the end of the game. -/
theorem good_guar (n k : ℕ) : ∀ m (st : St), ((allEdges n) \ st.D).card = m → Good n k st →
    Guar n (fun st : St => st.s1 ≤ k) st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IHm =>
  intro st hm hG
  have IH : ∀ st' : St, ((allEdges n) \ st'.D).card < m → Good n k st' →
      Guar n (fun st : St => st.s1 ≤ k) st' := fun st' h hg => IHm _ h st' rfl hg
  obtain ⟨hp2, hsub, hP, hI, hk⟩ := hG
  by_cases hPh : PhaseI n st.D
  swap
  · have hII : PhaseII n st.D := by
      intro j h1 h2; by_contra h; exact hPh ⟨j, h1, h2, h⟩
    exact phase2 n k _ (fun _ h => h) _ st rfl hsub hP hII (by unfold Phi at hk; omega)
  obtain ⟨j0, hj01, hj0n, hj0⟩ := hPh
  have hn2 : 2 ≤ n := by omega
  have hfull : ¬ allEdges n ⊆ st.D := fun h => hj0 (h (by simp; omega))
  apply Guar.p2 _ hp2 hfull
  intro e he hD
  have hm1 := card_sdiff_insert he hD
  by_cases hc : newBoxes n st.D e = 0
  swap
  · exact IH _ (by simp only [play]; omega)
      (complete_good st ⟨hp2, hsub, hP, hI, hk⟩ hn2 e he hD hc)
  have hplay : play n st e = ⟨insert e st.D, true, st.s1, st.s2⟩ := by simp [play, hc, hp2]
  have hP1 := par_play hP he hD (by omega)
  rw [hplay] at hP1 ⊢
  have hsub1 := insert_subset he hsub
  rcases edge_cases e with ⟨j, rfl⟩ | ⟨b, hhor⟩
  · exact answer_vert IH st.D st.s1 st.s2 j hn2 hsub1 hP1 (by omega) hI hk hD
  · have hbn : b < n := by rcases hhor with rfl | rfl <;> simpa using he
    exact answer_hor IH st.D st.s1 st.s2 b e hhor hbn hn2 hsub1 hP1 (by omega) hI hk hD hc

end MisereDotsBoxes

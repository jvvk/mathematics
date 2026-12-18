import LeanProofs.MisereDotsBoxes.Board

/-!
# Phase II: once every interior edge is drawn, P1 completes no box

The counting argument of the note (end of Section 4, after Collette, Demaine, Demaine and
Langerman): as long as no edge completes two boxes at once, the parity of
`#undrawn edges + #complete boxes + n` says whose turn it is (`Par`). If P1 is to move and every
undrawn edge would complete a box, then, all interior edges being drawn, undrawn edges and
incomplete boxes are in bijection, so that parity is even, which means it is P2's turn.
-/

namespace MisereDotsBoxes

open Edge Finset

/-- The number of complete boxes. -/
def cc (n : ℕ) (D : Finset Edge) : ℕ := ((range n).filter (Complete D)).card

/-- Whose turn it is, by parity (P1 starts with `3n + 1` undrawn edges and no complete box). -/
def Par (n : ℕ) (st : St) : Prop :=
  (((allEdges n) \ st.D).card + cc n st.D + n) % 2 = 1 ↔ st.p1 = true

/-- Phase II: every interior edge is drawn. -/
def PhaseII (n : ℕ) (D : Finset Edge) : Prop := ∀ j, 1 ≤ j → j < n → vert j ∈ D

@[simp] lemma vert_mem_allEdges {n j : ℕ} : vert j ∈ allEdges n ↔ j ≤ n := by
  simp [allEdges]

@[simp] lemma top_mem_allEdges {n b : ℕ} : top b ∈ allEdges n ↔ b < n := by
  simp [allEdges]

@[simp] lemma bot_mem_allEdges {n b : ℕ} : bot b ∈ allEdges n ↔ b < n := by
  simp [allEdges]

lemma card_allEdges (n : ℕ) : (allEdges n).card = 3 * n + 1 := by
  unfold allEdges
  rw [card_union_of_disjoint, card_union_of_disjoint, card_image_of_injective _ (fun a b h => by
      simpa using h), card_image_of_injective _ (fun a b h => by simpa using h),
    card_image_of_injective _ (fun a b h => by simpa using h)]
  · simp; ring
  · rw [disjoint_left]; intro e h1 h2; simp at h1 h2; obtain ⟨_, _, rfl⟩ := h2; simp at h1
  · rw [disjoint_left]; intro e h1 h2; simp at h1 h2; obtain ⟨_, _, rfl⟩ := h2
    rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp at h

lemma complete_mono {D : Finset Edge} {e : Edge} {b : ℕ} (h : Complete D b) :
    Complete (insert e D) b :=
  ⟨mem_insert_of_mem h.1, mem_insert_of_mem h.2.1, mem_insert_of_mem h.2.2.1,
    mem_insert_of_mem h.2.2.2⟩

lemma cc_insert (n : ℕ) (D : Finset Edge) (e : Edge) :
    cc n (insert e D) = cc n D + newBoxes n D e := by
  unfold cc newBoxes
  rw [← Finset.card_filter_add_card_filter_not (p := Complete D), filter_filter,
    filter_filter]
  congr 2
  apply filter_congr
  intro b _
  exact ⟨fun h => h.2, fun h => ⟨complete_mono h, h⟩⟩

lemma card_sdiff_insert {n : ℕ} {D : Finset Edge} {e : Edge} (he : e ∈ allEdges n)
    (hD : e ∉ D) : ((allEdges n) \ insert e D).card + 1 = ((allEdges n) \ D).card := by
  rw [sdiff_insert, card_erase_of_mem (by simp [he, hD])]
  have : 0 < ((allEdges n) \ D).card := card_pos.2 ⟨e, by simp [he, hD]⟩
  omega

/-- An edge that completes at most one box keeps the parity rule. -/
lemma par_play {n : ℕ} {st : St} {e : Edge} (hP : Par n st) (he : e ∈ allEdges n)
    (hD : e ∉ st.D) (hc : newBoxes n st.D e ≤ 1) : Par n (play n st e) := by
  have h1 := card_sdiff_insert he hD
  have h2 := cc_insert n st.D e
  unfold Par at hP ⊢
  simp only [play]
  rw [h2]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h | h <;> rw [h] <;>
    cases hp : st.p1 <;> simp_all <;> omega

/-- In Phase II with P1 to move, some undrawn edge completes nothing. -/
lemma phase2_safe {n : ℕ} {st : St} (hP : Par n st) (hp : st.p1 = true)
    (hII : PhaseII n st.D) : ∃ e ∈ allEdges n, e ∉ st.D ∧ newBoxes n st.D e = 0 := by
  by_contra hcon
  push Not at hcon
  -- every undrawn edge completes a box: name that box
  have hbox : ∀ e ∈ allEdges n \ st.D, ∃ b < n, Complete (insert e st.D) b ∧ ¬ Complete st.D b := by
    intro e he
    rw [mem_sdiff] at he
    have := hcon e he.1 he.2
    unfold newBoxes at this
    obtain ⟨b, hb⟩ := card_pos.1 (Nat.pos_of_ne_zero this)
    simp only [mem_filter, mem_range] at hb
    exact ⟨b, hb.1, hb.2⟩
  let β : Edge → ℕ := fun e => match e with
    | vert j => j - 1
    | top b => b
    | bot b => b
  -- the box an undrawn edge completes is `β e` (for `v_0` read `β = 0`)
  have hβ : ∀ e ∈ allEdges n \ st.D, ∀ b < n, Complete (insert e st.D) b → ¬ Complete st.D b →
      b = β e := by
    intro e he b hb h1 h2
    rw [mem_sdiff] at he
    have hs := newly_side ⟨h1, h2⟩
    rcases hs with rfl | rfl | rfl | rfl
    · by_cases hb0 : b = 0
      · simp [β, hb0]
      · exact absurd (hII b (by omega) hb) he.2
    · simp [β]
    · simp [β]
    · simp [β]
  have hcard : (allEdges n \ st.D).card = ((range n).filter (fun b => ¬ Complete st.D b)).card := by
    apply Finset.card_bij (fun e _ => β e)
    · intro e he
      obtain ⟨b, hb, h1, h2⟩ := hbox e he
      rw [← hβ e he b hb h1 h2]
      simp [hb, h2]
    · intro e he e' he' heq
      obtain ⟨b, hb, h1, h2⟩ := hbox e he
      obtain ⟨b', hb', h1', h2'⟩ := hbox e' he'
      have hbb : b = b' := by rw [hβ e he b hb h1 h2, hβ e' he' b' hb' h1' h2']; exact heq
      subst hbb
      have hs' := newly_side ⟨h1', h2'⟩
      by_contra hne
      have hmem : e' ∈ insert e st.D := by
        obtain ⟨c1, c2, c3, c4⟩ := h1
        rcases hs' with rfl | rfl | rfl | rfl <;> assumption
      rw [mem_insert] at hmem
      rcases hmem with h | h
      · exact hne h.symm
      · exact (mem_sdiff.1 he').2 h
    · intro b hb
      simp only [mem_filter, mem_range] at hb
      obtain ⟨hb, hnc⟩ := hb
      unfold Complete at hnc
      by_cases h1 : vert b ∈ st.D
      · by_cases h2 : vert (b + 1) ∈ st.D
        · by_cases h3 : top b ∈ st.D
          · have h4 : bot b ∉ st.D := fun h4 => hnc ⟨h1, h2, h3, h4⟩
            exact ⟨bot b, by simp [hb, h4], rfl⟩
          · exact ⟨top b, by simp [hb, h3], rfl⟩
        · have : b + 1 = n := by
            by_contra h; exact h2 (hII (b + 1) (by omega) (by omega))
          exact ⟨vert (b + 1), by simp [h2]; omega, by simp [β]⟩
      · have : b = 0 := by
          by_contra h; exact h1 (hII b (by omega) hb)
        subst this
        exact ⟨vert 0, by simp [h1], by simp [β]⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := range n) (Complete st.D)
  simp only [card_range] at hsplit
  unfold Par cc at hP
  rw [hp] at hP
  have := hP.2 rfl
  omega

/-- Phase II: P1 completes no further box (end of Section 4). -/
theorem phase2 (n k : ℕ) (goal : St → Prop) (hgoal : ∀ st : St, st.s1 ≤ k → goal st) :
    ∀ m (st : St), ((allEdges n) \ st.D).card = m → st.D ⊆ allEdges n → Par n st →
      PhaseII n st.D → st.s1 ≤ k → Guar n goal st := by
  intro m
  induction m with
  | zero =>
    intro st hm _ _ _ hk
    apply Guar.done _ _ (hgoal _ hk)
    intro e he; by_contra h
    have : e ∈ allEdges n \ st.D := mem_sdiff.2 ⟨he, h⟩
    rw [card_eq_zero] at hm; simp [hm] at this
  | succ m ih =>
    intro st hm hsub hP hII hk
    have hfull : ¬ allEdges n ⊆ st.D := by
      intro h; rw [sdiff_eq_empty_iff_subset.2 h] at hm; simp at hm
    have step : ∀ e ∈ allEdges n, e ∉ st.D → newBoxes n st.D e ≤ 1 →
        (st.p1 = true → newBoxes n st.D e = 0) → Guar n goal (play n st e) := by
      intro e he hD hc h0
      apply ih
      · have := card_sdiff_insert he hD; simp only [play]; omega
      · simp only [play]; exact insert_subset he hsub
      · exact par_play hP he hD hc
      · intro j h1 h2; simp only [play]; exact mem_insert_of_mem (hII j h1 h2)
      · simp only [play]; cases hp : st.p1
        · simpa using hk
        · simp [h0 hp, hk]
    cases hp : st.p1
    · apply Guar.p2 _ hp hfull
      intro e he hD
      refine step e he hD (newBoxes_boundary ?_) (by simp [hp])
      intro j hj; subst hj
      by_contra h; push Not at h
      exact hD (hII j (by omega) (by simp at he; omega))
    · obtain ⟨e, he, hD, h0⟩ := phase2_safe hP hp hII
      exact Guar.p1 _ e hp he hD (step e he hD (by omega) (fun _ => h0))

end MisereDotsBoxes

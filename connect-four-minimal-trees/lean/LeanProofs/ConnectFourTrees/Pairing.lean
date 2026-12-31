import LeanProofs.ConnectFourTrees.Game

/-!
# Pairing defences

The pairing argument of the report ("Pairing"): the board is split into two sides `X ∋ u` and
`Y ∋ w`, which may share only Maker cells, and every target lies in one side or contains both `u`
and `w`. If Breaker wins each side with its endpoint given to Maker, Breaker wins the whole
board: a Maker move at `u` is answered at `w` and conversely; other moves are answered on their
own side. Covers the edge case (`X`, `Y` disjoint) and the degree-two mark case (`X`, `Y` share
the marked middle vertex).
-/

namespace ConnectFourTrees

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The pairing invariant, Maker to move. -/
def PairInv (H : Finset (Finset V)) (X Y : Finset V) (u w : V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ (∀ v, v ∈ X → v ∈ Y → v ∈ A) ∧
  ¬ MB (res H X) (insert u (A ∩ X)) (B.erase u ∪ (univ \ X)) ∧
  ¬ MB (res H Y) (insert w (A ∩ Y)) (B.erase w ∪ (univ \ Y)) ∧
  (u ∈ A → w ∈ B) ∧ (w ∈ A → u ∈ B)

variable {H : Finset (Finset V)} {X Y : Finset V} {u w : V}

lemma PairInv.symm {A B : Finset V} (h : PairInv H X Y u w A B) : PairInv H Y X w u A B := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, fun v a b => h2 v b a, h4, h3, h6, h5⟩

/-- Static hypotheses of the pairing. -/
structure PairHyp (H : Finset (Finset V)) (X Y : Finset V) (u w : V) : Prop where
  hu : u ∈ X
  hw : w ∈ Y
  hcov : ∀ v, v ∈ X ∨ v ∈ Y
  ht : ∀ t ∈ H, t ⊆ X ∨ t ⊆ Y ∨ (u ∈ t ∧ w ∈ t)

lemma PairHyp.symm (h : PairHyp H X Y u w) : PairHyp H Y X w u :=
  ⟨h.hw, h.hu, fun v => (h.hcov v).symm, fun t ht => by
    rcases h.ht t ht with h1 | h1 | ⟨h1, h2⟩
    · exact .inr (.inl h1)
    · exact .inl h1
    · exact .inr (.inr ⟨h2, h1⟩)⟩

/-- A target inside `X` and inside `insert x A` lies in the `X`-game position after `x`. -/
lemma sub_side {A t : Finset V} {x : V} (htX : t ⊆ X) (htA : t ⊆ insert x A) :
    t ⊆ insert x (insert u (A ∩ X)) := by
  intro v hv
  have := htA hv
  simp only [Finset.mem_insert, Finset.mem_inter] at this ⊢
  rcases this with h | h
  · exact .inl h
  · exact .inr (.inr ⟨h, htX hv⟩)

/-- Maker's side game on `X` cannot be complete after a free Maker cell `x`. -/
lemma side_nc {A B : Finset V} (hX : ¬ MB (res H X) (insert u (A ∩ X)) (B.erase u ∪ (univ \ X)))
    {x : V} (hxA : x ∉ A) (hxB : x ∉ B) {t : Finset V} (htH : t ∈ H) (htX : t ⊆ X)
    (htA : t ⊆ insert x A) : False := by
  have hs := sub_side (u := u) htX htA
  by_cases hxu : x = u
  · subst hxu
    exact MB.not_complete hX ⟨t, mem_res.2 ⟨htH, htX⟩, by simpa using hs⟩
  by_cases hxX : x ∈ X
  · have h1 : x ∉ insert u (A ∩ X) := by simp [hxu, hxA]
    have h2 : x ∉ B.erase u ∪ (univ \ X) := by simp [hxB, hxX]
    exact (MB.unfold hX x h1 h2).1 ⟨t, mem_res.2 ⟨htH, htX⟩, hs⟩
  · refine MB.not_complete hX ⟨t, mem_res.2 ⟨htH, htX⟩, fun v hv => ?_⟩
    have := hs hv
    rw [Finset.mem_insert] at this
    rcases this with h | h
    · exact absurd (h ▸ htX hv) hxX
    · exact h

lemma PairInv.nc (hp : PairHyp H X Y u w) {A B : Finset V} (h : PairInv H X Y u w A B) {x : V}
    (hxA : x ∉ A) (hxB : x ∉ B) : ¬ Complete H (insert x A) := by
  rintro ⟨t, htH, htA⟩
  obtain ⟨hd, hsh, hX, hY, hp1, hp2⟩ := h
  rcases hp.ht t htH with htX | htY | ⟨hut, hwt⟩
  · exact side_nc hX hxA hxB htH htX htA
  · exact side_nc hY hxA hxB htH htY htA
  · have hu' := htA hut
    have hw' := htA hwt
    rw [Finset.mem_insert] at hu' hw'
    rcases hu' with hux | hu'
    · rcases hw' with hwx | hw'
      · exact hxA (hsh x (hux ▸ hp.hu) (hwx ▸ hp.hw))
      · exact hxB (hux ▸ hp2 hw')
    · rcases hw' with hwx | hw'
      · exact hxB (hwx ▸ hp1 hu')
      · exact disjoint_left.1 hd hw' (hp1 hu')

lemma PairInv.nc0 (hp : PairHyp H X Y u w) {A B : Finset V} (h : PairInv H X Y u w A B) :
    ¬ Complete H A := by
  rintro ⟨t, htH, htA⟩
  obtain ⟨hd, _, hX, hY, hp1, _⟩ := h
  rcases hp.ht t htH with htX | htY | ⟨hut, hwt⟩
  · exact MB.not_complete hX ⟨t, mem_res.2 ⟨htH, htX⟩, fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_inter]; exact .inr ⟨htA hv, htX hv⟩⟩
  · exact MB.not_complete hY ⟨t, mem_res.2 ⟨htH, htY⟩, fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_inter]; exact .inr ⟨htA hv, htY hv⟩⟩
  · exact disjoint_left.1 hd (htA hwt) (hp1 (htA hut))

lemma sideDisj {A B : Finset V} {X : Finset V} {u : V} (hd : Disjoint A B) (hu : u ∈ X) :
    Disjoint (insert u (A ∩ X)) (B.erase u ∪ (univ \ X)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_union, Finset.mem_erase,
    Finset.mem_sdiff, Finset.mem_univ, true_and] at hv1 hv2
  rcases hv1 with rfl | ⟨h1, h2⟩
  · rcases hv2 with ⟨h, _⟩ | h
    · exact h rfl
    · exact h hu
  · rcases hv2 with ⟨_, h⟩ | h
    · exact disjoint_left.1 hd h1 h
    · exact h h2

lemma sideIns {A X : Finset V} {u x : V} (hx : x ∈ X) :
    insert u (insert x A ∩ X) = insert x (insert u (A ∩ X)) := by
  ext v; simp only [Finset.mem_insert, Finset.mem_inter]
  constructor
  · rintro (h | ⟨h | h, h'⟩) <;> tauto
  · rintro (rfl | h | ⟨h, h'⟩) <;> tauto

lemma sideOut {A X : Finset V} {u x : V} (hx : x ∉ X) :
    insert u (insert x A ∩ X) ⊆ insert u (A ∩ X) := by
  intro v; simp only [Finset.mem_insert, Finset.mem_inter]
  rintro (h | ⟨rfl | h, h'⟩)
  · exact .inl h
  · exact absurd h' hx
  · exact .inr ⟨h, h'⟩

lemma sideBr {B X : Finset V} {u : V} (y : V) :
    B.erase u ∪ (univ \ X) ⊆ (insert y B).erase u ∪ (univ \ X) := by
  intro v; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]; tauto

lemma sideBrIns {B X : Finset V} {u z : V} (hz : z ≠ u) :
    insert z (B.erase u ∪ (univ \ X)) ⊆ (insert z B).erase u ∪ (univ \ X) := by
  intro v; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
  rintro (rfl | h | h)
  · exact .inl ⟨hz, .inl rfl⟩
  · exact .inl ⟨h.1, .inr h.2⟩
  · exact .inr h

/-- Breaker's reply to a Maker move on the `X` side other than `u`. -/
lemma PairInv.side_reply (hp : PairHyp H X Y u w) {A B : Finset V} (h : PairInv H X Y u w A B)
    {x : V} (hxX : x ∈ X) (hxu : x ≠ u) (hxA : x ∉ A) (hxB : x ∉ B)
    (hex : ∃ y, y ∉ insert x A ∧ y ∉ B) :
    ∃ y, y ∉ insert x A ∧ y ∉ B ∧ PairInv H X Y u w (insert x A) (insert y B) := by
  obtain ⟨hd, hsh, hX, hY, hp1, hp2⟩ := h
  have hxY : x ∉ Y := fun hy => hxA (hsh x hxX hy)
  have h1 : x ∉ insert u (A ∩ X) := by simp [hxu, hxA]
  have h2 : x ∉ B.erase u ∪ (univ \ X) := by simp [hxB, hxX]
  obtain ⟨hnc, hrep⟩ := MB.unfold hX x h1 h2
  have Ykeep : ∀ y, y ∉ insert x A → ¬ MB (res H Y) (insert w (insert x A ∩ Y))
      ((insert y B).erase w ∪ (univ \ Y)) := fun y hy hc =>
    hY (hc.mono (sideDisj (disj_step hd hxB hy) hp.hw) _ _ (sideDisj hd hp.hw) (sideOut hxY)
      (sideBr y))
  have shared : ∀ v, v ∈ X → v ∈ Y → v ∈ insert x A := fun v a b =>
    mem_insert_of_mem (hsh v a b)
  have pr1 : ∀ y, u ∈ insert x A → w ∈ insert y B := fun y hu' => by
    rw [Finset.mem_insert] at hu'
    rcases hu' with h | h
    · exact absurd h.symm hxu
    · exact mem_insert_of_mem (hp1 h)
  have pr2 : ∀ y, w ∈ insert x A → u ∈ insert y B := fun y hw' => by
    rw [Finset.mem_insert] at hw'
    rcases hw' with h | h
    · exact absurd (h ▸ hp.hw) hxY
    · exact mem_insert_of_mem (hp2 h)
  by_cases hfX : ∃ z, z ∉ insert x (insert u (A ∩ X)) ∧ z ∉ B.erase u ∪ (univ \ X)
  · obtain ⟨z, hz1, hz2, hz⟩ := hrep hfX
    have hzX : z ∈ X := by
      by_contra hn; exact hz2 (Finset.mem_union_right _ (by simp [hn]))
    have hzu : z ≠ u := fun e => hz1 (by simp [e])
    have hzins : z ∉ insert x A := by
      simp only [Finset.mem_insert, Finset.mem_inter, not_or, not_and] at hz1 ⊢
      exact ⟨hz1.1, fun h => hz1.2.2 h hzX⟩
    have hzB : z ∉ B := fun hb => hz2 (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hzu, hb⟩))
    refine ⟨z, hzins, hzB, disj_step hd hxB hzins, shared, fun hc => hz ?_, Ykeep z hzins,
      pr1 z, pr2 z⟩
    rw [sideIns hxX] at hc
    exact hc.mono (by rw [← sideIns hxX]; exact sideDisj (disj_step hd hxB hzins) hp.hu) _ _
      (disj_step (sideDisj hd hp.hu) h2 hz1) le_rfl (sideBrIns hzu)
  · push Not at hfX
    obtain ⟨y, hy1, hy2⟩ := hex
    refine ⟨y, hy1, hy2, disj_step hd hxB hy1, shared, ?_, Ykeep y hy1, pr1 y, pr2 y⟩
    rw [sideIns hxX]
    refine not_MB_of_full (fun v => ?_) hnc
    by_cases hv : v ∈ insert x (insert u (A ∩ X))
    · exact .inl hv
    · exact .inr (sideBr y (hfX v hv))

/-- Breaker's reply to a Maker move at `u`: take `w` if it is free, else any free cell. -/
lemma PairInv.pair_reply (hp : PairHyp H X Y u w) {A B : Finset V} (h : PairInv H X Y u w A B)
    (huA : u ∉ A) (huB : u ∉ B) (hex : ∃ y, y ∉ insert u A ∧ y ∉ B) :
    ∃ y, y ∉ insert u A ∧ y ∉ B ∧ PairInv H X Y u w (insert u A) (insert y B) := by
  obtain ⟨hd, hsh, hX, hY, hp1, hp2⟩ := h
  have huY : u ∉ Y := fun hy => huA (hsh u hp.hu hy)
  have hwA : w ∉ A := fun h => huB (hp2 h)
  have keep : ∀ y, y ∉ insert u A → w ∈ insert y B →
      PairInv H X Y u w (insert u A) (insert y B) := fun y hy hwy => by
    refine ⟨disj_step hd huB hy, fun v a b => mem_insert_of_mem (hsh v a b), fun hc => hX ?_,
      fun hc => hY ?_, fun _ => hwy, fun hw' => ?_⟩
    · refine hc.mono (sideDisj (disj_step hd huB hy) hp.hu) _ _ (sideDisj hd hp.hu) ?_ (sideBr y)
      intro v; simp only [Finset.mem_insert, Finset.mem_inter]; tauto
    · exact hc.mono (sideDisj (disj_step hd huB hy) hp.hw) _ _ (sideDisj hd hp.hw)
        (sideOut huY) (sideBr y)
    · rw [Finset.mem_insert] at hw'
      rcases hw' with e | e
      · exact absurd (e ▸ hp.hw) huY
      · exact absurd e hwA
  by_cases hwB : w ∈ B
  · obtain ⟨y, hy1, hy2⟩ := hex
    exact ⟨y, hy1, hy2, keep y hy1 (mem_insert_of_mem hwB)⟩
  · have hwu : w ≠ u := fun e => huY (e ▸ hp.hw)
    have hw1 : w ∉ insert u A := by simp [hwu, hwA]
    exact ⟨w, hw1, hwB, keep w hw1 (mem_insert_self w B)⟩

/-- The pairing defence: Breaker wins from any position satisfying the invariant. -/
theorem pairing (hp : PairHyp H X Y u w) {A B : Finset V} (h : PairInv H X Y u w A B) :
    ¬ MB H A B := by
  refine not_MB_of_inv (PairInv H X Y u w) (fun A B h => h.nc0 hp)
    (fun A B h x hxA hxB => ⟨h.nc hp hxA hxB, fun hex => ?_⟩) h
  by_cases hxu : x = u
  · subst hxu; exact h.pair_reply hp hxA hxB hex
  by_cases hxw : x = w
  · subst hxw
    obtain ⟨y, h1, h2, h3⟩ := h.symm.pair_reply hp.symm hxA hxB hex
    exact ⟨y, h1, h2, h3.symm⟩
  rcases hp.hcov x with hxX | hxY
  · exact h.side_reply hp hxX hxu hxA hxB hex
  · obtain ⟨y, h1, h2, h3⟩ := h.symm.side_reply hp.symm hxY hxw hxA hxB hex
    exact ⟨y, h1, h2, h3.symm⟩

end ConnectFourTrees

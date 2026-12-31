import LeanProofs.ConnectFourTrees.Game

/-!
# A general Breaker defence: side boards and pairs

Breaker's strategies in the proof all have one shape. Some cells come in disjoint pairs `v, m v`
(the set `Q`); some regions `X i` carry their own Maker-Breaker games, in which the pair cells of
the region (`E i`) count as Maker's. Every target contains a whole pair or lies in one region,
and regions overlap only in Maker's initial cells. If Breaker wins every region game, Breaker
wins: a pair cell is answered by its mate, a move in a region by that region's defence, and
anything else by an arbitrary cell.

This covers the pairing defences of the report (an edge, a degree-two mark), the defence in the
adjacent-marks lemma (pairs `f, g` in all arms), the "useful child" fact, independent defences of
disjoint boards (no pairs), and the arm defences of the degree lemma.
-/

namespace ConnectFourTrees

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {ι : Type*}

/-- Static data of a defence. -/
structure DefHyp (H : Finset (Finset V)) (I : Finset ι) (X E : ι → Finset V) (Q : Finset V)
    (m : V → V) (A0 : Finset V) : Prop where
  hm : ∀ v ∈ Q, m v ∈ Q ∧ m (m v) = v ∧ m v ≠ v
  hEQ : ∀ i ∈ I, E i ⊆ Q
  hEX : ∀ i ∈ I, E i ⊆ X i
  hXQ : ∀ i ∈ I, X i ∩ Q ⊆ E i
  hov : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → X i ∩ X j ⊆ A0
  ht : ∀ t ∈ H, (∃ v ∈ Q, v ∈ t ∧ m v ∈ t) ∨ ∃ i ∈ I, t ⊆ X i

/-- The region game of region `i`. -/
def RegLose (H : Finset (Finset V)) (X E : Finset V) (A B : Finset V) : Prop :=
  ¬ MB (res H X) (E ∪ (A ∩ X)) ((B \ E) ∪ (univ \ X))

/-- The defence invariant, Maker to move. -/
def DefInv (H : Finset (Finset V)) (I : Finset ι) (X E : ι → Finset V) (Q : Finset V)
    (m : V → V) (A0 A B : Finset V) : Prop :=
  A0 ⊆ A ∧ Disjoint A B ∧ (∀ v ∈ Q, v ∈ A → m v ∈ B) ∧ ∀ i ∈ I, RegLose H (X i) (E i) A B

variable {H : Finset (Finset V)} {I : Finset ι} {X E : ι → Finset V} {Q : Finset V}
  {m : V → V} {A0 : Finset V}

lemma regDisj {X E A B : Finset V} (hEX : E ⊆ X) (hAB : Disjoint A B) :
    Disjoint (E ∪ (A ∩ X)) ((B \ E) ∪ (univ \ X)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
    true_and] at hv1 hv2
  rcases hv1 with h | ⟨h1, h2⟩ <;> rcases hv2 with ⟨h3, h4⟩ | h3
  · exact h4 h
  · exact h3 (hEX h)
  · exact disjoint_left.1 hAB h1 h3
  · exact h3 h2

/-- A region game stays lost when Maker gains nothing in the region and Breaker gains cells. -/
lemma RegLose.mono {X E A B A' B' : Finset V} (hEX : E ⊆ X) (h : RegLose H X E A B)
    (hAB' : Disjoint A' B') (hAB : Disjoint A B) (hA : A' ∩ X ⊆ E ∪ (A ∩ X)) (hB : B ⊆ B') :
    RegLose H X E A' B' := by
  intro hc
  refine h (hc.mono (regDisj hEX hAB') _ _ (regDisj hEX hAB) ?_ ?_)
  · intro v hv
    simp only [Finset.mem_union] at hv
    rcases hv with hv | hv
    · exact Finset.mem_union_left _ hv
    · exact hA hv
  · intro v hv
    simp only [Finset.mem_union, Finset.mem_sdiff] at hv ⊢
    rcases hv with ⟨h1, h2⟩ | h1
    · exact .inl ⟨hB h1, h2⟩
    · exact .inr h1

/-- Maker cannot have completed a target. -/
lemma DefInv.nc (hd : DefHyp H I X E Q m A0) {A B : Finset V}
    (h : DefInv H I X E Q m A0 A B) : ¬ Complete H A := by
  rintro ⟨t, htH, htA⟩
  obtain ⟨_, hAB, hp, hr⟩ := h
  rcases hd.ht t htH with ⟨v, hvQ, hvt, hmt⟩ | ⟨i, hi, htX⟩
  · exact disjoint_left.1 hAB (htA hmt) (hp v hvQ (htA hvt))
  · refine MB.not_complete (hr i hi) ⟨t, mem_res.2 ⟨htH, htX⟩, fun v hv => ?_⟩
    exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨htA hv, htX hv⟩)

/-- After a Maker move `x`, Maker cannot have completed a target. -/
lemma DefInv.nc1 (hd : DefHyp H I X E Q m A0) {A B : Finset V}
    (h : DefInv H I X E Q m A0 A B) {x : V} (hxA : x ∉ A) (hxB : x ∉ B) :
    ¬ Complete H (insert x A) := by
  rintro ⟨t, htH, htA⟩
  obtain ⟨_, hAB, hp, hr⟩ := h
  rcases hd.ht t htH with ⟨v, hvQ, hvt, hmt⟩ | ⟨i, hi, htX⟩
  · have h1 := htA hvt
    have h2 := htA hmt
    rw [Finset.mem_insert] at h1 h2
    rcases h1 with h1 | h1
    · subst h1
      rcases h2 with h2 | h2
      · exact (hd.hm v hvQ).2.2 h2
      · have := hp _ (hd.hm v hvQ).1 h2
        rw [(hd.hm v hvQ).2.1] at this
        exact hxB this
    · rcases h2 with h2 | h2
      · exact hxB (h2 ▸ hp v hvQ h1)
      · exact disjoint_left.1 hAB h2 (hp v hvQ h1)
  · by_cases hx : x ∈ X i ∧ x ∉ E i
    · have hx1 : x ∉ E i ∪ (A ∩ X i) := by
        simp only [Finset.mem_union, Finset.mem_inter, not_or, not_and]
        exact ⟨hx.2, fun h => absurd h hxA⟩
      have hx2 : x ∉ (B \ E i) ∪ (univ \ X i) := by
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or,
          not_and, not_not]
        exact ⟨fun h => absurd h hxB, hx.1⟩
      refine (MB.unfold (hr i hi) x hx1 hx2).1 ⟨t, mem_res.2 ⟨htH, htX⟩, fun v hv => ?_⟩
      have := htA hv
      rw [Finset.mem_insert] at this ⊢
      rcases this with h | h
      · exact .inl h
      · exact .inr (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨h, htX hv⟩))
    · refine MB.not_complete (hr i hi) ⟨t, mem_res.2 ⟨htH, htX⟩, fun v hv => ?_⟩
      have := htA hv
      rw [Finset.mem_insert] at this
      rcases this with h | h
      · subst h
        have : v ∈ E i := by
          by_contra hn; exact hx ⟨htX hv, hn⟩
        exact Finset.mem_union_left _ this
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨h, htX hv⟩)

/-- A region where Maker's move changes nothing keeps its lost game. -/
lemma regKeep {X' E' A B : Finset V} {x y : V} (hEX : E' ⊆ X') (h : RegLose H X' E' A B)
    (hAB : Disjoint A B) (hxB : x ∉ B) (hy : y ∉ insert x A) (hx : x ∉ X' ∨ x ∈ E') :
    RegLose H X' E' (insert x A) (insert y B) := by
  refine h.mono hEX (disj_step hAB hxB hy) hAB (fun v hv => ?_) (subset_insert _ _)
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union] at hv ⊢
  rcases hv with ⟨rfl | h1, h2⟩
  · rcases hx with hx | hx
    · exact absurd h2 hx
    · exact .inl hx
  · exact .inr ⟨h1, h2⟩

/-- Breaker's reply. -/
lemma DefInv.reply (hd : DefHyp H I X E Q m A0) {A B : Finset V}
    (h : DefInv H I X E Q m A0 A B) {x : V} (hxA : x ∉ A) (hxB : x ∉ B)
    (hex : ∃ y, y ∉ insert x A ∧ y ∉ B) :
    ∃ y, y ∉ insert x A ∧ y ∉ B ∧ DefInv H I X E Q m A0 (insert x A) (insert y B) := by
  obtain ⟨hA0, hAB, hp, hr⟩ := h
  have assemble : ∀ y, y ∉ insert x A → y ∉ B → (x ∈ Q → m x ∈ insert y B) →
      (∀ i ∈ I, RegLose H (X i) (E i) (insert x A) (insert y B)) →
      DefInv H I X E Q m A0 (insert x A) (insert y B) := fun y hy1 _ hpx hreg => by
    refine ⟨hA0.trans (subset_insert _ _), disj_step hAB hxB hy1, fun v hvQ hv => ?_, hreg⟩
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact hpx hvQ
    · exact mem_insert_of_mem (hp v hvQ hv)
  by_cases hxQ : x ∈ Q
  · have keepAll : ∀ y, y ∉ insert x A → ∀ i ∈ I, RegLose H (X i) (E i) (insert x A) (insert y B) :=
      fun y hy i hi => regKeep (hd.hEX i hi) (hr i hi) hAB hxB hy (by
        by_cases hxX : x ∈ X i
        · exact .inr (hd.hXQ i hi (Finset.mem_inter.2 ⟨hxX, hxQ⟩))
        · exact .inl hxX)
    obtain ⟨hmQ, hmm, hmne⟩ := hd.hm x hxQ
    by_cases hfree : m x ∉ insert x A ∧ m x ∉ B
    · exact ⟨m x, hfree.1, hfree.2, assemble _ hfree.1 hfree.2 (fun _ => mem_insert_self _ _)
        (keepAll _ hfree.1)⟩
    · have hmB : m x ∈ B := by
        by_contra hmB
        refine hfree ⟨?_, hmB⟩
        rw [Finset.mem_insert, not_or]
        refine ⟨hmne, fun hmA => ?_⟩
        have := hp _ hmQ hmA
        rw [hmm] at this
        exact hxB this
      obtain ⟨y, hy1, hy2⟩ := hex
      exact ⟨y, hy1, hy2, assemble y hy1 hy2 (fun _ => mem_insert_of_mem hmB) (keepAll y hy1)⟩
  · by_cases hreg : ∃ i ∈ I, x ∈ X i
    · obtain ⟨i, hi, hxX⟩ := hreg
      have hxE : x ∉ E i := fun h => hxQ (hd.hEQ i hi h)
      have others : ∀ y, y ∉ insert x A → ∀ j ∈ I, j ≠ i →
          RegLose H (X j) (E j) (insert x A) (insert y B) := fun y hy j hj hji =>
        regKeep (hd.hEX j hj) (hr j hj) hAB hxB hy (.inl fun hxj =>
          hxA (hA0 (hd.hov j hj i hi hji (Finset.mem_inter.2 ⟨hxj, hxX⟩))))
      have hx1 : x ∉ E i ∪ (A ∩ X i) := by
        simp only [Finset.mem_union, Finset.mem_inter, not_or, not_and]
        exact ⟨hxE, fun h => absurd h hxA⟩
      have hx2 : x ∉ (B \ E i) ∪ (univ \ X i) := by
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or,
          not_and, not_not]
        exact ⟨fun h => absurd h hxB, hxX⟩
      obtain ⟨hnc, hrep⟩ := MB.unfold (hr i hi) x hx1 hx2
      have subM : E i ∪ (insert x A ∩ X i) ⊆ insert x (E i ∪ (A ∩ X i)) := by
        intro v hv
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert] at hv ⊢
        rcases hv with h | ⟨rfl | h, h'⟩
        · exact .inr (.inl h)
        · exact .inl rfl
        · exact .inr (.inr ⟨h, h'⟩)
      by_cases hfX : ∃ z, z ∉ insert x (E i ∪ (A ∩ X i)) ∧ z ∉ (B \ E i) ∪ (univ \ X i)
      · obtain ⟨z, hz1, hz2, hz⟩ := hrep hfX
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_univ, true_and, not_or, not_and, not_not] at hz1 hz2
        have hzX : z ∈ X i := hz2.2
        have hzE : z ∉ E i := hz1.2.1
        have hzB : z ∉ B := fun hb => hzE (hz2.1 hb)
        have hzA : z ∉ insert x A := by
          rw [Finset.mem_insert, not_or]; exact ⟨hz1.1, fun ha => hz1.2.2 ha hzX⟩
        refine ⟨z, hzA, hzB, assemble z hzA hzB (fun h => absurd h hxQ) (fun j hj => ?_)⟩
        by_cases hji : j = i
        · subst hji
          intro hc
          refine hz (hc.mono (regDisj (hd.hEX j hj) (disj_step hAB hxB hzA)) _ _ ?_ subM ?_)
          · exact disj_step (regDisj (hd.hEX j hj) hAB) hx2 (by
              simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, not_or,
                not_and]; exact ⟨hz1.1, hzE, fun h _ => hzA (mem_insert_of_mem h)⟩)
          · intro v hv
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
              Finset.mem_univ, true_and] at hv ⊢
            rcases hv with rfl | ⟨h1, h2⟩ | h1
            · exact .inl ⟨.inl rfl, hzE⟩
            · exact .inl ⟨.inr h1, h2⟩
            · exact .inr h1
        · exact others z hzA j hj hji
      · push Not at hfX
        obtain ⟨y, hy1, hy2⟩ := hex
        refine ⟨y, hy1, hy2, assemble y hy1 hy2 (fun h => absurd h hxQ) (fun j hj => ?_)⟩
        by_cases hji : j = i
        · subst hji
          refine not_MB_of_full (fun v => ?_) (fun hc => hnc (hc.mono subM))
          by_cases hv : v ∈ insert x (E j ∪ (A ∩ X j))
          · left
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter] at hv ⊢
            rcases hv with rfl | h | ⟨h, h'⟩
            · exact .inr ⟨.inl rfl, hxX⟩
            · exact .inl h
            · exact .inr ⟨.inr h, h'⟩
          · right
            have := hfX v hv
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert] at this ⊢
            rcases this with ⟨h1, h2⟩ | h1
            · exact .inl ⟨.inr h1, h2⟩
            · exact .inr h1
        · exact others y hy1 j hj hji
    · push Not at hreg
      obtain ⟨y, hy1, hy2⟩ := hex
      exact ⟨y, hy1, hy2, assemble y hy1 hy2 (fun h => absurd h hxQ) (fun i hi =>
        regKeep (hd.hEX i hi) (hr i hi) hAB hxB hy1 (.inl (hreg i hi)))⟩

/-- The defence theorem. -/
theorem defence (hd : DefHyp H I X E Q m A0) {A B : Finset V}
    (h : DefInv H I X E Q m A0 A B) : ¬ MB H A B :=
  not_MB_of_inv (DefInv H I X E Q m A0) (fun _ _ h => h.nc hd)
    (fun _ _ h _ hxA hxB => ⟨h.nc1 hd hxA hxB, fun hex => h.reply hd hxA hxB hex⟩) h

end ConnectFourTrees

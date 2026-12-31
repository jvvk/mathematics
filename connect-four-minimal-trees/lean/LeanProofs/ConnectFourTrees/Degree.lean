import LeanProofs.ConnectFourTrees.Minimal
import LeanProofs.ConnectFourTrees.Spare

/-!
# Minimal winning trees have maximum degree at most four

Report, "one-sided reduction". At a vertex `v` of the board `U`, the arm of a neighbour `b` is
`U ∩ side G v b`. Its *arm game* has the targets inside the arm and the pairs `{b, c}` for the
children `c` of `b`; the *hub game* of `b` is played on the arm with `v` added, with the targets
inside it and the triples `{v, b, c}`. Every target through `v` contains such a pair or triple.

* Two winning arm games and two spare neighbours `s1, s2` give Maker a win on any board holding
  `v`, the spares and both arms: take `v`, play an arm Breaker has not touched, and finish a pair
  `{b, c}` with a spare as `s - v - b - c` (`MB.spare`, `MB.lift`).
* A winning hub game and two spares give Maker a win in the same way.
* Otherwise all arm games but one lose and that one's hub game loses: Breaker defends them
  independently (`defence`), and `U` loses.

With five neighbours one arm can be dropped in the first two cases, so a minimal Maker-Breaker
winning board has no vertex of degree five or more.
-/

namespace ConnectFourTrees

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

section Defs

variable (G) (U : Finset V) (v : V)

/-- The children of `b` in its arm at `v`. -/
noncomputable def kids (b : V) : Finset V := by
  classical exact (U ∩ side G v b).filter (G.Adj b)

/-- The arm game of the neighbour `b`: targets inside the arm and pairs `{b, c}`. -/
noncomputable def ArmH (b : V) : Finset (Finset V) :=
  res (P4 G) (U ∩ side G v b) ∪ (kids G U v b).image fun c => ({b, c} : Finset V)

/-- The hub game of `b`: targets inside the arm with `v`, and triples `{v, b, c}`. -/
noncomputable def Hub (b : V) : Finset (Finset V) :=
  res (P4 G) (insert v (U ∩ side G v b)) ∪ (kids G U v b).image fun c => ({v, b, c} : Finset V)

/-- Regions of the defence: the hub board for `b1`, the arm for any other neighbour. -/
noncomputable def RegX (b1 b : V) : Finset V :=
  if b = b1 then insert v (U ∩ side G v b1) else U ∩ side G v b

/-- Region games of the defence. -/
noncomputable def RegH (b1 b : V) : Finset (Finset V) :=
  if b = b1 then Hub G U v b1 else ArmH G U v b

end Defs

variable {U : Finset V} {v : V}

lemma mem_kids {b c : V} : c ∈ kids G U v b ↔ c ∈ U ∧ c ∈ side G v b ∧ G.Adj b c := by
  classical simp [kids, and_assoc]

lemma RegX_self (b1 : V) : RegX G U v b1 b1 = insert v (U ∩ side G v b1) := by simp [RegX]
lemma RegX_ne {b1 b : V} (h : b ≠ b1) : RegX G U v b1 b = U ∩ side G v b := by simp [RegX, h]
lemma RegH_self (b1 : V) : RegH G U v b1 b1 = Hub G U v b1 := by simp [RegH]
lemma RegH_ne {b1 b : V} (h : b ≠ b1) : RegH G U v b1 b = ArmH G U v b := by simp [RegH, h]

/-- A child of `b` other than `v` lies in `b`'s arm. -/
lemma kid_side {b c : V} (hb : G.Adj v b) (hbc : G.Adj b c) (hcv : c ≠ v) : c ∈ side G v b := by
  refine (side_adj hbc ?_).1 (self_mem_side v b)
  intro h; rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact hb.ne h1.symm
  · exact hcv h2

/-- A target through `v` contains a neighbour `b` of `v` and a further neighbour `c` of `b`. -/
lemma P4_thru {t : Finset V} (ht : t ∈ P4 G) (hv : v ∈ t) :
    ∃ b ∈ t, ∃ c ∈ t, G.Adj v b ∧ G.Adj b c ∧ c ≠ v := by
  obtain ⟨a, b, c, d, h1, h2, h3, hac, hbd, _, rfl⟩ := mem_P4.1 ht
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨b, by simp, c, by simp, h1, h2, Ne.symm hac⟩
  · exact ⟨c, by simp, d, by simp, h2, h3, Ne.symm hbd⟩
  · exact ⟨b, by simp, a, by simp, h2.symm, h1.symm, hac⟩
  · exact ⟨c, by simp, b, by simp, h3.symm, h2.symm, hbd⟩

lemma ArmH_sub {t : Finset V} {b : V} (hbU : b ∈ U) (ht : t ∈ ArmH G U v b) :
    t ⊆ U ∩ side G v b ∧ t.Nonempty := by
  rcases mem_union.1 ht with h | h
  · obtain ⟨hP, hs⟩ := mem_res.1 h
    exact ⟨hs, card_pos.1 (by rw [P4_card hP]; norm_num)⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 h
    obtain ⟨hcU, hcs, _⟩ := mem_kids.1 hc
    exact ⟨insert_subset (mem_inter.2 ⟨hbU, self_mem_side v b⟩)
      (singleton_subset_iff.2 (mem_inter.2 ⟨hcU, hcs⟩)), insert_nonempty _ _⟩

lemma Hub_sub {t : Finset V} {b : V} (hbU : b ∈ U) (ht : t ∈ Hub G U v b) :
    t ⊆ insert v (U ∩ side G v b) ∧ t.Nonempty := by
  rcases mem_union.1 ht with h | h
  · obtain ⟨hP, hs⟩ := mem_res.1 h
    exact ⟨hs, card_pos.1 (by rw [P4_card hP]; norm_num)⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 h
    obtain ⟨hcU, hcs, _⟩ := mem_kids.1 hc
    exact ⟨insert_subset_insert _ (insert_subset (mem_inter.2 ⟨hbU, self_mem_side v b⟩)
      (singleton_subset_iff.2 (mem_inter.2 ⟨hcU, hcs⟩))), insert_nonempty _ _⟩

/-- Arm targets with `v` and a spare neighbour `s` contain targets of any board holding them. -/
lemma arm_target (hG : G.IsTree) {S : Finset V} {b s : V} (hb : G.Adj v b) (hs : G.Adj v s)
    (hsb : s ≠ b) (hvS : v ∈ S) (hsS : s ∈ S) (hbU : b ∈ U) (harm : U ∩ side G v b ⊆ S) :
    ∀ t ∈ ArmH G U v b, ∃ t' ∈ res (P4 G) S, t' ⊆ insert s (t ∪ {v}) := by
  intro t ht
  rcases mem_union.1 ht with h | h
  · obtain ⟨hP, hsub⟩ := mem_res.1 h
    exact ⟨t, mem_res.2 ⟨hP, hsub.trans harm⟩,
      fun x hx => mem_insert_of_mem (mem_union_left _ hx)⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 h
    obtain ⟨hcU, hcs, hbc⟩ := mem_kids.1 hc
    have hcv : c ≠ v := fun e => not_mem_side hG.isAcyclic hb (e ▸ hcs)
    refine ⟨{s, v, b, c}, mem_res.2 ⟨P4_mem hG hs.symm hb hbc hsb (Ne.symm hcv),
      quad_sub hsS hvS (harm (mem_inter.2 ⟨hbU, self_mem_side v b⟩))
        (harm (mem_inter.2 ⟨hcU, hcs⟩))⟩, ?_⟩
    intro x hx
    simp only [mem_insert, mem_union, mem_singleton] at hx ⊢
    tauto

/-- Hub targets with a spare neighbour `s` contain targets of any board holding them. -/
lemma hub_target (hG : G.IsTree) {S : Finset V} {b s : V} (hb : G.Adj v b) (hs : G.Adj v s)
    (hsb : s ≠ b) (hsS : s ∈ S) (hbU : b ∈ U) (hX : insert v (U ∩ side G v b) ⊆ S) :
    ∀ t ∈ Hub G U v b, ∃ t' ∈ res (P4 G) S, t' ⊆ insert s (t ∪ ∅) := by
  intro t ht
  rcases mem_union.1 ht with h | h
  · obtain ⟨hP, hsub⟩ := mem_res.1 h
    exact ⟨t, mem_res.2 ⟨hP, hsub.trans hX⟩, fun x hx => mem_insert_of_mem (mem_union_left _ hx)⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 h
    obtain ⟨hcU, hcs, hbc⟩ := mem_kids.1 hc
    have hcv : c ≠ v := fun e => not_mem_side hG.isAcyclic hb (e ▸ hcs)
    refine ⟨{s, v, b, c}, mem_res.2 ⟨P4_mem hG hs.symm hb hbc hsb (Ne.symm hcv),
      quad_sub hsS (hX (mem_insert_self _ _))
        (hX (mem_insert_of_mem (mem_inter.2 ⟨hbU, self_mem_side v b⟩)))
        (hX (mem_insert_of_mem (mem_inter.2 ⟨hcU, hcs⟩)))⟩, ?_⟩
    intro x hx
    simp only [mem_insert, mem_union, mem_singleton, notMem_empty] at hx ⊢
    tauto

lemma not_arm (hG : G.IsTree) {b s : V} (hb : G.Adj v b) (hs : G.Adj v s) (hsb : s ≠ b) :
    s ∉ U ∩ side G v b := fun h =>
  disjoint_left.1 (side_nbr_disj hG hs hb hsb) (self_mem_side v s) (mem_inter.1 h).2

lemma v_not_arm (hG : G.IsTree) {b : V} (hb : G.Adj v b) : v ∉ U ∩ side G v b := fun h =>
  not_mem_side hG.isAcyclic hb (mem_inter.1 h).2

omit [Fintype V] in
lemma not_ins_empty {s w : V} (h : s ≠ w) : s ∉ insert w (∅ : Finset V) := by simp [h]

lemma not_ins_compl {y s : V} {S : Finset V} (hys : y ≠ s) (hsS : s ∈ S) :
    s ∉ insert y (univ \ S) := by simp [Ne.symm hys, hsS]

/-- Maker holds `v` and a spare `s` and plays an untouched winning arm. -/
lemma arm_one (hG : G.IsTree) {S : Finset V} {b s y y2 : V} (hb : G.Adj v b) (hs : G.Adj v s)
    (hsb : s ≠ b) (hbU : b ∈ U) (hvS : v ∈ S) (hsS : s ∈ S) (hAS : U ∩ side G v b ⊆ S)
    (hwb : MB (ArmH G U v b) ∅ (univ \ (U ∩ side G v b))) (hy : y ∉ U ∩ side G v b)
    (hy2 : y2 ∉ U ∩ side G v b) :
    MB (res (P4 G) S) (insert s (insert v ∅)) (insert y2 (insert y (univ \ S))) := by
  have hH : ∀ t ∈ ArmH G U v b, ∃ t' ∈ res (P4 G) S, t' ⊆ t ∪ {s, v} := by
    intro t ht
    obtain ⟨t', ht', hsub⟩ := arm_target hG hb hs hsb hvS hsS hbU hAS t ht
    refine ⟨t', ht', hsub.trans fun x hx => ?_⟩
    simp only [mem_insert, mem_union, mem_singleton] at hx ⊢
    tauto
  have c1 : insert s (insert v ∅) ⊆ ∅ ∪ (univ \ (U ∩ side G v b)) := by
    intro x hx
    rw [empty_union, mem_compl_iff']
    rcases mem_insert.1 hx with h | h
    · rw [h]; exact not_arm hG hb hs hsb
    rcases mem_insert.1 h with h | h
    · rw [h]; exact v_not_arm hG hb
    · exact absurd h (notMem_empty x)
  have c2 : ({s, v} : Finset V) ⊆ insert s (insert v ∅) :=
    insert_subset_insert s (singleton_subset_iff.2 (mem_insert_self v ∅))
  have c3 : insert y2 (insert y (univ \ S)) ⊆ univ \ (U ∩ side G v b) := by
    intro x hx
    rw [mem_compl_iff']
    rcases mem_insert.1 hx with h | h
    · rw [h]; exact hy2
    rcases mem_insert.1 h with h | h
    · rw [h]; exact hy
    · exact fun h' => (mem_compl_iff'.1 h) (hAS h')
  exact MB.lift hH hwb _ _ (empty_subset _) c1 c2 c3

/-- Maker holds `v`, both spares are free, and Maker plays an untouched winning arm. -/
lemma arm_two (hG : G.IsTree) {S : Finset V} {b s1 s2 y : V} (hb : G.Adj v b)
    (hs1 : G.Adj v s1) (hs2 : G.Adj v s2) (hs12 : s1 ≠ s2) (hs1b : s1 ≠ b) (hs2b : s2 ≠ b)
    (hbU : b ∈ U) (hvS : v ∈ S) (hs1S : s1 ∈ S) (hs2S : s2 ∈ S) (hAS : U ∩ side G v b ⊆ S)
    (hwb : MB (ArmH G U v b) ∅ (univ \ (U ∩ side G v b))) (hyb : y ∉ U ∩ side G v b)
    (hy1 : y ≠ s1) (hy2 : y ≠ s2) :
    MB (res (P4 G) S) (insert v ∅) (insert y (univ \ S)) := by
  have hH : ∀ t ∈ ArmH G U v b, ∀ s, (s = s1 ∨ s = s2) →
      ∃ t' ∈ res (P4 G) S, t' ⊆ insert s (t ∪ {v}) := by
    intro t ht s hs
    rcases hs with rfl | rfl
    exacts [arm_target hG hb hs1 hs1b hvS hs1S hbU hAS t ht,
      arm_target hG hb hs2 hs2b hvS hs2S hbU hAS t ht]
  have c1 : insert v (∅ : Finset V) ⊆ ∅ ∪ (univ \ (U ∩ side G v b)) := by
    intro x hx
    rw [empty_union, mem_compl_iff']
    rcases mem_insert.1 hx with h | h
    · rw [h]; exact v_not_arm hG hb
    · exact absurd h (notMem_empty x)
  have c2 : ({v} : Finset V) ⊆ insert v ∅ := singleton_subset_iff.2 (mem_insert_self v ∅)
  have c3 : insert y (univ \ S) ⊆ univ \ (U ∩ side G v b) := by
    intro x hx
    rw [mem_compl_iff']
    rcases mem_insert.1 hx with h | h
    · rw [h]; exact hyb
    · exact fun h' => (mem_compl_iff'.1 h) (hAS h')
  exact MB.spare hs12 hH hwb _ _ (empty_subset _) c1 c2 c3
    (mem_compl_iff'.2 (not_arm hG hb hs1 hs1b)) (mem_compl_iff'.2 (not_arm hG hb hs2 hs2b))
    (not_ins_empty hs1.ne.symm) (not_ins_empty hs2.ne.symm) (not_ins_compl hy1 hs1S)
    (not_ins_compl hy2 hs2S)

/-- **Two winning arms and two spares win.** -/
theorem two_arms (hG : G.IsTree) {S : Finset V} {b1 b2 s1 s2 : V} (h1 : G.Adj v b1)
    (h2 : G.Adj v b2) (hs1 : G.Adj v s1) (hs2 : G.Adj v s2) (hb12 : b1 ≠ b2) (hs12 : s1 ≠ s2)
    (h11 : s1 ≠ b1) (h12 : s1 ≠ b2) (h21 : s2 ≠ b1) (h22 : s2 ≠ b2) (hb1U : b1 ∈ U)
    (hb2U : b2 ∈ U) (hvS : v ∈ S) (hs1S : s1 ∈ S) (hs2S : s2 ∈ S)
    (hA1 : U ∩ side G v b1 ⊆ S) (hA2 : U ∩ side G v b2 ⊆ S)
    (hw1 : MB (ArmH G U v b1) ∅ (univ \ (U ∩ side G v b1)))
    (hw2 : MB (ArmH G U v b2) ∅ (univ \ (U ∩ side G v b2))) :
    MB (res (P4 G) S) ∅ (univ \ S) := by
  have fb : ∀ b, (b = b1 ∨ b = b2) → G.Adj v b ∧ b ∈ U ∧ s1 ≠ b ∧ s2 ≠ b ∧
      U ∩ side G v b ⊆ S ∧ MB (ArmH G U v b) ∅ (univ \ (U ∩ side G v b)) := by
    rintro b (rfl | rfl)
    exacts [⟨h1, hb1U, h11, h21, hA1, hw1⟩, ⟨h2, hb2U, h12, h22, hA2, hw2⟩]
  have pick : ∀ y, ∃ b, (b = b1 ∨ b = b2) ∧ y ∉ U ∩ side G v b := fun y => by
    by_cases hy : y ∈ U ∩ side G v b1
    · exact ⟨b2, .inr rfl, fun h => disjoint_left.1 (side_nbr_disj hG h1 h2 hb12)
        (mem_inter.1 hy).2 (mem_inter.1 h).2⟩
    · exact ⟨b1, .inl rfl, hy⟩
  have hb1S : b1 ∈ S := hA1 (mem_inter.2 ⟨hb1U, self_mem_side v b1⟩)
  refine .move v (notMem_empty v) (mem_compl_iff'.not.2 (not_not.2 hvS))
    ⟨s1, not_ins_empty hs1.ne.symm, mem_compl_iff'.not.2 (not_not.2 hs1S)⟩ (fun y _ _ => ?_)
  by_cases hy : y = s1 ∨ y = s2
  · -- Breaker took a spare: Maker takes the other one
    obtain ⟨sj, hsj, hsjy, hsjS, hsjv, hyb1, hyArm⟩ : ∃ sj, (sj = s1 ∨ sj = s2) ∧ sj ≠ y ∧
        sj ∈ S ∧ G.Adj v sj ∧ y ≠ b1 ∧ ∀ b, (b = b1 ∨ b = b2) → y ∉ U ∩ side G v b := by
      rcases hy with rfl | rfl
      · exact ⟨s2, .inr rfl, Ne.symm hs12, hs2S, hs2, h11, fun b hb =>
          not_arm hG (fb b hb).1 hs1 (fb b hb).2.2.1⟩
      · exact ⟨s1, .inl rfl, hs12, hs1S, hs1, h21, fun b hb =>
          not_arm hG (fb b hb).1 hs2 (fb b hb).2.2.2.1⟩
    have hsjb1 : sj ≠ b1 := by rcases hsj with rfl | rfl; exacts [h11, h21]
    refine .move sj (not_ins_empty hsjv.ne.symm) (not_ins_compl (Ne.symm hsjy) hsjS)
      ⟨b1, by simp [Ne.symm hsjb1, h1.ne.symm], not_ins_compl hyb1 hb1S⟩
      (fun y2 _ _ => ?_)
    obtain ⟨b, hb, hy2b⟩ := pick y2
    obtain ⟨hvb, hbU, hs1b, hs2b, hAS, hwb⟩ := fb b hb
    have hsjb : sj ≠ b := by rcases hsj with rfl | rfl; exacts [hs1b, hs2b]
    exact arm_one hG hvb hsjv hsjb hbU hvS hsjS hAS hwb (hyArm b hb) hy2b
  · push Not at hy
    obtain ⟨b, hb, hyb⟩ := pick y
    obtain ⟨hvb, hbU, hs1b, hs2b, hAS, hwb⟩ := fb b hb
    exact arm_two hG hvb hs1 hs2 hs12 hs1b hs2b hbU hvS hs1S hs2S hAS hwb hyb hy.1 hy.2

/-- **A winning hub game and two spares win.** -/
theorem hub_win (hG : G.IsTree) {S : Finset V} {b s1 s2 : V} (hb : G.Adj v b)
    (hs1 : G.Adj v s1) (hs2 : G.Adj v s2) (hs12 : s1 ≠ s2) (h1b : s1 ≠ b) (h2b : s2 ≠ b)
    (hbU : b ∈ U) (hs1S : s1 ∈ S) (hs2S : s2 ∈ S) (hX : insert v (U ∩ side G v b) ⊆ S)
    (hw : MB (Hub G U v b) ∅ (univ \ insert v (U ∩ side G v b))) :
    MB (res (P4 G) S) ∅ (univ \ S) := by
  have hout : ∀ s, G.Adj v s → s ≠ b → s ∈ univ \ insert v (U ∩ side G v b) := fun s hs hsb => by
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or]
    exact ⟨hs.ne.symm, not_arm hG hb hs hsb⟩
  refine MB.spare (K := ∅) hs12 (fun t ht s hs => ?_) hw _ _ subset_rfl (by simp) subset_rfl
    (sdiff_subset_sdiff subset_rfl hX) (hout s1 hs1 h1b) (hout s2 hs2 h2b) (notMem_empty _)
    (notMem_empty _) (by simpa using hs1S) (by simpa using hs2S)
  rcases hs with rfl | rfl
  exacts [hub_target hG hb hs1 h1b hs1S hbU hX t ht, hub_target hG hb hs2 h2b hs2S hbU hX t ht]

/-- **Independent defences.** If the hub game of `b1` and the arm games of all other neighbours
lose, the board loses. -/
theorem arm_defence (hG : G.IsTree) (hU : Conn G U) (hvU : v ∈ U) {b1 : V} (hb1U : b1 ∈ U)
    (hhub : ¬ MB (Hub G U v b1) ∅ (univ \ insert v (U ∩ side G v b1)))
    (harm : ∀ b ∈ U, G.Adj v b → b ≠ b1 → ¬ MB (ArmH G U v b) ∅ (univ \ (U ∩ side G v b))) :
    ¬ MB (res (P4 G) U) ∅ (univ \ U) := by
  classical
  let N := U.filter (G.Adj v)
  have hN : ∀ {b}, b ∈ N ↔ b ∈ U ∧ G.Adj v b := by simp [N]
  have hHg : ∀ b ∈ N, ∀ t ∈ RegH G U v b1 b, t ⊆ RegX G U v b1 b ∧ t.Nonempty := by
    intro b hb t ht
    by_cases hbb : b = b1
    · subst hbb
      rw [RegH_self] at ht; rw [RegX_self]; exact Hub_sub hb1U ht
    · rw [RegH_ne hbb] at ht; rw [RegX_ne hbb]; exact ArmH_sub (hN.1 hb).1 ht
  have hXU : ∀ b ∈ N, RegX G U v b1 b ⊆ U := by
    intro b _
    by_cases hbb : b = b1
    · subst hbb; rw [RegX_self]; exact insert_subset hvU inter_subset_left
    · rw [RegX_ne hbb]; exact inter_subset_left
  have hdis : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → Disjoint (RegX G U v b1 i) (RegX G U v b1 j) := by
    intro i hi j hj hij
    have hvi := (hN.1 hi).2
    have hvj := (hN.1 hj).2
    have base : Disjoint (U ∩ side G v i) (U ∩ side G v j) :=
      disj_inter (side_nbr_disj hG hvi hvj hij)
    by_cases hi1 : i = b1
    · subst hi1
      rw [RegX_self, RegX_ne (Ne.symm hij)]
      exact disjoint_insert_left.2 ⟨v_not_arm hG hvj, base⟩
    · by_cases hj1 : j = b1
      · subst hj1
        rw [RegX_self, RegX_ne hij]
        exact disjoint_insert_right.2 ⟨v_not_arm hG hvi, base⟩
      · rw [RegX_ne hi1, RegX_ne hj1]; exact base
  let H' := N.biUnion (RegH G U v b1)
  have hres : ∀ i ∈ N, res H' (RegX G U v b1 i) ⊆ RegH G U v b1 i := by
    intro i hi t ht
    obtain ⟨htH, htX⟩ := mem_res.1 ht
    obtain ⟨j, hj, htj⟩ := mem_biUnion.1 htH
    by_cases hij : i = j
    · exact hij ▸ htj
    · obtain ⟨htXj, w, hw⟩ := hHg j hj t htj
      exact absurd (htXj hw) (disjoint_left.1 (hdis i hi j hj hij) (htX hw))
  have hd : DefHyp H' N (RegX G U v b1) (fun _ => ∅) ∅ id ∅ :=
    { hm := by simp
      hEQ := by simp
      hEX := by simp
      hXQ := by simp
      hov := fun i hi j hj hij => by
        rw [disjoint_iff_inter_eq_empty.1 (hdis i hi j hj hij)]
      ht := fun t ht => .inr (by
        obtain ⟨j, hj, htj⟩ := mem_biUnion.1 ht
        exact ⟨j, hj, (hHg j hj t htj).1⟩) }
  have hinv : DefInv H' N (RegX G U v b1) (fun _ => ∅) ∅ id ∅ ∅ (univ \ U) := by
    refine ⟨subset_rfl, disjoint_empty_left _, by simp, fun i hi => ?_⟩
    intro hm
    have e1 : (∅ : Finset V) ∪ (∅ ∩ RegX G U v b1 i) = ∅ := by simp
    have e2 : ((univ \ U) \ ∅) ∪ (univ \ RegX G U v b1 i) = univ \ RegX G U v b1 i := by
      ext w
      simp only [mem_union, mem_sdiff, mem_univ, true_and, notMem_empty, not_false_eq_true,
        and_true]
      exact ⟨fun h => h.elim (fun h' h'' => h' (hXU i hi h'')) id, .inr⟩
    rw [e1, e2] at hm
    have hm' := hm.mono_H (hres i hi)
    by_cases hi1 : i = b1
    · subst hi1; rw [RegH_self, RegX_self] at hm'; exact hhub hm'
    · rw [RegH_ne hi1, RegX_ne hi1] at hm'
      exact harm i (hN.1 hi).1 (hN.1 hi).2 hi1 hm'
  intro hW
  refine defence hd hinv (MB.lift (K := ∅) (fun t ht => ?_) hW ∅ (univ \ U) subset_rfl
    (by simp) (by simp) subset_rfl)
  obtain ⟨hP, htU⟩ := mem_res.1 ht
  suffices h : ∃ t' ∈ H', t' ⊆ t by
    obtain ⟨t', h1, h2⟩ := h
    exact ⟨t', h1, h2.trans subset_union_left⟩
  by_cases hvt : v ∈ t
  · obtain ⟨b, hbt, c, hct, hvb, hbc, hcv⟩ := P4_thru hP hvt
    have hbN : b ∈ N := hN.2 ⟨htU hbt, hvb⟩
    have hck : c ∈ kids G U v b := mem_kids.2 ⟨htU hct, kid_side hvb hbc hcv, hbc⟩
    by_cases hb1 : b = b1
    · subst hb1
      refine ⟨{v, b, c}, mem_biUnion.2 ⟨b, hbN, ?_⟩,
        insert_subset hvt (insert_subset hbt (singleton_subset_iff.2 hct))⟩
      rw [RegH_self]; exact mem_union_right _ (mem_image.2 ⟨c, hck, rfl⟩)
    · refine ⟨{b, c}, mem_biUnion.2 ⟨b, hbN, ?_⟩, insert_subset hbt (singleton_subset_iff.2 hct)⟩
      rw [RegH_ne hb1]; exact mem_union_right _ (mem_image.2 ⟨c, hck, rfl⟩)
  · obtain ⟨w, hw⟩ : t.Nonempty := card_pos.1 (by rw [P4_card hP]; norm_num)
    obtain ⟨c, hvc, _, hts⟩ := P4_in_side hG hP hvt hw
    have hcN : c ∈ N := hN.2 ⟨hU.toward_mem hG hvU (htU hw) hvc (hts hw), hvc⟩
    have htA : t ⊆ U ∩ side G v c := subset_inter htU hts
    refine ⟨t, mem_biUnion.2 ⟨c, hcN, ?_⟩, subset_rfl⟩
    by_cases hc1 : c = b1
    · subst hc1; rw [RegH_self]
      exact mem_union_left _ (mem_res.2 ⟨hP, htA.trans (subset_insert _ _)⟩)
    · rw [RegH_ne hc1]; exact mem_union_left _ (mem_res.2 ⟨hP, htA⟩)

/-- **Degree lemma.** In a minimal Maker-Breaker winning subtree every vertex has at most four
neighbours. -/
theorem MinW.deg_le [DecidableRel G.Adj] (hG : G.IsTree) {U : Finset V} (h : MinW G U) {v : V} (hvU : v ∈ U) :
    (U.filter (G.Adj v)).card ≤ 4 := by
  classical
  by_contra hcon
  push Not at hcon
  set N := U.filter (G.Adj v) with hNdef
  have hN : ∀ {b}, b ∈ N ↔ b ∈ U ∧ G.Adj v b := by simp [hNdef]
  -- dropping the arm of a neighbour `e` leaves a proper subtree, which must lose
  have cut : ∀ e ∈ N, ¬ MakerWins G (U ∩ side G e v) := by
    intro e he hw
    have hev : G.Adj e v := (hN.1 he).2.symm
    refine h.2.2 _ inter_subset_left (fun hEq => ?_) (h.1.inter (conn_side hG hev)) hw
    have : e ∈ U ∩ side G e v := by rw [hEq]; exact (hN.1 he).1
    exact not_mem_side hG.isAcyclic hev (mem_inter.1 this).2
  have inS : ∀ e ∈ N, ∀ w ∈ N, w ≠ e → U ∩ side G v w ⊆ U ∩ side G e v := by
    intro e he w hw hwe x hx
    refine mem_inter.2 ⟨(mem_inter.1 hx).1, (side_iff_not hG (hN.1 he).2.symm x).2 fun h' => ?_⟩
    exact disjoint_left.1 (side_nbr_disj hG (hN.1 hw).2 (hN.1 he).2 hwe) (mem_inter.1 hx).2 h'
  have vS : ∀ e ∈ N, v ∈ U ∩ side G e v := fun e _ => mem_inter.2 ⟨hvU, self_mem_side e v⟩
  have nS : ∀ e ∈ N, ∀ w ∈ N, w ≠ e → w ∈ U ∩ side G e v := fun e he w hw hwe =>
    inS e he w hw hwe (mem_inter.2 ⟨(hN.1 hw).1, self_mem_side v w⟩)
  -- five neighbours: a fresh one avoiding any four
  have pick4 : ∀ a b c d : V, ∃ w ∈ N, w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d := by
    intro a b c d
    by_contra hc
    push Not at hc
    have hsub : N ⊆ {a, b, c, d} := fun w hw => by
      by_cases h1 : w = a
      · simp [h1]
      by_cases h2 : w = b
      · simp [h2]
      by_cases h3 : w = c
      · simp [h3]
      simp [hc w hw h1 h2 h3]
    have := card_le_card hsub
    have h4 : ({a, b, c, d} : Finset V).card ≤ 4 := by
      have := card_insert_le a ({b, c, d} : Finset V)
      have := card_insert_le b ({c, d} : Finset V)
      have := card_insert_le c ({d} : Finset V)
      simp only [card_singleton] at *
      omega
    omega
  by_cases two : ∃ b1 ∈ N, ∃ b2 ∈ N, b1 ≠ b2 ∧
      MB (ArmH G U v b1) ∅ (univ \ (U ∩ side G v b1)) ∧
      MB (ArmH G U v b2) ∅ (univ \ (U ∩ side G v b2))
  · obtain ⟨b1, hb1, b2, hb2, hne, hw1, hw2⟩ := two
    obtain ⟨s1, hs1, h11, h12, -, -⟩ := pick4 b1 b2 b1 b1
    obtain ⟨s2, hs2, h21, h22, h2s, -⟩ := pick4 b1 b2 s1 s1
    obtain ⟨e, he, he1, he2, hes1, hes2⟩ := pick4 b1 b2 s1 s2
    exact cut e he (two_arms hG (hN.1 hb1).2 (hN.1 hb2).2 (hN.1 hs1).2 (hN.1 hs2).2 hne
      (Ne.symm h2s) h11 h12 h21 h22 (hN.1 hb1).1 (hN.1 hb2).1 (vS e he)
      (nS e he s1 hs1 (Ne.symm hes1)) (nS e he s2 hs2 (Ne.symm hes2))
      (inS e he b1 hb1 (Ne.symm he1)) (inS e he b2 hb2 (Ne.symm he2)) hw1 hw2)
  obtain ⟨b1, hb1, hone⟩ : ∃ b1 ∈ N, ∀ b ∈ N, b ≠ b1 →
      ¬ MB (ArmH G U v b) ∅ (univ \ (U ∩ side G v b)) := by
    by_cases ha : ∃ b1 ∈ N, MB (ArmH G U v b1) ∅ (univ \ (U ∩ side G v b1))
    · obtain ⟨b1, hb1, hw1⟩ := ha
      exact ⟨b1, hb1, fun b hb hbb hw => two ⟨b1, hb1, b, hb, Ne.symm hbb, hw1, hw⟩⟩
    · push Not at ha
      obtain ⟨b1, hb1, -⟩ := pick4 v v v v
      exact ⟨b1, hb1, fun b hb _ => ha b hb⟩
  by_cases hhub : MB (Hub G U v b1) ∅ (univ \ insert v (U ∩ side G v b1))
  · obtain ⟨s1, hs1, h11, -⟩ := pick4 b1 b1 b1 b1
    obtain ⟨s2, hs2, h21, h2s, -⟩ := pick4 b1 s1 s1 s1
    obtain ⟨e, he, he1, hes1, hes2, -⟩ := pick4 b1 s1 s2 s2
    exact cut e he (hub_win hG (hN.1 hb1).2 (hN.1 hs1).2 (hN.1 hs2).2 (Ne.symm h2s) h11 h21
      (hN.1 hb1).1 (nS e he s1 hs1 (Ne.symm hes1)) (nS e he s2 hs2 (Ne.symm hes2))
      (insert_subset (vS e he) (inS e he b1 hb1 (Ne.symm he1))) hhub)
  · exact arm_defence hG h.1 hvU (hN.1 hb1).1 hhub
      (fun b hbU hvb hbb => hone b (hN.2 ⟨hbU, hvb⟩) hbb) h.2.1

end ConnectFourTrees

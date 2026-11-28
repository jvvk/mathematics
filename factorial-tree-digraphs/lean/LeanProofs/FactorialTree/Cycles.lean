import LeanProofs.FactorialTree.Digraphs

/-!
# Removing the new vertex: paths and cycles

`nCycles f` is the number of cycles of `f`: the number of distinct orbits of the vertices that lie on a cycle.

`del G` removes the new vertex `none` from `G`, joining its predecessor to its successor. This changes no path and no
cycle unless `none` is a component on its own: a lone vertex was one path (`nStarts_del`), a loop was one cycle
(`nCycles_del`). Both cases of the note's split insert `none` into `H`, so `del (insS x H) = H` and `del (insJ p) = H`,
and the weight of the result is read off from which kind of component `none` is.
-/

set_option linter.unusedSectionVars false

namespace FactorialTree

open Finset

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-! ## Reachability, cycles and orbits -/

/-- One step along the arcs; `none` means the walk has run off the end of a path. -/
def step (f : PInj α) (o : Option α) : Option α := o.bind f.1

/-- `w` is reached from `v` along the arcs, in zero or more steps. -/
def Reach (f : PInj α) (v w : α) : Prop := ∃ k, (step f)^[k] (some v) = some w

/-- `v` lies on a cycle: its successor leads back to it. -/
def Cyc (f : PInj α) (v : α) : Prop := ∃ u, f.1 v = some u ∧ Reach f u v

noncomputable instance (f : PInj α) (v : α) : DecidablePred (Reach f v) := Classical.decPred _
noncomputable instance (f : PInj α) : DecidablePred (Cyc f) := Classical.decPred _

/-- The vertices reached from `v`; when `v` is on a cycle, that cycle. -/
noncomputable def orb (f : PInj α) (v : α) : Finset α := univ.filter (Reach f v)

/-- The number of cycles: the number of distinct orbits of the vertices on cycles. -/
noncomputable def nCycles (f : PInj α) : ℕ := ((univ.filter (Cyc f)).image (orb f)).card

lemma step_some (f : PInj α) (v : α) : step f (some v) = f.1 v := rfl

lemma iterate_step_none (f : PInj α) : ∀ k, (step f)^[k] none = none
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply]; exact iterate_step_none f k

lemma reach_refl (f : PInj α) (v : α) : Reach f v v := ⟨0, rfl⟩

lemma reach_trans {f : PInj α} {u v w : α} (h1 : Reach f u v) (h2 : Reach f v w) : Reach f u w := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨l + k, by rw [Function.iterate_add_apply, hk, hl]⟩

lemma reach_cons {f : PInj α} {v u w : α} (h : f.1 v = some u) (h2 : Reach f u w) : Reach f v w := by
  obtain ⟨k, hk⟩ := h2
  exact ⟨k + 1, by rw [Function.iterate_succ_apply, step_some, h, hk]⟩

lemma reach_one {f : PInj α} {v u : α} (h : f.1 v = some u) : Reach f v u := reach_cons h (reach_refl f u)

lemma reach_uncons {f : PInj α} {v w : α} (h : Reach f v w) (hvw : v ≠ w) :
    ∃ u, f.1 v = some u ∧ Reach f u w := by
  obtain ⟨k, hk⟩ := h
  rcases k with _ | k
  · exact absurd (by simpa using hk) hvw
  · rw [Function.iterate_succ_apply, step_some] at hk
    rcases hv : f.1 v with _ | u
    · rw [hv, iterate_step_none] at hk; simp at hk
    · rw [hv] at hk; exact ⟨u, rfl, k, hk⟩

lemma mem_orb {f : PInj α} {v w : α} : w ∈ orb f v ↔ Reach f v w := by simp [orb]

lemma mem_orb_self (f : PInj α) (v : α) : v ∈ orb f v := mem_orb.2 (reach_refl f v)

lemma cyc_iff {f : PInj α} {v : α} : Cyc f v ↔ ∃ p, (step f)^[p + 1] (some v) = some v := by
  constructor
  · rintro ⟨u, hu, k, hk⟩
    exact ⟨k, by rw [Function.iterate_succ_apply, step_some, hu, hk]⟩
  · rintro ⟨p, hp⟩
    rw [Function.iterate_succ_apply, step_some] at hp
    rcases hv : f.1 v with _ | u
    · rw [hv, iterate_step_none] at hp; simp at hp
    · rw [hv] at hp; exact ⟨u, hv, p, hp⟩

/-- On a cycle every vertex reached leads back. -/
lemma reach_back {f : PInj α} {v w : α} (hv : Cyc f v) (h : Reach f v w) : Reach f w v := by
  obtain ⟨p, hp⟩ := cyc_iff.1 hv
  obtain ⟨k, hk⟩ := h
  have hper : Function.IsPeriodicPt (step f) (p + 1) (some v) := hp
  refine ⟨k * p, ?_⟩
  rw [← hk, ← Function.iterate_add_apply, show k * p + k = (p + 1) * k by ring]
  exact (hper.mul_const k).eq

lemma cyc_of_reach {f : PInj α} {v w : α} (hv : Cyc f v) (h : Reach f v w) : Cyc f w := by
  by_cases hwv : w = v
  · rw [hwv]; exact hv
  · obtain ⟨u, hu, hr⟩ := reach_uncons (reach_back hv h) hwv
    exact ⟨u, hu, reach_trans hr h⟩

lemma orb_eq {f : PInj α} {v w : α} (hv : Cyc f v) (h : Reach f v w) : orb f w = orb f v := by
  ext x
  rw [mem_orb, mem_orb]
  exact ⟨fun hx => reach_trans h hx, fun hx => reach_trans (reach_back hv h) hx⟩

/-! ## Relabelling does not change the cycles -/

lemma step_map (e : α ≃ β) (f : PInj α) (o : Option α) : step (f.map e) (o.map e) = (step f o).map e := by
  rcases o with _ | a
  · rfl
  · simp [step, PInj.map]

lemma iterate_step_map (e : α ≃ β) (f : PInj α) (k : ℕ) (o : Option α) :
    (step (f.map e))^[k] (o.map e) = ((step f)^[k] o).map e := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_map, ih]

lemma reach_map (e : α ≃ β) (f : PInj α) (v w : α) : Reach (f.map e) (e v) (e w) ↔ Reach f v w := by
  unfold Reach
  refine exists_congr fun k => ?_
  have h : (step (f.map e))^[k] (some (e v)) = ((step f)^[k] (some v)).map e := iterate_step_map e f k (some v)
  rw [h]
  constructor
  · intro h'
    obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.1 h'
    rw [hx, e.injective hxe]
  · intro h'; rw [h']; rfl

lemma cyc_map (e : α ≃ β) (f : PInj α) (v : α) : Cyc (f.map e) (e v) ↔ Cyc f v := by
  constructor
  · rintro ⟨u, hu, hr⟩
    rw [PInj.map_apply] at hu
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hu
    exact ⟨x, hx, (reach_map e f x v).1 hr⟩
  · rintro ⟨u, hu, hr⟩
    exact ⟨e u, by rw [PInj.map_apply, hu]; rfl, (reach_map e f u v).2 hr⟩

lemma orb_map (e : α ≃ β) (f : PInj α) (v : α) : orb (f.map e) (e v) = (orb f v).map e.toEmbedding := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [mem_orb, Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_orb, reach_map]

lemma nCycles_map (e : α ≃ β) (f : PInj α) : nCycles (f.map e) = nCycles f := by
  unfold nCycles
  have hs : univ.filter (Cyc (f.map e)) = (univ.filter (Cyc f)).image e := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [mem_filter, mem_univ, true_and, mem_image, cyc_map]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨x', h, hx'⟩ => e.injective hx' ▸ h⟩
  have hi : ((univ.filter (Cyc f)).image e).image (orb (f.map e)) =
      ((univ.filter (Cyc f)).image (orb f)).image (fun s => s.map e.toEmbedding) := by
    rw [Finset.image_image, Finset.image_image]
    congr 1
    funext v
    simp [Function.comp, orb_map]
  rw [hs, hi, card_image_of_injective _ (Finset.map_injective _)]

/-! ## Removing the new vertex -/

/-- The successor of `a` once `none` is removed: if `a` pointed to `none`, it now points to `none`'s successor. -/
def delFun (G : PInj (Option α)) (a : α) : Option α :=
  (G.1 (some a)).bind fun x => x.elim (G.1 none).join some

lemma delFun_eq_some {G : PInj (Option α)} {a c : α} :
    delFun G a = some c ↔
      G.1 (some a) = some (some c) ∨ (G.1 (some a) = some none ∧ G.1 none = some (some c)) := by
  unfold delFun
  rcases G.1 (some a) with _ | _ | x
  · simp
  · simp [Option.join_eq_some_iff]
  · simp

/-- `G` with the vertex `none` removed and its predecessor joined to its successor. -/
def del (G : PInj (Option α)) : PInj α :=
  ⟨delFun G, by
    intro a b c ha hb
    rw [delFun_eq_some] at ha hb
    rcases ha with ha | ⟨ha, ha'⟩ <;> rcases hb with hb | ⟨hb, hb'⟩
    · exact Option.some_injective _ (G.2 _ _ _ ha hb)
    · exact absurd (G.2 _ _ _ ha hb') (by simp)
    · exact absurd (G.2 _ _ _ ha' hb) (by simp)
    · exact Option.some_injective _ (G.2 _ _ _ ha hb)⟩

lemma del_apply (G : PInj (Option α)) (a : α) : (del G).1 a = delFun G a := rfl

/-- A walk in `G` between old vertices gives a walk in `del G`. -/
lemma reach_del_of {G : PInj (Option α)} :
    ∀ k (a w : α), (step G)^[k] (some (some a)) = some (some w) → Reach (del G) a w := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a w h
    rcases k with _ | k
    · simp at h; subst h; exact reach_refl _ _
    · rw [Function.iterate_succ_apply, step_some] at h
      rcases hA : G.1 (some a) with _ | _ | c
      · rw [hA, iterate_step_none] at h; simp at h
      · rw [hA] at h
        rcases k with _ | k
        · simp at h
        · rw [Function.iterate_succ_apply, step_some] at h
          rcases hN : G.1 none with _ | _ | c
          · rw [hN, iterate_step_none] at h; simp at h
          · exact absurd (G.2 _ _ _ hA hN) (by simp)
          · rw [hN] at h
            refine reach_cons (u := c) ?_ (ih k (by omega) c w h)
            rw [del_apply, delFun_eq_some]; exact Or.inr ⟨hA, hN⟩
      · rw [hA] at h
        refine reach_cons (u := c) ?_ (ih k (by omega) c w h)
        rw [del_apply, delFun_eq_some]; exact Or.inl hA

/-- A walk in `del G` gives a walk in `G`. -/
lemma reach_of_del {G : PInj (Option α)} :
    ∀ k (a w : α), (step (del G))^[k] (some a) = some w → Reach G (some a) (some w) := by
  intro k
  induction k with
  | zero => intro a w h; simp at h; subst h; exact reach_refl _ _
  | succ k ih =>
    intro a w h
    rw [Function.iterate_succ_apply, step_some] at h
    rcases hD : (del G).1 a with _ | c
    · rw [hD, iterate_step_none] at h; simp at h
    · rw [hD] at h
      have hr := ih c w h
      rw [del_apply, delFun_eq_some] at hD
      rcases hD with hA | ⟨hA, hN⟩
      · exact reach_cons hA hr
      · exact reach_cons hA (reach_cons hN hr)

lemma reach_del {G : PInj (Option α)} {a w : α} : Reach (del G) a w ↔ Reach G (some a) (some w) :=
  ⟨fun ⟨k, h⟩ => reach_of_del k a w h, fun ⟨k, h⟩ => reach_del_of k a w h⟩

lemma cyc_del {G : PInj (Option α)} {a : α} : Cyc (del G) a ↔ Cyc G (some a) := by
  constructor
  · rintro ⟨u, hu, hr⟩
    rw [reach_del] at hr
    rw [del_apply, delFun_eq_some] at hu
    rcases hu with hA | ⟨hA, hN⟩
    · exact ⟨some u, hA, hr⟩
    · exact ⟨none, hA, reach_cons hN hr⟩
  · rintro ⟨x, hx, hr⟩
    rcases x with _ | c
    · obtain ⟨y, hy, hr'⟩ := reach_uncons hr (by simp)
      rcases y with _ | c
      · exact absurd (G.2 _ _ _ hx hy) (by simp)
      · exact ⟨c, by rw [del_apply, delFun_eq_some]; exact Or.inr ⟨hx, hy⟩, reach_del.2 hr'⟩
    · exact ⟨c, by rw [del_apply, delFun_eq_some]; exact Or.inl hx, reach_del.2 hr⟩

/-- The starts of `del G`: the old starts, and the successor of `none` when `none` was a start. -/
lemma isStart_del {G : PInj (Option α)} {a : α} :
    IsStart (del G) a ↔ IsStart G (some a) ∨ (G.1 none = some (some a) ∧ IsStart G none) := by
  constructor
  · intro h
    by_cases hN : G.1 none = some (some a)
    · refine Or.inr ⟨hN, fun u hu => ?_⟩
      rcases u with _ | b
      · rw [hN] at hu; simp at hu
      · exact h b (by rw [del_apply, delFun_eq_some]; exact Or.inr ⟨hu, hN⟩)
    · refine Or.inl fun u hu => ?_
      rcases u with _ | b
      · exact hN hu
      · exact h b (by rw [del_apply, delFun_eq_some]; exact Or.inl hu)
  · rintro (h | ⟨hN, h⟩) b hb <;> rw [del_apply, delFun_eq_some] at hb
    · rcases hb with hb | ⟨-, hb⟩
      · exact h _ hb
      · exact h _ hb
    · rcases hb with hb | ⟨hb, -⟩
      · exact absurd (G.2 _ _ _ hb hN) (by simp)
      · exact h _ hb

/-- **Removing the new vertex changes no path, except that a lone vertex `none` was one path.** -/
lemma nStarts_del (G : PInj (Option α)) :
    nStarts G = nStarts (del G) + if G.1 none = none ∧ IsStart G none then 1 else 0 := by
  have hdis : ∀ a, (if IsStart (del G) a then 1 else 0) =
      (if IsStart G (some a) then 1 else 0) + if G.1 none = some (some a) ∧ IsStart G none then 1 else 0 := by
    intro a
    by_cases h1 : IsStart G (some a)
    · have h2 : ¬ (G.1 none = some (some a) ∧ IsStart G none) := fun h => h1 none h.1
      simp [isStart_del, h1, h2]
    · simp [isStart_del, h1]
  have hsum : (∑ a : α, if G.1 none = some (some a) ∧ IsStart G none then 1 else 0) =
      if G.1 none ≠ none ∧ IsStart G none then 1 else 0 := by
    by_cases hs : IsStart G none
    · rcases hN : G.1 none with _ | _ | c
      · simp
      · exact absurd hN (hs none)
      · simp [hs]
    · simp [hs]
  rw [nStarts_eq_sum, nStarts_eq_sum, Fintype.sum_option]
  simp only [hdis, Finset.sum_add_distrib, hsum]
  by_cases hs : IsStart G none <;> by_cases hn : G.1 none = none <;> simp [hs, hn] <;> omega

/-- **Removing the new vertex changes no cycle, except that a loop at `none` was one cycle.** -/
lemma nCycles_del (G : PInj (Option α)) :
    nCycles G = nCycles (del G) + if G.1 none = some none then 1 else 0 := by
  set S := (univ.filter (Cyc (del G))).image (fun a => orb G (some a)) with hS
  -- The orbits of the old vertices on cycles of `G` are as many as the cycles of `del G`.
  have hcard : S.card = nCycles (del G) := by
    unfold nCycles
    let Φ : Finset (Option α) → Finset α := fun O => univ.filter (fun x => some x ∈ O)
    have hΦ : ∀ a, Φ (orb G (some a)) = orb (del G) a := by
      intro a; ext x; simp [Φ, mem_orb, reach_del]
    have h : (univ.filter (Cyc (del G))).image (orb (del G)) = S.image Φ := by
      rw [hS, Finset.image_image]; congr 1; funext a; simp [Function.comp, hΦ]
    rw [h]
    refine (card_image_of_injOn ?_).symm
    rintro _ hO₁ _ hO₂ hΦO
    simp only [hS, coe_image, Set.mem_image, mem_coe, mem_filter, mem_univ, true_and] at hO₁ hO₂
    obtain ⟨a, -, rfl⟩ := hO₁
    obtain ⟨b, hb, rfl⟩ := hO₂
    have ha : a ∈ Φ (orb G (some b)) := by rw [← hΦO, hΦ]; exact mem_orb_self _ _
    rw [hΦ, mem_orb, reach_del] at ha
    exact orb_eq (cyc_del.1 hb) ha
  -- The cycles of `G` are those orbits, together with the loop at `none` if there is one.
  have hmem : ∀ O, O ∈ (univ.filter (Cyc G)).image (orb G) ↔
      O ∈ S ∨ (G.1 none = some none ∧ O = orb G none) := by
    intro O
    simp only [hS, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases v with _ | a
      · rcases id hv with ⟨x, hx, -⟩
        rcases x with _ | c
        · exact Or.inr ⟨hx, rfl⟩
        · exact Or.inl ⟨c, cyc_del.2 (cyc_of_reach hv (reach_one hx)), orb_eq hv (reach_one hx)⟩
      · exact Or.inl ⟨a, cyc_del.2 hv, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨hN, rfl⟩)
      · exact ⟨some a, cyc_del.1 ha, rfl⟩
      · exact ⟨none, ⟨none, hN, reach_refl _ _⟩, rfl⟩
  -- The loop is a new cycle: no old vertex is reached from it.
  have hnot : G.1 none = some none → orb G none ∉ S := by
    intro hN hO
    simp only [hS, mem_image, mem_filter, mem_univ, true_and] at hO
    obtain ⟨a, -, ha⟩ := hO
    have hr : some a ∈ orb G none := ha ▸ mem_orb_self _ _
    rw [mem_orb] at hr
    obtain ⟨k, hk⟩ := hr
    have hfix : ∀ k, (step G)^[k] (some none) = some none := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply, step_some, hN, ih]
    rw [hfix] at hk
    simp at hk
  split_ifs with hN
  · have h : (univ.filter (Cyc G)).image (orb G) = insert (orb G none) S := by
      ext O; rw [hmem, mem_insert]; tauto
    rw [nCycles, h, card_insert_of_notMem (hnot hN), hcard]
  · have h : (univ.filter (Cyc G)).image (orb G) = S := by
      ext O; rw [hmem]; simp [hN]
    rw [nCycles, h, hcard, add_zero]

/-! ## The two cases of the split -/

lemma del_insS (x : Option α) (H : PInj α) : del (insS x H) = H := by
  apply Subtype.ext
  funext a
  show delFun (insS x H) a = H.1 a
  by_cases hx : x = some a
  · subst hx
    simp [delFun, insS, insSFun]
  · rcases hH : H.1 a with _ | c <;> simp [delFun, insS, insSFun, hx, hH]

lemma del_insJ (p : JData α) : del (insJ p) = p.1.2 := by
  apply Subtype.ext
  funext a
  show delFun (insJ p) a = p.1.2.1 a
  rcases hH : p.1.2.1 a with _ | c <;> simp [delFun, insJ, insJFun, hH]

lemma nStarts_insS (x : Option α) (H : PInj α) : nStarts (insS x H) = nStarts H := by
  rw [nStarts_del, del_insS]; simp [insS_notStart]

lemma nCycles_insS (x : Option α) (H : PInj α) :
    nCycles (insS x H) = nCycles H + if x = none then 1 else 0 := by
  rw [nCycles_del, del_insS]
  rcases x with _ | a
  · simp [show (insS none H).1 none = some none from rfl]
  · have h : (insS (some a) H).1 none ≠ some none := by
      show (H.1 a).map some ≠ some none; cases H.1 a <;> simp
    simp [h]

lemma nStarts_insJ (p : JData α) : nStarts (insJ p) = nStarts p.1.2 + if p.1.1 = none then 1 else 0 := by
  rw [nStarts_del, del_insJ]
  have hN : (insJ p).1 none = p.1.1.map some := rfl
  rw [hN]
  rcases p.1.1 with _ | b <;> simp [insJ_isStart]

lemma nCycles_insJ (p : JData α) : nCycles (insJ p) = nCycles p.1.2 := by
  rw [nCycles_del, del_insJ]
  have hN : (insJ p).1 none = p.1.1.map some := rfl
  rw [hN]
  rcases p.1.1 with _ | b <;> simp

end FactorialTree

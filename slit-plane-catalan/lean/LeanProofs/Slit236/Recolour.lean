import LeanProofs.Slit236.Count

/-!
# Stanley's Problems 236–237: the recolouring involution of Proposition 8

Atoms carry a colour (`Bool × A`). On sets of labelled cycles (`Str`) whose canonical readings do not depend on the
colours (`hCan`), act by: **among the odd cycles, take the one containing the least label and switch its colour**
(an adaptation of Spivey's involution, with the parity of a cycle in place of its length). This maps sets of cycles
to sets of cycles (`recol_mem`), is an involution (`recol_recol`), and reverses the sign when an odd cycle changes
sign under recolouring (`swt_recol`). Hence **`recolour_sum`**: the signed sum over all sets of cycles equals the sum
over the fixed points, the sets with no odd cycle. `flip_weight`: for the weight of Proposition 8 (sign `+1` in the
first colour, `(-1)^size` in the second), a monochromatic cycle of odd size changes sign under recolouring.
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Switch the colour of every atom of a reading. -/
def flip (c : List ((Bool × A) × ℕ)) : List ((Bool × A) × ℕ) := c.map fun x => ((!x.1.1, x.1.2), x.2)

lemma flip_flip (c : List ((Bool × A) × ℕ)) : flip (flip c) = c := by
  simp only [flip, List.map_map]; conv_rhs => rw [← List.map_id c]
  congr 1; funext x; simp

lemma lset_flip (c : List ((Bool × A) × ℕ)) : lset (flip c) = lset c := by
  simp only [lset, flip, List.map_map]; rfl

lemma flip_ne {c : List ((Bool × A) × ℕ)} (h : c ≠ []) : flip c ≠ c := by
  intro e
  obtain ⟨x, c', rfl⟩ := List.exists_cons_of_ne_nil h
  simp only [flip, List.map_cons, List.cons.injEq] at e
  have := congrArg (fun y => y.1.1) e.1
  cases hx : x.1.1 <;> simp [hx] at this

lemma lset_nonempty {c : List ((Bool × A) × ℕ)} (h : c ≠ []) : (lset c).Nonempty := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c h
  exact ⟨x.2, by simp only [lset, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩⟩

/-- The root of a reading: its least label. -/
noncomputable def rootL (c : List ((Bool × A) × ℕ)) : ℕ := if h : (lset c).Nonempty then (lset c).min' h else 0

lemma rootL_flip (c : List ((Bool × A) × ℕ)) : rootL (flip c) = rootL c := by
  unfold rootL; simp only [lset_flip]

lemma rootL_mem {c : List ((Bool × A) × ℕ)} (h : c ≠ []) : rootL c ∈ lset c := by
  unfold rootL; rw [dif_pos (lset_nonempty h)]; exact Finset.min'_mem _ _

variable {R : Type*} [CommRing R] (w : List (Bool × A) → R) {Can : List ((Bool × A) × ℕ) → Prop} [DecidablePred Can]
  {odd : List ((Bool × A) × ℕ) → Prop} [DecidablePred odd]

/-- Recolour `c` and nothing else. -/
def swap1 (c d : List ((Bool × A) × ℕ)) : List ((Bool × A) × ℕ) := if d = c then flip c else d

lemma lset_swap1 (c d : List ((Bool × A) × ℕ)) : lset (swap1 c d) = lset d := by
  unfold swap1; split_ifs with h
  · rw [h, lset_flip]
  · rfl

lemma rootL_swap1 (c d : List ((Bool × A) × ℕ)) : rootL (swap1 c d) = rootL d := by
  unfold rootL; simp only [lset_swap1]

/-- Distinct cycles of a set of cycles have different roots. -/
lemma root_inj {S : Finset ℕ} {X : Finset (List ((Bool × A) × ℕ))} (hX : X ∈ Str Can S)
    {c d : List ((Bool × A) × ℕ)} (hc : c ∈ X) (hd : d ∈ X) (h : rootL c = rootL d) : c = d := by
  rw [mem_Str] at hX
  by_contra hne
  have hdis := hX.2.1 c hc d hd hne
  have h1 := rootL_mem (hX.1 c hc).2.1
  have h2 := rootL_mem (hX.1 d hd).2.1
  rw [h] at h1
  exact Finset.disjoint_left.1 hdis h1 h2

lemma swap1_injOn {S : Finset ℕ} {X : Finset (List ((Bool × A) × ℕ))} (hX : X ∈ Str Can S)
    {c : List ((Bool × A) × ℕ)} (hc : c ∈ X) : Set.InjOn (swap1 c) X := by
  intro d hd e he h
  have hr : rootL d = rootL e := by
    have := congrArg rootL h; rwa [rootL_swap1, rootL_swap1] at this
  exact root_inj hX hd he hr

variable (hCan : ∀ c, Can (flip c) ↔ Can c) (hodd : ∀ c, odd (flip c) ↔ odd c)

include hCan in
lemma image_swap1_mem {S : Finset ℕ} {X : Finset (List ((Bool × A) × ℕ))} (hX : X ∈ Str Can S)
    {c : List ((Bool × A) × ℕ)} (hc : c ∈ X) : X.image (swap1 c) ∈ Str Can S := by
  classical
  have hinj := swap1_injOn hX hc
  have hX' := hX
  rw [mem_Str] at hX ⊢
  obtain ⟨h1, h2, h3⟩ := hX
  refine ⟨fun d hd => ?_, fun d hd e he hde => ?_, ?_⟩
  · obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨a1, a2, a3⟩ := h1 d' hd'
    unfold swap1; split_ifs with h
    · subst h
      refine ⟨(hCan d').2 a1, fun hf => a2 ?_, ?_⟩
      · have := congrArg List.length hf; simp only [flip, List.length_map, List.length_nil] at this
        exact List.length_eq_zero_iff.1 this
      · simp only [flip, List.map_map]; exact a3
    · exact ⟨a1, a2, a3⟩
  · obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    rw [lset_swap1, lset_swap1]
    exact h2 d' hd' e' he' fun h => hde (by rw [h])
  · rw [Finset.image_biUnion]
    simp only [lset_swap1]; exact h3

/-- The odd cycle with the least label, if any. -/
noncomputable def pickOdd (odd : List ((Bool × A) × ℕ) → Prop) [DecidablePred odd]
    (X : Finset (List ((Bool × A) × ℕ))) :
    List ((Bool × A) × ℕ) :=
  if h : (X.filter odd).Nonempty then Classical.choose ((X.filter odd).exists_min_image rootL h) else []

lemma pickOdd_spec {X : Finset (List ((Bool × A) × ℕ))} (h : (X.filter odd).Nonempty) :
    pickOdd odd X ∈ X.filter odd ∧ ∀ d ∈ X.filter odd, rootL (pickOdd odd X) ≤ rootL d := by
  unfold pickOdd; rw [dif_pos h]
  exact Classical.choose_spec ((X.filter odd).exists_min_image rootL h)

/-- The involution: recolour the odd cycle with the least label. -/
noncomputable def recol (odd : List ((Bool × A) × ℕ) → Prop) [DecidablePred odd]
    (X : Finset (List ((Bool × A) × ℕ))) : Finset (List ((Bool × A) × ℕ)) :=
  X.image (swap1 (pickOdd odd X))

include hCan in
lemma recol_mem {S : Finset ℕ} {X : Finset (List ((Bool × A) × ℕ))} (hX : X ∈ Str Can S)
    (h : (X.filter odd).Nonempty) : recol odd X ∈ Str Can S :=
  image_swap1_mem hCan hX (Finset.mem_filter.1 (pickOdd_spec h).1).1

include hodd in
lemma filter_recol {S : Finset ℕ} {X : Finset (List ((Bool × A) × ℕ))} (c : List ((Bool × A) × ℕ)) :
    (X.image (swap1 c)).filter odd = (X.filter odd).image (swap1 c) := by
  classical
  ext d
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨d', hd', rfl⟩, ho⟩
    refine ⟨d', ⟨hd', ?_⟩, rfl⟩
    unfold swap1 at ho; split_ifs at ho with h
    · subst h; exact (hodd _).1 ho
    · exact ho
  · rintro ⟨d', ⟨hd', ho⟩, rfl⟩
    refine ⟨⟨d', hd', rfl⟩, ?_⟩
    unfold swap1; split_ifs with h
    · subst h; exact (hodd _).2 ho
    · exact ho

include hCan hodd in
lemma pickOdd_recol {S : Finset ℕ} {X : Finset (List ((Bool × A) × ℕ))} (hX : X ∈ Str Can S)
    (h : (X.filter odd).Nonempty) : pickOdd odd (recol odd X) = flip (pickOdd odd X) := by
  classical
  set c := pickOdd odd X
  obtain ⟨hc, hmin⟩ := pickOdd_spec h
  have hcX := (Finset.mem_filter.1 hc).1
  have hX' := recol_mem hCan hX h
  have hf : (recol odd X).filter odd = (X.filter odd).image (swap1 c) := filter_recol hodd (S := S) c
  have hne : ((recol odd X).filter odd).Nonempty := by rw [hf]; exact h.image _
  obtain ⟨hc', hmin'⟩ := pickOdd_spec hne
  have hflip : flip c ∈ (recol odd X).filter odd := by
    rw [hf]; exact Finset.mem_image.2 ⟨c, hc, by simp [swap1]⟩
  have hle := hmin' (flip c) hflip
  rw [hf] at hc'
  obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.1 hc'
  have hle2 : rootL c ≤ rootL d := hmin d hd
  have hrd : rootL (pickOdd odd (recol odd X)) = rootL d := by rw [← hdeq, swap1]; split_ifs with h' <;>
    [rw [h', rootL_flip]; rfl]
  rw [rootL_flip] at hle
  have heq : rootL c = rootL d := le_antisymm hle2 (hrd ▸ hle)
  have hcd := root_inj hX hcX (Finset.mem_filter.1 hd).1 heq
  subst hcd
  rw [← hdeq]; simp [swap1, c]

include hCan hodd in
lemma recol_recol {S : Finset ℕ} {X : Finset (List ((Bool × A) × ℕ))} (hX : X ∈ Str Can S)
    (h : (X.filter odd).Nonempty) : recol odd (recol odd X) = X := by
  classical
  show (recol odd X).image (swap1 (pickOdd odd (recol odd X))) = X
  rw [pickOdd_recol hCan hodd hX h, recol, Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := X)]
  have hcX := (Finset.mem_filter.1 (pickOdd_spec h).1).1
  refine Finset.image_congr fun d hd => ?_
  simp only [Function.comp_apply, id]
  by_cases h1 : d = pickOdd odd X
  · rw [h1]; simp [swap1, flip_flip]
  · have e1 : swap1 (pickOdd odd X) d = d := by rw [swap1, if_neg h1]
    rw [e1, swap1, if_neg]
    intro h2; apply h1; exact root_inj hX hd hcX (by rw [h2, rootL_flip])

include hCan in
/-- **Recolouring reverses the sign.** -/
lemma swt_recol (hw : ∀ c, odd c → w ((flip c).map Prod.fst) = -w (c.map Prod.fst)) {S : Finset ℕ}
    {X : Finset (List ((Bool × A) × ℕ))} (hX : X ∈ Str Can S) (h : (X.filter odd).Nonempty) :
    swt w (recol odd X) = -swt w X := by
  classical
  set c := pickOdd odd X
  obtain ⟨hc, -⟩ := pickOdd_spec h
  have hcX := (Finset.mem_filter.1 hc).1
  rw [swt, swt, recol, Finset.prod_image (swap1_injOn hX hcX), ← Finset.mul_prod_erase X _ hcX,
    ← Finset.mul_prod_erase X _ hcX]
  have e : ∏ d ∈ X.erase c, w ((swap1 c d).map Prod.fst) = ∏ d ∈ X.erase c, w (d.map Prod.fst) :=
    Finset.prod_congr rfl fun d hd => by rw [swap1, if_neg (Finset.ne_of_mem_erase hd)]
  rw [e, swap1, if_pos rfl, hw c (Finset.mem_filter.1 hc).2]; ring

include hCan hodd in
/-- **The recolouring involution**: only the sets of cycles with no odd cycle remain. -/
theorem recolour_sum (hw : ∀ c, odd c → w ((flip c).map Prod.fst) = -w (c.map Prod.fst)) (S : Finset ℕ) :
    ∑ X ∈ Str Can S, swt w X = ∑ X ∈ (Str Can S).filter (fun X => ∀ c ∈ X, ¬ odd c), swt w X := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Str Can S) (fun X => ∀ c ∈ X, ¬ odd c)]
  have hne : ∀ X : Finset (List ((Bool × A) × ℕ)), ¬ (∀ c ∈ X, ¬ odd c) → (X.filter odd).Nonempty := by
    intro X h; simp only [not_forall, not_not] at h; obtain ⟨c, hc, ho⟩ := h
    exact ⟨c, Finset.mem_filter.2 ⟨hc, ho⟩⟩
  have h0 : ∑ X ∈ (Str Can S).filter (fun X => ¬ ∀ c ∈ X, ¬ odd c), swt w X = 0 := by
    refine Finset.sum_involution (fun X _ => recol odd X) ?_ ?_ ?_ ?_
    · intro X hX
      obtain ⟨hX1, hX2⟩ := Finset.mem_filter.1 hX
      rw [swt_recol w hCan hw hX1 (hne X hX2)]; ring
    · intro X hX _ heq
      obtain ⟨hX1, hX2⟩ := Finset.mem_filter.1 hX
      obtain ⟨hc, -⟩ := pickOdd_spec (hne X hX2)
      have hcX := (Finset.mem_filter.1 hc).1
      have hfl : flip (pickOdd odd X) ∈ recol odd X := Finset.mem_image.2 ⟨_, hcX, by simp [swap1]⟩
      rw [heq] at hfl
      have hcne := (((mem_Str _).1 hX1).1 _ hcX).2.1
      have := root_inj hX1 hfl hcX (rootL_flip _)
      exact flip_ne hcne this
    · intro X hX
      obtain ⟨hX1, hX2⟩ := Finset.mem_filter.1 hX
      refine Finset.mem_filter.2 ⟨recol_mem hCan hX1 (hne X hX2), fun hall => ?_⟩
      obtain ⟨hc, -⟩ := pickOdd_spec (hne X hX2)
      have hfl : flip (pickOdd odd X) ∈ recol odd X := Finset.mem_image.2 ⟨_, (Finset.mem_filter.1 hc).1,
        by simp [swap1]⟩
      exact hall _ hfl ((hodd _).2 (Finset.mem_filter.1 hc).2)
    · intro X hX
      obtain ⟨hX1, hX2⟩ := Finset.mem_filter.1 hX
      exact recol_recol hCan hodd hX1 (hne X hX2)
  rw [h0, add_zero]

/-- **Proposition 8's weight**: sign `+1` in the first colour and `(-1)^size` in the second. -/
lemma flip_weight (size : A → ℕ) (u : List (Bool × A)) (b : Bool) (hmono : ∀ x ∈ u, x.1 = b)
    (hodd : Odd (u.map fun x => size x.2).sum) :
    ((u.map fun x => (!x.1, x.2)).map fun x => if x.1 then (-1 : ℤ) ^ size x.2 else 1).prod =
      -(u.map fun x => if x.1 then (-1 : ℤ) ^ size x.2 else 1).prod := by
  have hgen : ∀ (b : Bool) (u : List (Bool × A)), (∀ x ∈ u, x.1 = b) →
      (u.map fun x => if x.1 then (-1 : ℤ) ^ size x.2 else 1).prod =
        if b then (-1) ^ (u.map fun x => size x.2).sum else 1 := by
    intro b u h
    induction u with
    | nil => cases b <;> simp
    | cons x u ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [ih fun y hy => h y (by simp [hy]), h x (by simp)]
      cases b <;> simp [pow_add]
  rw [List.map_map]
  have h1 := hgen (!b) (u.map fun x => (!x.1, x.2)) (by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; simp [hmono x hx])
  rw [List.map_map] at h1
  simp only [Function.comp_def, List.map_map] at h1 ⊢
  rw [h1, hgen b u hmono]
  cases b <;> simp [hodd.neg_one_pow]

end Slit236

import Mathlib

/-!
# Row insertion (Robinson-Schensted), with rows as finite sets

A tableau is a list of rows, each a finite set of naturals (read in increasing order). Column strictness between a
row `A` and the row `B` below it is the counting condition `Dom A B`: for every `v`, at most as many entries of
`B` are `≤ v` as entries of `A` are `< v`. (Equivalently the `j`-th entry of `B` exceeds the `j`-th entry of `A`.)

Row insertion of `x` into `A` bumps the least entry of `A` above `x`, if any. This file proves that insertion keeps
tableaux valid (`ins_WF`) and adds exactly one cell.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution
namespace RS

open Classical

abbrev Tab := List (Finset ℕ)

/-- Column strictness of `B` under `A`. -/
def Dom (A B : Finset ℕ) : Prop := ∀ v, (B.filter (· ≤ v)).card ≤ (A.filter (· < v)).card

/-- Valid tableaux: nonempty rows, each row column-strict under the previous one. -/
def WF : Tab → Prop
  | [] => True
  | [A] => A.Nonempty
  | A :: B :: rest => A.Nonempty ∧ Dom A B ∧ WF (B :: rest)

/-- All entries. -/
def ent : Tab → Finset ℕ
  | [] => ∅
  | A :: rest => A ∪ ent rest

/-- Rows are pairwise disjoint. -/
def Disj : Tab → Prop
  | [] => True
  | A :: rest => Disjoint A (ent rest) ∧ Disj rest

/-- The entries of `A` above `x`. -/
noncomputable def above (A : Finset ℕ) (x : ℕ) : Finset ℕ := A.filter (x < ·)

/-- The entry bumped by `x`. -/
noncomputable def bump (A : Finset ℕ) (x : ℕ) : Option ℕ :=
  if h : (above A x).Nonempty then some ((above A x).min' h) else none

/-- Row insertion. -/
noncomputable def ins : Tab → ℕ → Tab
  | [], x => [{x}]
  | A :: rest, x =>
    match bump A x with
    | none => insert x A :: rest
    | some y => insert x (A.erase y) :: ins rest y

lemma ins_none {A : Finset ℕ} {x : ℕ} (rest : Tab) (h : bump A x = none) : ins (A :: rest) x = insert x A :: rest := by
  rw [ins, h]

lemma ins_some {A : Finset ℕ} {x y : ℕ} (rest : Tab) (h : bump A x = some y) :
    ins (A :: rest) x = insert x (A.erase y) :: ins rest y := by
  rw [ins, h]

lemma ins_ne_nil (T : Tab) (x : ℕ) : ins T x ≠ [] := by
  cases T with
  | nil => simp [ins]
  | cons A rest => cases hb : bump A x <;> simp [ins_none, ins_some, hb]

/-! ## Counting helpers -/

lemma card_filter_insert (S : Finset ℕ) (x : ℕ) (hx : x ∉ S) (p : ℕ → Prop) [DecidablePred p] :
    ((insert x S).filter p).card = (S.filter p).card + if p x then 1 else 0 := by
  rw [Finset.filter_insert]; split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hx])]
  · rfl

lemma card_filter_erase (S : Finset ℕ) (y : ℕ) (hy : y ∈ S) (p : ℕ → Prop) [DecidablePred p] :
    ((S.erase y).filter p).card + (if p y then 1 else 0) = (S.filter p).card := by
  rw [Finset.filter_erase]; split_ifs with h
  · rw [Finset.card_erase_of_mem (by simp [hy, h])]
    have : 0 < (S.filter p).card := Finset.card_pos.2 ⟨y, by simp [hy, h]⟩
    omega
  · rw [Finset.erase_eq_of_notMem (by simp [h])]; rfl

lemma bump_some {A : Finset ℕ} {x y : ℕ} (h : bump A x = some y) :
    y ∈ A ∧ x < y ∧ ∀ a ∈ A, x < a → y ≤ a := by
  unfold bump at h; split_ifs at h with hne
  · simp only [Option.some.injEq] at h; subst h
    have hm := Finset.min'_mem _ hne
    simp only [above, Finset.mem_filter] at hm
    exact ⟨hm.1, hm.2, fun a ha hxa => Finset.min'_le _ _ (by simp [above, ha, hxa])⟩

lemma bump_none {A : Finset ℕ} {x : ℕ} (h : bump A x = none) : ∀ a ∈ A, a ≤ x := by
  unfold bump at h; split_ifs at h with hne
  intro a ha; by_contra hc
  exact hne ⟨a, by simp [above, ha]; omega⟩

lemma bump_eq_none_iff (A : Finset ℕ) (x : ℕ) : bump A x = none ↔ ∀ a ∈ A, a ≤ x := by
  constructor
  · exact bump_none
  · intro h; unfold bump; rw [dif_neg]; rintro ⟨a, ha⟩
    simp only [above, Finset.mem_filter] at ha; have := h a ha.1; omega

/-- The new row after inserting `x` (with the bumped entry, if any). -/
noncomputable def rowNew (A : Finset ℕ) (x : ℕ) : Finset ℕ :=
  match bump A x with
  | none => insert x A
  | some y => insert x (A.erase y)

lemma head_ins (T : Tab) (x : ℕ) : (ins T x).headD ∅ = rowNew (T.headD ∅) x := by
  cases T with
  | nil => simp [ins, rowNew, bump, above]
  | cons A rest =>
    cases hb : bump A x
    · rw [ins_none rest hb]; simp [rowNew, hb]
    · rw [ins_some rest hb]; simp [rowNew, hb]

/-! ## Insertion keeps column strictness -/

lemma dom_mono_left {A A' B : Finset ℕ} (hD : Dom A B) (h : ∀ v, (A.filter (· < v)).card ≤ (A'.filter (· < v)).card) :
    Dom A' B := fun v => (hD v).trans (h v)

lemma dom_mono_right {A B B' : Finset ℕ} (hD : Dom A B) (h : B' ⊆ B) : Dom A B' :=
  fun v => (Finset.card_le_card (Finset.filter_subset_filter _ h)).trans (hD v)

/-- Inserting into `B` does not shrink its counts `< v`. -/
lemma rowNew_lt_ge (B : Finset ℕ) (y : ℕ) (hy : y ∉ B) (v : ℕ) :
    (B.filter (· < v)).card ≤ ((rowNew B y).filter (· < v)).card := by
  unfold rowNew
  cases hb : bump B y with
  | none => rw [card_filter_insert _ _ hy]; omega
  | some z =>
    obtain ⟨hz, hyz, -⟩ := bump_some hb
    rw [card_filter_insert _ _ (by simp [hy])]
    have := card_filter_erase B z hz (· < v)
    split_ifs at this ⊢ <;> omega

/-- **Column strictness after one step of bumping.** `x` enters `A` bumping `y`, and `y` enters `B`. -/
theorem dom_step {A B : Finset ℕ} (hD : Dom A B) {x y : ℕ} (hx : x ∉ A) (hb : bump A x = some y) (hyB : y ∉ B) :
    Dom (insert x (A.erase y)) (rowNew B y) := by
  obtain ⟨hyA, hxy, hmin⟩ := bump_some hb
  intro v
  have hA' : ((insert x (A.erase y)).filter (· < v)).card + (if y < v then 1 else 0) =
      (A.filter (· < v)).card + (if x < v then 1 else 0) := by
    rw [card_filter_insert _ _ (by simp [hx])]
    have := card_filter_erase A y hyA (· < v); omega
  -- no entry of A lies strictly between x and y
  have hgap : ∀ a ∈ A, a < y → a < x := fun a ha hay => by
    rcases lt_trichotomy a x with h | h | h
    · exact h
    · exact absurd (h ▸ ha) hx
    · exact absurd (hmin a ha h) (by omega)
  unfold rowNew
  cases hbB : bump B y with
  | none =>
    have hB := bump_none hbB
    rw [card_filter_insert _ _ hyB]
    by_cases hvy : y ≤ v
    · rw [if_pos hvy]
      -- all of B is ≤ y ≤ v, so count = |B| = count ≤ y
      have h1 : (B.filter (· ≤ v)).card = (B.filter (· ≤ y)).card := by
        congr 1; ext b; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hb, -⟩; exact ⟨hb, hB b hb⟩
        · rintro ⟨hb, hby⟩; exact ⟨hb, by omega⟩
      have h2 := hD y
      have h3 : (A.filter (· < y)).card + 1 ≤ (A.filter (· < v)).card + (if y < v then 0 else 1) := by
        by_cases hyv : y < v
        · rw [if_pos hyv]
          have : A.filter (· < y) ⊂ A.filter (· < v) := by
            refine Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun he => ?_⟩
            · simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩
            · have : y ∈ A.filter (· < v) := by simp [hyA, hyv]
              rw [← he] at this; simp at this
          have := Finset.card_lt_card this; omega
        · rw [if_neg hyv]; have : v = y := by omega
          subst this; omega
      split_ifs at hA' h3 with h4 h5 <;> omega
    · rw [if_neg hvy]
      have := hD v
      have hle : (A.filter (· < v)).card ≤ ((insert x (A.erase y)).filter (· < v)).card := by
        split_ifs at hA' <;> omega
      omega
  | some z =>
    obtain ⟨hzB, hyz, hzmin⟩ := bump_some hbB
    rw [card_filter_insert _ _ (by simp [hyB])]
    have hBe := card_filter_erase B z hzB (· ≤ v)
    by_cases hvy : y ≤ v
    · rw [if_pos hvy]
      by_cases hvz : z ≤ v
      · rw [if_pos hvz] at hBe
        have := hD v
        have : (A.filter (· < v)).card ≤ ((insert x (A.erase y)).filter (· < v)).card := by
          split_ifs at hA' <;> omega
        omega
      · rw [if_neg hvz] at hBe
        -- no entry of B lies in (y, z), so count ≤ v = count ≤ y
        have h1 : (B.filter (· ≤ v)).card = (B.filter (· ≤ y)).card := by
          congr 1; ext b; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hb, hbv⟩; refine ⟨hb, ?_⟩; by_contra hc; have := hzmin b hb (by omega); omega
          · rintro ⟨hb, hby⟩; exact ⟨hb, by omega⟩
        have h2 := hD y
        have h3 : (A.filter (· < y)).card + 1 ≤ (A.filter (· < v)).card + (if y < v then 0 else 1) := by
          by_cases hyv : y < v
          · rw [if_pos hyv]
            have : A.filter (· < y) ⊂ A.filter (· < v) := by
              refine Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun he => ?_⟩
              · simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩
              · have : y ∈ A.filter (· < v) := by simp [hyA, hyv]
                rw [← he] at this; simp at this
            have := Finset.card_lt_card this; omega
          · rw [if_neg hyv]; have : v = y := by omega
            subst this; omega
        split_ifs at hA' h3 <;> omega
    · rw [if_neg hvy]
      have hvz : ¬ z ≤ v := by omega
      rw [if_neg hvz] at hBe
      have := hD v
      have : (A.filter (· < v)).card ≤ ((insert x (A.erase y)).filter (· < v)).card := by
        split_ifs at hA' <;> omega
      omega

lemma dom_insert_left {A B : Finset ℕ} (hD : Dom A B) {x : ℕ} (hx : x ∉ A) : Dom (insert x A) B :=
  dom_mono_left hD (fun v => by rw [card_filter_insert _ _ hx]; omega)

lemma ent_cons (A : Finset ℕ) (rest : Tab) : ent (A :: rest) = A ∪ ent rest := rfl

lemma mem_ent_ins (T : Tab) (x : ℕ) : ∀ z, z ∈ ent (ins T x) ↔ z = x ∨ z ∈ ent T := by
  induction T generalizing x with
  | nil => intro z; simp [ins, ent]
  | cons A rest ih =>
    intro z
    cases hb : bump A x with
    | none => rw [ins_none rest hb]; simp only [ent_cons, Finset.mem_union, Finset.mem_insert]; tauto
    | some y =>
      obtain ⟨hyA, hxy, -⟩ := bump_some hb
      rw [ins_some rest hb]
      simp only [ent_cons, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, ih]
      constructor
      · rintro ((h | ⟨-, h⟩) | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inl (h ▸ hyA))
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · by_cases hzy : z = y
          · exact Or.inr (Or.inl hzy)
          · exact Or.inl (Or.inr ⟨hzy, h⟩)
        · exact Or.inr (Or.inr h)

/-- **Insertion keeps tableaux valid.** -/
theorem ins_WF : ∀ (T : Tab) (x : ℕ), WF T → Disj T → x ∉ ent T → WF (ins T x) ∧ Disj (ins T x)
  | [], x, _, _, _ => by simp [ins, WF, Disj, ent]
  | [A], x, hw, hd, hx => by
    have hxA : x ∉ A := by simpa [ent] using hx
    cases hb : bump A x with
    | none => rw [ins_none _ hb]; exact ⟨by simp [WF], by simp [Disj, ent]⟩
    | some y =>
      obtain ⟨hyA, hxy, -⟩ := bump_some hb
      rw [ins_some _ hb]
      refine ⟨⟨by simp, ?_, by simp [ins, WF]⟩, ?_⟩
      · have := dom_step (B := ∅) (fun v => by simp) hxA hb (by simp)
        simpa [rowNew, bump, above] using this
      · simp only [ins, Disj, ent]
        refine ⟨?_, by simp, trivial⟩
        simp only [Finset.union_empty, Finset.disjoint_singleton_right, Finset.mem_insert, Finset.mem_erase]
        rintro (h | ⟨h, -⟩); · omega
        · exact h rfl
  | A :: B :: rest, x, hw, hd, hx => by
    obtain ⟨hA, hD, hw'⟩ := hw
    obtain ⟨hdA, hd'⟩ := hd
    have hxA : x ∉ A := by simp only [ent, Finset.mem_union, not_or] at hx; exact hx.1
    have hxr : x ∉ ent (B :: rest) := by simp only [ent, Finset.mem_union, not_or] at hx ⊢; exact hx.2
    cases hb : bump A x with
    | none =>
      rw [ins_none _ hb]
      refine ⟨⟨by simp, dom_insert_left hD hxA, hw'⟩, ⟨?_, hd'⟩⟩
      rw [Finset.disjoint_insert_left]; exact ⟨hxr, hdA⟩
    | some y =>
      obtain ⟨hyA, hxy, -⟩ := bump_some hb
      have hyr : y ∉ ent (B :: rest) := Finset.disjoint_left.1 hdA hyA
      have hyB : y ∉ B := by simp only [ent, Finset.mem_union, not_or] at hyr; exact hyr.1
      obtain ⟨ih1, ih2⟩ := ins_WF (B :: rest) y hw' hd' hyr
      have hhead := head_ins (B :: rest) y
      simp only [List.headD_cons] at hhead
      have hds := dom_step hD hxA hb hyB
      rw [← hhead] at hds
      rw [ins_some _ hb]
      refine ⟨?_, ?_⟩
      · rcases hI : ins (B :: rest) y with _ | ⟨B', rest'⟩
        · exact absurd hI (ins_ne_nil _ _)
        · rw [hI] at ih1 hds
          simp only [List.headD_cons] at hds
          exact ⟨by simp, hds, ih1⟩
      · refine ⟨?_, ih2⟩
        rw [Finset.disjoint_left]
        intro z hz hz'
        rw [mem_ent_ins] at hz'
        simp only [Finset.mem_insert, Finset.mem_erase] at hz
        rcases hz with rfl | ⟨hzy, hzA⟩
        · rcases hz' with h | h
          · omega
          · exact hxr h
        · rcases hz' with h | h
          · exact hzy h
          · exact Finset.disjoint_left.1 hdA hzA h

/-! ## Reverse bumping -/

/-- The row in which insertion adds its cell. -/
noncomputable def insRow : Tab → ℕ → ℕ
  | [], _ => 0
  | A :: rest, x =>
    match bump A x with
    | none => 0
    | some y => insRow rest y + 1

/-- Largest entry of `A` below `y` (junk `0` if none). -/
noncomputable def below (A : Finset ℕ) (y : ℕ) : ℕ :=
  if h : (A.filter (· < y)).Nonempty then (A.filter (· < y)).max' h else 0

/-- Drop a row that became empty. -/
def consNE (A : Finset ℕ) (rest : Tab) : Tab := if A = ∅ then rest else A :: rest

/-- Largest entry (junk `0` for the empty row). -/
noncomputable def top (A : Finset ℕ) : ℕ := if h : A.Nonempty then A.max' h else 0

/-- **Reverse bumping** from the end of row `k`: returns the smaller tableau and the extracted letter. -/
noncomputable def unins : Tab → ℕ → Tab × ℕ
  | [], _ => ([], 0)
  | A :: rest, 0 => (consNE (A.erase (top A)) rest, top A)
  | A :: rest, k + 1 =>
    ((insert (unins rest k).2 (A.erase (below A (unins rest k).2))) :: (unins rest k).1, below A (unins rest k).2)

lemma below_spec {A : Finset ℕ} {y : ℕ} (h : (A.filter (· < y)).Nonempty) :
    below A y ∈ A ∧ below A y < y ∧ ∀ a ∈ A, a < y → a ≤ below A y := by
  unfold below; rw [dif_pos h]
  have hm := Finset.max'_mem _ h
  simp only [Finset.mem_filter] at hm
  exact ⟨hm.1, hm.2, fun a ha hay => Finset.le_max' _ _ (by simp [ha, hay])⟩

lemma top_spec {A : Finset ℕ} (h : A.Nonempty) : top A ∈ A ∧ ∀ a ∈ A, a ≤ top A := by
  unfold top; rw [dif_pos h]; exact ⟨Finset.max'_mem _ h, fun a ha => Finset.le_max' _ _ ha⟩

/-- **Reverse bumping undoes insertion.** -/
theorem unins_ins : ∀ (T : Tab) (x : ℕ), WF T → Disj T → x ∉ ent T → unins (ins T x) (insRow T x) = (T, x)
  | [], x, _, _, _ => by
    simp [ins, insRow, unins, consNE, top]
  | A :: rest, x, hw, hd, hx => by
    have hA : A.Nonempty := by cases rest <;> simp_all [WF]
    have hxA : x ∉ A := by simp only [ent, Finset.mem_union, not_or] at hx; exact hx.1
    cases hb : bump A x with
    | none =>
      have hall := bump_none hb
      rw [ins_none rest hb]; simp only [insRow, hb, unins]
      have htop : top (insert x A) = x := by
        have := top_spec (Finset.insert_nonempty x A)
        apply le_antisymm (by
          rcases Finset.mem_insert.1 this.1 with h | h
          · omega
          · have := hall _ h; omega) (this.2 x (by simp))
      rw [htop, Finset.erase_insert hxA]
      simp [consNE, Finset.nonempty_iff_ne_empty.1 hA]
    | some y =>
      obtain ⟨hyA, hxy, hmin⟩ := bump_some hb
      have hw' : WF rest := by cases rest <;> simp_all [WF]
      have hd' : Disj rest := hd.2
      have hyr : y ∉ ent rest := Finset.disjoint_left.1 hd.1 hyA
      rw [ins_some rest hb]; simp only [insRow, hb, unins]
      rw [unins_ins rest y hw' hd' hyr]
      simp only
      -- the largest entry below y in the new row is x
      have hgap : ∀ a ∈ A, a < y → a < x := fun a ha hay => by
        rcases lt_trichotomy a x with h | h | h
        · exact h
        · exact absurd (h ▸ ha) hxA
        · exact absurd (hmin a ha h) (by omega)
      have hne : ((insert x (A.erase y)).filter (· < y)).Nonempty := ⟨x, by simp [hxy]⟩
      obtain ⟨hb1, hb2, hb3⟩ := below_spec hne
      have hbx : below (insert x (A.erase y)) y = x := by
        apply le_antisymm _ (hb3 x (by simp) hxy)
        rcases Finset.mem_insert.1 hb1 with h | h
        · omega
        · have := hgap _ (Finset.mem_of_mem_erase h) hb2; omega
      rw [hbx]
      have : insert y ((insert x (A.erase y)).erase x) = A := by
        rw [Finset.erase_insert (by simp [hxA]), Finset.insert_erase hyA]
      rw [this]

/-- A corner: the end of row `k` can be removed. -/
def Corner (T : Tab) (k : ℕ) : Prop :=
  k < T.length ∧ (k + 1 = T.length ∨ (T.getD (k + 1) ∅).card < (T.getD k ∅).card)

/-- **Column strictness after one step of reverse bumping.** -/
theorem dom_unstep {A B B0 : Finset ℕ} {y : ℕ} (hD : Dom A B) (hB : B = rowNew B0 y) (hyB0 : y ∉ B0)
    (hyA : y ∉ A) (hne : (A.filter (· < y)).Nonempty) :
    Dom (insert y (A.erase (below A y))) B0 := by
  obtain ⟨hzA, hzy, hzmax⟩ := below_spec hne
  set z := below A y
  intro v
  have hA0 : ((insert y (A.erase z)).filter (· < v)).card + (if z < v then 1 else 0) =
      (A.filter (· < v)).card + (if y < v then 1 else 0) := by
    rw [card_filter_insert _ _ (by simp [hyA])]
    have := card_filter_erase A z hzA (· < v); omega
  -- A has no entry in (z, y)
  have hAgap : ∀ v, z < v → v ≤ y → (A.filter (· < v)).card = (A.filter (· < z)).card + 1 := by
    intro v hzv hvy
    have : A.filter (· < v) = insert z (A.filter (· < z)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨ha, hav⟩
        rcases lt_trichotomy a z with h | h | h
        · exact Or.inr ⟨ha, h⟩
        · exact Or.inl h
        · have : a < y := by
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : a < y + 1)) with h1 | h1
            · exact h1
            · exact absurd (h1 ▸ ha) hyA
          have := hzmax a ha this; omega
      · rintro (rfl | ⟨ha, h⟩)
        · exact ⟨hzA, hzv⟩
        · exact ⟨ha, by omega⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
  have hDy := hD y
  have hy_in : y ∈ B := by
    rw [hB]; unfold rowNew; cases bump B0 y <;> simp
  have hBy : (B.filter (· ≤ y)).card ≥ 1 := Finset.card_pos.2 ⟨y, by simp [hy_in]⟩
  unfold rowNew at hB
  cases hbB : bump B0 y with
  | none =>
    rw [hbB] at hB
    have hall := bump_none hbB
    -- B = insert y B0
    have hcnt : (B0.filter (· ≤ v)).card + (if y ≤ v then 1 else 0) = (B.filter (· ≤ v)).card := by
      rw [hB, card_filter_insert _ _ hyB0]
    have hDv := hD v
    by_cases hvz : v < z
    · have h1 : ¬ y ≤ v := by omega
      rw [if_neg h1] at hcnt
      split_ifs at hA0 <;> omega
    · by_cases hvy : v < y
      · rw [if_neg (by omega)] at hcnt
        -- count of B ≤ v ≤ count of B ≤ y minus 1
        have : (B.filter (· ≤ v)).card + 1 ≤ (B.filter (· ≤ y)).card := by
          have : insert y (B.filter (· ≤ v)) ⊆ B.filter (· ≤ y) := by
            intro b hb; simp only [Finset.mem_insert, Finset.mem_filter] at hb ⊢
            rcases hb with rfl | ⟨hb, hbv⟩
            · exact ⟨hy_in, le_rfl⟩
            · exact ⟨hb, by omega⟩
          have := Finset.card_le_card this
          rw [Finset.card_insert_of_notMem (by simp; omega)] at this; exact this
        rcases Nat.lt_or_ge z v with hzv | hzv
        · have h2 := hAgap y hzy le_rfl
          have h3 := hAgap v hzv (by omega)
          split_ifs at hA0 <;> omega
        · have hzv' : z = v := by omega
          have h2 := hAgap y hzy le_rfl
          subst hzv'
          split_ifs at hA0 <;> omega
      · rw [if_pos (by omega)] at hcnt
        split_ifs at hA0 with h1 h2 <;> omega
  | some w =>
    rw [hbB] at hB
    obtain ⟨hwB0, hyw, hwmin⟩ := bump_some hbB
    have hcnt : (B0.filter (· ≤ v)).card + (if y ≤ v then 1 else 0) =
        (B.filter (· ≤ v)).card + (if w ≤ v then 1 else 0) := by
      rw [hB, card_filter_insert _ _ (by simp [hyB0])]
      have := card_filter_erase B0 w hwB0 (· ≤ v); omega
    have hDv := hD v
    by_cases hvz : v < z
    · rw [if_neg (by omega), if_neg (by omega)] at hcnt
      split_ifs at hA0 <;> omega
    · by_cases hvy : v < y
      · rw [if_neg (by omega), if_neg (by omega)] at hcnt
        have : (B.filter (· ≤ v)).card + 1 ≤ (B.filter (· ≤ y)).card := by
          have : insert y (B.filter (· ≤ v)) ⊆ B.filter (· ≤ y) := by
            intro b hb; simp only [Finset.mem_insert, Finset.mem_filter] at hb ⊢
            rcases hb with rfl | ⟨hb, hbv⟩
            · exact ⟨hy_in, le_rfl⟩
            · exact ⟨hb, by omega⟩
          have := Finset.card_le_card this
          rw [Finset.card_insert_of_notMem (by simp; omega)] at this; exact this
        rcases Nat.lt_or_ge z v with hzv | hzv
        · have h2 := hAgap y hzy le_rfl
          have h3 := hAgap v hzv (by omega)
          split_ifs at hA0 <;> omega
        · have hzv' : z = v := by omega
          have h2 := hAgap y hzy le_rfl
          subst hzv'
          split_ifs at hA0 <;> omega
      · rw [if_pos (by omega)] at hcnt
        by_cases hwv : w ≤ v
        · rw [if_pos hwv] at hcnt; split_ifs at hA0 <;> omega
        · rw [if_neg hwv] at hcnt
          by_cases hyv : y = v
          · subst hyv
            have h2 := hAgap y hzy le_rfl
            split_ifs at hA0 <;> omega
          · split_ifs at hA0 <;> omega

lemma WF_cons {A : Finset ℕ} {rest : Tab} (h : WF (A :: rest)) :
    A.Nonempty ∧ Dom A (rest.headD ∅) ∧ WF rest := by
  cases rest with
  | nil => exact ⟨h, fun v => by simp, trivial⟩
  | cons B rest' => exact ⟨h.1, h.2.1, h.2.2⟩

lemma WF_of_cons {A : Finset ℕ} {rest : Tab} (hA : A.Nonempty) (hD : Dom A (rest.headD ∅)) (h : WF rest) :
    WF (A :: rest) := by
  cases rest with
  | nil => exact hA
  | cons B rest' => exact ⟨hA, hD, h⟩

lemma not_mem_head {y : ℕ} {T : Tab} (h : y ∉ ent T) : y ∉ T.headD ∅ := by
  cases T with
  | nil => simp
  | cons B rest => simp only [ent, Finset.mem_union, not_or] at h; exact h.1

lemma WF_head_ne {B : Finset ℕ} {rest : Tab} (h : WF (B :: rest)) : B.Nonempty := (WF_cons h).1

/-- **Insertion undoes reverse bumping at a corner.** -/
theorem ins_unins : ∀ (T : Tab) (k : ℕ), WF T → Disj T → Corner T k →
    WF (unins T k).1 ∧ Disj (unins T k).1 ∧ (unins T k).2 ∉ ent (unins T k).1 ∧
      ins (unins T k).1 (unins T k).2 = T ∧ insRow (unins T k).1 (unins T k).2 = k ∧
      (unins T k).2 ∈ T.headD ∅
  | [], k, _, _, hc => absurd hc.1 (by simp)
  | A :: rest, 0, hw, hd, hc => by
    obtain ⟨hA, hD, hw'⟩ := WF_cons hw
    obtain ⟨hxA, hmax⟩ := top_spec hA
    set x := top A
    have hu : unins (A :: rest) 0 = (consNE (A.erase x) rest, x) := rfl
    rw [hu]; simp only [List.headD_cons]
    by_cases he : A.erase x = ∅
    · -- A = {x}, and it is the last row
      have hAx : A = {x} := by
        ext a; constructor
        · intro ha; by_contra hne
          have : a ∈ A.erase x := Finset.mem_erase.2 ⟨by simpa using hne, ha⟩
          rw [he] at this; simp at this
        · intro ha; simp at ha; rw [ha]; exact hxA
      have hrest : rest = [] := by
        rcases hc.2 with h1 | h1
        · simpa using h1
        · cases rest with
          | nil => rfl
          | cons B rest' =>
            have := WF_head_ne hw'
            simp [hAx] at h1
            exact absurd h1 (Finset.nonempty_iff_ne_empty.1 this)
      subst hrest
      simp only [consNE, he, if_true]
      refine ⟨trivial, trivial, by simp [ent], by simp [ins, hAx], by simp [insRow], hxA⟩
    · simp only [consNE, he, if_false]
      have hne : (A.erase x).Nonempty := Finset.nonempty_iff_ne_empty.2 he
      have hbn : bump (A.erase x) x = none := by
        rw [bump_eq_none_iff]; intro a ha; exact hmax a (Finset.mem_of_mem_erase ha)
      have hdisj := hd.1
      refine ⟨WF_of_cons hne ?_ hw', ⟨Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj, hd.2⟩,
        ?_, ?_, by simp [insRow, hbn], hxA⟩
      · intro v
        have hDv := hD v
        by_cases hxv : x < v
        · have h1 := card_filter_erase A x hxA (· < v)
          rw [if_pos hxv] at h1
          have h2 : (A.filter (· < v)).card = A.card := by
            congr 1; ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro ha; have := hmax a ha; omega
          have h3 : ((rest.headD ∅).filter (· ≤ v)).card ≤ (rest.headD ∅).card := Finset.card_filter_le _ _
          have h4 : (rest.headD ∅).card < A.card := by
            rcases hc.2 with h5 | h5
            · have : rest = [] := by simpa using h5
              subst this; simpa using hA
            · have e : rest.headD ∅ = rest.getD 0 ∅ := by cases rest <;> rfl
              rw [e]; simpa using h5
          omega
        · have : (A.erase x).filter (· < v) = A.filter (· < v) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
            · rintro ⟨⟨-, ha⟩, hav⟩; exact ⟨ha, hav⟩
            · rintro ⟨ha, hav⟩; exact ⟨⟨by omega, ha⟩, hav⟩
          rw [this]; exact hDv
      · simp only [ent, Finset.mem_union, Finset.mem_erase, not_or, not_and, not_not]
        exact ⟨fun h => absurd rfl h, Finset.disjoint_left.1 hdisj hxA⟩
      · rw [ins_none rest hbn, Finset.insert_erase hxA]
  | A :: rest, k + 1, hw, hd, hc => by
    obtain ⟨hA, hD, hw'⟩ := WF_cons hw
    have hc' : Corner rest k := ⟨by have := hc.1; simp at this; omega, by
      rcases hc.2 with h1 | h1
      · left; simpa using h1
      · right; simpa using h1⟩
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ins_unins rest k hw' hd.2 hc'
    set r := unins rest k
    set y := r.2
    have hyrest : y ∈ ent rest := by
      rw [← i4, mem_ent_ins]; exact Or.inl rfl
    have hyA : y ∉ A := fun h => Finset.disjoint_left.1 hd.1 h hyrest
    have hne : (A.filter (· < y)).Nonempty := by
      have := hD y
      have h2 : 0 < ((rest.headD ∅).filter (· ≤ y)).card := Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨i6, le_rfl⟩⟩
      exact Finset.card_pos.1 (lt_of_lt_of_le h2 this)
    obtain ⟨hzA, hzy, hzmax⟩ := below_spec hne
    set z := below A y
    have hu : unins (A :: rest) (k + 1) = (insert y (A.erase z) :: r.1, z) := rfl
    rw [hu]; simp only [List.headD_cons]
    have hbz : bump (insert y (A.erase z)) z = some y := by
      unfold bump
      have hab : y ∈ above (insert y (A.erase z)) z := by simp [above, hzy]
      rw [dif_pos ⟨y, hab⟩]
      congr 1
      apply le_antisymm (Finset.min'_le _ _ hab)
      apply Finset.le_min'
      intro a ha
      simp only [above, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at ha
      rcases ha with ⟨rfl | ⟨haz, haA⟩, hza⟩
      · exact le_rfl
      · by_contra hlt; push_neg at hlt
        have := hzmax a haA hlt; omega
    have hsub : ent r.1 ⊆ ent rest := fun w hw => by rw [← i4, mem_ent_ins]; exact Or.inr hw
    refine ⟨?_, ?_, ?_, ?_, by simp [insRow, hbz, i5], hzA⟩
    · refine WF_of_cons (Finset.insert_nonempty _ _) ?_ i1
      have hhead := head_ins r.1 y
      rw [i4] at hhead
      exact dom_unstep hD hhead (not_mem_head i3) hyA hne
    · refine ⟨?_, i2⟩
      rw [Finset.disjoint_left]
      intro a ha ha'
      simp only [Finset.mem_insert, Finset.mem_erase] at ha
      rcases ha with rfl | ⟨-, haA⟩
      · exact i3 ha'
      · exact Finset.disjoint_left.1 hd.1 haA (hsub ha')
    · simp only [ent, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, not_or]
      refine ⟨⟨by omega, fun h => h.1 rfl⟩, fun h => Finset.disjoint_left.1 hd.1 hzA (hsub h)⟩
    · rw [ins_some _ hbz, Finset.erase_insert (by simp [hyA]), Finset.insert_erase hzA, i4]

/-! ## The shape grows by one cell -/

/-- Length of row `i` (`0` past the end). -/
noncomputable def rlen (T : Tab) (i : ℕ) : ℕ := (T.getD i ∅).card

lemma rlen_cons_zero (A : Finset ℕ) (rest : Tab) : rlen (A :: rest) 0 = A.card := rfl
lemma rlen_cons_succ (A : Finset ℕ) (rest : Tab) (i : ℕ) : rlen (A :: rest) (i + 1) = rlen rest i := rfl
lemma rlen_nil (i : ℕ) : rlen [] i = 0 := by simp [rlen]

/-- **Insertion adds one cell, in row `insRow`.** -/
theorem rlen_ins : ∀ (T : Tab) (x : ℕ), Disj T → x ∉ ent T →
    ∀ i, rlen (ins T x) i = rlen T i + if i = insRow T x then 1 else 0
  | [], x, _, _, i => by cases i <;> simp [ins, insRow, rlen]
  | A :: rest, x, hd, hx, i => by
    have hxA : x ∉ A := by simp only [ent, Finset.mem_union, not_or] at hx; exact hx.1
    cases hb : bump A x with
    | none =>
      rw [ins_none rest hb]; simp only [insRow, hb]
      cases i with
      | zero => simp [rlen_cons_zero, Finset.card_insert_of_notMem hxA]
      | succ i => simp [rlen_cons_succ]
    | some y =>
      obtain ⟨hyA, hxy, -⟩ := bump_some hb
      have hyr : y ∉ ent rest := Finset.disjoint_left.1 hd.1 hyA
      rw [ins_some rest hb]; simp only [insRow, hb]
      cases i with
      | zero =>
        simp only [rlen_cons_zero, show (0 : ℕ) ≠ insRow rest y + 1 by omega, if_false, add_zero]
        rw [Finset.card_insert_of_notMem (by simp [hxA]), Finset.card_erase_of_mem hyA]
        have := Finset.card_pos.2 ⟨y, hyA⟩; omega
      | succ i =>
        simp only [rlen_cons_succ, add_left_inj]
        exact rlen_ins rest y hd.2 hyr i

lemma dom_card {A B : Finset ℕ} (hD : Dom A B) : B.card ≤ A.card := by
  have := hD ((A ∪ B).sup id + 1)
  have h1 : B.filter (· ≤ (A ∪ B).sup id + 1) = B := by
    apply Finset.filter_true_of_mem; intro b hb
    have := Finset.le_sup (f := id) (Finset.mem_union_right A hb); simp at this; omega
  have h2 : A.filter (· < (A ∪ B).sup id + 1) = A := by
    apply Finset.filter_true_of_mem; intro a ha
    have := Finset.le_sup (f := id) (Finset.mem_union_left B ha); simp at this; omega
  rw [h1, h2] at this; exact this

/-- Row lengths weakly decrease. -/
lemma rlen_mono : ∀ (T : Tab), WF T → ∀ i, rlen T (i + 1) ≤ rlen T i
  | [], _, i => by simp [rlen_nil]
  | [A], _, i => by cases i <;> simp [rlen, List.getD]
  | A :: B :: rest, hw, i => by
    cases i with
    | zero => exact dom_card hw.2.1
    | succ i => rw [rlen_cons_succ, rlen_cons_succ]; exact rlen_mono (B :: rest) hw.2.2 i

lemma corner_of_rlen {T : Tab} {k : ℕ} (h0 : 0 < rlen T k) (h1 : rlen T (k + 1) < rlen T k) : Corner T k := by
  refine ⟨?_, Or.inr h1⟩
  by_contra hk; push_neg at hk
  have : T.getD k ∅ = ∅ := List.getD_eq_default _ _ hk
  simp only [rlen, this, Finset.card_empty] at h0; omega

/-- **The new cell of an insertion is a corner.** -/
theorem corner_ins (T : Tab) (x : ℕ) (hw : WF T) (hd : Disj T) (hx : x ∉ ent T) : Corner (ins T x) (insRow T x) := by
  have h := rlen_ins T x hd hx
  apply corner_of_rlen
  · rw [h, if_pos rfl]; omega
  · rw [h, h, if_pos rfl, if_neg (by omega), add_zero]
    have := rlen_mono T hw (insRow T x); omega

/-! ## Schensted's theorem for the first row -/

/-- Insertion tableau of a word. -/
noncomputable def P (w : List ℕ) : Tab := w.foldl ins []

lemma P_snoc (w : List ℕ) (x : ℕ) : P (w ++ [x]) = ins (P w) x := by simp [P, List.foldl_append]

lemma P_props : ∀ (w : List ℕ), w.Nodup → WF (P w) ∧ Disj (P w) ∧ ∀ z, z ∈ ent (P w) ↔ z ∈ w := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _; simp [P, WF, Disj, ent]
  | append_singleton w x ih =>
    intro hnd
    rw [List.nodup_append] at hnd
    obtain ⟨ih1, ih2, ih3⟩ := ih hnd.1
    have hx : x ∉ ent (P w) := by rw [ih3]; intro h; exact hnd.2.2 x h x (by simp) rfl
    rw [P_snoc]
    obtain ⟨h1, h2⟩ := ins_WF _ _ ih1 ih2 hx
    refine ⟨h1, h2, fun z => ?_⟩
    rw [mem_ent_ins, ih3]; simp; tauto

/-- Increasing subsequences of `w` of length `L` with all letters below `u`. -/
def IS (w : List ℕ) (u L : ℕ) : Prop :=
  ∃ s : List ℕ, s.Sublist w ∧ s.Pairwise (· < ·) ∧ (∀ a ∈ s, a < u) ∧ s.length = L

lemma IS_nil (u L : ℕ) : IS [] u L ↔ L = 0 := by
  constructor
  · rintro ⟨s, hs, -, -, rfl⟩; rw [List.sublist_nil] at hs; subst hs; rfl
  · rintro rfl; exact ⟨[], List.Sublist.slnil, List.Pairwise.nil, by simp, rfl⟩

lemma IS_snoc (w : List ℕ) (x u L : ℕ) :
    IS (w ++ [x]) u L ↔ IS w u L ∨ (x < u ∧ 0 < L ∧ IS w x (L - 1)) := by
  constructor
  · rintro ⟨s, hs, hp, hu, hl⟩
    obtain ⟨l1, l2, rfl, h1, h2⟩ := List.sublist_append_iff.1 hs
    rcases List.sublist_singleton.1 h2 with rfl | rfl
    · left; exact ⟨l1, h1, by simpa using hp, fun a ha => hu a (by simp [ha]), by simpa using hl⟩
    · right
      rw [List.pairwise_append] at hp
      refine ⟨hu x (by simp), by simp at hl; omega, l1, h1, hp.1, fun a ha => hp.2.2 a ha x (by simp), ?_⟩
      simp at hl; omega
  · rintro (⟨s, hs, hp, hu, hl⟩ | ⟨hxu, hL, s, hs, hp, hu, hl⟩)
    · exact ⟨s, hs.trans (List.sublist_append_left w [x]), hp, hu, hl⟩
    · refine ⟨s ++ [x], hs.append (List.Sublist.refl _), ?_, ?_, by simp; omega⟩
      · rw [List.pairwise_append]; exact ⟨hp, by simp, fun a ha b hb => by simp at hb; rw [hb]; exact hu a ha⟩
      · intro a ha; simp at ha; rcases ha with ha | rfl
        · exact lt_trans (hu a ha) hxu
        · exact hxu

lemma card_lt_eq_of_gap (R : Finset ℕ) {x u : ℕ} (hxu : x ≤ u) (hgap : ∀ a ∈ R, x ≤ a → u ≤ a) :
    (R.filter (· < u)).card = (R.filter (· < x)).card := by
  congr 1; ext a; simp only [Finset.mem_filter]; constructor
  · rintro ⟨ha, hau⟩; refine ⟨ha, ?_⟩; by_contra hc; have := hgap a ha (by omega); omega
  · rintro ⟨ha, hax⟩; exact ⟨ha, by omega⟩

/-- **Schensted (first row).** A word with distinct letters has an increasing subsequence of length `L` with
letters below `u` exactly when the first row of its insertion tableau has at least `L` entries below `u`. -/
theorem schensted (w : List ℕ) (hw : w.Nodup) :
    ∀ u L, IS w u L ↔ L ≤ (((P w).headD ∅).filter (· < u)).card := by
  induction w using List.reverseRecOn with
  | nil => intro u L; rw [IS_nil]; simp [P]
  | append_singleton w x ih =>
    intro u L
    have hnd := hw; rw [List.nodup_append] at hnd
    have ihw := ih hnd.1
    obtain ⟨-, -, hent⟩ := P_props w hnd.1
    rw [IS_snoc, ihw, ihw, P_snoc, head_ins]
    set R := (P w).headD ∅ with hR
    have hxR : x ∉ R := by
      intro h; have : x ∈ ent (P w) := by
        cases hP : P w with
        | nil => simp [R, hP] at h
        | cons A rest => simp [R, hP] at h; simp [ent, h]
      rw [hent] at this; exact hnd.2.2 x this x (by simp) rfl
    unfold rowNew
    cases hb : bump R x with
    | none =>
      have hall := bump_none hb
      rw [card_filter_insert _ _ hxR]
      by_cases hxu : x < u
      · rw [if_pos hxu]
        have : (R.filter (· < u)).card = (R.filter (· < x)).card :=
          card_lt_eq_of_gap R hxu.le (fun a ha hxa => by have := hall a ha; exact absurd (lt_of_le_of_ne this (fun h => hxR (h ▸ ha))) (by omega))
        constructor
        · rintro (h | ⟨-, h1, h2⟩) <;> omega
        · intro h; by_cases hL : L ≤ (R.filter (· < u)).card
          · exact Or.inl hL
          · exact Or.inr ⟨hxu, by omega, by omega⟩
      · rw [if_neg hxu]; constructor
        · rintro (h | ⟨h, -⟩); · exact h
          · exact absurd h hxu
        · exact Or.inl
    | some y =>
      obtain ⟨hyR, hxy, hmin⟩ := bump_some hb
      rw [card_filter_insert _ _ (fun h => hxR (Finset.mem_of_mem_erase h))]
      have he := card_filter_erase R y hyR (· < u)
      by_cases hxu : x < u
      · rw [if_pos hxu]
        by_cases hyu : y < u
        · rw [if_pos hyu] at he
          have : (R.filter (· < x)).card + 1 ≤ (R.filter (· < u)).card := by
            have : insert y (R.filter (· < x)) ⊆ R.filter (· < u) := by
              intro a ha; simp only [Finset.mem_insert, Finset.mem_filter] at ha ⊢
              rcases ha with rfl | ⟨ha, hax⟩
              · exact ⟨hyR, hyu⟩
              · exact ⟨ha, by omega⟩
            have := Finset.card_le_card this
            rw [Finset.card_insert_of_notMem (by simp; omega)] at this; exact this
          constructor
          · rintro (h | ⟨-, h1, h2⟩) <;> omega
          · intro h; left; omega
        · rw [if_neg hyu] at he
          have : (R.filter (· < u)).card = (R.filter (· < x)).card :=
            card_lt_eq_of_gap R hxu.le (fun a ha hxa => by
              rcases lt_or_eq_of_le hxa with h | h
              · have := hmin a ha h; omega
              · exact absurd (h ▸ ha) hxR)
          constructor
          · rintro (h | ⟨-, h1, h2⟩) <;> omega
          · intro h; by_cases hL : L ≤ (R.filter (· < u)).card
            · exact Or.inl hL
            · exact Or.inr ⟨hxu, by omega, by omega⟩
      · rw [if_neg hxu, if_neg (by omega)] at *
        constructor
        · rintro (h | ⟨h, -⟩); · omega
          · exact absurd h hxu
        · intro h; left; omega

/-! ## Deleting the largest letter -/

/-- Remove `a` (dropping a row that becomes empty). -/
noncomputable def del (a : ℕ) : Tab → Tab
  | [] => []
  | A :: rest => consNE (A.erase a) (del a rest)

/-- Add `a` at the end of row `k`. -/
noncomputable def addAt : Tab → ℕ → ℕ → Tab
  | [], _, a => [{a}]
  | A :: rest, 0, a => insert a A :: rest
  | A :: rest, k + 1, a => A :: addAt rest k a

lemma rows_ne : ∀ (T : Tab), WF T → ∀ A ∈ T, A.Nonempty
  | [], _, A, h => by simp at h
  | B :: rest, hw, A, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact (WF_cons hw).1
    · exact rows_ne rest (WF_cons hw).2.2 A h

lemma del_of_not_mem : ∀ (T : Tab) (a : ℕ), (∀ A ∈ T, A.Nonempty) → a ∉ ent T → del a T = T
  | [], a, _, _ => rfl
  | A :: rest, a, hne, ha => by
    simp only [ent, Finset.mem_union, not_or] at ha
    simp only [del, Finset.erase_eq_of_notMem ha.1, consNE,
      Finset.nonempty_iff_ne_empty.1 (hne A (by simp)), if_false,
      del_of_not_mem rest a (fun B hB => hne B (by simp [hB])) ha.2]

/-- Inserting a new largest letter and deleting it again. -/
lemma del_ins_max (T : Tab) (a : ℕ) (hw : WF T) (ha : ∀ z ∈ ent T, z < a) : del a (ins T a) = T := by
  cases T with
  | nil => simp [ins, del, consNE]
  | cons A rest =>
    have hb : bump A a = none := by
      rw [bump_eq_none_iff]; intro z hz; exact (ha z (by simp [ent, hz])).le
    rw [ins_none rest hb]
    have haA : a ∉ A := fun h => absurd (ha a (by simp [ent, h])) (lt_irrefl a)
    have har : a ∉ ent rest := fun h => absurd (ha a (by simp [ent, h])) (lt_irrefl a)
    simp only [del, Finset.erase_insert haA, consNE, Finset.nonempty_iff_ne_empty.1 (WF_cons hw).1, if_false,
      del_of_not_mem rest a (rows_ne rest (WF_cons hw).2.2) har]

/-- **Deleting the largest entry commutes with inserting a smaller letter.** -/
theorem ins_del_comm : ∀ (T : Tab) (a x : ℕ), WF T → Disj T → a ∈ ent T → (∀ z ∈ ent T, z ≤ a) → x < a →
    x ∉ ent T → ins (del a T) x = del a (ins T x)
  | [], a, x, _, _, ha, _, _, _ => by simp [ent] at ha
  | A :: rest, a, x, hw, hd, ha, hmax, hxa, hx => by
    obtain ⟨hA, hD, hw'⟩ := WF_cons hw
    have hxA : x ∉ A := by simp only [ent, Finset.mem_union, not_or] at hx; exact hx.1
    have hxr : x ∉ ent rest := by simp only [ent, Finset.mem_union, not_or] at hx; exact hx.2
    have hmr : ∀ z ∈ ent rest, z ≤ a := fun z hz => hmax z (by simp [ent, hz])
    by_cases haA : a ∈ A
    · -- `a` is the last entry of the first row; it is not in the rest
      have har : a ∉ ent rest := Finset.disjoint_left.1 hd.1 haA
      have hdr : del a rest = rest := del_of_not_mem rest a (rows_ne rest hw') har
      cases hb : bump A x with
      | none =>
        have := bump_none hb; exact absurd (this a haA) (by omega)
      | some y =>
        obtain ⟨hyA, hxy, hmin⟩ := bump_some hb
        rw [ins_some rest hb]
        by_cases hya : y = a
        · subst hya
          -- only `a` lies above `x` in the first row
          have hlow : ∀ z ∈ A.erase y, z < x := by
            intro z hz
            obtain ⟨hzy, hzA⟩ := Finset.mem_erase.1 hz
            by_contra hc; push_neg at hc
            have := hmin z hzA (lt_of_le_of_ne hc (fun h => hxA (h ▸ hzA))); have := hmax z (by simp [ent, hzA]); omega
          have hdi : del y (ins rest y) = rest := del_ins_max rest y hw' (fun z hz =>
            lt_of_le_of_ne (hmr z hz) (fun h => har (h ▸ hz)))
          by_cases he : A.erase y = ∅
          · -- the first row was `{a}`; then it was the only row
            have hrest : rest = [] := by
              cases rest with
              | nil => rfl
              | cons B rest' =>
                exfalso
                obtain ⟨b, hbB⟩ := (WF_cons hw').1
                have hAy : A = {y} := by
                  ext z; constructor
                  · intro hz; by_contra hne
                    have : z ∈ A.erase y := Finset.mem_erase.2 ⟨by simpa using hne, hz⟩
                    rw [he] at this; simp at this
                  · intro hz; simp at hz; rw [hz]; exact hyA
                have h1 := hD y
                have h2 : 0 < (B.filter (· ≤ y)).card :=
                  Finset.card_pos.2 ⟨b, by simp [hbB, hmr b (by simp [ent, hbB])]⟩
                have h3 : (A.filter (· < y)).card = 0 := by rw [hAy]; simp
                simp only [List.headD_cons] at h1; omega
            subst hrest
            simp [del, consNE, he, ins, Finset.erase_insert (show y ∉ ({x} : Finset ℕ) by simp; omega),
              Finset.erase_eq_of_notMem (show y ∉ insert x (A.erase y) by simp; omega)]
            rw [Finset.erase_eq_of_notMem (by simp; omega)]; simp
          · have hbn : bump (A.erase y) x = none := by
              rw [bump_eq_none_iff]; intro z hz; exact (hlow z hz).le
            simp only [del, consNE, he, if_false]
            rw [ins_none _ hbn, hdi, hdr]
            have : (insert x (A.erase y)).erase y = insert x (A.erase y) :=
              Finset.erase_eq_of_notMem (by simp; omega)
            rw [this]
            simp [Finset.nonempty_iff_ne_empty.1 (Finset.insert_nonempty x (A.erase y))]
        · -- the bumped entry is not `a`
          have hb' : bump (A.erase a) x = some y := by
            unfold bump
            have hab : y ∈ above (A.erase a) x := by simp [above, hyA, hxy, hya]
            rw [dif_pos ⟨y, hab⟩]; congr 1
            apply le_antisymm (Finset.min'_le _ _ hab)
            apply Finset.le_min'; intro z hz
            simp only [above, Finset.mem_filter, Finset.mem_erase] at hz
            exact hmin z hz.1.2 hz.2
          have hne : A.erase a ≠ ∅ := Finset.nonempty_iff_ne_empty.1 ⟨y, by simp [hyA, hya]⟩
          simp only [del, consNE, hne, if_false]
          rw [ins_some _ hb', hdr]
          have hai : a ∉ ent (ins rest y) := by
            rw [mem_ent_ins]; rintro (h | h)
            · exact hya h.symm
            · exact har h
          rw [del_of_not_mem _ a (rows_ne _ (ins_WF rest y hw' hd.2 (Finset.disjoint_left.1 hd.1 hyA)).1) hai]
          have : (insert x (A.erase y)).erase a = insert x ((A.erase a).erase y) := by
            rw [Finset.erase_insert_of_ne (show x ≠ a by omega), Finset.erase_right_comm]
          rw [this]
          simp [Finset.nonempty_iff_ne_empty.1 (Finset.insert_nonempty x _)]
    · -- `a` lies further down
      have hdA : A.erase a = A := Finset.erase_eq_of_notMem haA
      have har : a ∈ ent rest := by
        simp only [ent, Finset.mem_union] at ha; tauto
      cases hb : bump A x with
      | none =>
        rw [ins_none rest hb]
        simp only [del, hdA, consNE, Finset.nonempty_iff_ne_empty.1 hA, if_false]
        rw [ins_none _ hb, Finset.erase_eq_of_notMem (by simp [haA]; omega)]
        simp [Finset.nonempty_iff_ne_empty.1 (Finset.insert_nonempty x A)]
      | some y =>
        obtain ⟨hyA, hxy, -⟩ := bump_some hb
        have hya : y ≠ a := fun h => haA (h ▸ hyA)
        rw [ins_some rest hb]
        simp only [del, hdA, consNE, Finset.nonempty_iff_ne_empty.1 hA, if_false]
        rw [ins_some _ hb, Finset.erase_eq_of_notMem (show a ∉ insert x (A.erase y) by simp [haA]; omega)]
        simp only [Finset.nonempty_iff_ne_empty.1 (Finset.insert_nonempty x (A.erase y)), if_false]
        congr 1
        exact ins_del_comm rest a y hw' hd.2 har hmr (lt_of_le_of_ne (hmax y (by simp [ent, hyA])) hya)
          (Finset.disjoint_left.1 hd.1 hyA)

/-- **Restriction.** Deleting the largest letter of the word deletes it from the insertion tableau. -/
theorem P_erase_max (w : List ℕ) (hw : w.Nodup) (a : ℕ) (ha : a ∈ w) (hmax : ∀ b ∈ w, b ≤ a) :
    P (w.erase a) = del a (P w) := by
  induction w using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton w x ih =>
    have hnd := hw; rw [List.nodup_append] at hnd
    obtain ⟨hW, hD, hent⟩ := P_props w hnd.1
    by_cases hxa : x = a
    · subst hxa
      have hxw : x ∉ w := fun h => hnd.2.2 x h x (by simp) rfl
      rw [List.erase_append_right _ hxw, List.erase_cons_head, List.append_nil, P_snoc,
        del_ins_max _ _ hW (fun z hz => by
          rw [hent] at hz
          exact lt_of_le_of_ne (hmax z (by simp [hz])) (fun h => hxw (h ▸ hz)))]
    · have haw : a ∈ w := by simp at ha; tauto
      rw [List.erase_append_left _ haw, P_snoc, P_snoc,
        ih hnd.1 haw (fun b hb => hmax b (by simp [hb]))]
      apply ins_del_comm _ _ _ hW hD (by rw [hent]; exact haw) (fun z hz => by rw [hent] at hz; exact hmax z (by simp [hz]))
      · exact lt_of_le_of_ne (hmax x (by simp)) hxa
      · rw [hent]; intro h; exact hnd.2.2 x h x (by simp) rfl

lemma filter_le_eq_card {B : Finset ℕ} {a v : ℕ} (h : ∀ b ∈ B, b ≤ a) (hav : a ≤ v) :
    (B.filter (· ≤ v)).card = (B.filter (· ≤ a)).card := by
  congr 1; ext b; simp only [Finset.mem_filter]; constructor
  · rintro ⟨hb, -⟩; exact ⟨hb, h b hb⟩
  · rintro ⟨hb, hba⟩; exact ⟨hb, by omega⟩

lemma head_del_sub (T : Tab) (a : ℕ) (hw : WF T) (hmax : ∀ z ∈ ent T, z ≤ a) :
    (del a T).headD ∅ ⊆ T.headD ∅ := by
  cases T with
  | nil => simp [del]
  | cons B rest =>
    simp only [del, consNE]
    split_ifs with he
    · cases rest with
      | nil => simp [del]
      | cons C rest' =>
        exfalso
        obtain ⟨hB, hD, hw'⟩ := WF_cons hw
        obtain ⟨c, hc⟩ := (WF_cons hw').1
        have hBa : B = {a} := by
          obtain ⟨b, hb⟩ := hB
          have hba : b = a := by
            by_contra hne
            have : b ∈ B.erase a := Finset.mem_erase.2 ⟨hne, hb⟩
            rw [he] at this; simp at this
          ext z; constructor
          · intro hz; by_contra hne
            have : z ∈ B.erase a := Finset.mem_erase.2 ⟨by simpa using hne, hz⟩
            rw [he] at this; simp at this
          · intro hz; simp at hz; rw [hz, ← hba]; exact hb
        have h1 := hD a
        have h2 : 0 < (C.filter (· ≤ a)).card := Finset.card_pos.2 ⟨c, by simp [hc, hmax c (by simp [ent, hc])]⟩
        rw [hBa, show ({a} : Finset ℕ).filter (· < a) = ∅ by
          ext z; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]; omega] at h1
        simp only [Finset.card_empty, List.headD_cons] at h1; omega
    · exact Finset.erase_subset _ _

/-- Validity after deleting the largest entry. -/
theorem del_WF : ∀ (T : Tab) (a : ℕ), WF T → Disj T → (∀ z ∈ ent T, z ≤ a) →
    WF (del a T) ∧ Disj (del a T) ∧ ∀ z, z ∈ ent (del a T) ↔ z ∈ ent T ∧ z ≠ a
  | [], a, _, _, _ => by simp [del, WF, Disj, ent]
  | A :: rest, a, hw, hd, hmax => by
    obtain ⟨hA, hD, hw'⟩ := WF_cons hw
    obtain ⟨ih1, ih2, ih3⟩ := del_WF rest a hw' hd.2 (fun z hz => hmax z (by simp [ent, hz]))
    have hent : ∀ z, z ∈ ent (del a (A :: rest)) ↔ z ∈ ent (A :: rest) ∧ z ≠ a := by
      intro z
      simp only [del, consNE]
      split_ifs with he
      · rw [ih3]; simp only [ent, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · have : z ∈ A.erase a := Finset.mem_erase.2 ⟨h2, h1⟩
            rw [he] at this; simp at this
          · exact ⟨h1, h2⟩
      · simp only [ent, Finset.mem_union, Finset.mem_erase, ih3]; tauto
    refine ⟨?_, ?_, hent⟩
    · simp only [del, consNE]
      split_ifs with he
      · exact ih1
      · apply WF_of_cons (Finset.nonempty_iff_ne_empty.2 he) _ ih1
        intro v
        have hDv := hD v
        by_cases harest : a ∈ ent rest
        · -- a sits lower; the first row is untouched
          have haA : a ∉ A := fun h => Finset.disjoint_left.1 hd.1 h harest
          rw [Finset.erase_eq_of_notMem haA]
          refine le_trans ?_ hDv
          apply Finset.card_le_card
          apply Finset.filter_subset_filter
          exact head_del_sub rest a hw' (fun z hz => hmax z (by simp [ent, hz]))
        · -- the rest is untouched
          have : del a rest = rest := del_of_not_mem rest a (rows_ne rest hw') harest
          rw [this]
          by_cases haA : a ∈ A
          · by_cases hav : a < v
            · have h1 := card_filter_erase A a haA (· < v)
              rw [if_pos hav] at h1
              have hBle : ∀ b ∈ rest.headD ∅, b ≤ a := fun b hb => hmax b (by
                cases rest with
                | nil => simp at hb
                | cons B rest' => simp only [List.headD_cons] at hb; simp [ent, hb])
              have h2 := filter_le_eq_card hBle hav.le
              have h3 := hD a
              have h4 : (A.filter (· < a)).card + 1 ≤ (A.filter (· < v)).card := by
                have : insert a (A.filter (· < a)) ⊆ A.filter (· < v) := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_filter] at hz ⊢
                  rcases hz with rfl | ⟨hz, hza⟩
                  · exact ⟨haA, hav⟩
                  · exact ⟨hz, by omega⟩
                have := Finset.card_le_card this
                rw [Finset.card_insert_of_notMem (by simp)] at this; exact this
              omega
            · have : (A.erase a).filter (· < v) = A.filter (· < v) := by
                ext z; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
                · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h, h'⟩
                · rintro ⟨h, h'⟩; exact ⟨⟨by omega, h⟩, h'⟩
              rw [this]; exact hDv
          · rw [Finset.erase_eq_of_notMem haA]; exact hDv
    · simp only [del, consNE]
      split_ifs with he
      · exact ih2
      · refine ⟨?_, ih2⟩
        rw [Finset.disjoint_left]; intro z hz hz'
        rw [ih3] at hz'
        exact Finset.disjoint_left.1 hd.1 (Finset.mem_of_mem_erase hz) hz'.1

/-! ## Re-adding the largest entry at a corner -/

lemma rlen_pos_of_lt {T : Tab} (hw : WF T) {i : ℕ} (hi : i < T.length) : 0 < rlen T i := by
  unfold rlen; rw [List.getD_eq_getElem _ _ hi]
  exact Finset.card_pos.2 (rows_ne T hw _ (List.getElem_mem hi))

lemma lt_length_of_rlen_pos {T : Tab} {i : ℕ} (h : 0 < rlen T i) : i < T.length := by
  by_contra hk; push_neg at hk
  have : T.getD i ∅ = ∅ := List.getD_eq_default _ _ hk
  have h' : rlen T i = 0 := by simp only [rlen, this, Finset.card_empty]
  omega

lemma corner_cons {A : Finset ℕ} {rest : Tab} {k : ℕ} (h : Corner rest k) : Corner (A :: rest) (k + 1) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp; omega, ?_⟩
  rcases h2 with h2 | h2
  · left; simp; omega
  · right; simpa using h2

/-- **Where the largest entry sits**: a corner row `k`; deleting it shortens row `k`, and adding it back at the end
of row `k` restores the tableau. -/
theorem del_row : ∀ (T : Tab) (a : ℕ), WF T → Disj T → a ∈ ent T → (∀ z ∈ ent T, z ≤ a) →
    ∃ k, Corner T k ∧ (∀ i, rlen (del a T) i + (if i = k then 1 else 0) = rlen T i) ∧ addAt (del a T) k a = T
  | [], a, _, _, ha, _ => by simp [ent] at ha
  | A :: rest, a, hw, hd, ha, hmax => by
    obtain ⟨hA, hD, hw'⟩ := WF_cons hw
    have hmr : ∀ z ∈ ent rest, z ≤ a := fun z hz => hmax z (by simp [ent, hz])
    by_cases haA : a ∈ A
    · have har : a ∉ ent rest := Finset.disjoint_left.1 hd.1 haA
      have hdr : del a rest = rest := del_of_not_mem rest a (rows_ne rest hw') har
      have hBle : ∀ b ∈ rest.headD ∅, b ≤ a := fun b hb => hmr b (by
        cases rest with
        | nil => simp at hb
        | cons B rest' => simp only [List.headD_cons] at hb; simp [ent, hb])
      have hshort : (rest.headD ∅).card < A.card := by
        have h1 := hD a
        rw [Finset.filter_true_of_mem hBle] at h1
        have h2 : (A.filter (· < a)).card < A.card :=
          Finset.card_lt_card (Finset.filter_ssubset.2 ⟨a, haA, lt_irrefl a⟩)
        omega
      have hcorner : Corner (A :: rest) 0 := corner_of_rlen (by rw [rlen_cons_zero]; exact Finset.card_pos.2 hA) (by
        rw [rlen_cons_succ, rlen_cons_zero]
        cases rest with
        | nil => simp only [rlen_nil]; exact Finset.card_pos.2 hA
        | cons B rest' => simpa [rlen] using hshort)
      have hcard := Finset.card_erase_of_mem haA
      by_cases he : A.erase a = ∅
      · have hA1 : A.card = 1 := by rw [he] at hcard; simp at hcard; have := Finset.card_pos.2 hA; omega
        have hAa : A = {a} := by
          rw [Finset.card_eq_one] at hA1; obtain ⟨b, rfl⟩ := hA1; simp at haA; rw [haA]
        have hrest : rest = [] := by
          cases rest with
          | nil => rfl
          | cons B rest' =>
            exfalso; have hB := Finset.card_pos.2 (WF_cons hw').1
            simp at hshort; omega
        subst hrest
        refine ⟨0, hcorner, ?_, ?_⟩
        · intro i; simp only [del, consNE, he, if_true]
          cases i with
          | zero => simp [rlen_nil, rlen_cons_zero, hA1]
          | succ i => simp [rlen_nil, rlen_cons_succ]
        · simp [del, consNE, he, addAt, hAa]
      · refine ⟨0, hcorner, ?_, ?_⟩
        · intro i; simp only [del, consNE, he, if_false, hdr]
          cases i with
          | zero => simp only [rlen_cons_zero, if_true]; have := Finset.card_pos.2 hA; try omega
          | succ i => simp [rlen_cons_succ]
        · simp only [del, consNE, he, if_false, hdr, addAt, Finset.insert_erase haA]
    · have har : a ∈ ent rest := by simp only [ent, Finset.mem_union] at ha; tauto
      obtain ⟨k, hc, hr, hadd⟩ := del_row rest a hw' hd.2 har hmr
      have hdA : del a (A :: rest) = A :: del a rest := by
        simp [del, consNE, Finset.erase_eq_of_notMem haA, Finset.nonempty_iff_ne_empty.1 hA]
      refine ⟨k + 1, corner_cons hc, ?_, ?_⟩
      · intro i; rw [hdA]
        cases i with
        | zero => simp [rlen_cons_zero]
        | succ i => simp only [rlen_cons_succ, add_left_inj]; have := hr i; simpa using this
      · rw [hdA, addAt, hadd]

/-- An addable row: the top row, or one shorter than the row above. -/
def Addable (T : Tab) (k : ℕ) : Prop := k ≤ T.length ∧ (k = 0 ∨ rlen T k < rlen T (k - 1))

/-- **Adding a new largest entry at an addable row.** -/
theorem addAt_spec : ∀ (T : Tab) (k a : ℕ), WF T → Disj T → (∀ z ∈ ent T, z < a) → Addable T k →
    WF (addAt T k a) ∧ Disj (addAt T k a) ∧ (∀ z, z ∈ ent (addAt T k a) ↔ z = a ∨ z ∈ ent T) ∧
      (∀ i, rlen (addAt T k a) i = rlen T i + if i = k then 1 else 0) ∧ del a (addAt T k a) = T
  | [], k, a, _, _, _, hk => by
    have : k = 0 := by have := hk.1; simp at this; omega
    subst this
    refine ⟨by simp [addAt, WF], by simp [addAt, Disj, ent], by simp [addAt, ent], fun i => ?_, by simp [addAt, del, consNE]⟩
    cases i <;> simp [addAt, rlen]
  | A :: rest, 0, a, hw, hd, ha, _ => by
    obtain ⟨hA, hD, hw'⟩ := WF_cons hw
    have haA : a ∉ A := fun h => absurd (ha a (by simp [ent, h])) (lt_irrefl a)
    have har : a ∉ ent rest := fun h => absurd (ha a (by simp [ent, h])) (lt_irrefl a)
    simp only [addAt]
    refine ⟨WF_of_cons (Finset.insert_nonempty _ _) (dom_insert_left hD haA) hw', ⟨?_, hd.2⟩, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_insert_left]; exact ⟨har, hd.1⟩
    · intro z; simp [ent]
    · intro i; cases i with
      | zero => simp [rlen_cons_zero, Finset.card_insert_of_notMem haA]
      | succ i => simp [rlen_cons_succ]
    · simp [del, consNE, Finset.erase_insert haA, del_of_not_mem rest a (rows_ne rest hw') har,
        Finset.nonempty_iff_ne_empty.1 hA]
  | A :: rest, k + 1, a, hw, hd, ha, hk => by
    obtain ⟨hA, hD, hw'⟩ := WF_cons hw
    have haA : a ∉ A := fun h => absurd (ha a (by simp [ent, h])) (lt_irrefl a)
    have hk' : Addable rest k := by
      refine ⟨by have := hk.1; simp at this; omega, ?_⟩
      rcases hk.2 with h | h
      · omega
      · rcases k with _ | k
        · left; rfl
        · right; simpa [rlen_cons_succ] using h
    obtain ⟨i1, i2, i3, i4, i5⟩ := addAt_spec rest k a hw' hd.2 (fun z hz => ha z (by simp [ent, hz])) hk'
    simp only [addAt]
    refine ⟨WF_of_cons hA ?_ i1, ⟨?_, i2⟩, ?_, ?_, ?_⟩
    · -- column strictness of the (possibly grown) next row under A
      rcases k with _ | k
      · -- the next row grows by `a`
        intro v
        have hlen : rlen rest 0 < A.card := by
          rcases hk.2 with h | h
          · omega
          · simpa [rlen_cons_succ, rlen_cons_zero] using h
        have hnext : (addAt rest 0 a).headD ∅ = insert a (rest.headD ∅) := by
          cases rest <;> simp [addAt]
        rw [hnext]
        have haB : a ∉ rest.headD ∅ := fun h => absurd (ha a (by
          cases rest with
          | nil => simp at h
          | cons B rest' => simp only [List.headD_cons] at h; simp [ent, h])) (lt_irrefl a)
        rw [card_filter_insert _ _ haB]
        by_cases hav : a ≤ v
        · rw [if_pos hav]
          have h1 : ((rest.headD ∅).filter (· ≤ v)).card ≤ (rest.headD ∅).card := Finset.card_filter_le _ _
          have h2 : (A.filter (· < v)).card = A.card := by
            congr 1; apply Finset.filter_true_of_mem; intro z hz; have := ha z (by simp [ent, hz]); omega
          have : rlen rest 0 = (rest.headD ∅).card := by cases rest <;> rfl
          omega
        · rw [if_neg hav]; simpa using hD v
      · have hnext : (addAt rest (k + 1) a).headD ∅ = rest.headD ∅ := by
          rcases rest with _ | ⟨B, rest'⟩
          · exfalso; have := hk'.1; simp at this
          · simp [addAt]
        rw [hnext]; exact hD
    · rw [Finset.disjoint_left]; intro z hz hz'
      rw [i3] at hz'
      rcases hz' with rfl | hz'
      · exact haA hz
      · exact Finset.disjoint_left.1 hd.1 hz hz'
    · intro z; simp only [ent, Finset.mem_union, i3]; tauto
    · intro i; cases i with
      | zero => simp [rlen_cons_zero]
      | succ i => simp only [rlen_cons_succ, i4 i]; simp
    · simp only [del, consNE, Finset.erase_eq_of_notMem haA, Finset.nonempty_iff_ne_empty.1 hA, if_false, i5]

end RS
end WilfInvolution

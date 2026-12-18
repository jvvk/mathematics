import LeanProofs.WilfInvolution.Walk1
import LeanProofs.WilfInvolution.Count

/-!
# Wilf's identity, Lemma 2: involutions = closed walks of `m` folded walkers

`Φ g` records, for each label `j` read upwards, the walker move from the tableau `T g r j` to `T g r (j+1)`. For an
involution with no decreasing subsequence of length `2m+1` this is a legal closed walk of the `m` red walkers with
wall loops (`Phi_spec`). Conversely every such walk comes from exactly one involution (`card_inv_eq`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution
namespace Enc

open Classical RS

/-- The red event between two red states. -/
noncomputable def evOf (R R' : ℕ → Bool) : Event :=
  if R = R' then ⟨false, 0, 0⟩
  else ⟨false, (if h : ∃ x, R x = true ∧ R' x = false then Classical.choose h else 0),
    (if h : ∃ y, R' y = true ∧ R y = false then Classical.choose h else 0)⟩

lemma evOf_same (R : ℕ → Bool) : evOf R R = ⟨false, 0, 0⟩ := by simp [evOf]

lemma evOf_move {R : ℕ → Bool} {x y : ℕ} (hx : R x = true) (hy : R y = false) (hxy : x ≠ y) :
    evOf R (moveR R x y) = ⟨false, x, y⟩ := by
  have hne : R ≠ moveR R x y := fun h => by have := congrFun h x; rw [moveR_x hxy, hx] at this; simp at this
  have e1 : ∃ x', R x' = true ∧ moveR R x y x' = false := ⟨x, hx, moveR_x hxy⟩
  have e2 : ∃ y', moveR R x y y' = true ∧ R y' = false := ⟨y, moveR_y, hy⟩
  unfold evOf; rw [if_neg hne, dif_pos e1, dif_pos e2]
  congr
  · have h := Classical.choose_spec e1
    rw [moveR_apply] at h; split_ifs at h with h1 h2
    · exact absurd h.2 (by simp)
    · exact h2
    · rw [h.1] at h; exact absurd h.2 (by simp)
  · have h := Classical.choose_spec e2
    rw [moveR_apply] at h; split_ifs at h with h1 h2
    · exact h1
    · exact absurd h.1 (by simp)
    · rw [h.2] at h; exact absurd h.1 (by simp)

variable (m : ℕ)

/-- The walk of an involution. -/
noncomputable def Phi (g : ℕ → ℕ) (r : ℕ) : List Event :=
  (List.range r).map fun j => evOf (red m (T g r j)) (red m (T g r (j + 1)))

variable {m}

lemma red_nil : red m [] = (stdStart m).1 := by
  funext z; simp only [red, cv_nil, zero_add, stdStart, decide_eq_decide]
  constructor
  · rintro ⟨c, hc, rfl⟩; omega
  · intro h; exact ⟨m - 1 - z, by omega, by omega⟩

lemma T_props {g : ℕ → ℕ} {r : ℕ} (hg : Inv g r) (j : ℕ) :
    WF (T g r j) ∧ Disj (T g r j) ∧ ∀ z ∈ ent (T g r j), z < j := by
  obtain ⟨h1, h2, h3⟩ := P_props _ (W_nodup hg j)
  exact ⟨h1, h2, fun z hz => W_lt ((h3 z).1 hz)⟩

lemma row0_eq (g : ℕ → ℕ) (r j : ℕ) : row0 g r j = rlen (T g r j) 0 := by
  unfold row0 rlen; cases T g r j <;> rfl

/-- **One step of the walk of an involution** is a legal red event. -/
theorem Phi_step {g : ℕ → ℕ} {r : ℕ} (hg : Inv g r) (hc : ¬ DS g r (2 * m + 1)) (hm : 0 < m) (j : ℕ) (hj : j < r) :
    let st : State := (red m (T g r j), (stdStart m).2)
    (evOf (red m (T g r j)) (red m (T g r (j + 1)))).legal st ∧
      Event.next st (evOf (red m (T g r j)) (red m (T g r (j + 1)))) = (red m (T g r (j + 1)), (stdStart m).2) ∧
      (evOf (red m (T g r j)) (red m (T g r (j + 1)))).blue = false := by
  intro st
  obtain ⟨hw, hd, hent⟩ := T_props hg j
  obtain ⟨hw1, hd1, hent1⟩ := T_props hg (j + 1)
  have hcon := (noDS_iff hg m).1 hc
  have hm0 : rlen (T g r j) 0 ≤ m := by rw [← row0_eq]; exact (hcon j hj.le).1
  have hm1 : rlen (T g r (j + 1)) 0 ≤ m := by rw [← row0_eq]; exact (hcon (j + 1) hj).1
  obtain ⟨hs1, hs2, hs3⟩ := T_step hg j hj
  rcases lt_trichotomy (g j) j with hlt | heq | hgt
  · -- right endpoint: the tableau loses the cell where `g j` was inserted
    have hT := hs2 hlt
    have hx : g j ∉ ent (T g r (j + 1)) := by
      intro h
      rw [T, (P_props _ (W_nodup hg (j + 1))).2.2, mem_W] at h
      obtain ⟨b, hb, hjb, -, hgb⟩ := h
      have := (hg b hb).2; rw [hgb, (hg j hj).2] at this; omega
    have hk := corner_ins _ _ hw1 hd1 hx
    rw [← hT] at hk
    have hu := unins_ins _ _ hw1 hd1 hx
    rw [← hT] at hu
    obtain ⟨e1, e2, e3⟩ := red_ext (m := m) hw hd hk hm0
    simp only [hu] at e1 e2 e3
    set q := cv (T g r (j + 1)) (rlen (T g r (j + 1)) (insRow (T g r (j + 1)) (g j))) +
      (m - 1 - rlen (T g r (j + 1)) (insRow (T g r (j + 1)) (g j)))
    rw [e1, evOf_move e2 e3 (by omega)]
    refine ⟨⟨by simp [mover, st, e2], Or.inr ⟨by right; rfl, by simp [mover, st, e3]⟩⟩, ?_, rfl⟩
    simp [Event.next, st, show q + 1 ≠ q by omega]
  · -- fixed point: a wall loop
    have hT := hs1 heq
    rw [← hT, evOf_same]
    have h0 : red m (T g r j) 0 = true := (red_zero_iff _ hw hm).2 (by
      rw [← row0_eq]; exact (hcon j hj.le).2 hj heq)
    exact ⟨⟨by simp [mover, st, h0], Or.inl ⟨rfl, rfl⟩⟩, by simp [Event.next, st], rfl⟩
  · -- left endpoint: `j` is added at the end of a row
    have hT := hs3 hgt
    have hjin : j ∈ ent (T g r (j + 1)) := by
      rw [T, (P_props _ (W_nodup hg (j + 1))).2.2]; exact (mem_W_self hg hj).2 hgt
    obtain ⟨k, hck, hr, hadd⟩ := del_row _ j hw1 hd1 hjin (fun z hz => by have := hent1 z hz; omega)
    rw [← hT] at hr hadd
    have hkA : Addable (T g r j) k := by
      refine ⟨?_, ?_⟩
      · rcases Nat.eq_zero_or_pos k with h0 | h0
        · omega
        · have h1 := hr (k - 1); rw [if_neg (by omega), add_zero] at h1
          have h2 := rlen_mono _ hw1 (k - 1); rw [show k - 1 + 1 = k by omega] at h2
          have h3 := hr k; rw [if_pos rfl] at h3
          have := lt_length_of_rlen_pos (T := T g r j) (i := k - 1) (by omega); omega
      · rcases Nat.eq_zero_or_pos k with h0 | h0
        · left; exact h0
        · right
          have h1 := hr (k - 1); rw [if_neg (by omega), add_zero] at h1
          have h2 := rlen_mono _ hw1 (k - 1); rw [show k - 1 + 1 = k by omega] at h2
          have h3 := hr k; rw [if_pos rfl] at h3
          omega
    have hkm : rlen (T g r j) k < m := by
      have h3 := hr k; rw [if_pos rfl] at h3
      have := rlen_le_head _ hw1 k; omega
    obtain ⟨e1, e2, e3⟩ := red_add (m := m) hw hd (fun z hz => hent z hz) hkA hkm
    rw [hadd] at e1
    rw [e1, evOf_move e2 e3 (by omega)]
    refine ⟨⟨by simp [mover, st, e2], Or.inr ⟨by left; rfl, by simp [mover, st, e3]⟩⟩, ?_, rfl⟩
    simp [Event.next, st]

lemma Phi_length (g : ℕ → ℕ) (r : ℕ) : (Phi m g r).length = r := by simp [Phi]

lemma Phi_get (g : ℕ → ℕ) (r j : ℕ) (hj : j < (Phi m g r).length) :
    (Phi m g r)[j] = evOf (red m (T g r j)) (red m (T g r (j + 1))) := by simp [Phi]

/-- **The walk of an involution is a legal closed walk of red walkers.** -/
theorem Phi_spec {g : ℕ → ℕ} {r : ℕ} (hg : Inv g r) (hc : ¬ DS g r (2 * m + 1)) (hm : 0 < m) :
    Legal (stdStart m) (Phi m g r) ∧
      (∀ j ≤ r, states (stdStart m) (Phi m g r) j = (red m (T g r j), (stdStart m).2)) ∧
      (∀ e ∈ Phi m g r, e.blue = false) := by
  have hst : ∀ j ≤ r, states (stdStart m) (Phi m g r) j = (red m (T g r j), (stdStart m).2) := by
    intro j
    induction j with
    | zero => intro _; rw [states_zero, T_bot, red_nil]
    | succ j ih =>
      intro hj
      have hj' : j < (Phi m g r).length := by rw [Phi_length]; omega
      rw [states_succ _ _ j hj', ih (by omega), Phi_get]
      exact (Phi_step hg hc hm j (by omega)).2.1
  refine ⟨fun j hj => ?_, hst, fun e he => ?_⟩
  · rw [hst j (by rw [Phi_length] at hj; omega), Phi_get]
    exact (Phi_step hg hc hm j (by rw [Phi_length] at hj; exact hj)).1
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [Phi_get]; exact (Phi_step hg hc hm j (by rw [Phi_length] at hj; exact hj)).2.2

/-- The shape change of each step. -/
lemma step_shape {g : ℕ → ℕ} {r : ℕ} (hg : Inv g r) (j : ℕ) (hj : j < r) :
    (g j = j → T g r (j + 1) = T g r j) ∧
    (g j < j → (∀ i, rlen (T g r j) i = rlen (T g r (j + 1)) i + if i = insRow (T g r (j + 1)) (g j) then 1 else 0) ∧
      unins (T g r j) (insRow (T g r (j + 1)) (g j)) = (T g r (j + 1), g j)) ∧
    (j < g j → ∃ k, (∀ i, rlen (T g r j) i + (if i = k then 1 else 0) = rlen (T g r (j + 1)) i) ∧
      addAt (T g r j) k j = T g r (j + 1)) := by
  obtain ⟨hw1, hd1, hent1⟩ := T_props hg (j + 1)
  obtain ⟨hs1, hs2, hs3⟩ := T_step hg j hj
  refine ⟨fun h => (hs1 h).symm, fun h => ?_, fun h => ?_⟩
  · have hx : g j ∉ ent (T g r (j + 1)) := by
      intro hm
      rw [T, (P_props _ (W_nodup hg (j + 1))).2.2, mem_W] at hm
      obtain ⟨b, hb, hjb, -, hgb⟩ := hm
      have := (hg b hb).2; rw [hgb, (hg j hj).2] at this; omega
    rw [hs2 h]; exact ⟨fun i => rlen_ins _ _ hd1 hx i, unins_ins _ _ hw1 hd1 hx⟩
  · have hjin : j ∈ ent (T g r (j + 1)) := by
      rw [T, (P_props _ (W_nodup hg (j + 1))).2.2]; exact (mem_W_self hg hj).2 h
    obtain ⟨k, -, hr, hadd⟩ := del_row _ j hw1 hd1 hjin (fun z hz => by have := hent1 z hz; omega)
    exact ⟨k, fun i => by rw [hs3 h]; exact hr i, by rw [hs3 h]; exact hadd⟩

/-- The type of a step is read off the shapes. -/
lemma step_type {g : ℕ → ℕ} {r : ℕ} (hg : Inv g r) (j : ℕ) (hj : j < r) :
    (g j < j ↔ ∃ i, rlen (T g r (j + 1)) i < rlen (T g r j) i) ∧
      (j < g j ↔ ∃ i, rlen (T g r j) i < rlen (T g r (j + 1)) i) := by
  obtain ⟨a1, a2, a3⟩ := step_shape hg j hj
  rcases lt_trichotomy (g j) j with h | h | h
  · obtain ⟨hr, -⟩ := a2 h
    refine ⟨⟨fun _ => ⟨insRow (T g r (j + 1)) (g j), by rw [hr]; simp⟩, fun _ => h⟩,
      ⟨fun h' => by omega, fun ⟨i, hi⟩ => by rw [hr i] at hi; omega⟩⟩
  · rw [a1 h]
    exact ⟨⟨fun h' => by omega, fun ⟨i, hi⟩ => by omega⟩, ⟨fun h' => by omega, fun ⟨i, hi⟩ => by omega⟩⟩
  · obtain ⟨k, hr, -⟩ := a3 h
    refine ⟨⟨fun h' => by omega, fun ⟨i, hi⟩ => by have := hr i; omega⟩,
      ⟨fun _ => ⟨k, by have := hr k; simp at this; omega⟩, fun _ => h⟩⟩

lemma ind_eq {k k' : ℕ} {f f' : ℕ → ℕ} (h1 : ∀ i, f i = f' i + if i = k then 1 else 0)
    (h2 : ∀ i, f i = f' i + if i = k' then 1 else 0) : k = k' := by
  have e1 := h1 k; have e2 := h2 k; by_contra hne
  rw [if_pos rfl] at e1; rw [if_neg hne] at e2; omega

/-- **The walk determines the involution.** -/
theorem Phi_inj {g g' : ℕ → ℕ} {r : ℕ} (hg : Inv g r) (hg' : Inv g' r) (hc : ¬ DS g r (2 * m + 1))
    (hc' : ¬ DS g' r (2 * m + 1)) (hm : 0 < m) (h : Phi m g r = Phi m g' r) : ∀ i < r, g i = g' i := by
  obtain ⟨-, hs, -⟩ := Phi_spec hg hc hm
  obtain ⟨-, hs', -⟩ := Phi_spec hg' hc' hm
  have hred : ∀ j ≤ r, red m (T g r j) = red m (T g' r j) := fun j hj => by
    have := (hs j hj).symm.trans ((congrArg (fun l => states (stdStart m) l j) h).trans (hs' j hj))
    exact (Prod.mk.inj this).1
  have hcon := (noDS_iff hg m).1 hc
  have hcon' := (noDS_iff hg' m).1 hc'
  have hshape : ∀ j ≤ r, ∀ i, rlen (T g r j) i = rlen (T g' r j) i := fun j hj i =>
    red_inj (T_props hg j).1 (T_props hg' j).1 (by rw [← row0_eq]; exact (hcon j hj).1)
      (by rw [← row0_eq]; exact (hcon' j hj).1) (hred j hj) i
  have key : ∀ j ≤ r, T g r j = T g' r j ∧ ∀ i < j, (g i < i ↔ g' i < i) ∧ (i < g i ↔ i < g' i) ∧
      (g i ≤ i → g i = g' i) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨by rw [T_bot, T_bot], fun i hi => absurd hi (by omega)⟩
    | succ j ih =>
      intro hj
      obtain ⟨hT, hprev⟩ := ih (by omega)
      have hjr : j < r := by omega
      obtain ⟨a1, a2, a3⟩ := step_shape hg j hjr
      obtain ⟨b1, b2, b3⟩ := step_shape hg' j hjr
      have s0 := hshape j (by omega)
      have s1 := hshape (j + 1) hj
      have t1 := step_type hg j hjr
      have t2 := step_type hg' j hjr
      have e1 : (g j < j ↔ g' j < j) := by rw [t1.1, t2.1]; simp only [s0, s1]
      have e2 : (j < g j ↔ j < g' j) := by rw [t1.2, t2.2]; simp only [s0, s1]
      have hstep : T g r (j + 1) = T g' r (j + 1) ∧ (g j ≤ j → g j = g' j) := by
        rcases lt_trichotomy (g j) j with hl | he | hgt
        · have hl' := e1.1 hl
          obtain ⟨r1, u1⟩ := a2 hl
          obtain ⟨r2, u2⟩ := b2 hl'
          have hk : insRow (T g r (j + 1)) (g j) = insRow (T g' r (j + 1)) (g' j) :=
            ind_eq r1 (fun i => by rw [s0 i, s1 i]; exact r2 i)
          rw [hk, hT, u2] at u1
          exact ⟨(Prod.mk.inj u1).1.symm, fun _ => (Prod.mk.inj u1).2.symm⟩
        · have hne1 : ¬ g' j < j := fun h1 => by have := e1.2 h1; omega
          have hne2 : ¬ j < g' j := fun h1 => by have := e2.2 h1; omega
          have he' : g' j = j := by omega
          exact ⟨by rw [a1 he, b1 he', hT], fun _ => by rw [he, he']⟩
        · have hg' := e2.1 hgt
          obtain ⟨k, r1, u1⟩ := a3 hgt
          obtain ⟨k', r2, u2⟩ := b3 hg'
          have hk : k = k' := by
            refine ind_eq (f := fun i => rlen (T g r (j + 1)) i) (f' := fun i => rlen (T g r j) i)
              (fun i => by rw [← r1 i]) (fun i => by rw [s0 i, s1 i, ← r2 i])
          exact ⟨by rw [← u1, ← u2, hT, hk], fun h' => by omega⟩
      refine ⟨hstep.1, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hprev i hi
      · exact ⟨e1, e2, hstep.2⟩
  obtain ⟨-, hall⟩ := key r le_rfl
  intro i hi
  obtain ⟨h1, h2, h3⟩ := hall i hi
  by_cases hle : g i ≤ i
  · exact h3 hle
  · -- `i` is a left endpoint; its partner `b = g i` is a right endpoint
    have hb : g i < r := (hg i hi).1
    have hgb : g (g i) = i := (hg i hi).2
    have hbr : g (g i) ≤ g i := by rw [hgb]; omega
    obtain ⟨-, -, h3'⟩ := hall (g i) hb
    have := h3' hbr
    rw [hgb] at this
    have := (hg' (g i) hb).2; rw [← ‹i = g' (g i)›] at this; exact this.symm

/-! ## Reconstructing the tableaux from a walk -/

variable (m)

/-- The column whose walker stands at `x`. -/
noncomputable def colAt (U : Tab) (x : ℕ) : ℕ :=
  if hx : ∃ c, c < m ∧ cv U c + (m - 1 - c) = x then Classical.choose hx else 0

/-- The inverse step at label `j`. -/
noncomputable def stepU (U : Tab) (e : Event) (j : ℕ) : Tab :=
  if e.x = e.y then U
  else if e.y = e.x + 1 then addAt U (cv U (colAt m U e.x)) j
  else (unins U (cv U (colAt m U e.x) - 1)).1

/-- The letter extracted by a down step. -/
noncomputable def exU (U : Tab) (e : Event) : ℕ := (unins U (cv U (colAt m U e.x) - 1)).2

/-- The reconstructed tableaux. -/
noncomputable def Ut (h : List Event) : ℕ → Tab
  | 0 => []
  | j + 1 => stepU m (Ut h j) (h.getD j default) j

variable {m}

lemma colAt_eq {U : Tab} {c : ℕ} (hc : c < m) : colAt m U (cv U c + (m - 1 - c)) = c := by
  have hx : ∃ c', c' < m ∧ cv U c' + (m - 1 - c') = cv U c + (m - 1 - c) := ⟨c, hc, rfl⟩
  unfold colAt; rw [dif_pos hx]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hx
  exact pos_inj (cv_anti' U) h1 hc h2

/-- Red walks of length `r`. -/
structure RW (m r : ℕ) (h : List Event) : Prop where
  len : h.length = r
  red : ∀ e ∈ h, e.blue = false
  legal : Legal (stdStart m) h
  ret : states (stdStart m) h r = stdStart m

lemma blue_const {m r : ℕ} {h : List Event} (hh : RW m r h) : ∀ t ≤ r, (states (stdStart m) h t).2 = (stdStart m).2 := by
  intro t
  induction t with
  | zero => intro _; rw [states_zero]
  | succ t ih =>
    intro ht
    have ht' : t < h.length := by rw [hh.len]; omega
    rw [states_succ _ _ t ht']
    have hb := hh.red _ (List.getElem_mem ht')
    unfold Event.next
    split_ifs with h1 h2
    · exact ih (by omega)
    · rw [hb] at h2; exact absurd h2 (by simp)
    · exact ih (by omega)

/-- **Invariants of the reconstruction.** -/
theorem Ut_inv {r : ℕ} {h : List Event} (hh : RW m r h) (hm : 0 < m) :
    ∀ j ≤ r, WF (Ut m h j) ∧ Disj (Ut m h j) ∧ rlen (Ut m h j) 0 ≤ m ∧ red m (Ut m h j) = (states (stdStart m) h j).1 ∧
      ∀ z ∈ ent (Ut m h j), z < j := by
  intro j
  induction j with
  | zero => intro _; refine ⟨trivial, trivial, by simp [Ut, rlen_nil], by rw [states_zero]; exact red_nil, by simp [Ut, ent]⟩
  | succ j ih =>
    intro hj
    obtain ⟨hw, hd, hm0, hred, hent⟩ := ih (by omega)
    have hjl : j < h.length := by rw [hh.len]; omega
    have hl := hh.legal j hjl
    have hb := hh.red _ (List.getElem_mem hjl)
    have hblue := blue_const hh j (by omega)
    have hnext := states_succ (stdStart m) h j hjl
    set e := h[j] with he
    have hg : h.getD j default = e := getD_eq_get h j hjl
    have hU : Ut m h (j + 1) = stepU m (Ut m h j) e j := by simp only [Ut, hg]
    have hmov : mover (states (stdStart m) h j) e = (states (stdStart m) h j).1 := by simp [mover, hb]
    obtain ⟨hmx, hloop | ⟨hadj, hmy⟩⟩ := hl
    · -- wall loop
      have hxy : e.x = e.y := hloop.1.trans hloop.2.symm
      rw [hU]; simp only [stepU, if_pos hxy]
      refine ⟨hw, hd, hm0, ?_, fun z hz => by have := hent z hz; omega⟩
      rw [hnext, next_loop' hxy, hred]
    · have hxy := adj_ne hadj
      rw [hmov, ← hred] at hmx hmy
      have hnx : (states (stdStart m) h (j + 1)).1 = moveR (red m (Ut m h j)) e.x e.y := by
        rw [hnext]; simp [Event.next, hxy, hb, hred]
      rcases hadj with hup | hdn
      · -- up move: add a cell
        rw [hup] at hmy hnx
        obtain ⟨c, hc, hxc, hkA, hkc⟩ := up_is_add hw hmx hmy
        have hcol : colAt m (Ut m h j) e.x = c := by rw [hxc]; exact colAt_eq hc
        rw [hU]; simp only [stepU, if_neg hxy, if_pos hup, hcol]
        have hent' : ∀ z ∈ ent (Ut m h j), z < j := hent
        obtain ⟨a1, a2, a3, a4, -⟩ := addAt_spec _ _ j hw hd hent' hkA
        obtain ⟨e1, -, -⟩ := red_add (m := m) hw hd hent' hkA (by rw [hkc]; exact hc)
        refine ⟨a1, a2, ?_, ?_, fun z hz => ?_⟩
        · rw [a4 0]; split_ifs with h0
          · have : rlen (Ut m h j) 0 = c := by rw [h0]; exact hkc
            omega
          · omega
        · rw [e1, hnx, hkc, hxc]
        · rw [a3] at hz; rcases hz with rfl | hz
          · omega
          · have := hent z hz; omega
      · -- down move: reverse bumping
        have hx1 : 1 ≤ e.x := by omega
        have hy : e.y = e.x - 1 := by omega
        rw [hy] at hmy hnx
        obtain ⟨c, hc, hxc, hpos, hk, hkc⟩ := down_is_ext hw hm0 hmx hx1 hmy
        have hcol : colAt m (Ut m h j) e.x = c := by rw [hxc]; exact colAt_eq hc
        have hne : ¬ e.y = e.x + 1 := by omega
        rw [hU]; simp only [stepU, if_neg hxy, if_neg hne, hcol]
        obtain ⟨i1, i2, i3, i4, i5, -⟩ := ins_unins _ _ hw hd hk
        obtain ⟨e1, e2, e3⟩ := red_ext (m := m) hw hd hk hm0
        have hr := rlen_ins _ _ i2 i3
        rw [i4, i5] at hr
        have hcv := cv_step (T := Ut m h j) (T' := (unins (Ut m h j) (cv (Ut m h j) c - 1)).1)
          (k := cv (Ut m h j) c - 1) (fun i => by rw [hr i])
        have hrk : rlen (unins (Ut m h j) (cv (Ut m h j) c - 1)).1 (cv (Ut m h j) c - 1) = c := by
          have := hr (cv (Ut m h j) c - 1); rw [if_pos rfl] at this; omega
        refine ⟨i1, i2, ?_, ?_, fun z hz => ?_⟩
        · have := hr 0; split_ifs at this <;> omega
        · rw [e1, hnx]
          have hq : cv (unins (Ut m h j) (cv (Ut m h j) c - 1)).1
              (rlen (unins (Ut m h j) (cv (Ut m h j) c - 1)).1 (cv (Ut m h j) c - 1)) +
              (m - 1 - rlen (unins (Ut m h j) (cv (Ut m h j) c - 1)).1 (cv (Ut m h j) c - 1)) + 1 = e.x := by
            rw [hrk]; have := hcv c; rw [hrk, if_pos rfl] at this; omega
          rw [hq]; congr 1; omega
        · have hz' : z ∈ ent (Ut m h j) := by rw [← i4, mem_ent_ins]; exact Or.inr hz
          have := hent z hz'; omega

/-! ## The three kinds of step of a walk -/

section Kinds

variable {r : ℕ} {h : List Event} (hh : RW m r h) (hm : 0 < m)
include hh hm

/-- **Each step of the reconstruction** is a stay at a short first row, an addition of label `j` at an addable row,
or a reverse bump at a corner. -/
theorem Ut_step (j : ℕ) (hj : j < r) :
    ((h.getD j default).x = (h.getD j default).y ∧ Ut m h (j + 1) = Ut m h j ∧ rlen (Ut m h j) 0 < m) ∨
    ((h.getD j default).y = (h.getD j default).x + 1 ∧ ∃ k, Addable (Ut m h j) k ∧ Ut m h (j + 1) = addAt (Ut m h j) k j) ∨
    ((h.getD j default).x = (h.getD j default).y + 1 ∧ ∃ k, Corner (Ut m h j) k ∧
      Ut m h (j + 1) = (unins (Ut m h j) k).1 ∧ exU m (Ut m h j) (h.getD j default) = (unins (Ut m h j) k).2) := by
  obtain ⟨hw, hd, hm0, hred, hent⟩ := Ut_inv hh hm j hj.le
  have hjl : j < h.length := by rw [hh.len]; exact hj
  have hl := hh.legal j hjl
  have hb := hh.red _ (List.getElem_mem hjl)
  have hg : h.getD j default = h[j] := getD_eq_get h j hjl
  have hU : Ut m h (j + 1) = stepU m (Ut m h j) h[j] j := by simp only [Ut, hg]
  have hmov : mover (states (stdStart m) h j) h[j] = (states (stdStart m) h j).1 := by simp [mover, hb]
  rw [hg]
  obtain ⟨hmx, hloop | ⟨hadj, hmy⟩⟩ := hl
  · have hxy : h[j].x = h[j].y := hloop.1.trans hloop.2.symm
    left
    refine ⟨hxy, by rw [hU]; simp [stepU, hxy], ?_⟩
    rw [hmov, ← hred, hloop.1] at hmx
    exact (red_zero_iff _ hw hm).1 hmx
  · have hxy := adj_ne hadj
    rw [hmov, ← hred] at hmx hmy
    rcases hadj with hup | hdn
    · right; left
      rw [hup] at hmy
      obtain ⟨c, hc, hxc, hkA, -⟩ := up_is_add hw hmx hmy
      have hcol : colAt m (Ut m h j) h[j].x = c := by rw [hxc]; exact colAt_eq hc
      exact ⟨hup, _, hkA, by rw [hU]; simp only [stepU, if_neg hxy, if_pos hup, hcol]⟩
    · right; right
      have hy : h[j].y = h[j].x - 1 := by omega
      rw [hy] at hmy
      obtain ⟨c, hc, hxc, -, hk, -⟩ := down_is_ext hw hm0 hmx (by omega) hmy
      have hcol : colAt m (Ut m h j) h[j].x = c := by rw [hxc]; exact colAt_eq hc
      have hne : ¬ h[j].y = h[j].x + 1 := by omega
      exact ⟨by omega, _, hk, by rw [hU]; simp only [stepU, if_neg hxy, if_neg hne, hcol],
        by simp only [exU, hcol]⟩

/-- The extracted letter of step `j`. -/
noncomputable def ex (j : ℕ) : ℕ := exU m (Ut m h j) (h.getD j default)

/-- Entries change only as the step says. -/
theorem ent_step (j : ℕ) (hj : j < r) :
    ((h.getD j default).x = (h.getD j default).y → ent (Ut m h (j + 1)) = ent (Ut m h j)) ∧
    ((h.getD j default).y = (h.getD j default).x + 1 → ∀ z, z ∈ ent (Ut m h (j + 1)) ↔ z = j ∨ z ∈ ent (Ut m h j)) ∧
    ((h.getD j default).x = (h.getD j default).y + 1 →
      ex (m := m) (h := h) j ∈ ent (Ut m h j) ∧ ex (m := m) (h := h) j ∉ ent (Ut m h (j + 1)) ∧
      ∀ z, z ∈ ent (Ut m h j) ↔ z = ex (m := m) (h := h) j ∨ z ∈ ent (Ut m h (j + 1))) := by
  obtain ⟨hw, hd, hm0, hred, hent⟩ := Ut_inv hh hm j hj.le
  rcases Ut_step hh hm j hj with ⟨hl, hU, -⟩ | ⟨hu, k, hk, hU⟩ | ⟨hdn, k, hk, hU, hx⟩
  · exact ⟨fun _ => by rw [hU], fun h1 => by omega, fun h1 => by omega⟩
  · refine ⟨fun h1 => by omega, fun _ z => ?_, fun h1 => by omega⟩
    rw [hU]; exact (addAt_spec _ _ j hw hd hent hk).2.2.1 z
  · refine ⟨fun h1 => by omega, fun h1 => by omega, fun _ => ?_⟩
    obtain ⟨-, -, i3, i4, -, -⟩ := ins_unins _ _ hw hd hk
    simp only [ex, hx, hU]
    refine ⟨?_, i3, fun z => ?_⟩
    · have := mem_ent_ins (unins (Ut m h j) k).1 (unins (Ut m h j) k).2 (unins (Ut m h j) k).2
      rw [i4] at this; exact this.2 (Or.inl rfl)
    · have := mem_ent_ins (unins (Ut m h j) k).1 (unins (Ut m h j) k).2 z
      rw [i4] at this; exact this

lemma Ut_top : Ut m h r = [] := by
  obtain ⟨hw, -, hm0, hred, -⟩ := Ut_inv hh hm r le_rfl
  have hr0 : red m (Ut m h r) = red m [] := by
    rw [hred, red_nil, hh.ret]
  have hall := red_inj (T := Ut m h r) (T' := []) hw trivial hm0 (by simp [rlen_nil]) hr0
  cases hU : Ut m h r with
  | nil => rfl
  | cons A rest =>
    exfalso
    have := hall 0; rw [hU, rlen_cons_zero, rlen_nil] at this
    have hA := (WF_cons (hU ▸ hw)).1
    exact absurd this (Finset.card_ne_zero.2 hA)

/-- Every entry was added by an up step. -/
lemma ent_up : ∀ t ≤ r, ∀ z ∈ ent (Ut m h t), z < t ∧ (h.getD z default).y = (h.getD z default).x + 1 := by
  intro t
  induction t with
  | zero => intro _ z hz; simp [Ut, ent] at hz
  | succ t ih =>
    intro ht z hz
    obtain ⟨e1, e2, e3⟩ := ent_step hh hm t (by omega)
    rcases Ut_step hh hm t (by omega) with ⟨hl, -, -⟩ | ⟨hu, -⟩ | ⟨hdn, -⟩
    · rw [e1 hl] at hz; have := ih (by omega) z hz; exact ⟨by omega, this.2⟩
    · rcases (e2 hu z).1 hz with rfl | hz'
      · exact ⟨by omega, hu⟩
      · have := ih (by omega) z hz'; exact ⟨by omega, this.2⟩
    · have hz' := ((e3 hdn).2.2 z).2 (Or.inr hz)
      have := ih (by omega) z hz'; exact ⟨by omega, this.2⟩

/-- Once a letter leaves, it never comes back. -/
lemma never_back {z t : ℕ} (hzt : z < t) (ht : t ≤ r) (hz : z ∉ ent (Ut m h t)) :
    ∀ t', t ≤ t' → t' ≤ r → z ∉ ent (Ut m h t') := by
  intro t' htt'
  induction t', htt' using Nat.le_induction with
  | base => intro _; exact hz
  | succ t' htt' ih =>
    intro ht'
    obtain ⟨e1, e2, e3⟩ := ent_step hh hm t' (by omega)
    rcases Ut_step hh hm t' (by omega) with ⟨hl, -, -⟩ | ⟨hu, -⟩ | ⟨hdn, -⟩
    · rw [e1 hl]; exact ih (by omega)
    · rw [e2 hu]; rintro (h1 | h1)
      · omega
      · exact ih (by omega) h1
    · intro h1; exact ih (by omega) (((e3 hdn).2.2 z).2 (Or.inr h1))

end Kinds

/-! ## The reconstructed involution -/

section Recon

variable {r : ℕ} {h : List Event} (hh : RW m r h) (hm : 0 < m)

/-- The right endpoint whose step extracts `z`. -/
noncomputable def partner (m r : ℕ) (h : List Event) (z : ℕ) : ℕ :=
  if hex : ∃ b, z < b ∧ b < r ∧ z ∉ ent (Ut m h (b + 1)) then Nat.find hex else z

/-- **The reconstructed involution.** -/
noncomputable def gR (m r : ℕ) (h : List Event) (j : ℕ) : ℕ :=
  if j < r then
    (if (h.getD j default).x = (h.getD j default).y then j
     else if (h.getD j default).x = (h.getD j default).y + 1 then ex (m := m) (h := h) j
     else partner m r h j)
  else j

lemma gR_loop {j : ℕ} (hj : j < r) (hl : (h.getD j default).x = (h.getD j default).y) : gR m r h j = j := by
  unfold gR; rw [if_pos hj, if_pos hl]

lemma gR_down {j : ℕ} (hj : j < r) (hl : ¬ (h.getD j default).x = (h.getD j default).y)
    (hd : (h.getD j default).x = (h.getD j default).y + 1) : gR m r h j = ex (m := m) (h := h) j := by
  unfold gR; rw [if_pos hj, if_neg hl, if_pos hd]

lemma gR_up {j : ℕ} (hj : j < r) (hl : ¬ (h.getD j default).x = (h.getD j default).y)
    (hd : ¬ (h.getD j default).x = (h.getD j default).y + 1) : gR m r h j = partner m r h j := by
  unfold gR; rw [if_pos hj, if_neg hl, if_neg hd]

include hh hm

lemma partner_spec {z : ℕ} (hz : z < r) (hu : (h.getD z default).y = (h.getD z default).x + 1) :
    z < partner m r h z ∧ partner m r h z < r ∧
      (h.getD (partner m r h z) default).x = (h.getD (partner m r h z) default).y + 1 ∧
      ex (m := m) (h := h) (partner m r h z) = z := by
  have hzin : z ∈ ent (Ut m h (z + 1)) := ((ent_step hh hm z hz).2.1 hu z).2 (Or.inl rfl)
  have hz1 : z + 1 < r := by
    rcases Nat.lt_or_ge (z + 1) r with h1 | h1
    · exact h1
    · have : z + 1 = r := by omega
      rw [this, Ut_top hh hm] at hzin; simp [ent] at hzin
  have hex : ∃ b, z < b ∧ b < r ∧ z ∉ ent (Ut m h (b + 1)) :=
    ⟨r - 1, by omega, by omega, by rw [show r - 1 + 1 = r by omega, Ut_top hh hm]; simp [ent]⟩
  have hp : partner m r h z = Nat.find hex := by simp [partner, hex]
  obtain ⟨hb1, hb2, hb3⟩ := Nat.find_spec hex
  set b := Nat.find hex
  have hzb : z ∈ ent (Ut m h b) := by
    rcases Nat.lt_or_ge (z + 1) b with h1 | h1
    · have := Nat.find_min hex (show b - 1 < b by omega)
      push_neg at this
      have h2 := this (by omega) (by omega)
      rwa [show b - 1 + 1 = b by omega] at h2
    · rwa [show b = z + 1 by omega]
  rw [hp]
  obtain ⟨e1, e2, e3⟩ := ent_step hh hm b hb2
  rcases Ut_step hh hm b hb2 with ⟨hl, -, -⟩ | ⟨hu', -⟩ | ⟨hdn, -⟩
  · exact absurd (by rw [e1 hl]; exact hzb) hb3
  · exact absurd ((e2 hu' z).2 (Or.inr hzb)) hb3
  · refine ⟨hb1, hb2, hdn, ?_⟩
    rcases ((e3 hdn).2.2 z).1 hzb with h1 | h1
    · exact h1.symm
    · exact absurd h1 hb3

lemma partner_unique {b : ℕ} (hb : b < r) (hd : (h.getD b default).x = (h.getD b default).y + 1) :
    partner m r h (ex (m := m) (h := h) b) = b := by
  obtain ⟨e1, e2, e3⟩ := ent_step hh hm b hb
  obtain ⟨hin, hout, -⟩ := e3 hd
  have hzb := (ent_up hh hm b hb.le _ hin).1
  have hex : ∃ b', ex (m := m) (h := h) b < b' ∧ b' < r ∧ ex (m := m) (h := h) b ∉ ent (Ut m h (b' + 1)) :=
    ⟨b, hzb, hb, hout⟩
  simp only [partner, hex, dif_pos]
  apply le_antisymm (Nat.find_min' hex ⟨hzb, hb, hout⟩)
  by_contra hlt; push_neg at hlt
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  exact never_back hh hm (by omega) (by omega) h3 b (by omega) hb.le hin

lemma kinds (j : ℕ) (hj : j < r) :
    (h.getD j default).x = (h.getD j default).y ∨ (h.getD j default).y = (h.getD j default).x + 1 ∨
      (h.getD j default).x = (h.getD j default).y + 1 := by
  rcases Ut_step hh hm j hj with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

/-- **The reconstruction is an involution.** -/
theorem gR_inv : Inv (gR m r h) r := by
  intro j hj
  have hkind := kinds hh hm j hj
  simp only [gR, if_pos hj]
  by_cases hl : (h.getD j default).x = (h.getD j default).y
  · simp only [if_pos hl]; exact ⟨hj, by simp [gR, hj, hl]⟩
  · simp only [if_neg hl]
    by_cases hd : (h.getD j default).x = (h.getD j default).y + 1
    · simp only [if_pos hd]
      obtain ⟨hin, -, -⟩ := (ent_step hh hm j hj).2.2 hd
      obtain ⟨hzj, hzu⟩ := ent_up hh hm j hj.le _ hin
      have hz : ex (m := m) (h := h) j < r := by omega
      refine ⟨hz, ?_⟩
      simp only [gR, if_pos hz, if_neg (show ¬ (h.getD (ex (m := m) (h := h) j) default).x =
        (h.getD (ex (m := m) (h := h) j) default).y by omega),
        if_neg (show ¬ (h.getD (ex (m := m) (h := h) j) default).x =
        (h.getD (ex (m := m) (h := h) j) default).y + 1 by omega)]
      exact partner_unique hh hm hj hd
    · simp only [if_neg hd]
      have hu : (h.getD j default).y = (h.getD j default).x + 1 := by omega
      obtain ⟨h1, h2, h3, h4⟩ := partner_spec hh hm hj hu
      refine ⟨h2, ?_⟩
      simp only [gR, if_pos h2, if_neg (show ¬ (h.getD (partner m r h j) default).x =
        (h.getD (partner m r h j) default).y by omega), if_pos h3]
      exact h4

/-- **The tableaux of the reconstruction are the reconstructed tableaux.** -/
theorem T_gR : ∀ d ≤ r, T (gR m r h) r (r - d) = Ut m h (r - d) := by
  have hg := gR_inv hh hm
  intro d
  induction d with
  | zero => intro _; rw [Nat.sub_zero, T_top, Ut_top hh hm]
  | succ d ih =>
    intro hd
    have hj : r - (d + 1) < r := by omega
    set j := r - (d + 1)
    have hj1 : j + 1 = r - d := by omega
    have ih' := ih (by omega); rw [← hj1] at ih'
    obtain ⟨hs1, hs2, hs3⟩ := T_step hg j hj
    obtain ⟨hw, hd', -, -, hent⟩ := Ut_inv hh hm j hj.le
    rcases Ut_step hh hm j hj with ⟨hl, hU, -⟩ | ⟨hu, k, hk, hU⟩ | ⟨hdn, k, hk, hU, hx⟩
    · rw [hs1 (gR_loop hj hl), ih', hU]
    · have hne : ¬ (h.getD j default).x = (h.getD j default).y := by omega
      have hne2 : ¬ (h.getD j default).x = (h.getD j default).y + 1 := by omega
      have : gR m r h j = partner m r h j := gR_up hj hne hne2
      have hgt : j < gR m r h j := by rw [this]; exact (partner_spec hh hm hj hu).1
      rw [hs3 hgt, ih', hU]
      exact (addAt_spec _ _ j hw hd' hent hk).2.2.2.2
    · have hne : ¬ (h.getD j default).x = (h.getD j default).y := by omega
      have : gR m r h j = ex (m := m) (h := h) j := gR_down hj hne hdn
      have hin := ((ent_step hh hm j hj).2.2 hdn).1
      have hlt : gR m r h j < j := by rw [this]; exact (ent_up hh hm j hj.le _ hin).1
      rw [hs2 hlt, ih', hU, this]
      simp only [ex, hx]
      exact (ins_unins _ _ hw hd' hk).2.2.2.1

lemma T_gR' (j : ℕ) (hj : j ≤ r) : T (gR m r h) r j = Ut m h j := by
  have := T_gR hh hm (r - j) (by omega); rwa [show r - (r - j) = j by omega] at this

/-- **The reconstruction has no long decreasing subsequence.** -/
theorem gR_noDS : ¬ DS (gR m r h) r (2 * m + 1) := by
  have hg := gR_inv hh hm
  rw [noDS_iff hg m]
  intro j hj
  rw [row0_eq, T_gR' hh hm j hj]
  refine ⟨(Ut_inv hh hm j hj).2.2.1, fun hjr hfix => ?_⟩
  rcases Ut_step hh hm j hjr with ⟨-, -, h0⟩ | ⟨hu, -⟩ | ⟨hdn, -⟩
  · exact h0
  · have := (partner_spec hh hm hjr hu).1
    have hne : ¬ (h.getD j default).x = (h.getD j default).y := by omega
    have hne2 : ¬ (h.getD j default).x = (h.getD j default).y + 1 := by omega
    rw [gR_up hjr hne hne2] at hfix; omega
  · have hne : ¬ (h.getD j default).x = (h.getD j default).y := by omega
    have hin := ((ent_step hh hm j hjr).2.2 hdn).1
    have := (ent_up hh hm j hjr.le _ hin).1
    rw [gR_down hjr hne hdn] at hfix; omega

omit hh hm in
lemma ev_eta (e : Event) (hb : e.blue = false) : (⟨false, e.x, e.y⟩ : Event) = e := by
  cases e; simp_all

/-- **The walk of the reconstruction is the walk.** -/
theorem Phi_gR : Phi m (gR m r h) r = h := by
  apply List.ext_getElem (by rw [Phi_length, hh.len])
  intro j h1 h2
  have hj : j < r := by rw [Phi_length] at h1; exact h1
  rw [Phi_get, T_gR' hh hm j hj.le, T_gR' hh hm (j + 1) hj, (Ut_inv hh hm j hj.le).2.2.2.1,
    (Ut_inv hh hm (j + 1) hj).2.2.2.1, states_succ _ _ j h2]
  have hl := hh.legal j h2
  have hb := hh.red _ (List.getElem_mem h2)
  obtain ⟨hmx, hloop | ⟨hadj, hmy⟩⟩ := hl
  · have hxy : h[j].x = h[j].y := hloop.1.trans hloop.2.symm
    rw [next_loop' hxy, evOf_same, ← ev_eta _ hb, hloop.1, hloop.2]
  · have hxy := adj_ne hadj
    simp only [mover, hb, Bool.false_eq_true, if_false] at hmx hmy
    have : (Event.next (states (stdStart m) h j) h[j]).1 = moveR (states (stdStart m) h j).1 h[j].x h[j].y := by
      simp [Event.next, hxy, hb]
    rw [this, evOf_move hmx hmy hxy, ev_eta _ hb]

end Recon

/-! ## Counting: Lemma 2 -/

/-- A function on `Fin r` as a function on `ℕ`. -/
def ext {r : ℕ} (f : Fin r → Fin r) (i : ℕ) : ℕ := if h : i < r then (f ⟨i, h⟩).val else i

/-- Involutions of `Fin r` with no decreasing subsequence of length `2m+1`. -/
noncomputable def InvSet (m r : ℕ) : Finset (Fin r → Fin r) :=
  Finset.univ.filter fun f => (∀ i, f (f i) = i) ∧ ¬ DS (ext f) r (2 * m + 1)

/-- Closed walks of length `r` of the `m` red walkers with wall loops. -/
noncomputable def RedSet (m r : ℕ) : Finset (List Event) :=
  (listsOf (evSet (m + r + 1)) r).filter fun h =>
    (∀ e ∈ h, e.blue = false) ∧ Legal (stdStart m) h ∧ states (stdStart m) h r = stdStart m

lemma Bl_congr {g g' : ℕ → ℕ} {r : ℕ} (hgg : ∀ i < r, g i = g' i) (j : ℕ) : Bl g r j = Bl g' r j := by
  unfold Bl; apply List.filter_congr; intro b hb
  simp at hb; rw [hgg b hb]

lemma T_congr {g g' : ℕ → ℕ} {r : ℕ} (hgg : ∀ i < r, g i = g' i) (j : ℕ) : T g r j = T g' r j := by
  unfold T W; rw [Bl_congr hgg]; congr 1
  apply List.map_congr_left; intro b hb; rw [mem_Bl] at hb; exact hgg b hb.1

lemma Phi_congr {g g' : ℕ → ℕ} {r : ℕ} (hgg : ∀ i < r, g i = g' i) : Phi m g r = Phi m g' r := by
  unfold Phi; simp only [T_congr hgg]

lemma DS_congr {g g' : ℕ → ℕ} {r : ℕ} (hgg : ∀ i < r, g i = g' i) (L : ℕ) : DS g r L ↔ DS g' r L := by
  unfold DS
  constructor <;> rintro ⟨s, h1, h2, h3, h4⟩ <;> refine ⟨s, h1, h2, ?_, h4⟩
  · rwa [List.map_congr_left (fun i hi => (hgg i (h2 i hi)).symm)]
  · rwa [List.map_congr_left (fun i hi => hgg i (h2 i hi))]

lemma inv_ext {r : ℕ} (f : Fin r → Fin r) (hf : ∀ i, f (f i) = i) : Inv (ext f) r := by
  intro i hi
  simp only [ext, dif_pos hi, (f ⟨i, hi⟩).isLt, Fin.eta, hf]
  exact ⟨trivial, rfl⟩

/-- **Lemma 2.** For `m ≥ 1`, involutions of `{0, …, r-1}` with no decreasing subsequence of length `2m+1` are
equinumerous with closed walks of length `r` of `m` folded walkers with wall loops. -/
theorem card_inv_eq (m r : ℕ) (hm : 0 < m) : (InvSet m r).card = (RedSet m r).card := by
  refine Finset.card_bij (fun f _ => Phi m (ext f) r) ?_ ?_ ?_
  · intro f hf
    simp only [InvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hg := inv_ext f hf.1
    obtain ⟨hl, hs, hb⟩ := Phi_spec hg hf.2 hm
    simp only [RedSet, Finset.mem_filter, mem_listsOf, Phi_length]
    refine ⟨⟨trivial, fun e he => ?_⟩, hb, hl, by rw [hs r le_rfl, T_top, red_nil]⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
    rw [mem_evSet]; have := hist_bound hl t ht; rwa [Phi_length] at this
  · intro f hf f' hf' heq
    simp only [InvSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf hf'
    have := Phi_inj (inv_ext f hf.1) (inv_ext f' hf'.1) hf.2 hf'.2 hm heq
    funext i; apply Fin.ext
    have h1 := this i.val i.isLt
    unfold ext at h1; rw [dif_pos i.isLt, dif_pos i.isLt] at h1; exact h1
  · intro h hh
    simp only [RedSet, Finset.mem_filter, mem_listsOf] at hh
    obtain ⟨⟨hlen, -⟩, hb, hl, hret⟩ := hh
    have hRW : RW m r h := ⟨hlen, hb, hl, hret⟩
    have hg := gR_inv hRW hm
    let f : Fin r → Fin r := fun i => ⟨gR m r h i, (hg i.val i.isLt).1⟩
    have hext : ∀ i < r, ext f i = gR m r h i := fun i hi => by simp [ext, hi, f]
    refine ⟨f, ?_, ?_⟩
    · simp only [InvSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i => Fin.ext (by simp only [f]; exact (hg i.val i.isLt).2), ?_⟩
      rw [DS_congr hext]; exact gR_noDS hRW hm
    · rw [Phi_congr hext]; exact Phi_gR hRW hm

end Enc
end WilfInvolution

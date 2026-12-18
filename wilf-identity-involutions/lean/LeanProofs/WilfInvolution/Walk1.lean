import LeanProofs.WilfInvolution.Encode
import LeanProofs.WilfInvolution.Signature

/-!
# Wilf's identity, Section 2: tableaux as `m` folded walkers

A tableau with at most `m` columns is recorded by its column lengths `cv T c` (`c < m`). Walker `c` stands at
`cv T c + (m - 1 - c)`; these positions are distinct. Adding a cell in column `c` moves walker `c` up by one,
removing one moves it down, and a walker can stand at the wall `0` exactly when the first row is shorter than `m`
(`red_zero_iff`). The red state `red m T` determines the shape (`red_inj`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution
namespace Enc

open Classical RS

/-- Length of column `c`: the number of rows longer than `c`. -/
noncomputable def cv (T : Tab) (c : ℕ) : ℕ := ((Finset.range T.length).filter fun i => c < rlen T i).card

lemma cv_cons (A : Finset ℕ) (rest : Tab) (c : ℕ) :
    cv (A :: rest) c = (if c < A.card then 1 else 0) + cv rest c := by
  unfold cv
  rw [Finset.card_filter, Finset.card_filter, List.length_cons, Finset.sum_range_succ']
  simp only [rlen_cons_succ, rlen_cons_zero]; rw [add_comm]; congr

lemma cv_nil (c : ℕ) : cv [] c = 0 := by simp [cv]

lemma rlen_le_head : ∀ (T : Tab), WF T → ∀ i, rlen T i ≤ rlen T 0
  | T, hw, 0 => le_rfl
  | T, hw, i + 1 => (rlen_mono T hw i).trans (rlen_le_head T hw i)

/-- **Column `c` consists of the first `cv T c` rows.** -/
theorem lt_cv_iff : ∀ (T : Tab), WF T → ∀ c i, i < cv T c ↔ c < rlen T i
  | [], _, c, i => by simp [cv_nil, rlen_nil]
  | A :: rest, hw, c, i => by
    obtain ⟨-, -, hw'⟩ := WF_cons hw
    rw [cv_cons]
    by_cases hc : c < A.card
    · rw [if_pos hc]
      cases i with
      | zero => simp [rlen_cons_zero, hc]
      | succ i => rw [rlen_cons_succ, ← lt_cv_iff rest hw' c i]; omega
    · rw [if_neg hc, zero_add]
      -- every row of `rest` is at most as long as `A`
      have h0 : cv rest c = 0 := by
        by_contra hne
        have := (lt_cv_iff rest hw' c 0).1 (by omega)
        have h1 := rlen_le_head (A :: rest) hw 1
        rw [rlen_cons_succ, rlen_cons_zero] at h1; omega
      rw [h0]
      constructor
      · intro h; omega
      · intro h
        have := rlen_le_head (A :: rest) hw i
        rw [rlen_cons_zero] at this; omega

lemma cv_anti (T : Tab) {c c' : ℕ} (h : c ≤ c') : cv T c' ≤ cv T c :=
  Finset.card_le_card (fun i hi => by simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩)

lemma cv_le_length (T : Tab) (c : ℕ) : cv T c ≤ T.length := by
  unfold cv; exact (Finset.card_filter_le _ _).trans (by simp)

lemma cv_range (T : Tab) (c N : ℕ) (hN : T.length ≤ N) :
    cv T c = ((Finset.range N).filter fun i => c < rlen T i).card := by
  unfold cv; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨-, h2⟩; exact ⟨lt_length_of_rlen_pos (by omega), h2⟩

/-- **Removing one cell in column `c` lowers column `c` by one.** -/
lemma cv_step {T T' : Tab} {k : ℕ} (h : ∀ i, rlen T' i + (if i = k then 1 else 0) = rlen T i) (c' : ℕ) :
    cv T c' = cv T' c' + if c' = rlen T' k then 1 else 0 := by
  have hlen : T'.length ≤ T.length + T'.length := by omega
  rw [cv_range T c' (T.length + T'.length) (by omega), cv_range T' c' (T.length + T'.length) hlen]
  have hk : k < T.length := lt_length_of_rlen_pos (by have := h k; simp at this; omega)
  have hkm : k ∈ Finset.range (T.length + T'.length) := Finset.mem_range.2 (by omega)
  have hs : ∑ i ∈ (Finset.range (T.length + T'.length)).erase k, (if c' < rlen T i then 1 else 0) =
      ∑ i ∈ (Finset.range (T.length + T'.length)).erase k, (if c' < rlen T' i then 1 else 0) :=
    Finset.sum_congr rfl (fun i hi => by rw [← h i, if_neg (Finset.ne_of_mem_erase hi), add_zero])
  have hkk := h k; rw [if_pos rfl] at hkk
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ hkm, ← Finset.add_sum_erase _ _ hkm, hs,
    ← hkk]
  split_ifs <;> omega

/-! ## Walkers -/

variable (m : ℕ)

/-- The red walkers of a tableau. -/
noncomputable def red (T : Tab) : ℕ → Bool := fun z => decide (∃ c < m, cv T c + (m - 1 - c) = z)

/-- Walker positions of an arbitrary column-length vector. -/
noncomputable def redv (a : ℕ → ℕ) : ℕ → Bool := fun z => decide (∃ c < m, a c + (m - 1 - c) = z)

variable {m}

lemma pos_strict {a : ℕ → ℕ} (ha : ∀ c c', c ≤ c' → c' < m → a c' ≤ a c) {c c' : ℕ} (hcc : c < c') (hc' : c' < m) :
    a c' + (m - 1 - c') < a c + (m - 1 - c) := by
  have := ha c c' hcc.le hc'; omega

lemma pos_inj {a : ℕ → ℕ} (ha : ∀ c c', c ≤ c' → c' < m → a c' ≤ a c) {c c' : ℕ} (hc : c < m) (hc' : c' < m)
    (h : a c + (m - 1 - c) = a c' + (m - 1 - c')) : c = c' := by
  rcases lt_trichotomy c c' with h1 | h1 | h1
  · have := pos_strict ha h1 hc'; omega
  · exact h1
  · have := pos_strict ha h1 hc; omega

/-- **One walker steps up** when one column grows by one. -/
theorem redv_up {a a' : ℕ → ℕ} (ha : ∀ c c', c ≤ c' → c' < m → a c' ≤ a c)
    (ha' : ∀ c c', c ≤ c' → c' < m → a' c' ≤ a' c) {c : ℕ} (hc : c < m)
    (hstep : ∀ c', a' c' = a c' + if c' = c then 1 else 0) :
    redv m a' = moveR (redv m a) (a c + (m - 1 - c)) (a c + (m - 1 - c) + 1) ∧
      redv m a (a c + (m - 1 - c)) = true ∧ redv m a (a c + (m - 1 - c) + 1) = false := by
  have hac : a' c = a c + 1 := by rw [hstep]; simp
  have hne : ∀ c', c' ≠ c → a' c' = a c' := fun c' h => by rw [hstep, if_neg h, add_zero]
  refine ⟨funext fun z => ?_, by simp [redv]; exact ⟨c, hc, rfl⟩, ?_⟩
  · rw [moveR_apply]
    simp only [redv]
    split_ifs with h1 h2
    · rw [decide_eq_true_iff]; exact ⟨c, hc, by rw [hac, h1]; omega⟩
    · rw [decide_eq_false_iff_not]; rintro ⟨c', hc', hz⟩
      by_cases hcc : c' = c
      · rw [hcc, hac] at hz; omega
      · rw [hne c' hcc] at hz; exact hcc (pos_inj ha hc' hc (hz.trans h2))
    · rw [decide_eq_decide]; constructor
      · rintro ⟨c', hc', hz⟩
        by_cases hcc : c' = c
        · rw [hcc, hac] at hz; exact absurd (by omega : z = a c + (m - 1 - c) + 1) h1
        · exact ⟨c', hc', by rw [← hne c' hcc]; exact hz⟩
      · rintro ⟨c', hc', hz⟩
        by_cases hcc : c' = c
        · rw [hcc] at hz; exact absurd hz.symm h2
        · exact ⟨c', hc', by rw [hne c' hcc]; exact hz⟩
  · simp only [redv, decide_eq_false_iff_not]; rintro ⟨c', hc', hz⟩
    by_cases hcc : c' = c
    · rw [hcc] at hz; omega
    · have h := hne c' hcc; rw [← h] at hz
      have := pos_inj ha' hc' hc (hz.trans (by rw [hac]; omega)); exact hcc this

lemma red_eq_redv (T : Tab) : red m T = redv m (cv T) := rfl

lemma cv_anti' (T : Tab) : ∀ c c', c ≤ c' → c' < m → cv T c' ≤ cv T c := fun c c' h _ => cv_anti T h

/-- **A walker stands at the wall exactly when the first row is shorter than `m`.** -/
theorem red_zero_iff (T : Tab) (hw : WF T) (hm : 0 < m) : red m T 0 = true ↔ rlen T 0 < m := by
  simp only [red, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, h0⟩
    have hc' : c = m - 1 := by omega
    have : cv T c = 0 := by omega
    by_contra hge; push_neg at hge
    have := (lt_cv_iff T hw c 0).2 (by omega); omega
  · intro h
    refine ⟨m - 1, by omega, ?_⟩
    have : ¬ 0 < cv T (m - 1) := fun h1 => by have := (lt_cv_iff T hw (m - 1) 0).1 h1; omega
    omega

/-- The shape from the column lengths. -/
lemma rlen_eq_card (T : Tab) (hw : WF T) (hm : rlen T 0 ≤ m) (i : ℕ) :
    rlen T i = ((Finset.range m).filter fun c => i < cv T c).card := by
  have : (Finset.range m).filter (fun c => i < cv T c) = Finset.range (rlen T i) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_range, lt_cv_iff T hw]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨lt_of_lt_of_le h ((rlen_le_head T hw i).trans hm), h⟩
  rw [this, Finset.card_range]

/-- **The walkers determine the shape.** -/
theorem red_inj {T T' : Tab} (hw : WF T) (hw' : WF T') (hm : rlen T 0 ≤ m) (hm' : rlen T' 0 ≤ m)
    (h : red m T = red m T') (i : ℕ) : rlen T i = rlen T' i := by
  -- the walker vectors agree, by the injectivity of configurations on ℤ
  let a : Fin m → ℤ := fun c => (cv T c : ℤ)
  let b : Fin m → ℤ := fun c => (cv T' c : ℤ)
  have ha : Antitone a := fun c c' hcc => by simp only [a]; exact_mod_cast cv_anti T hcc
  have hb : Antitone b := fun c c' hcc => by simp only [b]; exact_mod_cast cv_anti T' hcc
  have hconf : conf m a = conf m b := by
    funext z
    unfold conf
    rw [decide_eq_decide]
    simp only [ppos, a, b]
    by_cases hz : z < 0
    · constructor <;> rintro ⟨c, hc⟩ <;> omega
    · have hz' := congrFun h z.toNat
      simp only [red, decide_eq_decide] at hz'
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨c', hc', hc''⟩ := hz'.1 ⟨c.val, c.isLt, by omega⟩
        exact ⟨⟨c', hc'⟩, by simp only; omega⟩
      · rintro ⟨c, hc⟩
        obtain ⟨c', hc', hc''⟩ := hz'.2 ⟨c.val, c.isLt, by omega⟩
        exact ⟨⟨c', hc'⟩, by simp only; omega⟩
  have hab := conf_inj ha hb hconf
  have hcv : ∀ c < m, cv T c = cv T' c := fun c hc => by
    have := congrFun hab ⟨c, hc⟩; simp only [a, b] at this; exact_mod_cast this
  rw [rlen_eq_card T hw hm, rlen_eq_card T' hw' hm']
  congr 1; apply Finset.filter_congr; intro c hc; rw [hcv c (Finset.mem_range.1 hc)]

lemma moveR_inv {R : ℕ → Bool} {x y : ℕ} (hx : R x = true) (hy : R y = false) (hxy : x ≠ y) :
    moveR (moveR R x y) y x = R := by
  funext z; simp only [moveR_apply]
  split_ifs with h1 h2 h3 h4 <;> simp_all

/-- **Adding a cell at an addable row moves one walker up.** -/
theorem red_add {T : Tab} {k a : ℕ} (hw : WF T) (hd : Disj T) (ha : ∀ z ∈ ent T, z < a) (hk : Addable T k)
    (hc : rlen T k < m) :
    red m (addAt T k a) = moveR (red m T) (cv T (rlen T k) + (m - 1 - rlen T k)) (cv T (rlen T k) + (m - 1 - rlen T k) + 1) ∧
      red m T (cv T (rlen T k) + (m - 1 - rlen T k)) = true ∧
      red m T (cv T (rlen T k) + (m - 1 - rlen T k) + 1) = false := by
  obtain ⟨-, -, -, h4, -⟩ := addAt_spec T k a hw hd ha hk
  have hcv := cv_step (T := addAt T k a) (T' := T) (k := k) (fun i => by rw [h4 i]) 
  exact redv_up (cv_anti' T) (cv_anti' (addAt T k a)) hc (fun c' => by rw [hcv c'])

/-- **Reverse bumping at a corner moves one walker down.** -/
theorem red_ext {T : Tab} {k : ℕ} (hw : WF T) (hd : Disj T) (hk : Corner T k) (hm : rlen T 0 ≤ m) :
    let T' := (unins T k).1
    let q := cv T' (rlen T' k) + (m - 1 - rlen T' k)
    red m T' = moveR (red m T) (q + 1) q ∧ red m T (q + 1) = true ∧ red m T q = false := by
  intro T' q
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := ins_unins T k hw hd hk
  have hr := rlen_ins T' (unins T k).2 i2 i3
  rw [i4, i5] at hr
  have hcv := cv_step (T := T) (T' := T') (k := k) (fun i => by rw [hr i])
  have hc : rlen T' k < m := by
    have h1 := hr k; rw [if_pos rfl] at h1
    have := rlen_le_head T hw k; omega
  obtain ⟨h1, h2, h3⟩ := redv_up (m := m) (cv_anti' T') (cv_anti' T) hc (fun c' => by rw [hcv c'])
  rw [← red_eq_redv, ← red_eq_redv] at h1
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; exact (moveR_inv (R := red m T') h2 h3 (by omega)).symm
  · rw [h1, moveR_y]
  · rw [h1, moveR_x (by omega)]

/-! ## Every legal walker move is a tableau step -/

/-- **An up move is adding a cell** at row `k = cv T c`. -/
theorem up_is_add {T : Tab} (hw : WF T) {x : ℕ} (hx : red m T x = true) (hx1 : red m T (x + 1) = false) :
    ∃ c < m, x = cv T c + (m - 1 - c) ∧ Addable T (cv T c) ∧ rlen T (cv T c) = c := by
  simp only [red, decide_eq_true_eq] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  have hle : rlen T (cv T c) ≤ c := by
    by_contra h; push_neg at h; have := (lt_cv_iff T hw c (cv T c)).2 h; omega
  have hge : c ≤ rlen T (cv T c) := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · omega
    · have hne : cv T (c - 1) ≠ (cv T c) := by
        intro he
        have : red m T (cv T c + (m - 1 - c) + 1) = true := by
          simp only [red, decide_eq_true_eq]; exact ⟨c - 1, by omega, by rw [he]; omega⟩
        rw [hx1] at this; exact absurd this (by simp)
      have := cv_anti T (show c - 1 ≤ c by omega)
      have hk : (cv T c) < cv T (c - 1) := by omega
      have := (lt_cv_iff T hw (c - 1) (cv T c)).1 hk; omega
  refine ⟨c, hc, rfl, ⟨cv_le_length T c, ?_⟩, by omega⟩
  rcases Nat.eq_zero_or_pos (cv T c) with h0 | h0
  · left; exact h0
  · right
    have := (lt_cv_iff T hw c (cv T c - 1)).1 (by omega); omega

/-- **A down move is reverse bumping** at the corner row `cv T c - 1`. -/
theorem down_is_ext {T : Tab} (hw : WF T) (hm : rlen T 0 ≤ m) {x : ℕ} (hx : red m T x = true) (hx0 : 1 ≤ x)
    (hx1 : red m T (x - 1) = false) :
    ∃ c < m, x = cv T c + (m - 1 - c) ∧ 1 ≤ cv T c ∧ Corner T (cv T c - 1) ∧ rlen T (cv T c - 1) = c + 1 := by
  simp only [red, decide_eq_true_eq] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  have hpos : 1 ≤ cv T c := by
    by_cases hcm : c + 1 < m
    · by_contra h0; push_neg at h0
      have hz : cv T c = 0 := by omega
      have : cv T (c + 1) = 0 := by have := cv_anti T (show c ≤ c + 1 by omega); omega
      have : red m T (cv T c + (m - 1 - c) - 1) = true := by
        simp only [red, decide_eq_true_eq]; exact ⟨c + 1, hcm, by omega⟩
      rw [hx1] at this; exact absurd this (by simp)
    · omega
  have h1 : c < rlen T (cv T c - 1) := (lt_cv_iff T hw c (cv T c - 1)).1 (by omega)
  have h2 : rlen T ((cv T c - 1) + 1) ≤ c := by
    by_contra h; push_neg at h; have := (lt_cv_iff T hw c ((cv T c - 1) + 1)).2 h; omega
  have h3 : rlen T (cv T c - 1) ≤ c + 1 := by
    by_cases hcm : c + 1 < m
    · have hne : cv T (c + 1) ≠ cv T c := by
        intro he
        have : red m T (cv T c + (m - 1 - c) - 1) = true := by
          simp only [red, decide_eq_true_eq]; exact ⟨c + 1, hcm, by rw [he]; omega⟩
        rw [hx1] at this; exact absurd this (by simp)
      have := cv_anti T (show c ≤ c + 1 by omega)
      by_contra h; push_neg at h
      have := (lt_cv_iff T hw (c + 1) (cv T c - 1)).2 h; omega
    · have := rlen_le_head T hw (cv T c - 1); omega
  exact ⟨c, hc, rfl, hpos, corner_of_rlen (by omega) (by omega), by omega⟩

/-- **A wall loop needs a short first row.** -/
lemma loop_short (T : Tab) (hw : WF T) (hm : 0 < m) (h : red m T 0 = true) : rlen T 0 < m :=
  (red_zero_iff T hw hm).1 h

end Enc
end WilfInvolution

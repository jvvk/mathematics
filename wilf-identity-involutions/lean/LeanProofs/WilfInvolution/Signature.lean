import LeanProofs.WilfInvolution.Count
import LeanProofs.WilfInvolution.Sort

/-!
# Wilf's identity, Section 6: particle walks as signature walks

A signature `a : Fin k → ℤ` (weakly decreasing) places `k` particles at `p a i = a i + (m - 1 - i)`, strictly
decreasing in `i`. A unit move of particle `i` is a step `± e i` of the signature, legal exactly when the target point
is empty. Hence the closed particle walks of length `L` from `conf 0 = Qm m` (with `k = 2m`) are counted by
`∑_w cnt 0 w 0`, and Section 6 (`closed_walks_sorted`) applies.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution

open Classical

variable {k : ℕ} (m : ℕ)

/-- Position of particle `i`. -/
def ppos (a : Fin k → ℤ) (i : Fin k) : ℤ := a i + ((m : ℤ) - 1 - i.val)

/-- The configuration of a signature. -/
noncomputable def conf (a : Fin k → ℤ) : UState := fun z => decide (∃ i, ppos m a i = z)

variable {m}

lemma ppos_strict {a : Fin k → ℤ} (ha : Antitone a) {i j : Fin k} (hij : i < j) : ppos m a j < ppos m a i := by
  have := ha hij.le; unfold ppos; have : i.val < j.val := hij; omega

lemma ppos_inj {a : Fin k → ℤ} (ha : Antitone a) {i j : Fin k} (h : ppos m a i = ppos m a j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (ne_of_gt (ppos_strict ha hij))
  · exact hij
  · exact absurd h (ne_of_lt (ppos_strict ha hij))

/-- The number of particles at or right of particle `i` is `i + 1`. -/
lemma card_ge {a : Fin k → ℤ} (ha : Antitone a) (i : Fin k) :
    (Finset.univ.filter fun j => ppos m a i ≤ ppos m a j).card = i.val + 1 := by
  have : (Finset.univ.filter fun j => ppos m a i ≤ ppos m a j) = Finset.univ.filter fun j : Fin k => j ≤ i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h1; by_contra h2; push_neg at h2; exact absurd h1 (not_le.2 (ppos_strict ha h2))
    · intro h1; rcases h1.lt_or_eq with h1 | h1
      · exact (ppos_strict ha h1).le
      · rw [h1]
  rw [this]
  have : (Finset.univ.filter fun j : Fin k => j ≤ i) = Finset.Iic i := by ext; simp
  rw [this, Fin.card_Iic]

/-- **A configuration determines its signature.** -/
theorem conf_inj {a b : Fin k → ℤ} (ha : Antitone a) (hb : Antitone b) (h : conf m a = conf m b) : a = b := by
  have hset : ∀ z, (∃ i, ppos m a i = z) ↔ (∃ i, ppos m b i = z) := fun z => by
    have := congrFun h z; simp only [conf, decide_eq_decide] at this; exact this
  have key : ∀ i, ppos m a i = ppos m b i := by
    intro i
    obtain ⟨j, hj⟩ := (hset (ppos m a i)).1 ⟨i, rfl⟩
    -- count the particles at or right of this point in both configurations
    have h1 := card_ge (m := m) ha i
    have h2 := card_ge (m := m) hb j
    have hc : (Finset.univ.filter fun l => ppos m a i ≤ ppos m a l).card =
        (Finset.univ.filter fun l => ppos m b j ≤ ppos m b l).card := by
      rw [hj]
      refine Finset.card_bij (fun l _ => Classical.choose ((hset (ppos m a l)).1 ⟨l, rfl⟩)) ?_ ?_ ?_
      · intro l hl
        have := Classical.choose_spec ((hset (ppos m a l)).1 ⟨l, rfl⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; rw [this]; exact hl
      · intro l1 _ l2 _ he
        have e1 := Classical.choose_spec ((hset (ppos m a l1)).1 ⟨l1, rfl⟩)
        have e2 := Classical.choose_spec ((hset (ppos m a l2)).1 ⟨l2, rfl⟩)
        rw [he] at e1; exact ppos_inj ha (e1.symm.trans e2)
      · intro l hl
        obtain ⟨l', hl'⟩ := (hset (ppos m b l)).2 ⟨l, rfl⟩
        refine ⟨l', ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; rw [hl']; exact hl
        · exact ppos_inj hb ((Classical.choose_spec ((hset (ppos m a l')).1 ⟨l', rfl⟩)).trans hl')
    rw [h1, h2] at hc
    have : i = j := Fin.ext (by omega)
    rw [← this] at hj; exact hj.symm
  funext i; have := key i; unfold ppos at this; omega

/-- The start: `2m` particles on `-m, …, m-1`. -/
lemma conf_zero (m : ℕ) : conf m (0 : Fin (2 * m) → ℤ) = Qm m := by
  funext z
  simp only [conf, Qm, ppos, Pi.zero_apply, zero_add, decide_eq_decide]
  constructor
  · rintro ⟨i, rfl⟩; have := i.isLt; omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(m - 1 - z).toNat, by omega⟩, ?_⟩
    simp only; omega

/-- The move of particle `i` in direction `b`. -/
def mv (a : Fin k → ℤ) (i : Fin k) (b : Bool) : UEv := ⟨ppos m a i, ppos m a i + if b then 1 else -1⟩

lemma ppos_stepS (a : Fin k → ℤ) (b : Bool) (i j : Fin k) :
    ppos m (stepS a b i) j = ppos m a j + if j = i then (if b then 1 else -1) else 0 := by
  unfold ppos stepS
  cases b
  · simp only [Bool.false_eq_true, if_false, Pi.sub_apply, e_apply]; split_ifs <;> ring
  · simp only [if_true, Pi.add_apply, e_apply]; split_ifs <;> ring

/-- **A particle move is legal exactly when the signature step is.** -/
theorem mv_legal {a : Fin k → ℤ} (ha : Antitone a) (i : Fin k) (b : Bool) :
    (mv (m := m) a i b).legal (conf m a) ↔ Antitone (stepS a b i) := by
  have hocc : conf m a (ppos m a i) = true := by simp only [conf, decide_eq_true_eq]; exact ⟨i, rfl⟩
  simp only [UEv.legal, mv, hocc, true_and]
  cases b
  · -- down
    simp only [stepS, Bool.false_eq_true, if_false]
    rw [antitone_sub_e_iff ha]
    constructor
    · rintro ⟨-, hq⟩ j hij
      have hle := ha (show i ≤ j by rw [Fin.le_def]; omega)
      by_contra hc
      have : a j = a i := by omega
      simp only [conf, decide_eq_false_iff_not, not_exists] at hq
      exact hq j (by unfold ppos; rw [this]; omega)
    · intro h
      refine ⟨by right; ring, ?_⟩
      simp only [conf, decide_eq_false_iff_not, not_exists]
      intro j hj
      rcases lt_trichotomy j i with hji | hji | hji
      · have := ppos_strict (m := m) ha hji; omega
      · subst hji; omega
      · by_cases hnext : i.val + 1 = j.val
        · have := h j hnext; unfold ppos at hj; omega
        · have hij : i.val + 1 < j.val := by have : i.val < j.val := hji; omega
          let l : Fin k := ⟨i.val + 1, by omega⟩
          have h1 := ppos_strict (m := m) ha (show l < j from hij)
          have h2 := ha (show i ≤ l by rw [Fin.le_def]; simp [l])
          have hlv : (l.val : ℤ) = i.val + 1 := by simp [l]
          unfold ppos at h1 hj; omega
  · -- up
    simp only [stepS, if_true]
    rw [antitone_add_e_iff ha]
    constructor
    · rintro ⟨-, hq⟩ j hij
      have hle := ha (show j ≤ i by rw [Fin.le_def]; omega)
      by_contra hc
      have : a j = a i := by omega
      simp only [conf, decide_eq_false_iff_not, not_exists] at hq
      exact hq j (by unfold ppos; rw [this]; omega)
    · intro h
      refine ⟨by simp, ?_⟩
      simp only [conf, decide_eq_false_iff_not, not_exists]
      intro j hj
      rcases lt_trichotomy i j with hji | hji | hji
      · have := ppos_strict (m := m) ha hji; omega
      · subst hji; omega
      · by_cases hprev : j.val + 1 = i.val
        · have := h j hprev; unfold ppos at hj; omega
        · have hij : j.val + 1 < i.val := by have : j.val < i.val := hji; omega
          let l : Fin k := ⟨j.val + 1, by omega⟩
          have h1 := ppos_strict (m := m) ha (show j < l by rw [Fin.lt_def]; simp [l])
          have h2 := ha (show l ≤ i by rw [Fin.le_def]; simp [l]; omega)
          have hlv : (l.val : ℤ) = j.val + 1 := by simp [l]
          unfold ppos at h1 hj; omega

/-- The configuration after a legal move. -/
theorem mv_next {a : Fin k → ℤ} (ha : Antitone a) (i : Fin k) (b : Bool) :
    UEv.next (conf m a) (mv (m := m) a i b) = conf m (stepS a b i) := by
  funext z
  have hq : (mv (m := m) a i b).q = ppos m a i + if b then 1 else -1 := rfl
  have hp : (mv (m := m) a i b).p = ppos m a i := rfl
  unfold UEv.next
  split_ifs with h1 h2
  · rw [hq] at h1; symm; simp only [conf, decide_eq_true_eq]; exact ⟨i, by rw [ppos_stepS, if_pos rfl, h1]⟩
  · rw [hp] at h2; symm; simp only [conf, decide_eq_false_iff_not, not_exists]
    intro j hj; rw [ppos_stepS] at hj
    by_cases hji : j = i
    · rw [if_pos hji, hji] at hj; cases b <;> simp at hj <;> omega
    · rw [if_neg hji, add_zero, h2] at hj; exact hji (ppos_inj ha hj)
  · rw [hq] at h1; rw [hp] at h2
    simp only [conf, decide_eq_decide]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩; rw [ppos_stepS]
      have : j ≠ i := fun hji => h2 (by rw [← hj, hji])
      rw [if_neg this, add_zero, hj]
    · rintro ⟨j, hj⟩
      rw [ppos_stepS] at hj
      by_cases hji : j = i
      · rw [if_pos hji, hji] at hj; exact absurd hj.symm h1
      · rw [if_neg hji, add_zero] at hj; exact ⟨j, hj⟩

/-- Every legal move is the move of one particle. -/
theorem legal_mv {a : Fin k → ℤ} {e : UEv} (hl : e.legal (conf m a)) : ∃ i b, e = mv (m := m) a i b := by
  obtain ⟨hp, hadj, -⟩ := hl
  simp only [conf, decide_eq_true_eq] at hp
  obtain ⟨i, hi⟩ := hp
  rcases hadj with h | h
  · exact ⟨i, true, by obtain ⟨p, q⟩ := e; simp only at hi h; simp [mv, hi, h]⟩
  · exact ⟨i, false, by obtain ⟨p, q⟩ := e; simp only at hi h; simp [mv, hi]; omega⟩

lemma mv_inj {a : Fin k → ℤ} (ha : Antitone a) {i j : Fin k} {b c : Bool}
    (h : mv (m := m) a i b = mv (m := m) a j c) : i = j ∧ b = c := by
  simp only [mv, UEv.mk.injEq] at h
  have hij := ppos_inj ha h.1
  subst hij
  refine ⟨rfl, ?_⟩
  have := h.2; cases b <;> cases c <;> simp_all <;> omega

/-! ## Counting -/

lemma ustates_zero (Q : UState) (u : List UEv) : ustates Q u 0 = Q := by simp [ustates]

lemma ustates_cons (Q : UState) (e : UEv) (u : List UEv) (t : ℕ) :
    ustates Q (e :: u) (t + 1) = ustates (UEv.next Q e) u t := by
  simp [ustates, List.take_succ_cons, List.foldl_cons]

lemma ulegal_cons (Q : UState) (e : UEv) (u : List UEv) :
    ULegal Q (e :: u) ↔ e.legal Q ∧ ULegal (UEv.next Q e) u := by
  constructor
  · intro h
    refine ⟨by have := h 0 (by simp); simpa [ustates_zero] using this, fun t ht => ?_⟩
    have := h (t + 1) (by simp; omega)
    simpa [ustates_cons] using this
  · rintro ⟨h1, h2⟩ t ht
    rcases t with _ | t
    · simpa [ustates_zero] using h1
    · have := h2 t (by simp at ht; omega)
      simpa [ustates_cons] using this

lemma abs_ppos_stepS (a : Fin k → ℤ) (b : Bool) (i j : Fin k) :
    |ppos m (stepS a b i) j| ≤ |ppos m a j| + 1 := by
  rw [ppos_stepS]
  split_ifs
  · simpa using abs_add_le (ppos m a j) 1
  · simpa using abs_add_le (ppos m a j) (-1)
  · simp only [add_zero]; linarith

/-- **Closed particle walks = signature walks.** -/
theorem count_walks : ∀ (L : ℕ) {a : Fin k → ℤ}, Antitone a → ∀ (B : ℤ), (∀ i, |ppos m a i| + L + 1 ≤ B) →
    ∀ {γ : Fin k → ℤ}, Antitone γ →
      ((listsOf (uevSet B) L).filter fun u => ULegal (conf m a) u ∧ ustates (conf m a) u L = conf m γ).card =
        ∑ w ∈ words L, cnt a w γ := by
  intro L
  induction L with
  | zero =>
    intro a ha B _ γ hγ
    simp only [listsOf, words, Finset.sum_singleton, cnt_nil, ustates_zero]
    by_cases hag : a = γ
    · subst hag; rw [if_pos rfl]; simp [Finset.filter_singleton, ULegal]
    · rw [if_neg hag]
      have : ¬ conf m a = conf m γ := fun h1 => hag (conf_inj ha hγ h1)
      simp [Finset.filter_singleton, this]
  | succ L ih =>
    intro a ha B hB γ hγ
    set A := uevSet B
    -- left side: split off the first move
    have hL : ((listsOf A (L + 1)).filter fun u => ULegal (conf m a) u ∧ ustates (conf m a) u (L + 1) = conf m γ).card =
        ∑ e ∈ A, if e.legal (conf m a) then ((listsOf A L).filter fun u =>
          ULegal (UEv.next (conf m a) e) u ∧ ustates (UEv.next (conf m a) e) u L = conf m γ).card else 0 := by
      simp only [listsOf]
      rw [Finset.filter_image, Finset.card_image_of_injective _ (fun p q h => by
        simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2)]
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Function.comp, ulegal_cons, ustates_cons]
      split_ifs with he
      · rw [Finset.card_filter]; simp [he]
      · simp [he]
    -- legal first moves are the particle moves
    have hset : A.filter (fun e => e.legal (conf m a)) =
        (Finset.univ.filter fun ib : Fin k × Bool => Antitone (stepS a ib.2 ib.1)).image
          (fun ib => mv (m := m) a ib.1 ib.2) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨-, hl⟩
        obtain ⟨i, b, rfl⟩ := legal_mv hl
        exact ⟨i, b, (mv_legal ha i b).1 hl, rfl⟩
      · rintro ⟨i, b, hab, rfl⟩
        refine ⟨?_, (mv_legal ha i b).2 hab⟩
        rw [mem_uevSet]
        have h1 := hB i
        have h2 := neg_abs_le (ppos m a i)
        have h3 := le_abs_self (ppos m a i)
        have h4 : (0 : ℤ) ≤ (L : ℤ) := by positivity
        push_cast at h1
        simp only [mv]
        cases b <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    rw [hL, ← Finset.sum_filter, hset, Finset.sum_image (fun p _ q _ h => by
      obtain ⟨h1, h2⟩ := mv_inj ha h; exact Prod.ext h1 h2)]
    -- apply the induction hypothesis
    have step : ∀ ib ∈ (Finset.univ.filter fun ib : Fin k × Bool => Antitone (stepS a ib.2 ib.1)),
        ((listsOf A L).filter fun u =>
          ULegal (UEv.next (conf m a) (mv (m := m) a ib.1 ib.2)) u ∧
            ustates (UEv.next (conf m a) (mv (m := m) a ib.1 ib.2)) u L = conf m γ).card =
        ∑ w ∈ words L, cnt (stepS a ib.2 ib.1) w γ := by
      intro ib hib
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hib
      rw [mv_next ha]
      exact ih hib B (fun j => by
        have h1 := hB j; have h2 := abs_ppos_stepS (m := m) a ib.2 ib.1 j; push_cast at h1; linarith) hγ
    rw [Finset.sum_congr rfl step]
    -- right side
    have aux : ∀ b : Bool, ∑ w ∈ words L, cnt a (b :: w) γ =
        ∑ i : Fin k, if Antitone (stepS a b i) then ∑ w ∈ words L, cnt (stepS a b i) w γ else 0 := by
      intro b
      simp only [cnt_cons]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    simp only [words]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; simp at h)]
    rw [Finset.sum_image (fun _ _ _ _ h => List.cons_injective h),
      Finset.sum_image (fun _ _ _ _ h => List.cons_injective h), aux true, aux false]
    rw [Finset.sum_filter, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]

/-- **Sections 5 and 6: the fixed points of the involution number `C(2n, n) · cnt 0 (UⁿDⁿ) 0`** for `k = 2m`
walkers, i.e. `C(2n, n)` times the pairs of same-shape growth chains of length `n` with at most `2m` rows. -/
theorem card_FixSet_eq (m n : ℕ) :
    (FixSet m (2 * n)).card =
      (2 * n).choose n * cnt (0 : Fin (2 * m) → ℤ) (List.replicate n true ++ List.replicate n false) 0 := by
  rw [card_FixSet, ← closed_walks_sorted n]
  have h0 : Antitone (0 : Fin (2 * m) → ℤ) := fun _ _ _ => le_rfl
  have := count_walks (m := m) (2 * n) h0 (((m + 2 * n + 1 : ℕ) : ℤ)) (fun i => by
    have := i.isLt; simp only [ppos, Pi.zero_apply, zero_add]; push_cast
    have h2 : |(m : ℤ) - 1 - (i.val : ℤ)| ≤ m := abs_le.2 ⟨by omega, by omega⟩
    linarith) h0
  rw [← this, conf_zero]
  rfl

end WilfInvolution

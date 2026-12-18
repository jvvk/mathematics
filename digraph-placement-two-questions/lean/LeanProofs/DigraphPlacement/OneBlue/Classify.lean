import LeanProofs.DigraphPlacement.OneBlue.Values

/-!
# Digraph placement, one blue vertex: every value lies in the list

Theorem 3 of `digraph-placement-two-questions`, first part, in the paper's stronger form: a position
with one blue vertex `v` and parameters `a = ρ(R \ N⁺(v))`, `b = max_{r → v} ρ(R \ N⁺[r])` is a
listed number above `-a` when there is no killer or `b < a`, and a switch `T(a, b, t)` otherwise.
Alongside, the number of reds is at least the least red count of the value (`rcN`, `b + t`), which
gives Theorem 3's least red counts without birthdays.
-/

namespace DigraphPlacement

open SGame DNum

/-! ### The listed numbers and their least red counts -/

/-- The numbers in Theorem 3's list: integers `n ≤ 1` and all `-a + 2^{-(j+1)}`. -/
def Listed : DNum → Prop
  | int n => n ≤ 1
  | half _ _ => True

/-- Theorem 3's least red count of a listed number: `0` for `1`, `1` for `0`, `m + 1` for `-m`,
`j` for `2^{-j}` and `m + j - 1` for `-m + 2^{-j}`. -/
def rcN : DNum → ℕ
  | int n => (1 - n).toNat
  | half a j => if a = 0 then j + 1 else a + j

lemma simplest_listed_rc (a k : ℕ) (W : Option DNum) (hak : a ≤ k)
    (hW : ∀ w, W = some w → Listed w ∧ -(a : ℚ) < val w ∧
      (rcN w + 1 ≤ k ∨ ∃ b : ℕ, w = int (-(b : ℤ)) ∧ b < a)) :
    Listed (simplest a W) ∧ rcN (simplest a W) ≤ k := by
  rcases W with _ | ⟨n | ⟨a', i⟩⟩
  · by_cases ha : a = 0 <;> simp [simplest, ha, Listed, rcN] <;> omega
  · obtain ⟨hl, hv, hk⟩ := hW _ rfl
    simp only [Listed] at hl
    have hn' : -(a : ℤ) < n := by simp only [val_int] at hv; exact_mod_cast hv
    simp only [simplest]
    split_ifs with h1 h2 h3
    · simp [Listed, rcN]; omega
    · simp [Listed, rcN]
    · simp only [Listed, rcN]; constructor <;> omega
    · simp only [Listed, rcN, true_and]
      split_ifs with ha
      · subst ha
        rcases hk with hk | ⟨b, hb, _⟩
        · simp only [rcN] at hk; omega
        · simp only [int.injEq] at hb; omega
      · omega
  · obtain ⟨-, hv, hk⟩ := hW _ rfl
    have hk' : rcN (half a' i) + 1 ≤ k := by
      rcases hk with hk | ⟨b, hb, _⟩
      · exact hk
      · cases hb
    simp only [simplest]
    split_ifs with h1
    · simp [Listed, rcN]; omega
    · have hw2 := val_half_lt a' i
      have haa : a' = a := by
        rcases lt_or_eq_of_le (not_lt.1 h1) with h | h
        · have : (a : ℚ) + 1 ≤ a' := by exact_mod_cast h
          linarith
        · exact h.symm
      subst haa
      simp only [Listed, rcN, true_and] at hk' ⊢
      split_ifs at hk' ⊢ <;> omega

/-! ### Choosing a least number option and a largest switch option -/

lemma exists_min_val {ι : Type} (s : Finset ι) (P : ι → DNum → Prop)
    (hu : ∀ i y y', P i y → P i y' → val y = val y') (hne : ∃ i ∈ s, ∃ y, P i y) :
    ∃ i0 ∈ s, ∃ y0, P i0 y0 ∧ ∀ i ∈ s, ∀ y, P i y → val y0 ≤ val y := by
  classical
  let s' := s.filter fun i => ∃ y, P i y
  have hs' : s'.Nonempty := by
    obtain ⟨i, hi, y, hy⟩ := hne; exact ⟨i, Finset.mem_filter.2 ⟨hi, y, hy⟩⟩
  let f : ι → ℚ := fun i => if h : ∃ y, P i y then val (Classical.choose h) else 0
  obtain ⟨i0, hi0, hmin⟩ := s'.exists_min_image f hs'
  obtain ⟨hi0s, hex⟩ := Finset.mem_filter.1 hi0
  refine ⟨i0, hi0s, Classical.choose hex, Classical.choose_spec hex, fun i hi y hy => ?_⟩
  have hi' : i ∈ s' := Finset.mem_filter.2 ⟨hi, y, hy⟩
  have h1 := hmin i hi'
  have hex' : ∃ y, P i y := ⟨y, hy⟩
  simp only [f, dif_pos hex, dif_pos hex'] at h1
  rw [hu i y (Classical.choose hex') hy (Classical.choose_spec hex')]
  exact h1

lemma exists_max_nat {ι : Type} (s : Finset ι) (P : ι → ℕ → Prop)
    (hne : ∃ i ∈ s, ∃ t, P i t) (hu : ∀ i t t', P i t → P i t' → t = t') :
    ∃ i0 ∈ s, ∃ t0, P i0 t0 ∧ ∀ i ∈ s, ∀ t, P i t → t ≤ t0 := by
  classical
  let s' := s.filter fun i => ∃ t, P i t
  have hs' : s'.Nonempty := by
    obtain ⟨i, hi, t, ht⟩ := hne; exact ⟨i, Finset.mem_filter.2 ⟨hi, t, ht⟩⟩
  let f : ι → ℕ := fun i => if h : ∃ t, P i t then Classical.choose h else 0
  obtain ⟨i0, hi0, hmax⟩ := s'.exists_max_image f hs'
  obtain ⟨hi0s, hex⟩ := Finset.mem_filter.1 hi0
  refine ⟨i0, hi0s, Classical.choose hex, Classical.choose_spec hex, fun i hi t ht => ?_⟩
  have hi' : i ∈ s' := Finset.mem_filter.2 ⟨hi, t, ht⟩
  have h1 := hmax i hi'
  have hex' : ∃ t, P i t := ⟨t, ht⟩
  simp only [f, dif_pos hex, dif_pos hex'] at h1
  rw [hu i t (Classical.choose hex') ht (Classical.choose_spec hex')]
  exact h1

/-! ### Red runs -/

variable {V : Type} [DecidableEq V] (c : V → Bool) (adj : V → V → Prop) [DecidableRel adj]

/-- `ρ(Y)`: the most moves Right can make in a row in `Y` (Left passing). -/
noncomputable def rho (Y : Finset V) : ℕ :=
  (Y.filter fun r => c r = false).attach.sup fun r => rho (move adj Y r.1) + 1
termination_by Y.card
decreasing_by exact card_move_lt (Finset.mem_filter.1 r.2).1

/-- The number of red vertices. -/
def reds (Y : Finset V) : ℕ := (Y.filter fun r => c r = false).card

variable {c adj}

lemma rho_eq (Y : Finset V) : rho c adj Y =
    (Y.filter fun r => c r = false).attach.sup fun r => rho c adj (move adj Y r.1) + 1 := by
  rw [rho]

lemma le_rho {Y : Finset V} {r : V} (hr : r ∈ Y) (hc : c r = false) :
    rho c adj (move adj Y r) + 1 ≤ rho c adj Y := by
  rw [rho_eq Y]
  exact Finset.le_sup (f := fun r : {x // x ∈ Y.filter fun r => c r = false} =>
    rho c adj (move adj Y r.1) + 1) (Finset.mem_attach _ ⟨r, Finset.mem_filter.2 ⟨hr, hc⟩⟩)

lemma rho_exists {Y : Finset V} (h : 0 < rho c adj Y) :
    ∃ r ∈ Y, c r = false ∧ rho c adj Y = rho c adj (move adj Y r) + 1 := by
  rw [rho_eq Y] at h ⊢
  rcases (Y.filter fun r => c r = false).attach.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sup_empty] at h; exact absurd h (lt_irrefl 0)
  · obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup _ hne
      (fun r : {x // x ∈ Y.filter fun r => c r = false} => rho c adj (move adj Y r.1) + 1)
    obtain ⟨hrY, hrc⟩ := Finset.mem_filter.1 r.2
    exact ⟨r.1, hrY, hrc, hr⟩

lemma rho_mono {Y' Y : Finset V} (h : Y' ⊆ Y) : rho c adj Y' ≤ rho c adj Y := by
  rw [rho_eq Y']
  apply Finset.sup_le
  rintro ⟨r, hr⟩ -
  obtain ⟨hrY', hrc⟩ := Finset.mem_filter.1 hr
  have := card_move_lt (adj := adj) hrY'
  exact le_trans (Nat.add_le_add_right (rho_mono (move_mono h r)) 1) (le_rho (h hrY') hrc)
termination_by Y'.card

lemma reds_mono {Y' Y : Finset V} (h : Y' ⊆ Y) : reds c Y' ≤ reds c Y :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma reds_move_lt {Y : Finset V} {r : V} (hr : r ∈ Y) (hc : c r = false) :
    reds c (move adj Y r) + 1 ≤ reds c Y := by
  unfold reds
  have : (move adj Y r).filter (fun r => c r = false) ⊂ Y.filter fun r => c r = false := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset_filter _ (move_subset Y r), ?_⟩
    intro heq
    have : r ∈ (move adj Y r).filter fun r => c r = false := by
      rw [heq]; exact Finset.mem_filter.2 ⟨hr, hc⟩
    simp [move] at this
  exact Finset.card_lt_card this

lemma rho_le_reds (Y : Finset V) : rho c adj Y ≤ reds c Y := by
  rcases Nat.eq_zero_or_pos (rho c adj Y) with h | h
  · omega
  · obtain ⟨r, hr, hc, he⟩ := rho_exists h
    have := card_move_lt (adj := adj) hr
    have := rho_le_reds (move adj Y r)
    have := reds_move_lt (adj := adj) hr hc
    omega
termination_by Y.card

/-- A red-only position has value `-ρ`. -/
theorem red_only_equiv (Y : Finset V) (h : ∀ y ∈ Y, c y = false) :
    SGame.Equiv (game c adj Y) (negInt (rho c adj Y)) := by
  have hleft : (game c adj Y).left = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro a ha
    obtain ⟨v, hv, hc, -⟩ := (mem_left_game c adj).1 ha
    simp [h v hv] at hc
  have hopt : ∀ g ∈ (game c adj Y).right, ∃ r ∈ Y, c r = false ∧
      SGame.Equiv g (negInt (rho c adj (move adj Y r))) := by
    intro g hg
    obtain ⟨r, hr, hc, rfl⟩ := (mem_right_game c adj).1 hg
    have := card_move_lt (adj := adj) hr
    exact ⟨r, hr, hc, red_only_equiv (move adj Y r) fun y hy => h y (move_subset Y r hy)⟩
  constructor
  · rw [le_iff_of_left_nil hleft]
    intro zr hzr
    rcases hρ : rho c adj Y with _ | k
    · rw [hρ] at hzr; simp [negInt, zero] at hzr
    · rw [hρ] at hzr
      simp only [negInt, right_mk, List.mem_singleton] at hzr; subst hzr
      obtain ⟨r, hr, hc, he⟩ := rho_exists (show 0 < rho c adj Y by omega)
      have hg : game c adj (move adj Y r) ∈ (game c adj Y).right :=
        (mem_right_game c adj).2 ⟨r, hr, hc, rfl⟩
      obtain ⟨r', -, -, hgr⟩ := hopt _ hg
      refine not_le_of_right_le hg ?_
      have := card_move_lt (adj := adj) hr
      have hre := red_only_equiv (move adj Y r) fun y hy => h y (move_subset Y r hy)
      rw [le_congr_equiv hre (SGame.Equiv.refl _), negInt_le_negInt_iff]; omega
  · rw [le_iff_of_left_nil (left_negInt _)]
    intro g hg
    obtain ⟨r, hr, hc, hgr⟩ := hopt g hg
    rw [le_congr_equiv hgr (SGame.Equiv.refl _), negInt_le_negInt_iff]
    have := le_rho (adj := adj) hr hc
    omega
termination_by Y.card

/-! ### Positions with one blue vertex -/

variable (c adj)

/-- `S` has exactly one blue vertex, `v`. -/
def OneBlue (S : Finset V) (v : V) : Prop :=
  v ∈ S ∧ c v = true ∧ ∀ w ∈ S, w ≠ v → c w = false

/-- `a = ρ(R \ N⁺(v))`, Left's only option being `-a`. -/
noncomputable def aP (S : Finset V) (v : V) : ℕ := rho c adj (move adj S v)

/-- The killers: reds `r` with `r → v`. -/
def killers (S : Finset V) (v : V) : Finset V := S.filter fun r => c r = false ∧ adj r v

/-- `b = max_{r → v} ρ(R \ N⁺[r])`. -/
noncomputable def bP (S : Finset V) (v : V) : ℕ :=
  (killers c adj S v).sup fun r => rho c adj (move adj S r)

variable {c adj}

lemma OneBlue.move_v_red {S : Finset V} {v : V} (h : OneBlue c S v) :
    ∀ w ∈ move adj S v, c w = false := by
  intro w hw
  simp only [move, Finset.mem_filter] at hw
  exact h.2.2 w hw.1 hw.2.1

lemma OneBlue.killer_red {S : Finset V} {v r : V} (h : OneBlue c S v) (hk : adj r v) :
    ∀ w ∈ move adj S r, c w = false := by
  intro w hw
  simp only [move, Finset.mem_filter] at hw
  refine h.2.2 w hw.1 ?_
  rintro rfl; exact hw.2.2 hk

lemma OneBlue.move_red {S : Finset V} {v r : V} (h : OneBlue c S v) (hc : c r = false)
    (hk : ¬ adj r v) : OneBlue c (move adj S r) v := by
  refine ⟨?_, h.2.1, fun w hw hne => h.2.2 w (move_subset S r hw) hne⟩
  simp only [move, Finset.mem_filter]
  refine ⟨h.1, ?_, hk⟩
  rintro rfl; simp [h.2.1] at hc

lemma OneBlue.red_of_ne {S : Finset V} {v r : V} (h : OneBlue c S v) (hr : r ∈ S)
    (hc : c r = false) : r ≠ v := by
  rintro rfl; simp [h.2.1] at hc

lemma aP_le_reds {S : Finset V} {v : V} : aP c adj S v ≤ reds c S :=
  le_trans (rho_le_reds _) (reds_mono (move_subset S v))

lemma killers_mono {S : Finset V} {v r : V} :
    killers c adj (move adj S r) v ⊆ killers c adj S v :=
  Finset.filter_subset_filter _ (move_subset S r)

lemma rho_le_bP {S : Finset V} {v r : V} (hr : r ∈ killers c adj S v) :
    rho c adj (move adj S r) ≤ bP c adj S v :=
  Finset.le_sup (f := fun r => rho c adj (move adj S r)) hr

lemma bP_move_le {S : Finset V} {v r : V} : bP c adj (move adj S r) v ≤ bP c adj S v := by
  apply Finset.sup_le
  intro q hq
  exact le_trans (rho_mono (move_mono (move_subset S r) q)) (rho_le_bP (killers_mono hq))

lemma aP_move_le {S : Finset V} {v r : V} : aP c adj (move adj S r) v ≤ aP c adj S v :=
  rho_mono (move_mono (move_subset S r) v)

lemma exists_bP {S : Finset V} {v : V} (h : (killers c adj S v).Nonempty) :
    ∃ r ∈ killers c adj S v, rho c adj (move adj S r) = bP c adj S v := by
  obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup _ h fun r => rho c adj (move adj S r)
  exact ⟨r, hr, he.symm⟩

lemma mem_killers {S : Finset V} {v r : V} :
    r ∈ killers c adj S v ↔ r ∈ S ∧ c r = false ∧ adj r v := by
  simp [killers]

/-- Left's options of a one-blue position: exactly `-a`. -/
lemma OneBlue.left_options {S : Finset V} {v : V} (h : OneBlue c S v) :
    (∀ g ∈ (game c adj S).left, SGame.Equiv g (negInt (aP c adj S v))) ∧
      (game c adj S).left ≠ [] := by
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨u, hu, hc, rfl⟩ := (mem_left_game c adj).1 hg
    have : u = v := by
      by_contra hne; simp [h.2.2 u hu hne] at hc
    subst this
    exact red_only_equiv _ h.move_v_red
  · intro he
    have : game c adj (move adj S v) ∈ (game c adj S).left :=
      (mem_left_game c adj).2 ⟨v, h.1, h.2.1, rfl⟩
    rw [he] at this; simp at this

variable (c adj) in
/-- The classification statement for one position. -/
def Classified (S : Finset V) (v : V) : Prop :=
  ((killers c adj S v = ∅ ∨ bP c adj S v < aP c adj S v) →
    ∃ z, Listed z ∧ rcN z ≤ reds c S ∧ -(aP c adj S v : ℚ) < val z ∧
      SGame.Equiv (game c adj S) (DNum.game z)) ∧
  ((killers c adj S v).Nonempty ∧ aP c adj S v ≤ bP c adj S v →
    ∃ t, bP c adj S v + t + 1 ≤ reds c S ∧
      SGame.Equiv (game c adj S) (Tsw (aP c adj S v) (bP c adj S v) t))

/-- What a Right move at a red `r` of a classified-below position gives. -/
lemma right_option_desc {S : Finset V} {v r : V} (h : OneBlue c S v) (hr : r ∈ S)
    (hc : c r = false)
    (ih : ∀ S' : Finset V, S'.card < S.card → OneBlue c S' v → Classified c adj S' v) :
    (adj r v ∧ SGame.Equiv (game c adj (move adj S r)) (negInt (rho c adj (move adj S r))) ∧
      r ∈ killers c adj S v ∧ rho c adj (move adj S r) + 1 ≤ reds c S) ∨
    (∃ y, SGame.Equiv (game c adj (move adj S r)) (DNum.game y) ∧ Listed y ∧
      -(aP c adj S v : ℚ) < val y ∧ rcN y + 1 ≤ reds c S) ∨
    (∃ a' b' t', SGame.Equiv (game c adj (move adj S r)) (Tsw a' b' t') ∧ a' ≤ b' ∧
      b' ≤ bP c adj S v ∧ a' ≤ aP c adj S v ∧ b' + t' + 2 ≤ reds c S ∧
      (killers c adj S v).Nonempty) := by
  have hred := reds_move_lt (adj := adj) hr hc
  by_cases hk : adj r v
  · left
    refine ⟨hk, red_only_equiv _ (h.killer_red hk), mem_killers.2 ⟨hr, hc, hk⟩, ?_⟩
    have := rho_le_reds (c := c) (adj := adj) (move adj S r)
    omega
  · right
    have hS' := h.move_red hc hk
    have hcl := ih _ (card_move_lt hr) hS'
    have haP := aP_move_le (c := c) (adj := adj) (S := S) (v := v) (r := r)
    have hbP := bP_move_le (c := c) (adj := adj) (S := S) (v := v) (r := r)
    by_cases hcase : killers c adj (move adj S r) v = ∅ ∨
        bP c adj (move adj S r) v < aP c adj (move adj S r) v
    · left
      obtain ⟨z, hz, hrc, hval, heq⟩ := hcl.1 hcase
      refine ⟨z, heq, hz, ?_, by omega⟩
      have : (aP c adj (move adj S r) v : ℚ) ≤ aP c adj S v := by exact_mod_cast haP
      linarith
    · right
      push Not at hcase
      obtain ⟨hne, hlt⟩ := hcase
      have hne' : (killers c adj (move adj S r) v).Nonempty := hne
      obtain ⟨t, hrc, heq⟩ := hcl.2 ⟨hne', hlt⟩
      exact ⟨_, _, t, heq, hlt, hbP, haP, by omega, hne'.mono killers_mono⟩

/-- **Theorem 3, every value lies in the list** (the paper's stronger statement): a one-blue
position is a listed number above `-a` when there is no killer or `b < a`, and `T(a, b, t)`
otherwise; in each case it has at least the value's least red count of reds. -/
theorem classify : ∀ (S : Finset V) (v : V), OneBlue c S v → Classified c adj S v := by
  intro S
  induction hS : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  intro v h
  subst hS
  have ih' : ∀ S' : Finset V, S'.card < S.card → OneBlue c S' v → Classified c adj S' v :=
    fun S' hlt h' => ih _ hlt S' rfl v h'
  obtain ⟨hL, hLne⟩ := h.left_options (adj := adj)
  set a := aP c adj S v with ha
  set b := bP c adj S v with hb
  have hak : a ≤ reds c S := aP_le_reds
  have hdesc : ∀ r ∈ S.filter (fun r => c r = false), _ := fun r hr =>
    right_option_desc (adj := adj) h (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hr).2 ih'
  have hRopt : ∀ g ∈ (game c adj S).right, ∃ r ∈ S.filter (fun r => c r = false),
      g = game c adj (move adj S r) := by
    intro g hg
    obtain ⟨r, hr, hc, rfl⟩ := (mem_right_game c adj).1 hg
    exact ⟨r, Finset.mem_filter.2 ⟨hr, hc⟩, rfl⟩
  have hmemR : ∀ r ∈ S.filter (fun r => c r = false),
      game c adj (move adj S r) ∈ (game c adj S).right := fun r hr =>
    (mem_right_game c adj).2 ⟨r, (Finset.mem_filter.1 hr).1, (Finset.mem_filter.1 hr).2, rfl⟩
  constructor
  · -- the number case
    intro hcase
    -- number options, with what `simplest_listed_rc` needs
    let P : V → DNum → Prop := fun r y =>
      SGame.Equiv (game c adj (move adj S r)) (DNum.game y) ∧ Listed y ∧ -(a : ℚ) < val y ∧
        (rcN y + 1 ≤ reds c S ∨ ∃ b' : ℕ, y = int (-(b' : ℤ)) ∧ b' < a)
    have hu : ∀ r y y', P r y → P r y' → val y = val y' := fun r y y' h1 h2 =>
      (game_equiv_iff y y').1 (SGame.Equiv.trans h1.1.symm h2.1)
    -- every red's option is a number option or (only when `b < a`) a switch below `-b`
    have hkill : ∀ r ∈ S.filter (fun r => c r = false), adj r v →
        P r (int (-(rho c adj (move adj S r) : ℤ))) := by
      intro r hr hk
      have hrk : r ∈ killers c adj S v :=
        mem_killers.2 ⟨(Finset.mem_filter.1 hr).1, (Finset.mem_filter.1 hr).2, hk⟩
      have hba : b < a := by
        rcases hcase with he | hlt
        · rw [he] at hrk; simp at hrk
        · exact hlt
      have hρ := rho_le_bP hrk
      refine ⟨?_, by simp [Listed], ?_, Or.inr ⟨_, rfl, by omega⟩⟩
      · rw [← negInt_eq_game]
        exact red_only_equiv _ (h.killer_red hk)
      · simp only [val_int]; push_cast
        have : (rho c adj (move adj S r) : ℚ) < a := by exact_mod_cast (show _ < a by omega)
        linarith
    by_cases hex : ∃ r ∈ S.filter (fun r => c r = false), ∃ y, P r y
    · obtain ⟨r0, hr0, y0, hy0, hmin⟩ := exists_min_val _ P hu hex
      have hW : ∀ w, some y0 = some w → -(a : ℚ) < val w ∧
          ∃ g ∈ (game c adj S).right, SGame.Equiv g (DNum.game w) := by
        rintro w ⟨⟩
        exact ⟨hy0.2.2.1, _, hmemR r0 hr0, hy0.1⟩
      have hR : ∀ g ∈ (game c adj S).right, ∃ w, some y0 = some w ∧
          ((∃ y, SGame.Equiv g (DNum.game y) ∧ val w ≤ val y) ∨
           (∃ a' b' t, SGame.Equiv g (Tsw a' b' t) ∧ val w ≤ -(a' : ℚ))) := by
        intro g hg
        obtain ⟨r, hr, rfl⟩ := hRopt g hg
        refine ⟨y0, rfl, ?_⟩
        rcases hdesc r hr with ⟨hk, -, -, -⟩ | ⟨y, hy, hyl, hyv, hyr⟩ |
            ⟨a', b', t', heq, hab', hb', ha', -, hne⟩
        · have := hkill r hr hk
          exact Or.inl ⟨_, this.1, hmin r hr _ this⟩
        · exact Or.inl ⟨y, hy, hmin r hr y ⟨hy, hyl, hyv, Or.inl hyr⟩⟩
        · refine Or.inr ⟨a', b', t', heq, ?_⟩
          obtain ⟨q, hq, hqe⟩ := exists_bP hne
          have hqS : q ∈ S.filter (fun r => c r = false) :=
            Finset.mem_filter.2 ⟨(mem_killers.1 hq).1, (mem_killers.1 hq).2.1⟩
          have := hmin q hqS _ (hkill q hqS (mem_killers.1 hq).2.2)
          rw [hqe] at this
          simp only [val_int] at this; push_cast at this
          have : (a' : ℚ) ≤ b := by exact_mod_cast (le_trans hab' hb')
          linarith
      have heq := number_core hL hLne hW hR
      obtain ⟨hl, hrc⟩ := simplest_listed_rc a (reds c S) (some y0) hak (by
        rintro w ⟨⟩; exact ⟨hy0.2.1, hy0.2.2.1, hy0.2.2.2⟩)
      exact ⟨_, hl, hrc, (simplest_spec a (some y0) (by rintro w ⟨⟩; exact hy0.2.2.1)).1, heq⟩
    · -- no number option: then there is no red at all
      push Not at hex
      have hRnil : (game c adj S).right = [] := by
        apply List.eq_nil_iff_forall_not_mem.2
        intro g hg
        obtain ⟨r, hr, rfl⟩ := hRopt g hg
        rcases hdesc r hr with ⟨hk, -, -, -⟩ | ⟨y, hy, hyl, hyv, hyr⟩ |
            ⟨a', b', t', -, -, -, -, -, hne⟩
        · exact hex r hr _ (hkill r hr hk)
        · exact hex r hr y ⟨hy, hyl, hyv, Or.inl hyr⟩
        · obtain ⟨q, hq, -⟩ := exists_bP hne
          have hqS : q ∈ S.filter (fun r => c r = false) :=
            Finset.mem_filter.2 ⟨(mem_killers.1 hq).1, (mem_killers.1 hq).2.1⟩
          exact hex q hqS _ (hkill q hqS (mem_killers.1 hq).2.2)
      have hW : ∀ w, (none : Option DNum) = some w → -(a : ℚ) < val w ∧
          ∃ g ∈ (game c adj S).right, SGame.Equiv g (DNum.game w) := by
        rintro w ⟨⟩
      have hR : ∀ g ∈ (game c adj S).right, ∃ w, (none : Option DNum) = some w ∧
          ((∃ y, SGame.Equiv g (DNum.game y) ∧ val w ≤ val y) ∨
           (∃ a' b' t, SGame.Equiv g (Tsw a' b' t) ∧ val w ≤ -(a' : ℚ))) := by
        intro g hg; rw [hRnil] at hg; simp at hg
      have heq := number_core hL hLne hW hR
      obtain ⟨hl, hrc⟩ := simplest_listed_rc a (reds c S) none hak (by rintro w ⟨⟩)
      exact ⟨_, hl, hrc, (simplest_spec a none (by rintro w ⟨⟩)).1, heq⟩
  · -- the switch case
    rintro ⟨hne, hab⟩
    obtain ⟨q, hq, hqe⟩ := exists_bP hne
    obtain ⟨hqS, hqc, hqv⟩ := mem_killers.1 hq
    have hqopt : SGame.Equiv (game c adj (move adj S q)) (negInt b) := by
      have hqe' : rho c adj (move adj S q) = b := hqe
      rw [← hqe']; exact red_only_equiv _ (h.killer_red hqv)
    have hqred : b + 1 ≤ reds c S := by
      have := rho_le_reds (c := c) (adj := adj) (move adj S q)
      have := reds_move_lt (adj := adj) hqS hqc
      omega
    let Q : V → ℕ → Prop := fun r t =>
      SGame.Equiv (game c adj (move adj S r)) (Tsw a b t) ∧ b + t + 2 ≤ reds c S
    have hu : ∀ r t t', Q r t → Q r t' → t = t' := by
      intro r t t' h1 h2
      have e := SGame.Equiv.trans h1.1.symm h2.1
      have := (T_le_T_iff hab t t').1 e.1
      have := (T_le_T_iff hab t' t).1 e.2
      omega
    have hRdesc : ∀ g ∈ (game c adj S).right, ∀ T : Option ℕ,
        (∀ r ∈ S.filter (fun r => c r = false), ∀ t, Q r t → ∃ t0, T = some t0 ∧ t ≤ t0) →
        (∃ y, SGame.Equiv g (DNum.game y) ∧ -(b : ℚ) ≤ val y) ∨
        (∃ a' b' t', SGame.Equiv g (Tsw a' b' t') ∧
          ((a' < a ∧ a' ≤ b) ∨ (a' = a ∧ a ≤ b' ∧ b' < b) ∨
           (a' = a ∧ b' = b ∧ ∃ t, T = some t ∧ t' ≤ t))) := by
      intro g hg T hT
      obtain ⟨r, hr, rfl⟩ := hRopt g hg
      rcases hdesc r hr with ⟨-, heq, hrk, -⟩ | ⟨y, hy, -, hyv, -⟩ |
          ⟨a', b', t', heq, hab', hb', ha', hrc, -⟩
      · left
        refine ⟨_, by rw [← negInt_eq_game]; exact heq, ?_⟩
        simp only [val_int]; push_cast
        have : (rho c adj (move adj S r) : ℚ) ≤ b := by exact_mod_cast rho_le_bP hrk
        linarith
      · left
        refine ⟨y, hy, ?_⟩
        have : (a : ℚ) ≤ b := by exact_mod_cast hab
        linarith
      · right
        refine ⟨a', b', t', heq, ?_⟩
        rcases lt_or_eq_of_le ha' with h1 | rfl
        · exact Or.inl ⟨h1, le_trans hab' hb'⟩
        · rcases lt_or_eq_of_le hb' with h2 | rfl
          · exact Or.inr (Or.inl ⟨rfl, hab', h2⟩)
          · obtain ⟨t0, hT0, ht0⟩ := hT r hr t' ⟨heq, hrc⟩
            exact Or.inr (Or.inr ⟨rfl, rfl, t0, hT0, ht0⟩)
    have hqm : q ∈ S.filter (fun r => c r = false) := Finset.mem_filter.2 ⟨hqS, hqc⟩
    by_cases hex : ∃ r ∈ S.filter (fun r => c r = false), ∃ t, Q r t
    · obtain ⟨r0, hr0, t0, ht0, hmax⟩ := exists_max_nat _ Q hex hu
      have heq := switch_core (T := some t0) hab hL hLne ⟨_, hmemR q hqm, hqopt⟩
        (by rintro t ⟨⟩; exact ⟨_, hmemR r0 hr0, ht0.1⟩)
        (fun g hg => hRdesc g hg (some t0) fun r hr t ht => ⟨t0, rfl, hmax r hr t ht⟩)
      exact ⟨_, by simp only [tIdx]; omega, heq⟩
    · push Not at hex
      have heq := switch_core (T := none) hab hL hLne ⟨_, hmemR q hqm, hqopt⟩
        (by rintro t ⟨⟩)
        (fun g hg => hRdesc g hg none fun r hr t ht => absurd ht (hex r hr t))
      exact ⟨_, by simp only [tIdx]; omega, heq⟩

end DigraphPlacement

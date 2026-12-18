import LeanProofs.WilfInvolution.Unfold

/-!
# Wilf's identity, Section 5: folding a walk of `2m` particles on `ℤ`

`sideState Q` reads a configuration on `ℤ` as a coloured folded state, colour = side. A move that does not cross
between `0` and `-1` is then a legal move of the side colour. Recolouring by `φ` (Wall lemma) gives the colouring
`col0 Q` in which a single site is red exactly when an odd number of single sites lie to its left; this colouring
depends only on the occupancy, so a crossing (a wall loop) does not change it. `H0` is the resulting legal coloured
history, with the unfolded sides satisfying the side rules along its edges.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution

open Classical

/-- Colour = side. -/
def sideState (Q : UState) : State := (fun z => Q (pos z false), fun z => Q (pos z true))

/-- The `φ` flags. -/
def pflag (st : State) (z : ℕ) : Bool := decide (phi st z = 1)

/-- The `N`-colouring of the folded configuration. -/
def col0 (Q : UState) : State := swapAt (pflag (sideState Q)) (sideState Q)

lemma col0_apply (Q : UState) (z : ℕ) :
    (col0 Q).1 z = ((Q (pos z false) && Q (pos z true)) || ((Q (pos z false) != Q (pos z true)) &&
      (N (sideState Q).1 (sideState Q).2 z % 2 == 1))) ∧
    (col0 Q).2 z = ((Q (pos z false) && Q (pos z true)) || ((Q (pos z false) != Q (pos z true)) &&
      (N (sideState Q).1 (sideState Q).2 z % 2 == 0))) := by
  have key : ∀ (A B : Bool) (n : ℕ),
      ((if (decide (((if A = true then 1 else 0) + n) % 2 = 1) && (A != B)) = true then B else A) =
        (A && B || (A != B) && (n % 2 == 1))) ∧
      ((if (decide (((if A = true then 1 else 0) + n) % 2 = 1) && (A != B)) = true then A else B) =
        (A && B || (A != B) && (n % 2 == 0))) := by
    intro A B n
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases A <;> cases B <;> simp [h, Nat.add_mod]
  exact key _ _ _

lemma single_sideState (Q : UState) (z : ℕ) :
    single (sideState Q).1 (sideState Q).2 z ↔ Q (pos z false) ≠ Q (pos z true) := Iff.rfl

lemma single_col0 (Q : UState) (z : ℕ) :
    single (col0 Q).1 (col0 Q).2 z ↔ Q (pos z false) ≠ Q (pos z true) := by
  unfold single; obtain ⟨h1, h2⟩ := col0_apply Q z; rw [h1, h2]
  rcases Nat.mod_two_eq_zero_or_one (N (sideState Q).1 (sideState Q).2 z) with hN | hN <;>
    cases Q (pos z false) <;> cases Q (pos z true) <;> simp [hN]

lemma N_col0 (Q : UState) (z : ℕ) : N (col0 Q).1 (col0 Q).2 z = N (sideState Q).1 (sideState Q).2 z :=
  N_congr (fun w _ => by rw [single_col0, single_sideState])

/-- Shape of a legal unfolded move: along one side between adjacent folded sites, or across the wall. -/
lemma uev_shape {Q : UState} {e : UEv} (hl : e.legal Q) :
    ∃ x b y, e.p = pos x b ∧ ((e.q = pos y b ∧ adj x y) ∨ (x = 0 ∧ y = 0 ∧ e.q = pos 0 (!b))) := by
  obtain ⟨x, b, hp⟩ := exists_pos e.p
  obtain ⟨y, c, hq⟩ := exists_pos e.q
  obtain ⟨-, hadj, -⟩ := hl
  refine ⟨x, b, y, hp, ?_⟩
  rw [hp, hq] at hadj
  cases b <;> cases c <;> simp only [pos, Bool.false_eq_true, if_false, if_true] at hadj
  · left; refine ⟨by rw [hq], ?_⟩; unfold adj; omega
  · right; refine ⟨by omega, by omega, by rw [hq]; simp [pos]; omega⟩
  · right; refine ⟨by omega, by omega, by rw [hq]; simp [pos]; omega⟩
  · left; refine ⟨by rw [hq], ?_⟩; unfold adj; omega

/-- A move along one side is a legal move of that colour of the side state. -/
lemma side_move {Q : UState} {e : UEv} (hl : e.legal Q) {x y : ℕ} {b : Bool} (hp : e.p = pos x b)
    (hq : e.q = pos y b) (hadj : adj x y) :
    (Event.legal (sideState Q) ⟨b, x, y⟩) ∧ Event.next (sideState Q) ⟨b, x, y⟩ = sideState (UEv.next Q e) := by
  obtain ⟨hQp, -, hQq⟩ := hl
  have hxy := adj_ne hadj
  refine ⟨⟨?_, Or.inr ⟨hadj, ?_⟩⟩, ?_⟩
  · unfold mover sideState; cases b <;> simp [← hp, hQp]
  · unfold mover sideState; cases b <;> simp [← hq, hQq]
  · simp only [Event.next, if_neg hxy]
    cases b
    · simp only [Bool.false_eq_true, if_false, sideState, Prod.mk.injEq]
      refine ⟨funext fun z => ?_, funext fun z => ?_⟩
      · simp only [moveR_apply, UEv.next, hp, hq, pos_inj, and_true]
        try (split_ifs <;> simp_all)
      · simp [UEv.next, hp, hq, pos_inj]
    · simp only [if_true, sideState, Prod.mk.injEq]
      refine ⟨funext fun z => ?_, funext fun z => ?_⟩
      · simp [UEv.next, hp, hq, pos_inj]
      · simp only [moveR_apply, UEv.next, hp, hq, pos_inj, and_true]
        try (split_ifs <;> simp_all)

/-- The coloured event of an unfolded move. -/
noncomputable def H0ev (Q : UState) (e : UEv) : Event :=
  if (fold e.p).1 = (fold e.q).1 then ⟨true, 0, 0⟩
  else recolourEv (sideState Q) ⟨(fold e.p).2, (fold e.p).1, (fold e.q).1⟩ (pflag (sideState Q))
    (pflag (sideState (UEv.next Q e)))

/-- `φ` flags are constant along the edges of a legal step. -/
lemma pflag_cons {st : State} {ev : Event} (hl : ev.legal st) :
    ∀ u v, StepEdge st ev u v →
      flagAt (pflag st) (pflag (Event.next st ev)) u = flagAt (pflag st) (pflag (Event.next st ev)) v := by
  intro u v he
  have := phi_step st ev hl he
  obtain ⟨hu, hv⟩ := he.offsets
  rcases hu with hu | hu <;> rcases hv with hv | hv <;>
    simp only [flagAt, at01, hu, hv, if_true, show (1 : ℕ) ≠ 0 by decide, if_false, pflag] at this ⊢ <;>
    rw [this]

/-- **One step of the folding.** -/
theorem H0_step {Q : UState} {e : UEv} (hl : e.legal Q) :
    (H0ev Q e).legal (col0 Q) ∧ Event.next (col0 Q) (H0ev Q e) = col0 (UEv.next Q e) := by
  obtain ⟨x, b, y, hp, (⟨hq, hadj⟩ | ⟨rfl, rfl, hq⟩)⟩ := uev_shape hl
  · have hxy := adj_ne hadj
    obtain ⟨hl', hn'⟩ := side_move hl hp hq hadj
    have hH : H0ev Q e = recolourEv (sideState Q) ⟨b, x, y⟩ (pflag (sideState Q)) (pflag (sideState (UEv.next Q e))) := by
      simp [H0ev, hp, hq, fold_pos, hxy]
    have hc := pflag_cons hl'
    rw [hn'] at hc
    have := recolour_step (sideState Q) ⟨b, x, y⟩ hl' _ _ hc
    rw [hH]; unfold col0; refine ⟨this.1, ?_⟩
    rw [this.2, hn']
  · -- across the wall: a blue loop; the N-colouring does not change
    obtain ⟨hQp, -, hQq⟩ := hl
    rw [hp] at hQp; rw [hq] at hQq
    have hH : H0ev Q e = ⟨true, 0, 0⟩ := by simp [H0ev, hp, hq, fold_pos]
    have hs0 : Q (pos 0 false) ≠ Q (pos 0 true) := by cases b <;> simp_all
    have hN0 : N (sideState Q).1 (sideState Q).2 0 = 0 := by simp [N]
    rw [hH]
    refine ⟨⟨?_, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    · unfold mover; simp only [if_true]
      rw [(col0_apply Q 0).2, hN0]; revert hs0; cases Q (pos 0 false) <;> cases Q (pos 0 true) <;> simp
    · rw [next_loop' rfl]
      -- the occupancy, hence the N-colouring, is unchanged
      have hocc : ∀ z, (UEv.next Q e (pos z false) = Q (pos z false) ∧ UEv.next Q e (pos z true) = Q (pos z true)) ∨
          (z = 0 ∧ UEv.next Q e (pos z false) = Q (pos z true) ∧ UEv.next Q e (pos z true) = Q (pos z false)) := by
        intro z
        by_cases hz : z = 0
        · subst hz; right; refine ⟨by simp, ?_, ?_⟩ <;>
            simp only [UEv.next, hp, hq, pos_inj] <;> cases b <;> simp_all
        · left; simp [UEv.next, hp, hq, pos_inj, hz]
      have hsg : ∀ z, (UEv.next Q e (pos z false) ≠ UEv.next Q e (pos z true)) ↔ (Q (pos z false) ≠ Q (pos z true)) := by
        intro z; rcases hocc z with ⟨h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2]; exact ne_comm
      have hN : ∀ z, N (sideState (UEv.next Q e)).1 (sideState (UEv.next Q e)).2 z = N (sideState Q).1 (sideState Q).2 z :=
        fun z => N_congr (fun w _ => by rw [single_sideState, single_sideState]; exact hsg w)
      ext z
      · rw [(col0_apply Q z).1, (col0_apply _ z).1, hN]
        rcases hocc z with ⟨h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2]
        cases Q (pos z false) <;> cases Q (pos z true) <;> rfl
      · rw [(col0_apply Q z).2, (col0_apply _ z).2, hN]
        rcases hocc z with ⟨h1, h2⟩ | ⟨-, h1, h2⟩ <;> rw [h1, h2]
        cases Q (pos z false) <;> cases Q (pos z true) <;> rfl

/-! ## The folded history -/

instance : Inhabited UEv := ⟨⟨0, 0⟩⟩

/-- The `N`-coloured history of an unfolded walk. -/
noncomputable def H0 (Q0 : UState) (u : List UEv) : List Event := u.mapIdx fun t e => H0ev (ustates Q0 u t) e

lemma H0_length (Q0 : UState) (u : List UEv) : (H0 Q0 u).length = u.length := by simp [H0]

lemma H0_get (Q0 : UState) (u : List UEv) (t : ℕ) (ht : t < (H0 Q0 u).length) :
    (H0 Q0 u)[t] = H0ev (ustates Q0 u t) (u[t]'(by rw [H0_length] at ht; exact ht)) := by simp [H0]

/-- **The folded history is legal**, with the `N`-coloured folded configurations as its states. -/
theorem H0_hist {Q0 : UState} {u : List UEv} (hu : ULegal Q0 u) :
    Legal (col0 Q0) (H0 Q0 u) ∧ ∀ t ≤ u.length, states (col0 Q0) (H0 Q0 u) t = col0 (ustates Q0 u t) := by
  have hst : ∀ t ≤ u.length, states (col0 Q0) (H0 Q0 u) t = col0 (ustates Q0 u t) := by
    intro t
    induction t with
    | zero => intro _; simp [states, ustates]
    | succ t ih =>
      intro ht
      have ht' : t < (H0 Q0 u).length := by rw [H0_length]; omega
      have ht'' : t < u.length := by omega
      rw [states_succ _ _ t ht', ih (by omega), H0_get _ _ t ht', (H0_step (hu t ht'')).2, ustates_succ _ _ t ht'']
  refine ⟨fun t ht => ?_, hst⟩
  have ht'' : t < u.length := by rw [H0_length] at ht; exact ht
  rw [H0_get _ _ t ht, hst t (by omega)]
  exact (H0_step (hu t ht'')).1

/-- The unfolded side of the folded site `z` at time `s` (`true`: the particle is at `-z-1`). -/
def sQ (Q0 : UState) (u : List UEv) (s z : ℕ) : Bool := ustates Q0 u s (pos z true)

/-- **Side rules of an unfolded walk along the edges of its folded history.** -/
theorem H0_side {Q0 : UState} {u : List UEv} (hu : ULegal Q0 u) (t : ℕ) (ht : t < (H0 Q0 u).length)
    {a c : ℕ × ℕ} (he : StepEdge (states (col0 Q0) (H0 Q0 u) t) (H0 Q0 u)[t] a c) :
    (a.1 ≠ c.1 → sQ Q0 u (t + c.1) c.2 = xor (sQ Q0 u (t + a.1) a.2) (decide (a.2 = 0) && lp (H0 Q0 u) t)) ∧
      (a.1 = c.1 → sQ Q0 u (t + c.1) c.2 = !sQ Q0 u (t + a.1) a.2) := by
  have ht'' : t < u.length := by rw [H0_length] at ht; exact ht
  have hl := hu t ht''
  set Q := ustates Q0 u t with hQ
  set e := u[t] with he'
  have hQ' : ustates Q0 u (t + 1) = UEv.next Q e := ustates_succ _ _ t ht''
  rw [(H0_hist hu).2 t (by omega), H0_get _ _ t ht] at he
  rw [lp_eq _ t ht, H0_get _ _ t ht]
  have hsQ : ∀ i, i = 0 ∨ i = 1 → ∀ z, sQ Q0 u (t + i) z = (if i = 0 then sideState Q else sideState (UEv.next Q e)).2 z := by
    intro i hi z; rcases hi with rfl | rfl
    · rfl
    · simp only [sQ, sideState, show (1 : ℕ) ≠ 0 by decide, if_false]; rw [hQ']
  obtain ⟨x, b, y, hp, (⟨hq, hadj⟩ | ⟨rfl, rfl, hq⟩)⟩ := uev_shape hl
  · have hxy := adj_ne hadj
    obtain ⟨hl', hn'⟩ := side_move hl hp hq hadj
    have hH : H0ev Q e = recolourEv (sideState Q) ⟨b, x, y⟩ (pflag (sideState Q)) (pflag (sideState (UEv.next Q e))) := by
      simp [H0ev, hp, hq, fold_pos, hxy]
    rw [hH] at he ⊢
    have hc := pflag_cons hl'
    rw [hn'] at hc
    have he2 := (stepEdge_recolour (sideState Q) ⟨b, x, y⟩ hl' _ _ hc).1 he
    have hcs := colour_step hl' he2
    obtain ⟨ha, hc'⟩ := he2.offsets
    rw [hsQ _ ha, hsQ _ hc']
    have hrx : (recolourEv (sideState Q) ⟨b, x, y⟩ (pflag (sideState Q)) (pflag (sideState (UEv.next Q e)))).x = x := rfl
    have hry : (recolourEv (sideState Q) ⟨b, x, y⟩ (pflag (sideState Q)) (pflag (sideState (UEv.next Q e)))).y = y := rfl
    rw [hrx, hry]
    simp only [decide_eq_false hxy, Bool.and_false, Bool.xor_false]
    have hat : ∀ i, i = 0 ∨ i = 1 → at01 (sideState Q) ⟨b, x, y⟩ i =
        (if i = 0 then sideState Q else sideState (UEv.next Q e)) := by
      intro i hi; rcases hi with rfl | rfl
      · simp [at01]
      · simp [at01, hn']
    rw [hat _ ha, hat _ hc'] at hcs
    exact hcs
  · have hH : H0ev Q e = ⟨true, 0, 0⟩ := by simp [H0ev, hp, hq, fold_pos]
    rw [hH] at he ⊢
    obtain ⟨hQp, -, hQq⟩ := hl
    rw [hp] at hQp; rw [hq] at hQq
    cases he with
    | vert z hz hne =>
      refine ⟨fun _ => ?_, fun h1 => absurd h1 (by simp)⟩
      simp only [add_zero, decide_true, Bool.and_true]
      rw [hsQ 1 (Or.inr rfl)]
      have h0 := hsQ 0 (Or.inl rfl) z; simp only [add_zero] at h0; rw [h0]
      simp only [show (1 : ℕ) ≠ 0 by decide, if_false, if_true, sideState, UEv.next, hp, hq, pos_inj]
      by_cases hz0 : z = 0
      · subst hz0; cases b <;> simp_all
      · simp [hz0]
    | e10 hne => exact absurd rfl hne
    | e21 hne => exact absurd rfl hne
    | e11 hne => exact absurd rfl hne
    | e20 hne => exact absurd rfl hne

end WilfInvolution

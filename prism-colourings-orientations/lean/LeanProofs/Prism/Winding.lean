import LeanProofs.Prism.Lift

/-!
# Stanley EC1 supplement 4.7(b): a winding walk gives a winding cycle (Lemma 1, the winding case)

In a square-free orientation, a closed walk of the prism that winds round it `k > 0` times gives a forward winding
cycle (`fwd_of_lifted`), and one that winds backwards gives a backward cycle. In the paper a directed cycle that uses
one edge of every gap is a winding cycle whose horizontal edges all point the same way; here the cycle is extracted
from a walk.

* `rung_dir`: in a square-free ladder, if one vertex of a column reaches the other, the rung points that way
  (otherwise the two would close a cycle, which `no_lifted_cycle` forbids).
* `cross`: a walk from the left of gap `j` to its right crosses the gap forwards, on some level.
* Along a walk across `2n` gaps, choose the crossing levels one gap at a time, each reached from the last, so
  consecutive levels are joined by correctly oriented rungs. If the level at some gap equals the level `n` gaps
  later, one period of the choice is a forward route. Otherwise every gap is forward on both levels, and the top cycle
  is a forward route.
-/

namespace Prism

open Relation

variable {n : ℕ} {hn : 0 < n} {r : Fin n → Bool} {g : Fin n → Bool × Bool}

lemma larc_shift (m : ℤ) {x y : ℤ × Bool} (h : larc hn r g x y) :
    larc hn r g (x.1 + m * n, x.2) (y.1 + m * n, y.2) := by
  unfold larc at h ⊢
  simp only [toFin_add_mul]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨by rw [h1], h2⟩
  · exact Or.inr (Or.inl ⟨by rw [h1]; ring, h2, h3⟩)
  · exact Or.inr (Or.inr ⟨by rw [h1]; ring, h2, h3⟩)

lemma rtg_shift (m : ℤ) {x y : ℤ × Bool} (h : ReflTransGen (larc hn r g) x y) :
    ReflTransGen (larc hn r g) (x.1 + m * n, x.2) (y.1 + m * n, y.2) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih => exact ih.tail (larc_shift m h)

/-- **Rungs follow reachability.** If `(c, l)` reaches `(c, l')` with `l ≠ l'`, the rung points from `l` to `l'`. -/
lemma rung_dir (hsf : ∀ i, ¬ dirSquare hn r g i) {c : ℤ} {l l' : Bool} (hne : l ≠ l')
    (h : ReflTransGen (larc hn r g) (c, l) (c, l')) : r (toFin hn c) = l := by
  by_contra hr
  have hr' : r (toFin hn c) = l' := by cases l <;> cases l' <;> cases hrc : r (toFin hn c) <;> simp_all
  have back : larc hn r g (c, l') (c, l) := by
    left; refine ⟨rfl, ?_⟩; simp only; rw [hr']
    cases l <;> cases l' <;> simp_all
  exact no_lifted_cycle hsf (c, l) (TransGen.tail' h back)

/-- **A walk crossing gap `j` crosses it forwards.** -/
lemma cross {u v : ℤ × Bool} (h : ReflTransGen (larc hn r g) u v) (j : ℤ) (hu : u.1 ≤ j) (hv : j < v.1) :
    ∃ l, lev (g (toFin hn j)) l = true ∧ ReflTransGen (larc hn r g) u (j, l) ∧
      ReflTransGen (larc hn r g) (j + 1, l) v := by
  induction h with
  | refl => omega
  | @tail w v huw hwv ih =>
    rcases hwv with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨l, hl, h4, h5⟩ := ih (by omega)
      exact ⟨l, hl, h4, h5.tail (Or.inl ⟨h1, h2⟩)⟩
    · by_cases hw : j < w.1
      · obtain ⟨l, hl, h4, h5⟩ := ih hw
        exact ⟨l, hl, h4, h5.tail (Or.inr (Or.inl ⟨h1, h2, h3⟩))⟩
      · have e : w.1 = j := by omega
        refine ⟨w.2, by rw [← e]; exact h3, ?_, ?_⟩
        · have : w = (j, w.2) := Prod.ext e rfl
          rw [← this]; exact huw
        · have : v = (j + 1, w.2) := Prod.ext (by omega) h2.symm
          rw [← this]
    · obtain ⟨l, hl, h4, h5⟩ := ih (by omega)
      exact ⟨l, hl, h4, h5.tail (Or.inr (Or.inr ⟨h1, h2, h3⟩))⟩

/-- Crossing levels for the first `T` gaps, each reached from the one before. -/
lemma levels {x y : ℤ × Bool} (h : ReflTransGen (larc hn r g) x y) {T : ℕ} (hT : x.1 + T ≤ y.1) :
    ∃ lam : ℕ → Bool, (∀ t < T, lev (g (toFin hn (x.1 + t))) (lam t) = true ∧
        ReflTransGen (larc hn r g) (x.1 + t + 1, lam t) y) ∧
      ∀ t, t + 1 < T → ReflTransGen (larc hn r g) (x.1 + t + 1, lam t) (x.1 + t + 1, lam (t + 1)) := by
  induction T with
  | zero => exact ⟨fun _ => false, fun t ht => absurd ht (by omega), fun t ht => absurd ht (by omega)⟩
  | succ T ih =>
    obtain ⟨lam, hP, hL⟩ := ih (by omega)
    rcases T with _ | T
    · obtain ⟨l, hl, _, h5⟩ := cross h x.1 le_rfl (by push_cast at hT; omega)
      refine ⟨fun _ => l, fun t ht => ?_, fun t ht => absurd ht (by omega)⟩
      obtain rfl : t = 0 := by omega
      simpa using ⟨hl, h5⟩
    · -- the crossing of gap `x.1 + T + 1`, reached from the crossing of the gap before
      have hprev := (hP T (by omega)).2
      obtain ⟨l, hl, h4, h5⟩ := cross hprev (x.1 + T + 1) le_rfl (by push_cast at hT; omega)
      refine ⟨fun t => if t = T + 1 then l else lam t, fun t ht => ?_, fun t ht => ?_⟩
      · by_cases e : t = T + 1
        · subst e; simp only [ite_true]; push_cast; rw [← add_assoc]; exact ⟨hl, h5⟩
        · simp only [e, ite_false]; exact hP t (by omega)
      · by_cases e : t + 1 = T + 1
        · simp only [if_neg (show ¬ (t = T + 1) by omega), if_pos e]
          obtain rfl : t = T := by omega
          push_cast at h4 ⊢; exact h4
        · simp only [show ¬ (t = T + 1) by omega, e, ite_false]; exact hL t (by omega)

/-- **A walk winding `k > 0` times forwards gives a forward winding cycle.** -/
theorem fwd_of_lifted (hsf : ∀ i, ¬ dirSquare hn r g i) {x : ℤ × Bool} {k : ℕ} (hk : 0 < k)
    (h : TransGen (larc hn r g) x (x.1 + k * n, x.2)) : fwd hn r g := by
  -- go round twice as often
  have h2 : ReflTransGen (larc hn r g) x (x.1 + (2 * k : ℕ) * n, x.2) := by
    have := rtg_shift (k : ℤ) h.to_reflTransGen
    simp only at this
    have e : x.1 + (k : ℤ) * n + k * n = x.1 + ((2 * k : ℕ) : ℤ) * n := by push_cast; ring
    rw [e] at this
    exact h.to_reflTransGen.trans this
  have hT : x.1 + ((2 * n : ℕ) : ℤ) ≤ x.1 + ((2 * k : ℕ) : ℤ) * n := by
    push_cast; nlinarith
  obtain ⟨lam, hP, hL⟩ := levels h2 (T := 2 * n) (by simpa using hT)
  set a := x.1
  -- consecutive levels are joined by correctly oriented rungs
  have hrung : ∀ t, t + 1 < 2 * n → lam t ≠ lam (t + 1) → r (toFin hn (a + t + 1)) = lam t :=
    fun t ht hne => rung_dir hsf hne (hL t ht)
  by_cases hA : ∃ s < n, lam s = lam (s + n)
  · obtain ⟨s, hs, hss⟩ := hA
    -- one period of the levels, starting at gap `a + s`
    let d : ℤ → ℕ := fun c => ((c - a - s) % n).toNat
    have hd_lt : ∀ c, d c < n := fun c => by
      have h1 := Int.emod_nonneg (c - a - s) (show (n : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos (c - a - s) (show (0 : ℤ) < n by omega)
      simp only [d]; omega
    have hd_val : ∀ c, (d c : ℤ) = (c - a - s) % n := fun c =>
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hd_col : ∀ c, toFin hn (a + ((s + d c : ℕ) : ℤ)) = toFin hn c := fun c => by
      rw [toFin_eq_iff]; push_cast; rw [hd_val]
      have : (a + (s + (c - a - s) % n)) % n = (a + s + (c - a - s)) % n := by
        rw [← add_assoc, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
      rw [this]; ring_nf
    have hd_succ : ∀ c, lam (s + d (c + 1)) = lam (s + d c + 1) := fun c => by
      have e : ((c + 1 - a - s) % n) = ((c - a - s) % n + 1) % n := by
        rw [Int.emod_add_emod]; ring_nf
      by_cases hlt : d c + 1 < n
      · have : d (c + 1) = d c + 1 := by
          have h3 : ((c - a - s) % n + 1) % n = (c - a - s) % n + 1 :=
            Int.emod_eq_of_lt (by have := Int.emod_nonneg (c - a - s) (show (n : ℤ) ≠ 0 by omega); omega)
              (by have := hd_val c; omega)
          simp only [d]; rw [e, h3]; have := hd_val c; omega
        rw [this]; rfl
      · have hdn : d c + 1 = n := by have := hd_lt c; omega
        have : d (c + 1) = 0 := by
          have h3 : ((c - a - s) % n + 1) % n = 0 := by
            rw [show (c - a - s) % n + 1 = n by have := hd_val c; omega]; exact Int.emod_self
          simp only [d]; rw [e, h3]; rfl
        rw [this, add_zero, add_assoc, hdn, hss]
    have hd_cong : ∀ c c' : ℤ, c % n = c' % n → d c = d c' := fun c c' e => by
      have : (c - a - s) % n = (c' - a - s) % n := by
        have hm : c ≡ c' [ZMOD n] := e
        exact (hm.sub_right _).sub_right _
      simp only [d]; rw [this]
    refine ⟨fun i => lam (s + d i), fun i => ?_⟩
    have hdi := hd_lt (i : ℤ)
    have hlev := (hP (s + d i) (by omega)).1
    rw [show a + ((s + d i : ℕ) : ℤ) = a + ((s + d i : ℕ) : ℤ) from rfl, hd_col, toFin_coe] at hlev
    have hnext : lam (s + d ((nxt hn i : Fin n) : ℤ)) = lam (s + d i + 1) := by
      rw [← hd_succ]; congr 2
      apply hd_cong
      have : (((nxt hn i).val : ℕ) : ℤ) = ((i : ℤ) + 1) % n := by
        simp only [nxt]; push_cast; rfl
      rw [this, Int.emod_emod_of_dvd _ (dvd_refl _)]
    have hcol : toFin hn (a + ((s + d i : ℕ) : ℤ) + 1) = nxt hn i := by
      rw [toFin_succ, hd_col, toFin_coe]
    have hr := hrung (s + d i) (by omega)
    push_cast at hr hcol
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h0 h1 => ?_, fun h0 h1 => ?_⟩
    · simp only at h0; rw [h0] at hlev; exact hlev
    · simp only at h1; rw [h1] at hlev; exact hlev
    · simp only at h0 h1; rw [hnext] at h1
      have := hr (by rw [h0, h1]; decide)
      rw [hcol, h0] at this; exact this
    · simp only at h0 h1; rw [hnext] at h1
      have := hr (by rw [h0, h1]; decide)
      rw [hcol, h0] at this; exact this
  · -- every gap is forward on both levels: the top cycle
    push Not at hA
    have hboth : ∀ i : Fin n, (g i).1 = true ∧ (g i).2 = true := by
      intro i
      let s : ℕ := (((i : ℤ) - a) % n).toNat
      have hs_val : (s : ℤ) = ((i : ℤ) - a) % n := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have hs_lt : s < n := by
        have := Int.emod_lt_of_pos ((i : ℤ) - a) (show (0 : ℤ) < n by omega); omega
      have hcol : toFin hn (a + (s : ℤ)) = i := by
        rw [← toFin_coe hn i, toFin_eq_iff, hs_val]
        rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]; ring_nf
      have hcol' : toFin hn (a + ((s + n : ℕ) : ℤ)) = i := by
        push_cast; rw [← add_assoc, show (n : ℤ) = 1 * n by ring, toFin_add_mul, hcol]
      have h1 := (hP s (by omega)).1
      have h2 := (hP (s + n) (by omega)).1
      rw [hcol] at h1; rw [hcol'] at h2
      have hne := hA s hs_lt
      cases e1 : lam s <;> cases e2 : lam (s + n) <;> simp_all [lev]
    exact ⟨fun _ => false, fun i => ⟨fun _ => (hboth i).1, fun h => by simp at h,
      fun _ h => by simp at h, fun h => by simp at h⟩⟩

/-- **In a square-free orientation, every directed closed walk winds, forwards or backwards.** -/
theorem fwd_or_bwd_of_cycle (hsf : ∀ i, ¬ dirSquare hn r g i) {v : Fin n × Bool}
    (h : TransGen (parc hn r g) v v) : fwd hn r g ∨ bwd hn r g := by
  obtain ⟨x, k, hk⟩ := lift_closed h
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · right
    have hsf' : ∀ i, ¬ dirSquare hn (revR r) (revG g) i := fun i => by
      rw [dirSquare_rev hn r g]; exact hsf i
    have hrev : TransGen (larc hn (revR r) (revG g)) (x.1 + k * n, x.2)
        ((x.1 + k * n) + ((-k).toNat : ℤ) * n, x.2) := by
      have e : (x.1 + k * n) + ((-k).toNat : ℤ) * n = x.1 := by
        rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [e]
      have : larc hn (revR r) (revG g) = Function.swap (larc hn r g) := by
        funext a b; exact propext (larc_rev a b)
      rw [this, transGen_swap]; exact hk
    exact fwd_of_lifted hsf' (by omega) hrev
  · simp only [zero_mul, add_zero] at hk
    exact absurd hk (no_lifted_cycle hsf x)
  · left
    have e : x.1 + k * n = x.1 + ((k.toNat : ℕ) : ℤ) * n := by rw [Int.toNat_of_nonneg (by omega)]
    rw [e] at hk
    exact fwd_of_lifted hsf (by omega) hk

end Prism

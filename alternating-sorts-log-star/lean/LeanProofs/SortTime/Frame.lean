import LeanProofs.SortTime.Block

/-! A projection invariant for both the square and the transposed rectangle. -/
namespace SortTime
noncomputable section
variable {m n b a d k : ℕ} {A : Mat m n} {f u : Fin b → Fin m} {g : Fin a → Fin n}

structure Frame (A : Mat m n) (f : Fin b → Fin m) (u : Fin b → Fin m)
    (g : Fin a → Fin n) (d k : ℕ) : Prop where
  front : Holds A d
  wr : Witness A d
  wc : Witness (tr A) k
  mono : StrictMono f
  packed : Shift u d
  cols : Shift g k
  rowsSel : Selects A f d k
  colsSel : Selects (tr A) g k d
  rowsSee : Sees A f g
  colsSee : Sees (tr A) g f

theorem Frame.perms (h : Frame A f u g d k) :
    ∀ i, perm A (u i) = f (perm (slice A f g) i) :=
  block_perm h.front h.mono h.packed h.cols h.rowsSel h.rowsSee

theorem Frame.project (h : Frame A f u g d k) :
    slice (rowSort A) u g = rowSort (slice A f g) := by
  funext i j
  change A (perm A (u i)) (g j) = _
  rw [h.perms]; rfl

theorem witness_after {r : ℕ} (h : Holds A r) (hw : Witness A r) :
    Witness (rowSort A) r := by
  intro i j hi hij
  have hl : i < perm A j := by
    by_contra! he
    have e : perm A j = j := (perm A).injective (h _ (by omega))
    omega
  obtain ⟨a, h0, h1⟩ := hw i _ hi hl
  refine ⟨a, fun l he => ?_, h1⟩
  change A (perm A l) a = false
  rw [h l (by omega)]
  exact h0 l he

theorem Frame.step (h : Frame A f u g d k) : Frame (tr (rowSort A)) g g u k d := by
  let τ := perm (slice A f g)
  refine ⟨(witness_step h.wc).1, witness_move _ h.wc, witness_after h.front h.wr,
    h.cols.mono, h.cols, h.packed, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [h.colsSel]
    apply and_congr_right
    intro _
    have eq (j : Fin m) (hj : j.val < d) : tr (rowSort A) i j = tr A i j :=
      congrArg (fun t => A t i) (h.front j hj)
    exact ⟨fun hz j hj => (eq j hj).trans (hz j hj),
      fun hz j hj => (eq j hj).symm.trans (hz j hj)⟩
  · intro i
    change (∃ j, u j = i) ↔ d ≤ i.val ∧ ZeroOn (A (perm A i)) k
    constructor
    · rintro ⟨j, rfl⟩
      rw [h.perms]
      exact ⟨by have := h.packed j; omega, ((h.rowsSel _).mp ⟨τ j, rfl⟩).2⟩
    · rintro ⟨hi, hz⟩
      obtain ⟨l, hl⟩ := (h.rowsSel _).mpr ⟨h.front.tail hi, hz⟩
      obtain ⟨j, rfl⟩ := τ.surjective l
      exact ⟨j, (perm A).injective ((h.perms j).trans hl)⟩
  · intro i j he
    have he' : slice (tr A) g f i = slice (tr A) g f j := by
      funext l
      obtain ⟨t, rfl⟩ := τ.surjective l
      have eq : A (perm A (u t)) (g i) = A (perm A (u t)) (g j) := congrFun he t
      rw [h.perms] at eq
      exact eq
    exact funext fun l => congrFun (h.colsSee i j he') (perm A l)
  · intro i j he
    change A (perm A (u i)) = A (perm A (u j))
    rw [h.perms, h.perms]
    apply h.rowsSee
    change slice (rowSort A) u g i = slice (rowSort A) u g j at he
    rw [h.project] at he
    exact he

def E (A : Mat m n) (l : ℕ) := seq A (2 * l)

theorem E_next (A : Mat m n) (l : ℕ) : E A (l + 1) = C A l := by
  unfold E C; rw [Nat.mul_add, Nat.mul_one]

theorem Frame.even (h : Frame A f u g d k) (l : ℕ) :
    Frame (E A (l + 1)) u u g d k ∧ slice (E A (l + 1)) u g = E (slice A f g) (l + 1) := by
  induction l with
  | zero =>
    rw [E_next, E_next, C_eq, C_eq, R_eq, R_eq]
    change Frame (colSort (rowSort A)) u u g d k ∧
      slice (colSort (rowSort A)) u g = colSort (rowSort (slice A f g))
    refine ⟨h.step.step, ?_⟩
    rw [← h.project]
    exact congrArg tr h.step.project
  | succ l ih =>
    rw [E_next, E_next, C_eq, C_eq, R_eq, R_eq]
    refine ⟨ih.1.step.step, ?_⟩
    change slice (colSort (rowSort (E A (l + 1)))) u g =
      colSort (rowSort (E (slice A f g) (l + 1)))
    rw [← ih.2, ← ih.1.project]
    exact congrArg tr ih.1.step.project

theorem Frame.odd (h : Frame A f u g d k) (l : ℕ) :
    Frame (tr (R A l)) g g u k d ∧ slice (R A l) u g = R (slice A f g) l := by
  rw [R_eq, R_eq]
  cases l with
  | zero => exact ⟨h.step, h.project⟩
  | succ l =>
    obtain ⟨hf, he⟩ := h.even l
    exact ⟨hf.step, hf.project.trans (congrArg rowSort he)⟩

theorem Frame.restrict (h : Frame A f u g d k) {s : ℕ} (hs : 1 ≤ s) :
    slice (seq A s) u g = seq (slice A f g) s := by
  by_cases e : s % 2 = 1
  · obtain ⟨l, rfl⟩ : ∃ l, s = 2 * l + 1 := ⟨s / 2, by omega⟩
    exact (h.odd l).2
  · obtain ⟨l, rfl⟩ : ∃ l, s = 2 * (l + 1) := ⟨s / 2 - 1, by omega⟩
    exact (h.even l).2

theorem Frame.T_lower (h : Frame A f u g d k) : T (slice A f g) ≤ T A := by
  have ht := (T_spec A).1
  apply T_le ht
  rw [stop_iff _ ht, ← h.restrict ht, ← h.restrict (by omega),
    (first_unchanged A ht).mpr le_rfl]

theorem Frame.square (h : Frame A f u g d k) (hall : n ≤ k + a) :
    T (slice A f g) ≤ T A ∧ T A ≤ T (slice A f g) + 1 := by
  refine ⟨h.T_lower, ?_⟩
  let B := slice A f g
  obtain ⟨l, hlo, hhi⟩ : ∃ l, T B ≤ 2 * l + 1 ∧ 2 * l + 1 ≤ T B + 1 := ⟨T B / 2, by omega, by omega⟩
  refine le_trans ?_ hhi
  apply T_le (by omega)
  apply (stop_R A l).mpr
  rw [C_eq, col_unchanged]
  have he : C B l = R B l := (first_unchanged B (t := 2 * l + 1) (by omega)).mpr hlo
  rw [C_eq, col_unchanged] at he
  obtain ⟨hf, hp⟩ := h.odd l
  intro i _
  by_cases hi : i.val < k
  · exact hf.front _ hi
  obtain ⟨j, rfl⟩ := h.cols.cover (i := i) (by omega) (by omega)
  rw [hf.perms]
  change g (perm (tr (slice (R A l) u g)) j) = g j
  rw [hp]
  exact congrArg g (he j j.isLt)

theorem square_projection (A : Mat m n) {s : Fin b → Fin m} {g : Fin a → Fin n}
    {u : Fin b → Fin m} (hs : StrictMono s) (hu : Shift u 0) (hg : Shift g k)
    (hall : n = k + a) (hz : ∀ i, (∃ j, s j = i) ↔ ZeroOn (A i) k)
    (hw : Witness (tr A) k) (hd : Function.Injective (tr (slice A s g))) :
    T (slice A s g) ≤ T A ∧ T A ≤ T (slice A s g) + 1 := by
  apply Frame.square (u := u) (d := 0) _ hall.le
  refine ⟨fun i hi => by omega, fun i j hi => by omega, hw, hs, hu, hg, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hz]; simp
  · intro i
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨by have := hg j; omega, fun l hl => by omega⟩
    · rintro ⟨hi, _⟩; exact hg.cover hi (by omega)
  · intro i j he
    funext l
    by_cases hl : l.val < k
    · exact (((hz _).mp ⟨i, rfl⟩) _ hl).trans (((hz _).mp ⟨j, rfl⟩) _ hl).symm
    obtain ⟨t, rfl⟩ := hg.cover (i := l) (by omega) (by omega)
    exact congrFun he t
  · intro i j he
    rw [hd he]

end
end SortTime

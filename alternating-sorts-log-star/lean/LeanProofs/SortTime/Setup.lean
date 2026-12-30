import LeanProofs.SortTime.Compare

/-! Recover the two selected sets from counts in the initial columns. -/
namespace SortTime
noncomputable section
open Finset
open scoped Classical
variable {m n a b k r h : ℕ}

theorem first_order (M : Mat m n) {x : Fin h → Fin n} (hx : Shift x 0)
    (hd : Function.Injective (fun i => M i ∘ x)) :
    perm (fun i => M i ∘ x) = perm M := by
  let X : Mat m h := fun i => M i ∘ x
  let σ := perm X
  have hlt (i j) (hij : i < j) : toLex (M (σ i)) < toLex (M (σ j)) := by
    apply lex_window hx (fun l hl => by omega) (fun l hl => by omega)
    apply lt_of_le_of_ne (sorted X hij.le)
    intro he
    exact hij.ne (σ.injective (hd (congrArg ofLex he)))
  apply Tuple.eq_sort_iff.mpr
  refine ⟨fun i j hij => ?_, ?_⟩
  · rcases hij.eq_or_lt with e|lt
    · rw [e]
    · exact (hlt _ _ lt).le
  · intro i j hij he
    rcases hij.eq_or_lt with e|lt
    · rw [e]
    · exact False.elim ((hlt _ _ lt).ne he)

def pop (M : Mat m n) (k : ℕ) := #{i | ZeroOn (M i) k}

theorem zero_rank (M : Mat m n) (k : ℕ) (i : Fin m) :
    ZeroOn (rowSort M i) k ↔ i.val < pop M k := by
  have h := Fin.lt_card_filter_univ_iff_apply_of_imp (j := i)
    (fun j => ZeroOn (rowSort M j) k) (fun _ _ h => zero_down (sorted M h))
  have he : pop (rowSort M) k = pop M k := by
    unfold pop
    refine card_bij (fun j _ => perm M j) ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    · exact fun _ _ _ _ he => (perm M).injective he
    · intro j hj
      obtain ⟨l, rfl⟩ := (perm M).surjective j
      exact ⟨l, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩
  rw [← he]
  exact h.symm

theorem select_A (M : Mat m n) {g : Fin a → Fin m} (hg : Shift g r)
    (hc : pop M k = r + a) : Selects (rowSort M) g r k := by
  intro i
  rw [zero_rank, hc]
  constructor
  · rintro ⟨j, rfl⟩
    have := hg j; omega
  · exact fun h => hg.cover h.1 h.2

theorem K_zero (M : Mat m n) (hc : r ≤ pop M k) :
    ∀ i : Fin n, i.val < k → ZeroOn (tr (rowSort M) i) r := by
  intro i hi j hj
  exact (zero_rank M k j).mpr (by omega) i hi

theorem select_B (M : Mat m n) {f : Fin b → Fin n}
    (hk : k < h) (hprev : r ≤ pop M k) (hc : pop M (k + 1) < r) (hr : r ≤ m)
    (hw : ∀ j : Fin n, k < j.val → j.val < h →
      ∃ i, ZeroOn (M i) (k + 1) ∧ M i j = true)
    (hf : Selects (tr (rowSort M)) f h r) : Selects (tr (rowSort M)) f k r := by
  intro j
  rw [hf]
  refine ⟨fun h => ⟨by omega, h.2⟩, ?_⟩
  rintro ⟨hj, hz⟩
  refine ⟨?_, hz⟩
  by_contra! jl
  rcases hj.eq_or_lt with e|lt
  · let i : Fin m := ⟨pop M (k + 1), by omega⟩
    have hi : i.val < r := hc
    have hi' : ZeroOn (rowSort M i) (k + 1) := by
      intro t ht
      by_cases htk : t.val < k
      · have hh : ∀ u : Fin n, u.val < k → rowSort M i u = false := by
          -- The rows zero on the first k columns extend past this position
          -- when r ≤ pop M k.
          exact (zero_rank M k i).mpr (by omega)
        exact hh t htk
      · have : t = j := Fin.ext (by omega)
        subst t; exact hz i hi
    have := (zero_rank M (k + 1) i).mp hi'
    exact lt_irrefl _ this
  · obtain ⟨i, h0, h1⟩ := hw j lt jl
    obtain ⟨t, rfl⟩ := (perm M).surjective i
    have ht := (zero_rank M (k + 1) t).mp h0
    exact Bool.false_ne_true ((hz t (by omega)).symm.trans h1)

theorem frame_from_counts (M : Mat m n) {f u : Fin b → Fin n} {g : Fin a → Fin m}
    (hf : StrictMono f) (hu : Shift u k) (hg : Shift g r)
    (hk : k < h) (hc : pop M k = r + a) (hn : pop M (k + 1) < r) (hr : r ≤ m)
    (hw : ∀ i j : Fin n, i < j → i.val ≤ k → j.val < h →
      ∃ l, ZeroOn (M l) (i.val + 1) ∧ M l j = true)
    (hb : Selects (tr (rowSort M)) f h r)
    (hp : Witness (rowSort M) r) (hwide : Wide (tr (rowSort M)) f r)
    (hd : Function.Injective (slice (tr (rowSort M)) f g))
    (hz : ∀ i, ∃ j, slice (tr (rowSort M)) f g i j = true) :
    Frame (tr (rowSort M)) f u g k r := by
  have hB := select_B M hk (by omega : r ≤ pop M k) hn hr (by
    intro j hj hj'
    exact hw ⟨k, by omega⟩ j hj le_rfl hj') hb
  have hA := select_A M hg hc
  apply rectangle_frame _ hp hf hu hg hB hA hwide hd
  apply extend_K hB hA _ (K_zero M (by omega)) hz
  intro i j hij hj
  obtain ⟨l, hl, he⟩ := hw i j hij (by omega) (by omega)
  obtain ⟨t, rfl⟩ := (perm M).surjective l
  exact ⟨t, fun x hx => hl _ (by omega), he⟩

end
end SortTime

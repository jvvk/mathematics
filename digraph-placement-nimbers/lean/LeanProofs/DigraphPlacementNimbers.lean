import LeanProofs.DigraphPlacement.Core

/-!
# The nimber `*n` needs `2n` vertices in Digraph placement (conjecture of Clow and McKay)

Formalises `digraph-placement-nimbers/paper/nimbers.tex` (Jandhyala, preprint v1, 30 Nov 2026).
Games, Conway's order and nimbers are those of `LeanProofs/DigraphPlacement/Core.lean`.

* `run_lemma` (Lemma 2): if `P ≤ *m` and `P ≰ *j` for some `j < m`, Left can make `j + 1` moves in a
  row in `P`. Proof: induction on the number of vertices, following the paper's three cases (heap
  move impossible; Right's reply in the heap forces `P/v = *j`; Right's reply `Q` in `P/v` gives
  `Q ≤ *m`, `Q ≰ *j`, and (M)).
* `blue_ge`, `red_ge`, `nim_needs` (Theorem 1, lower bound): a position equal to `*n` has at least
  `n` blue and `n` red vertices (red by colour reversal: `-G ≈ -*n ≈ *n`).
* `stack_equiv` (the Clow-McKay construction): the ordinal sum of `n` blue-red pairs equals `*n`.
* `f_nim` (Theorem 1): `2n` is the least number of vertices of a position equal to `*n`.
-/

namespace DigraphPlacement

open SGame

variable {V : Type*} [DecidableEq V] {c : V → Bool} {adj : V → V → Prop} [DecidableRel adj]

/-- **Lemma 2.** If `P ≤ *m` and `P ≰ *j` with `j < m`, then Left has a run of `j + 1` moves. -/
theorem run_lemma (S : Finset V) {j m : ℕ} (hjm : j < m) (hle : le (game c adj S) (nim m))
    (hnle : ¬ le (game c adj S) (nim j)) : LRun c adj S (j + 1) := by
  -- `P ≰ *j`: Left moving first wins `P - *j`
  rw [le_iff] at hnle
  push Not at hnle
  by_cases hheap : ∃ b ∈ (nim j).right, le b (game c adj S)
  · -- Left's winning move is not in the heap
    exfalso
    obtain ⟨b, hb, hbP⟩ := hheap
    obtain ⟨i, hi, rfl⟩ := mem_right_nim.1 hb
    exact nim_incomp (by omega : i ≠ m) (le_trans hbP hle)
  · -- so Left wins by playing a blue vertex `v`, with `*j ≤ P/v`
    obtain ⟨a, ha, hja⟩ : ∃ a ∈ (game c adj S).left, le (nim j) a := by
      by_contra h
      push Not at h hheap
      exact absurd (hnle (fun a ha => h a ha)) (by push Not; exact hheap)
    obtain ⟨v, hv, hcv, rfl⟩ := (mem_left_game c adj).1 ha
    have hcard := card_move_lt (adj := adj) hv
    -- since `P ≤ *m`, Right moving next wins `P/v - *m`
    have hnot : ¬ le (nim m) (game c adj (move adj S v)) := (le_iff.1 hle).1 _ ha
    rw [le_iff] at hnot
    push Not at hnot
    refine LRun.step S v j hv hcv ?_
    by_cases hR : ∃ a ∈ (nim m).left, le (game c adj (move adj S v)) a
    · -- Right replies in the heap, to `*i`: then `*j ≤ P/v ≤ *i`, so `i = j` and `P/v = *j`
      obtain ⟨a, ha', hPa⟩ := hR
      obtain ⟨i, hi, rfl⟩ := mem_left_nim.1 ha'
      have hij : j = i := nim_le_nim_iff.1 (le_trans hja hPa)
      subst hij
      rcases j with _ | j
      · exact LRun.zero _
      · have hnle' : ¬ le (game c adj (move adj S v)) (nim j) := fun h =>
          nim_incomp (by omega : j + 1 ≠ j) (le_trans hja h)
        exact run_lemma (move adj S v) (by omega) hPa hnle'
    · -- Right replies in `P/v`, to `Q` with `Q ≤ *m`; then `Q ≰ *j`, and (M)
      push Not at hR
      obtain ⟨b, hb, hbm⟩ := hnot hR
      obtain ⟨r, hr, -, rfl⟩ := (mem_right_game c adj).1 hb
      have hQ : ¬ le (game c adj (move adj (move adj S v) r)) (nim j) := (le_iff.1 hja).2 _ hb
      have := card_move_lt (adj := adj) hr
      exact (run_lemma _ hjm hbm hQ).mono (move_subset _ r) |>.le (by omega)
termination_by S.card

/-- **Theorem 1, blue part.** A position equal to `*n` lets Left make `n` moves in a row, so it has
at least `n` blue vertices. -/
theorem blue_ge (S : Finset V) {n : ℕ} (h : Equiv (game c adj S) (nim n)) :
    LRun c adj S n ∧ n ≤ (S.filter fun v => c v = true).card := by
  rcases n with _ | n
  · exact ⟨LRun.zero S, Nat.zero_le _⟩
  · have hnle : ¬ le (game c adj S) (nim n) := fun hle =>
      nim_incomp (by omega : n + 1 ≠ n) (le_trans h.2 hle)
    have hrun := run_lemma S (by omega) h.1 hnle
    exact ⟨hrun, hrun.le_card⟩

/-- **Theorem 1, red part** (colour reversal: the swapped position equals `-*n ≈ *n`). -/
theorem red_ge (S : Finset V) {n : ℕ} (h : Equiv (game c adj S) (nim n)) :
    n ≤ (S.filter fun v => c v = false).card := by
  have h' : Equiv (game (fun v => !c v) adj S) (nim n) :=
    ((game_not c adj S).trans h.neg).trans (neg_nim n)
  have := (blue_ge (c := fun v => !c v) S h').2
  simpa using this

/-- **Theorem 1 (lower bound).** Every Digraph placement game equal to `*n` has at least `n` blue
and at least `n` red vertices. -/
theorem nim_needs (S : Finset V) {n : ℕ} (h : Equiv (game c adj S) (nim n)) :
    n ≤ (S.filter fun v => c v = true).card ∧ n ≤ (S.filter fun v => c v = false).card :=
  ⟨(blue_ge S h).2, red_ge S h⟩

/-! ### The construction `*:*:...:*` on `2n` vertices -/

/-- Pairs `(i, b)`, `b = true` blue; arcs from each vertex of pair `i` to its partner and to every
vertex of the pairs `i' > i`. -/
def stackAdj (n : ℕ) : Fin n × Bool → Fin n × Bool → Prop := fun p q =>
  (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ p.1 < q.1

instance (n : ℕ) : DecidableRel (stackAdj n) := fun _ _ => by unfold stackAdj; infer_instance

/-- The pairs `0, ..., k-1`. -/
def stackSet (n k : ℕ) : Finset (Fin n × Bool) := Finset.univ.filter fun p => p.1.val < k

lemma move_stack (n k : ℕ) (p : Fin n × Bool) (hp : p ∈ stackSet n k) :
    move (stackAdj n) (stackSet n k) p = stackSet n p.1.val := by
  ext q
  obtain ⟨⟨i, hi⟩, b⟩ := p
  obtain ⟨⟨i', hi'⟩, b'⟩ := q
  simp [move, stackSet, stackAdj] at hp ⊢
  constructor
  · rintro ⟨-, h2, h3, h4⟩
    rcases lt_or_eq_of_le h4 with h | h
    · exact h
    · exact absurd (h3 h.symm).symm (h2 h)
  · intro h
    exact ⟨by omega, fun e => by omega, fun e => by omega, by omega⟩

/-- The stack on `k ≤ n` pairs equals `*k`. -/
theorem stack_equiv (n : ℕ) : ∀ k ≤ n,
    Equiv (game (fun p : Fin n × Bool => p.2) (stackAdj n) (stackSet n k)) (nim k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hmem : ∀ i (hi : i < k) (b : Bool), ((⟨i, by omega⟩ : Fin n), b) ∈ stackSet n k :=
      fun i hi b => by simp [stackSet, hi]
    apply congr_equiv
    · intro a ha
      obtain ⟨p, hp, -, rfl⟩ := (mem_left_game _ _).1 ha
      rw [move_stack n k p hp]
      have hpk : p.1.val < k := by simpa [stackSet] using hp
      exact ⟨nim p.1.val, mem_left_nim.2 ⟨_, hpk, rfl⟩, ih _ hpk (by omega)⟩
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_left_nim.1 ha
      refine ⟨_, (mem_left_game _ _).2 ⟨_, hmem i hi true, rfl, rfl⟩, ?_⟩
      rw [move_stack n k _ (hmem i hi true)]
      exact ih i hi (by omega)
    · intro a ha
      obtain ⟨p, hp, -, rfl⟩ := (mem_right_game _ _).1 ha
      rw [move_stack n k p hp]
      have hpk : p.1.val < k := by simpa [stackSet] using hp
      exact ⟨nim p.1.val, mem_right_nim.2 ⟨_, hpk, rfl⟩, ih _ hpk (by omega)⟩
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_right_nim.1 ha
      refine ⟨_, (mem_right_game _ _).2 ⟨_, hmem i hi false, rfl, rfl⟩, ?_⟩
      rw [move_stack n k _ (hmem i hi false)]
      exact ih i hi (by omega)

/-- `*n` is realised on `k` vertices. -/
def RealisesNim (n k : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (c : V → Bool) (adj : V → V → Prop)
    (_ : DecidableRel adj), Fintype.card V = k ∧ Equiv (game c adj Finset.univ) (nim n)

/-- **Theorem 1.** `f(*n) = 2n`: the least number of vertices of a Digraph placement game equal to
`*n` is `2n`. -/
theorem f_nim (n : ℕ) : IsLeast {k | RealisesNim n k} (2 * n) := by
  constructor
  · refine ⟨Fin n × Bool, inferInstance, inferInstance, fun p => p.2, stackAdj n, inferInstance,
      by simp [Fintype.card_prod]; ring, ?_⟩
    have huniv : (Finset.univ : Finset (Fin n × Bool)) = stackSet n n := by
      ext p; simp [stackSet]
    rw [huniv]
    exact stack_equiv n n le_rfl
  · rintro k ⟨V, _, _, c, adj, _, hk, h⟩
    obtain ⟨hb, hr⟩ := nim_needs (Finset.univ) h
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (fun v => c v = true)
    simp only [Bool.not_eq_true, Finset.card_univ] at hsplit
    omega

end DigraphPlacement

#print axioms DigraphPlacement.run_lemma
#print axioms DigraphPlacement.nim_needs
#print axioms DigraphPlacement.stack_equiv
#print axioms DigraphPlacement.f_nim

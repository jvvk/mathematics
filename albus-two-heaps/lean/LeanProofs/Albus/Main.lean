import Mathlib

/-!
# ALBUS with two heaps: the P-positions

Rule (Games of No Chance 6, problem A19; R. J. Nowakowski's list): a move removes `r ≥ 1` counters from one
heap, where `r` is not equal to the size of any current heap. Normal play. With heaps `a, b ≥ 1`, changing
`a` to `a'` removes `r = a - a'`; `r ≠ a` means `a' ≥ 1`, and `r ≠ b` means `a - a' ≠ b`.

Write `v p n` for the exponent of `p` in `n`, `s n = v 2 n + v 3 n + v 5 n`,
`S = {k : s k even}`, `T = {k : v 2 k = 0, v 3 k and v 5 k even}`.

**Theorem.** The P-positions are exactly `{k, k}` and `{k, 2k}` for `k ∈ S`, and `{2k, 3k}` and `{3k, 5k}` for
`k ∈ T` (`inP`, as an ordered relation, symmetric by `inP_symm`).

Proof (Claude, 2026-12-24; Codex check CORRECT), formalised step by step:
* `inP_facts`: each of the seven ways for `c` to be a partner of `y` (that is, `inP c y`), with the
  2-, 3- and 5-adic valuations of `c` and `y` (Lemma 2 of the paper).
* `no_move_inside` (Lemma 4): two partners `x' < x` of the same `y` satisfy `x = x' + y`, so the move between
  them removes `y` counters and is illegal.
* `exists_low_partner`: every `n ≥ 1` has a partner `u ≤ n`.
* `move_into` (Lemma 5): every position not in `P*` has a move into `P*`.
* `isPPositions_inP` and `pPositions_unique`: `P*` satisfies the recursive characterisation of the
  P-positions (a position is P iff every move leads to a position that is not P), and any set satisfying it
  agrees with `P*` on all positions.
-/

namespace Albus

/-- Exponent of `p` in `n`. -/
abbrev v (p n : ℕ) : ℕ := n.factorization p

def S (n : ℕ) : Prop := (v 2 n + v 3 n + v 5 n) % 2 = 0

def T (n : ℕ) : Prop := v 2 n = 0 ∧ v 3 n % 2 = 0 ∧ v 5 n % 2 = 0

/-- `c` is a partner of `y`: the position `{c, y}` is in `P*`. -/
def inP (c y : ℕ) : Prop :=
  (c = y ∧ S y) ∨ (2 * c = y ∧ S c) ∨ (c = 2 * y ∧ S y) ∨
  (∃ k, T k ∧ c = 2 * k ∧ y = 3 * k) ∨ (∃ k, T k ∧ c = 3 * k ∧ y = 2 * k) ∨
  (∃ k, T k ∧ c = 3 * k ∧ y = 5 * k) ∨ (∃ k, T k ∧ c = 5 * k ∧ y = 3 * k)

theorem inP_symm {c y : ℕ} (h : inP c y) : inP y c := by
  unfold inP at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩
  · exact Or.inl ⟨h1.symm, h1 ▸ h2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))
  · exact Or.inr (Or.inl ⟨h1.symm, h2⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h.1, h.2.2, h.2.1⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h.1, h.2.2, h.2.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, h.1, h.2.2, h.2.1⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h.1, h.2.2, h.2.1⟩)))))

/-- Valuations of `p * k`. -/
lemma v_mul {p q k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    v q (p * k) = v q k + if p = q then 1 else 0 := by
  simp only [v]
  rw [Nat.factorization_mul hp.ne_zero hk, Finsupp.add_apply, hp.factorization, Finsupp.single_apply]
  omega

lemma v2 {k : ℕ} (hk : k ≠ 0) : v 2 (2 * k) = v 2 k + 1 ∧ v 3 (2 * k) = v 3 k ∧ v 5 (2 * k) = v 5 k := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [v_mul Nat.prime_two hk] <;> simp

lemma v3 {k : ℕ} (hk : k ≠ 0) : v 2 (3 * k) = v 2 k ∧ v 3 (3 * k) = v 3 k + 1 ∧ v 5 (3 * k) = v 5 k := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [v_mul Nat.prime_three hk] <;> simp

lemma v5 {k : ℕ} (hk : k ≠ 0) : v 2 (5 * k) = v 2 k ∧ v 3 (5 * k) = v 3 k ∧ v 5 (5 * k) = v 5 k + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [v_mul Nat.prime_five hk] <;> simp

/-- Lemma 2 in valuation form: the seven partner shapes, each with the valuations it forces. -/
theorem inP_facts {c y : ℕ} (hy : 1 ≤ y) (h : inP c y) :
    (c = y ∧ (v 2 y + v 3 y + v 5 y) % 2 = 0) ∨
    (2 * c = y ∧ v 2 y = v 2 c + 1 ∧ v 3 y = v 3 c ∧ v 5 y = v 5 c ∧
      (v 2 c + v 3 c + v 5 c) % 2 = 0) ∨
    (c = 2 * y ∧ v 2 c = v 2 y + 1 ∧ v 3 c = v 3 y ∧ v 5 c = v 5 y ∧
      (v 2 y + v 3 y + v 5 y) % 2 = 0) ∨
    (∃ k, c = 2 * k ∧ y = 3 * k ∧ v 2 y = 0 ∧ v 3 y % 2 = 1 ∧ v 5 y % 2 = 0 ∧
      v 2 c = 1 ∧ v 3 c + 1 = v 3 y ∧ v 5 c = v 5 y) ∨
    (∃ k, c = 3 * k ∧ y = 2 * k ∧ v 2 y = 1 ∧ v 3 y % 2 = 0 ∧ v 5 y % 2 = 0 ∧
      v 2 c = 0 ∧ v 3 c = v 3 y + 1 ∧ v 5 c = v 5 y) ∨
    (∃ k, c = 3 * k ∧ y = 5 * k ∧ v 2 y = 0 ∧ v 3 y % 2 = 0 ∧ v 5 y % 2 = 1 ∧
      v 2 c = 0 ∧ v 3 c = v 3 y + 1 ∧ v 5 c + 1 = v 5 y) ∨
    (∃ k, c = 5 * k ∧ y = 3 * k ∧ v 2 y = 0 ∧ v 3 y % 2 = 1 ∧ v 5 y % 2 = 0 ∧
      v 2 c = 0 ∧ v 3 c + 1 = v 3 y ∧ v 5 c = v 5 y + 1) := by
  unfold inP S T at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hT, h1, h2⟩ | ⟨k, hT, h1, h2⟩ | ⟨k, hT, h1, h2⟩ |
      ⟨k, hT, h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · have hc : c ≠ 0 := by omega
    obtain ⟨a1, a2, a3⟩ := v2 hc
    subst h1; exact Or.inr (Or.inl ⟨rfl, a1, a2, a3, h2⟩)
  · have : y ≠ 0 := by omega
    obtain ⟨a1, a2, a3⟩ := v2 this
    subst h1; exact Or.inr (Or.inr (Or.inl ⟨rfl, a1, a2, a3, h2⟩))
  · have hk : k ≠ 0 := by omega
    obtain ⟨a1, a2, a3⟩ := v2 hk; obtain ⟨b1, b2, b3⟩ := v3 hk
    subst h1 h2
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl, rfl, ?_⟩))); omega
  · have hk : k ≠ 0 := by omega
    obtain ⟨a1, a2, a3⟩ := v2 hk; obtain ⟨b1, b2, b3⟩ := v3 hk
    subst h1 h2
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl, rfl, ?_⟩)))); omega
  · have hk : k ≠ 0 := by omega
    obtain ⟨a1, a2, a3⟩ := v5 hk; obtain ⟨b1, b2, b3⟩ := v3 hk
    subst h1 h2
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl, rfl, ?_⟩))))); omega
  · have hk : k ≠ 0 := by omega
    obtain ⟨a1, a2, a3⟩ := v5 hk; obtain ⟨b1, b2, b3⟩ := v3 hk
    subst h1 h2
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, rfl, rfl, ?_⟩))))); omega

/-- Lemma 4: two partners `x' < x` of the same heap `y` differ by `y`. -/
theorem no_move_inside {x x' y : ℕ} (hy : 1 ≤ y) (h : inP x y) (h' : inP x' y) (hlt : x' < x) :
    x = x' + y := by
  have f := inP_facts hy h
  have f' := inP_facts hy h'
  rcases f with f | f | f | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ <;>
  rcases f' with g | g | g | ⟨j, g⟩ | ⟨j, g⟩ | ⟨j, g⟩ | ⟨j, g⟩ <;> omega

/-- A positive exponent of `p` means `p` divides. -/
lemma dvd_of_v {p n : ℕ} (h : 1 ≤ v p n) : ∃ w, n = p * w := by
  have : p ∣ n := Nat.dvd_of_factorization_pos (by simp only [v] at h; omega)
  obtain ⟨w, hw⟩ := this; exact ⟨w, hw⟩

/-- Every heap `n ≥ 1` has a partner `u ≤ n` (the least partner of Lemma 2). -/
theorem exists_low_partner {n : ℕ} (hn : 1 ≤ n) : ∃ u, inP u n ∧ u ≤ n := by
  by_cases hs : (v 2 n + v 3 n + v 5 n) % 2 = 0
  · exact ⟨n, Or.inl ⟨rfl, hs⟩, le_rfl⟩
  by_cases h2 : 1 ≤ v 2 n
  · obtain ⟨w, rfl⟩ := dvd_of_v (p := 2) h2
    have hw : w ≠ 0 := by omega
    obtain ⟨a1, a2, a3⟩ := v2 hw
    refine ⟨w, Or.inr (Or.inl ⟨rfl, ?_⟩), by omega⟩
    unfold S; omega
  by_cases h3 : v 3 n % 2 = 1
  · obtain ⟨w, rfl⟩ := dvd_of_v (p := 3) (n := n) (by omega)
    have hw : w ≠ 0 := by omega
    obtain ⟨a1, a2, a3⟩ := v3 hw
    refine ⟨2 * w, Or.inr (Or.inr (Or.inr (Or.inl ⟨w, ?_, rfl, rfl⟩))), by omega⟩
    unfold T; omega
  · obtain ⟨w, rfl⟩ := dvd_of_v (p := 5) (n := n) (by omega)
    have hw : w ≠ 0 := by omega
    obtain ⟨a1, a2, a3⟩ := v5 hw
    refine ⟨3 * w, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, ?_, rfl, rfl⟩))))), by omega⟩
    unfold T; omega

/-- Corollary: every heap size `n ≥ 1` is the larger heap of exactly one P-position. -/
theorem unique_low_partner {n : ℕ} (hn : 1 ≤ n) : ∃! u, inP u n ∧ u ≤ n := by
  obtain ⟨u, hu, hun⟩ := exists_low_partner hn
  refine ⟨u, ⟨hu, hun⟩, fun w ⟨hw, hwn⟩ ↦ ?_⟩
  have hw1 : 1 ≤ w := by
    rcases inP_facts hn hw with f | f | f | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ <;> omega
  have hu1 : 1 ≤ u := by
    rcases inP_facts hn hu with f | f | f | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ <;> omega
  rcases lt_trichotomy w u with h | h | h
  · have := no_move_inside hn hu hw h; omega
  · exact h
  · have := no_move_inside hn hw hu h; omega

/-- A legal move from `{a, b}` to `{a', b'}`: one heap shrinks, stays `≥ 1`, and the number removed is not
the other heap. -/
def Move (a b a' b' : ℕ) : Prop :=
  (b' = b ∧ 1 ≤ a' ∧ a' < a ∧ a - a' ≠ b) ∨ (a' = a ∧ 1 ≤ b' ∧ b' < b ∧ b - b' ≠ a)

/-- Lemma 5 with `a ≤ b`: a position outside `P*` has a move into `P*`. -/
theorem move_into_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hn : ¬ inP a b) :
    ∃ a' b', Move a b a' b' ∧ inP a' b' := by
  by_contra hno
  push Not at hno
  -- every partner of `b` is at least `a`
  have hb : ∀ c, inP c b → a ≤ c := by
    intro c hc
    by_contra hlt; push Not at hlt
    have hc1 : 1 ≤ c := by
      rcases inP_facts (by omega) hc with f | f | f | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ <;> omega
    exact hno c b (Or.inl ⟨rfl, hc1, hlt, by omega⟩) hc
  obtain ⟨u, hu, hua⟩ := exists_low_partner ha
  have hu1 : 1 ≤ u := by
    rcases inP_facts ha hu with f | f | f | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ | ⟨k, f⟩ <;> omega
  -- the move `b → u` lands in `P*`, so it must be illegal: `b = a + u` (or `u = b`, then `a = b = u`)
  have hbu : b = a + u := by
    by_contra hne
    rcases Nat.lt_or_ge u b with hlt | hge
    · exact hno a u (Or.inr ⟨rfl, hu1, hlt, by omega⟩) (inP_symm hu)
    · have : u = a := by omega
      have : a = b := by omega
      subst_vars; exact hn (inP_symm hu)
  subst hbu
  unfold inP at hu
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hT, h1, h2⟩ | ⟨k, hT, h1, h2⟩ | ⟨k, hT, h1, h2⟩ |
      ⟨k, hT, h1, h2⟩
  · -- u = a: {a, 2a} ∈ P*
    subst h1; exact hn (Or.inr (Or.inl ⟨by ring, h2⟩))
  · -- a = 2u (cases (b) and (c))
    subst h1
    have hu0 : u ≠ 0 := by omega
    obtain ⟨a1, a2, a3⟩ := v2 hu0
    unfold S at h2
    by_cases he : 1 ≤ v 2 u
    · -- `a` has 2-exponent at least 2: `b/2 = 3u/2 < a` is a partner of `b = 3u`
      obtain ⟨w, rfl⟩ := dvd_of_v (p := 2) he
      have hw : w ≠ 0 := by omega
      obtain ⟨c1, c2, c3⟩ := v2 hw; obtain ⟨d1, d2, d3⟩ := v3 hw
      have := hb (3 * w) (Or.inr (Or.inl ⟨by ring, by unfold S; omega⟩))
      omega
    · by_cases ht : v 3 u % 2 = 0
      · -- `u ∈ T`: `{2u, 3u} ∈ P*`
        exact hn (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, ⟨by omega, ht, by omega⟩, rfl, by ring⟩))))
      · -- `v 3 u`, `v 5 u` odd: `3b/5 = 9u/5 < a` is a partner of `b = 3u`
        obtain ⟨w, rfl⟩ := dvd_of_v (p := 5) (n := u) (by omega)
        have hw : w ≠ 0 := by omega
        obtain ⟨c1, c2, c3⟩ := v5 hw
        obtain ⟨d1, d2, d3⟩ := v3 hw
        have := hb (3 * (3 * w))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨3 * w, by unfold T; omega, rfl, by ring⟩))))))
        omega
  · omega
  · -- u = 2k, a = 3k: `{3k, 5k} ∈ P*`
    subst h1 h2
    exact hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hT, rfl, by ring⟩))))))
  · omega
  · -- u = 3k, a = 5k (case (e)): `b/2 = 4k < a` is a partner of `b = 8k`
    subst h1 h2
    have hk : k ≠ 0 := by omega
    have e1 := v2 hk
    have e2 := v2 (show 2 * k ≠ 0 by omega)
    unfold T at hT
    have := hb (2 * (2 * k)) (Or.inr (Or.inl ⟨by ring, by unfold S; omega⟩))
    omega
  · omega

theorem move_symm {a b a' b' : ℕ} (h : Move a b a' b') : Move b a b' a' := by
  unfold Move at *; tauto

/-- Lemma 5: every position outside `P*` has a move into `P*`. -/
theorem move_into {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : ¬ inP a b) :
    ∃ a' b', Move a b a' b' ∧ inP a' b' := by
  rcases le_total a b with h | h
  · exact move_into_le ha h hn
  · obtain ⟨a', b', hm, hq⟩ := move_into_le hb h (fun h' ↦ hn (inP_symm h'))
    exact ⟨b', a', move_symm hm, inP_symm hq⟩

/-- The recursive characterisation of the P-positions: on positions with both heaps `≥ 1`, a position is a
P-position iff every move leads to a position that is not one. -/
def IsPPositions (Q : ℕ → ℕ → Prop) : Prop :=
  ∀ a b, 1 ≤ a → 1 ≤ b → (Q a b ↔ ∀ a' b', Move a b a' b' → ¬ Q a' b')

lemma move_pos {a b a' b' : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : Move a b a' b') :
    1 ≤ a' ∧ 1 ≤ b' ∧ a' + b' < a + b := by
  unfold Move at h; omega

/-- **Theorem.** `P*` satisfies the characterisation (Lemmas 4 and 5). -/
theorem isPPositions_inP : IsPPositions inP := by
  intro a b ha hb
  constructor
  · intro h a' b' hm h'
    unfold Move at hm
    rcases hm with ⟨rfl, h1, hlt, hne⟩ | ⟨rfl, h1, hlt, hne⟩
    · exact hne (by have := no_move_inside hb h h' hlt; omega)
    · have := no_move_inside ha (inP_symm h) (inP_symm h') hlt; omega
  · intro h
    by_contra hn
    obtain ⟨a', b', hm, hp⟩ := move_into ha hb hn
    exact h a' b' hm hp

/-- The characterisation determines the set: any `Q` satisfying it agrees with `P*` on every position. -/
theorem pPositions_unique {Q : ℕ → ℕ → Prop} (hQ : IsPPositions Q) :
    ∀ a b, 1 ≤ a → 1 ≤ b → (Q a b ↔ inP a b) := by
  have key : ∀ N a b, a + b ≤ N → 1 ≤ a → 1 ≤ b → (Q a b ↔ inP a b) := by
    intro N
    induction N with
    | zero => intro a b h ha; omega
    | succ N ih =>
      intro a b hN ha hb
      rw [hQ a b ha hb, isPPositions_inP a b ha hb]
      constructor <;> intro h a' b' hm <;>
        obtain ⟨h1, h2, h3⟩ := move_pos ha hb hm <;>
        [rw [← ih a' b' (by omega) h1 h2]; rw [ih a' b' (by omega) h1 h2]] <;> exact h a' b' hm
  exact fun a b ↦ key (a + b) a b le_rfl

end Albus

import LeanProofs.SymplecticBPD.P3

/-!
# P2 and injectivity of Pang's map `ψ`

`PROOF_P2_P3.md`, "P2 given O2" and the Corollary. For a reduced symmetric BPD `B` of a fixed-point-free
involution `z` with pops `(a_1, r_1), …, (a_m, r_m)`, Pang's map is the set of cells
`ψ(B) = {(a_i - r_i + 1, r_i)}`.

The statements of Hamaker–Marberg–Pawlowski (arXiv:1911.12009) used here, written out:

* a *reading order* is a linear extension of `≤_NE` on `[n] × [n]` (`(i, j) ≤_NE (i', j')` iff `i ≤ i'` and
  `j ≥ j'`), Def. 3.4 (`IsReadingOrder`);
* the *reading word* of `D` for `ω` lists the letters `i + j - 1` of the cells of `D` in `ω`-order
  (`ReadingWord`);
* an *fpf-involution word* for `z` is a minimal-length word `b_1 ⋯ b_l` with
  `z = s_{b_l} ⋯ s_{b_1} 1FPF s_{b_1} ⋯ s_{b_l}`, Sec. 2 (`FPFWord`);
* HMP Thm. 3.12 (cited, not formalised): a set `D` in the strict lower triangle lies in `FD(z)` if and only if some
  reading word of `D` is an fpf-involution word for `z`.

`p2`: `ψ(B)` lies in the strict lower triangle, and its reading word for the column reading order `colOrder`
(columns right to left, each column top to bottom) is the fpf-involution word `a_m ⋯ a_1` for `z`. So, by HMP
Thm. 3.12, `ψ(B) ∈ FD(z)`.

`psi_inj`: `ψ` is injective. Both use **O2** (consecutive steps with the same `r` have strictly decreasing pops),
proved in `O2.lean`; here it is the hypothesis `O2Statement n`.
-/

open Finset

namespace SymplecticBPD

/-- The cell recorded for a pop `(a, r)`. -/
def cellOf (p : ℕ × ℕ) : ℕ × ℕ := (p.1 - p.2 + 1, p.2)

/-- The letter `i + j - 1` of a cell. -/
def letter (c : ℕ × ℕ) : ℕ := c.1 + c.2 - 1

/-- `≤_NE` on cells. -/
def LeNE (s t : ℕ × ℕ) : Prop := s.1 ≤ t.1 ∧ t.2 ≤ s.2

/-- HMP Def. 3.4: a linear extension of `≤_NE` on `[n] × [n]`, as a bijection onto `[1, n²]`. -/
def IsReadingOrder (n : ℕ) (ω : ℕ × ℕ → ℕ) : Prop :=
  Set.BijOn ω (Set.Icc 1 n ×ˢ Set.Icc 1 n) (Set.Icc 1 (n * n)) ∧
    ∀ s t, s ∈ Set.Icc 1 n ×ˢ Set.Icc 1 n → t ∈ Set.Icc 1 n ×ˢ Set.Icc 1 n → LeNE s t → s ≠ t → ω s < ω t

/-- `word` is the reading word of `D` for `ω`: the letters of the cells of `D` in increasing `ω`. -/
def ReadingWord (D : Finset (ℕ × ℕ)) (ω : ℕ × ℕ → ℕ) (word : List ℕ) : Prop :=
  ∃ cs : List (ℕ × ℕ), cs.toFinset = D ∧ cs.Pairwise (fun s t => ω s < ω t) ∧ word = cs.map letter

/-- HMP Sec. 2: `word` is an fpf-involution word for `z` (a minimal-length word with
`z = s_{b_l} ⋯ s_{b_1} 1FPF s_{b_1} ⋯ s_{b_l}`). -/
def FPFWord (n : ℕ) (z : ℕ → ℕ) (word : List ℕ) : Prop :=
  (∀ b ∈ word, 1 ≤ b ∧ b < n) ∧ (∀ c, 1 ≤ c → c ≤ n → z c = conjW word fpf1 c) ∧
    ∀ word' : List ℕ, (∀ b ∈ word', 1 ≤ b ∧ b < n) → (∀ c, 1 ≤ c → c ≤ n → z c = conjW word' fpf1 c) →
      word.length ≤ word'.length

/-- The strict lower triangle of `[n] × [n]`. -/
def StrictLower (n : ℕ) (D : Finset (ℕ × ℕ)) : Prop := ∀ c ∈ D, 1 ≤ c.2 ∧ c.2 < c.1 ∧ c.1 ≤ n

/-- The column reading order: columns right to left, each column top to bottom. -/
def colOrder (n : ℕ) (c : ℕ × ℕ) : ℕ := (n - c.2) * n + c.1

/-- O2, as a statement: two consecutive steps started in the same row have strictly decreasing pops. -/
def O2Statement (n : ℕ) : Prop :=
  ∀ (g g1 g2 : Grid) (a a' x0 : ℕ), FBPD n g → Normal n g → Nabla n g g1 a x0 → Nabla n g1 g2 a' x0 → a' < a

/-- The order of consecutive pops: `r` increases, or `r` is equal and `a` decreases. -/
def PopLt (p q : ℕ × ℕ) : Prop := p.2 < q.2 ∨ (p.2 = q.2 ∧ q.1 < p.1)

instance : Trans PopLt PopLt PopLt := ⟨fun h1 h2 => by unfold PopLt at *; omega⟩

/-- Pang's `ψ(B)`. -/
def Psi (n : ℕ) (g : Grid) (D : Finset (ℕ × ℕ)) : Prop := ∃ L, Pops n g L ∧ D = (L.map cellOf).toFinset

theorem colOrder_isReadingOrder (n : ℕ) : IsReadingOrder n (colOrder n) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨i, j⟩ ⟨hi, hj⟩
    simp only [Set.mem_Icc] at hi hj ⊢
    unfold colOrder
    constructor
    · omega
    · have : (n - j) * n ≤ (n - 1) * n := Nat.mul_le_mul_right _ (by omega)
      have : (n - 1) * n + n = n * n := by
        rcases n with _ | n
        · simp
        · simp [Nat.succ_mul]
      simp only; omega
  · rintro ⟨i, j⟩ ⟨hi, hj⟩ ⟨i', j'⟩ ⟨hi', hj'⟩ he
    simp only [Set.mem_Icc] at hi hj hi' hj'
    unfold colOrder at he
    simp only at he
    have h1 : (n - j) * n + i = (n - j') * n + i' := he
    have q1 : ((n - j) * n + (i - 1)) / n = n - j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp
    have q2 : ((n - j') * n + (i' - 1)) / n = n - j' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp
    have e1 : (n - j) * n + (i - 1) = (n - j') * n + (i' - 1) := by omega
    have hjj : n - j = n - j' := by rw [← q1, ← q2, e1]
    have hj2 : j = j' := by omega
    subst hj2
    have : i = i' := by omega
    subst this; rfl
  · intro m hm
    simp only [Set.mem_Icc] at hm
    have hn : 1 ≤ n := by
      rcases n with _ | n
      · simp at hm; omega
      · omega
    obtain ⟨q, hq⟩ : ∃ q, q = (m - 1) / n := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = (m - 1) % n := ⟨_, rfl⟩
    have hrn : r < n := by rw [hr]; exact Nat.mod_lt _ (by omega)
    have hdm : n * q + r = m - 1 := by rw [hq, hr]; exact Nat.div_add_mod _ _
    have hqn : q < n := by
      by_contra hc
      have : n * n ≤ n * q := Nat.mul_le_mul_left _ (by omega)
      omega
    refine ⟨(r + 1, n - q), ⟨?_, ?_⟩, ?_⟩
    · simp only [Set.mem_Icc]; omega
    · simp only [Set.mem_Icc]; omega
    · unfold colOrder
      simp only
      rw [show n - (n - q) = q by omega, Nat.mul_comm q n]
      omega
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨hi, hj⟩ ⟨hi', hj'⟩ ⟨h1, h2⟩ hne
    simp only [Set.mem_Icc] at hi hj hi' hj' h1 h2
    unfold colOrder
    simp only
    rcases Nat.lt_or_ge j' j with h | h
    · have : (n - j) * n + n ≤ (n - j') * n := by
        have : n - j + 1 ≤ n - j' := by omega
        calc (n - j) * n + n = (n - j + 1) * n := by ring
          _ ≤ (n - j') * n := Nat.mul_le_mul_right _ this
      omega
    · obtain rfl : j = j' := by omega
      have : i ≠ i' := fun h => hne (by rw [h])
      omega

section
variable {n : ℕ}

/-- O1 and O2 together: along the pops, `r` increases, and for equal `r` the pop column strictly decreases. -/
theorem pops_strict (hO2 : O2Statement n) {g : Grid} {L : List (ℕ × ℕ)} (h : Pops n g L) (fb : FBPD n g)
    (hN : Normal n g) : L.IsChain PopLt := by
  induction h with
  | done => simp
  | @step g g1 a x0 L hNab hL ih =>
    obtain ⟨fb1, N1, odd1, -⟩ := nabla_spec fb hN hNab
    refine List.IsChain.cons (ih fb1 N1) ?_
    intro q hq
    cases hL with
    | done => simp at hq
    | @step _ g2 a' x0' L' hNab' _ =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
      subst hq
      have hc := (pops_spec (Pops.step hNab (Pops.step hNab' ‹_›)) fb hN).2.2.2.2
      simp only [List.isChain_cons_cons] at hc
      rcases Nat.lt_or_ge (rOf x0) (rOf x0') with hr | hr
      · exact Or.inl hr
      · right
        have he : rOf x0 = rOf x0' := le_antisymm hc.1 hr
        obtain ⟨-, -, odd2, -⟩ := nabla_spec fb1 N1 hNab'
        obtain rfl := x0_eq_of_rOf odd1 odd2 he
        exact ⟨rfl, hO2 g g1 g2 a a' x0 fb hN hNab hNab'⟩

theorem pops_r_pos {g : Grid} {L : List (ℕ × ℕ)} (h : Pops n g L) : ∀ p ∈ L, 1 ≤ p.2 := by
  induction h with
  | done => simp
  | step _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [rOf]
    · exact ih p hp

/-- The reversed list of cells is sorted by the column reading order. -/
theorem sorted_rev (hO2 : O2Statement n) {g : Grid} {L : List (ℕ × ℕ)} (h : Pops n g L) (fb : FBPD n g)
    (hN : Normal n g) : ((L.map cellOf).reverse).Pairwise (fun s t => colOrder n s < colOrder n t) := by
  obtain ⟨-, -, -, hp, -⟩ := pops_spec h fb hN
  have hpw := List.isChain_iff_pairwise.mp (pops_strict hO2 h fb hN)
  rw [List.pairwise_reverse, List.pairwise_map]
  refine hpw.imp_of_mem (fun {p q} hp' hq' hpq => ?_)
  obtain ⟨a1, _, a3⟩ := hp p hp'
  obtain ⟨b1, _, b3⟩ := hp q hq'
  unfold colOrder cellOf
  simp only
  rcases hpq with hlt | ⟨heq, hlt⟩
  · have : (n - q.2) * n + n ≤ (n - p.2) * n := by
      have : n - q.2 + 1 ≤ n - p.2 := by omega
      calc (n - q.2) * n + n = (n - q.2 + 1) * n := by ring
        _ ≤ (n - p.2) * n := Nat.mul_le_mul_right _ this
    omega
  · rw [heq]; omega

/-- **P2.** `ψ(B)` is in the strict lower triangle and its column reading word is an fpf-involution word for `z`;
so `ψ(B) ∈ FD(z)` by HMP Thm. 3.12. -/
theorem p2 (hO2 : O2Statement n) {g : Grid} {L : List (ℕ × ℕ)} (h : Pops n g L) (fb : FBPD n g)
    (hN : Normal n g) :
    StrictLower n (L.map cellOf).toFinset ∧ IsReadingOrder n (colOrder n) ∧
      ReadingWord (L.map cellOf).toFinset (colOrder n) (L.map Prod.fst).reverse ∧
      FPFWord n (w n g) (L.map Prod.fst).reverse := by
  obtain ⟨hw, hinv, hev, hp, -⟩ := pops_spec h fb hN
  refine ⟨?_, colOrder_isReadingOrder n, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨p, hp', rfl⟩ := hc
    have := hp p hp'
    have hr1 := pops_r_pos h p hp'
    simp only [cellOf]; omega
  · refine ⟨(L.map cellOf).reverse, by simp, sorted_rev hO2 h fb hN, ?_⟩
    simp only [List.map_reverse, List.map_map]
    congr 1
    refine List.map_congr_left (fun p hp' => ?_)
    obtain ⟨a1, _, _⟩ := hp p hp'
    simp only [Function.comp, letter, cellOf]; omega
  · refine ⟨?_, ?_, ?_⟩
    · intro b hb
      simp only [List.mem_reverse, List.mem_map] at hb
      obtain ⟨p, hp', rfl⟩ := hb
      obtain ⟨a1, a2, a3⟩ := hp p hp'
      exact ⟨a2, a3⟩
    · exact hw
    · intro word' hw1 hw2
      have hfr : ∀ c, 1 ≤ c → c ≤ n → 1 ≤ fpf1 c ∧ fpf1 c ≤ n := by
        intro c h1 h2; unfold fpf1; split_ifs <;> omega
      have hfi : ∀ c d, 1 ≤ c → c ≤ n → 1 ≤ d → d ≤ n → fpf1 c = fpf1 d → c = d := by
        intro c d _ _ _ _ he; unfold fpf1 at he; split_ifs at he <;> omega
      have hle := invF_conjW_le word' fpf1 hw1 hfr hfi
      have heq : invF n (conjW word' fpf1) = inv n g := by
        rw [inv_eq_invF]
        refine invF_congr (fun c h1 h2 => ?_)
        rw [fb.hsym.pi_eq_w, hw2 c h1 h2]
      simp only [List.length_reverse, List.length_map]
      omega

/-- The set `ψ(B)` determines the ordered list of pops. -/
theorem pops_of_psi (hO2 : O2Statement n) {g g' : Grid} {L L' : List (ℕ × ℕ)} (h : Pops n g L)
    (h' : Pops n g' L') (fb : FBPD n g) (fb' : FBPD n g') (hN : Normal n g) (hN' : Normal n g')
    (hD : (L.map cellOf).toFinset = (L'.map cellOf).toFinset) : L = L' := by
  have hpw := sorted_rev hO2 h fb hN
  have hpw' := sorted_rev hO2 h' fb' hN'
  have hnd : ∀ {l : List (ℕ × ℕ)}, l.Pairwise (fun s t => colOrder n s < colOrder n t) → l.Nodup :=
    fun hl => hl.imp (fun h he => by rw [he] at h; exact lt_irrefl _ h)
  have hperm := List.perm_of_nodup_nodup_toFinset_eq (hnd hpw) (hnd hpw') (by simpa using hD)
  have hcc := hperm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _)) hpw hpw'
  have hm : L.map cellOf = L'.map cellOf := List.reverse_injective hcc
  -- `cellOf` is invertible on pops (`r ≤ a`)
  have hp := (pops_spec h fb hN).2.2.2.1
  have hp' := (pops_spec h' fb' hN').2.2.2.1
  have back : ∀ {L : List (ℕ × ℕ)}, (∀ p ∈ L, 2 * p.2 ≤ p.1 ∧ 1 ≤ p.1 ∧ p.1 < n) →
      (L.map cellOf).map (fun c => (c.1 + c.2 - 1, c.2)) = L := by
    intro L hL
    rw [List.map_map]
    conv_rhs => rw [← List.map_id L]
    refine List.map_congr_left (fun p hp0 => ?_)
    obtain ⟨a1, _, _⟩ := hL p hp0
    simp only [Function.comp, cellOf, id]
    ext
    · simp; omega
    · simp
  rw [← back hp, ← back hp', hm]

/-- **Injectivity of `ψ`.** -/
theorem psi_inj (hO2 : O2Statement n) {g g' : Grid} {D : Finset (ℕ × ℕ)} (fb : FBPD n g) (fb' : FBPD n g')
    (hN : Normal n g) (hN' : Normal n g') (h : Psi n g D) (h' : Psi n g' D) : g = g' := by
  obtain ⟨L, hL, rfl⟩ := h
  obtain ⟨L', hL', hD⟩ := h'
  exact pops_inj hL hL' (pops_of_psi hO2 hL hL' fb fb' hN hN' hD) fb fb' hN hN'

end

end SymplecticBPD

import LeanProofs.QMiddleLevels.Shift
import LeanProofs.QMiddleLevels.Count

/-!
# `M_2(3)` is Hamiltonian

Etzion's q-analogue of the middle levels problem (arXiv 1303.7110, Conjecture 1) asks whether the inclusion graph
between the `k`- and `(k+1)`-dimensional subspaces of `𝔽_q^{2k+1}` is Hamiltonian. `M_isHamiltonian` settles
`k = 3`, `q = 2`, as a statement about Mathlib's `Submodule`s and `SimpleGraph.IsHamiltonian`.

Proof (the construction, step by step).
1. `blk 0, …, blk 185` are sets of exponents of `α`; even positions are 3-spaces, odd ones 4-spaces, and consecutive
   ones are nested (`blk_closed`, `blk_card`, `blk_chain`: finite checks on the 186 listed sets).
2. Vertex `n` is the block set `n % 186` multiplied by `α^(114 · (n / 186))` (`g`). Multiplication by a power of
   `α` keeps subspaces, sizes and containments (`Shift.lean`), and `α^114 · blk 0 ⊆ blk 185` (`blk_junction`) joins
   one copy of the block to the next, so consecutive vertices are adjacent, cyclically (`vtx_adj`, `vtx_period`).
3. The `127 · 186 = 23622` vertices are distinct (`vtx_inj`): an orbit invariant (`key`) separates the 186 block sets,
   and a shift fixing a set of 7 or 15 exponents is trivial.
4. There are `11811 + 11811 = 23622` vertices in all (`card_vert`, from `card_subspaces_mul`), so the cyclic
   sequence is a Hamilton cycle (`IsHamiltonian.of_perm` with `finRotate`).
-/

namespace QMiddleLevels

open Module Submodule SimpleGraph Fin.NatCast

/-- Block set number `n` (empty for `n ≥ 186`). -/
def blk (n : ℕ) : Finset (Fin 127) := (blockList.getD n []).toFinset

set_option maxRecDepth 100000 in
theorem blk_closed : ∀ i : Fin 186, ClosedV (vs (blk i)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk_card : ∀ i : Fin 186, (blk i).card = if i.val % 2 = 0 then 7 else 15 := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk_chain : ∀ i : Fin 185,
    if i.val % 2 = 0 then blk i ⊆ blk (i.val + 1) else blk (i.val + 1) ⊆ blk i := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk_junction : sh dShift (blk 0) ⊆ blk 185 := by decide +kernel

set_option maxRecDepth 100000 in
theorem blk_key_nodup : (List.ofFn fun i : Fin 186 => key (blk i)).Nodup := by decide +kernel

theorem blk_key_inj {i j : ℕ} (hi : i < 186) (hj : j < 186) (h : key (blk i) = key (blk j)) : i = j := by
  have := List.nodup_ofFn.mp blk_key_nodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
  exact congrArg Fin.val this

theorem mul_d_inj : ∀ a b : Fin 127, a * dShift = b * dShift → a = b := by decide +kernel

/-- Exponent set of vertex `n`. -/
def g (n : ℕ) : Finset (Fin 127) := sh (((n / 186 : ℕ) : Fin 127) * dShift) (blk (n % 186))

theorem g_closed (n : ℕ) : ClosedV (vs (g n)) :=
  closed_sh _ (blk_closed ⟨n % 186, Nat.mod_lt _ (by norm_num)⟩)

theorem g_card (n : ℕ) : (g n).card = if n % 186 % 2 = 0 then 7 else 15 := by
  rw [g, card_sh]; exact blk_card ⟨n % 186, Nat.mod_lt _ (by norm_num)⟩

/-- The vertices of `M_2(3)`: subspaces of `𝔽₂⁷` of dimension 3 or 4. -/
abbrev Vert := {U : Submodule (ZMod 2) V // finrank (ZMod 2) U = 3 ∨ finrank (ZMod 2) U = 4}

/-- `M_2(3)`: a 3-space and a 4-space are adjacent when the first lies in the second. -/
def M : SimpleGraph Vert where
  Adj U U' := (finrank (ZMod 2) U.1 = 3 ∧ finrank (ZMod 2) U'.1 = 4 ∧ U.1 ≤ U'.1) ∨
    (finrank (ZMod 2) U.1 = 4 ∧ finrank (ZMod 2) U'.1 = 3 ∧ U'.1 ≤ U.1)
  symm := ⟨fun U U' h => by
    rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact Or.inr ⟨b, a, c⟩
    · exact Or.inl ⟨b, a, c⟩⟩
  loopless := ⟨fun U h => by rcases h with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> omega⟩

theorem finrank_g (n : ℕ) : finrank (ZMod 2) (W (g n)) = if n % 186 % 2 = 0 then 3 else 4 := by
  split_ifs with h
  · exact finrank_W (g_closed n) (by rw [g_card, if_pos h]; rfl)
  · exact finrank_W (g_closed n) (by rw [g_card, if_neg h]; rfl)

/-- Vertex number `n` of the cycle. -/
def vtx (n : ℕ) : Vert := ⟨W (g n), by rw [finrank_g]; split_ifs <;> simp⟩

theorem vtx_finrank (n : ℕ) : finrank (ZMod 2) (vtx n).1 = if n % 186 % 2 = 0 then 3 else 4 := finrank_g n

theorem vtx_le (n m : ℕ) : (vtx n).1 ≤ (vtx m).1 ↔ g n ⊆ g m := W_le_iff (g_closed n) (g_closed m)

theorem vtx_adj (n : ℕ) : M.Adj (vtx n) (vtx (n + 1)) := by
  show (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)
  rw [vtx_finrank, vtx_finrank, vtx_le, vtx_le]
  set c : Fin 127 := ((n / 186 : ℕ) : Fin 127) * dShift
  have hgn : g n = sh c (blk (n % 186)) := rfl
  by_cases hi : n % 186 < 185
  · have h1 : (n + 1) / 186 = n / 186 := by omega
    have h2 : (n + 1) % 186 = n % 186 + 1 := by omega
    have hgs : g (n + 1) = sh c (blk (n % 186 + 1)) := by simp only [g, h1, h2, c]
    have hc := blk_chain ⟨n % 186, hi⟩
    simp only at hc
    rw [hgn, hgs, h2]
    by_cases hp : n % 186 % 2 = 0
    · rw [if_pos hp] at hc
      left; exact ⟨by rw [if_pos hp], by rw [if_neg (by omega)], sh_subset hc⟩
    · rw [if_neg hp] at hc
      right; exact ⟨by rw [if_neg hp], by rw [if_pos (by omega)], sh_subset hc⟩
  · have h1 : (n + 1) / 186 = n / 186 + 1 := by omega
    have h2 : (n + 1) % 186 = 0 := by omega
    have h3 : n % 186 = 185 := by omega
    have hgs : g (n + 1) = sh c (sh dShift (blk 0)) := by
      simp only [g, h1, h2, c, Nat.cast_succ, add_mul, one_mul]
      rw [add_comm, sh_add]
    rw [hgn, hgs, h2, h3]
    right
    exact ⟨by rw [if_neg (by omega)], by rw [if_pos (by omega)], sh_subset blk_junction⟩

theorem vtx_period : vtx 23622 = vtx 0 := by
  have : g 23622 = g 0 := by decide +kernel
  simp only [vtx, this]

theorem vtx_inj {n m : ℕ} (hn : n < 23622) (hm : m < 23622) (h : vtx n = vtx m) : n = m := by
  have hg := W_inj (g_closed n) (g_closed m) (congrArg Subtype.val h)
  have hk : key (blk (n % 186)) = key (blk (m % 186)) := by
    have := congrArg key hg; simpa only [g, key_sh] using this
  have hi := blk_key_inj (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hk
  set a : Fin 127 := ((n / 186 : ℕ) : Fin 127) * dShift
  set b : Fin 127 := ((m / 186 : ℕ) : Fin 127) * dShift
  set B := blk (n % 186)
  have hab : sh a B = sh b B := by simpa only [g, ← hi] using hg
  have hfix : sh (a - b) B = B := by
    have := congrArg (sh (-b)) hab
    rwa [← sh_add, ← sh_add, add_neg_cancel, sh_zero, ← sub_eq_add_neg] at this
  have hcard : B.card = 7 ∨ B.card = 15 := by
    have := blk_card ⟨n % 186, Nat.mod_lt _ (by norm_num)⟩
    simp only at this; split_ifs at this <;> simp [B, this]
  have hq := mul_d_inj _ _ (sub_eq_zero.mp (sh_fixed hfix hcard))
  have hq' := congrArg Fin.val hq
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hq'
  omega

theorem card_level (k : ℕ) (hk : k ≤ 7) :
    Nat.card {U : Submodule (ZMod 2) V // finrank (ZMod 2) U = k} * ∏ i : Fin k, (2 ^ k - 2 ^ i.val) =
      ∏ i : Fin k, (2 ^ 7 - 2 ^ i.val) := by
  have := card_subspaces_mul (K := ZMod 2) (V := V) (k := k) (by simpa using hk)
  simpa using this

theorem card_vert : Fintype.card Vert = 23622 := by
  classical
  have h3 := card_level 3 (by norm_num)
  have h4 := card_level 4 (by norm_num)
  rw [Fintype.card_subtype_or_disjoint (fun U : Submodule (ZMod 2) V => finrank (ZMod 2) U = 3)
    (fun U => finrank (ZMod 2) U = 4)
    (fun r hp hq U hU => absurd ((hp U hU).symm.trans (hq U hU)) (by norm_num))]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  generalize Nat.card {U : Submodule (ZMod 2) V // finrank (ZMod 2) U = 3} = c3 at h3 ⊢
  generalize Nat.card {U : Submodule (ZMod 2) V // finrank (ZMod 2) U = 4} = c4 at h4 ⊢
  simp only [Fin.prod_univ_three, Fin.prod_univ_four] at h3 h4
  norm_num at h3 h4
  omega

/-- **Etzion's Conjecture 1 for `k = 3`, `q = 2`.** The inclusion graph between the 3- and 4-dimensional subspaces
of `𝔽₂⁷` is Hamiltonian. -/
theorem M_isHamiltonian : M.IsHamiltonian := by
  classical
  have hinj : Function.Injective (fun j : Fin 23622 => vtx j.val) :=
    fun a b h => Fin.ext (vtx_inj a.2 b.2 h)
  have hbij : Function.Bijective (fun j : Fin 23622 => vtx j.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [card_vert, Fintype.card_fin]⟩
  let E := Equiv.ofBijective _ hbij
  have hG : (M.comap E).IsHamiltonian := by
    refine IsHamiltonian.of_perm (σ := finRotate 23622) (isCycle_finRotate_of_le (by norm_num)) ?_ (by simp)
    intro j
    show M.Adj (vtx j.val) (vtx (finRotate 23622 j).val)
    have key : ∀ j : Fin (23621 + 1), vtx (finRotate (23621 + 1) j).val = vtx (j.val + 1) := by
      intro j
      rw [coe_finRotate]
      split_ifs with hj
      · rw [hj]; exact vtx_period.symm
      · rfl
    rw [key j]; exact vtx_adj j.val
  intro _
  obtain ⟨a, p, hp⟩ := hG (by simp)
  exact ⟨E a, p.map (Embedding.comap E.toEmbedding M).toHom, hp.map hbij⟩

/-- The same, as an explicit Hamilton cycle. -/
theorem exists_hamiltonianCycle : ∃ (U : Vert) (p : M.Walk U U), p.IsHamiltonianCycle :=
  M_isHamiltonian (by rw [card_vert]; norm_num)

end QMiddleLevels

#print axioms QMiddleLevels.M_isHamiltonian
#print axioms QMiddleLevels.exists_hamiltonianCycle

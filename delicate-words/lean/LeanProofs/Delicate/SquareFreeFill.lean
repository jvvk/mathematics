/-
# Some filling is square-free
-/
import LeanProofs.Delicate.SquareFreeLoss

namespace Delicate.Ternary

open Finset

variable {E : Est} {P Q : Word} {a c : Fin 3} {A B : ℕ} {S T : Finset Word}

theorem sq_getElem? {W X u Y : Word} (h : W = X ++ (u ++ u) ++ Y) {i : ℕ} (h1 : X.length ≤ i)
    (h2 : i < X.length + u.length) : W[i]? = W[i + u.length]? := by
  subst h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hj : j < u.length := by omega
  have e1 : (X ++ (u ++ u) ++ Y)[X.length + j]? = u[j]? := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), List.append_assoc,
      List.getElem?_append_left (by omega)]
    congr 1; omega
  have e2 : (X ++ (u ++ u) ++ Y)[X.length + j + u.length]? = u[j]? := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), List.append_assoc,
      List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
    congr 1; omega
  rw [e1, e2]

/-- A block no longer than the period, inside a square, is determined by what surrounds it. -/
theorem block_unique {L Z k k' : Word} {s p : ℕ} (hk : k.length = k'.length) (hkp : k.length ≤ p)
    (h1 : s ≤ L.length) (h2 : L.length + k.length ≤ s + 2 * p)
    (hs : ∀ i, s ≤ i → i < s + p → (L ++ k ++ Z)[i]? = (L ++ k ++ Z)[i + p]?)
    (hs' : ∀ i, s ≤ i → i < s + p → (L ++ k' ++ Z)[i]? = (L ++ k' ++ Z)[i + p]?) : k = k' := by
  have low : ∀ (q : Word) i, i < L.length → (L ++ q ++ Z)[i]? = L[i]? := by
    intro q i hi
    rw [List.append_assoc, List.getElem?_append_left hi]
  have high : ∀ (q : Word) i, q.length = k.length → L.length + k.length ≤ i →
      (L ++ q ++ Z)[i]? = Z[i - (L.length + k.length)]? := by
    intro q i hq hi
    rw [List.getElem?_append_right (by simp; omega)]
    simp [hq]
  have mid : ∀ (q : Word) j, q.length = k.length → j < k.length →
      (L ++ q ++ Z)[L.length + j]? = q[j]? := by
    intro q j hq hj
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega)]
    congr 1; omega
  refine List.ext_getElem? fun j => ?_
  by_cases hj : j < k.length
  · rw [← mid k j rfl hj, ← mid k' j hk.symm hj]
    by_cases hc : L.length + j < s + p
    · rw [hs _ (by omega) hc, hs' _ (by omega) hc, high k _ rfl (by omega),
        high k' _ hk.symm (by omega)]
    · have e1 := hs (L.length + j - p) (by omega) (by omega)
      have e2 := hs' (L.length + j - p) (by omega) (by omega)
      rw [show L.length + j - p + p = L.length + j by omega] at e1 e2
      rw [← e1, ← e2, low _ _ (by omega), low _ _ (by omega)]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

open Classical in
/-- **Squares covering 140 letters of the gap.** -/
theorem card_block (hP : 0 < E.h (P ++ [a])) (hQ : 0 < E.h (Q ++ [c])) {g s p y : ℕ}
    (hPl : 100 ≤ P.length) (hQl : 100 ≤ Q.length) (hp : 140 ≤ p) (hy : y + 140 ≤ g)
    (h1 : s ≤ P.length + 1 + y) (h2 : P.length + 1 + y + 140 ≤ s + 2 * p) :
    (((words g).filter fun v => Legal 24 (fillW P Q a c v) ∧
      ∃ X u Y, X.length = s ∧ u.length = p ∧ fillW P Q a c v = X ++ (u ++ u) ++ Y).card : ℚ) *
        (118 / 1000) ^ 2 ≤ H ^ (g - 140) * E.h (P ++ [a]) * E.h (Q ++ [c]) := by
  have hcard : ((words g).filter fun v => Legal 24 (fillW P Q a c v) ∧
      ∃ X u Y, X.length = s ∧ u.length = p ∧ fillW P Q a c v = X ++ (u ++ u) ++ Y).card ≤
      (paths E.h (P ++ [a]) y ×ˢ paths E.h (Q ++ [c]) (g - 140 - y)).card := by
    have split : ∀ v : Word, v = v.take y ++ (v.drop y).take 140 ++ v.drop (y + 140) := by
      intro v
      rw [← List.take_add, List.take_append_drop]
    refine card_le_card_of_injOn (fun v => (v.take y, (v.drop (y + 140)).reverse)) ?_ ?_
    · intro v hv
      simp only [coe_filter, mem_words, Set.mem_ofPred_eq] at hv
      obtain ⟨hvl, hl, -⟩ := hv
      simp only [coe_product, Set.mem_prod, mem_coe]
      constructor
      · refine E.mem_paths (z := v.drop y ++ (Q ++ [c]).reverse) (by simp; omega) ?_
          (by simp; omega) (by simp; omega)
        have : P ++ [a] ++ v.take y ++ (v.drop y ++ (Q ++ [c]).reverse) = fillW P Q a c v := by
          rw [fillW, List.append_assoc, ← List.append_assoc (v.take y), List.take_append_drop,
            ← List.append_assoc]
        rwa [this]
      · refine E.mem_paths (z := (v.take (y + 140)).reverse ++ (P ++ [a]).reverse)
          (by simp; omega) ?_ (by simp; omega) (by simp; omega)
        have : Q ++ [c] ++ (v.drop (y + 140)).reverse ++
            ((v.take (y + 140)).reverse ++ (P ++ [a]).reverse) = (fillW P Q a c v).reverse := by
          rw [fillW, List.reverse_append, List.reverse_append, List.reverse_reverse]
          rw [List.append_assoc, ← List.append_assoc (v.drop _).reverse, ← List.reverse_append,
            List.take_append_drop]
          simp
        rw [this]
        exact hl.reverse
    · intro v hv v' hv' hvv
      simp only [coe_filter, mem_words, Set.mem_ofPred_eq] at hv hv'
      obtain ⟨hvl, -, X, u, Y, hX, hu, hW⟩ := hv
      obtain ⟨hvl', -, X', u', Y', hX', hu', hW'⟩ := hv'
      simp only [Prod.mk.injEq, List.reverse_inj] at hvv
      have form : ∀ v : Word, fillW P Q a c v = (P ++ [a] ++ v.take y) ++ (v.drop y).take 140 ++
          (v.drop (y + 140) ++ (Q ++ [c]).reverse) := by
        intro v
        conv_lhs => rw [fillW, split v]
        simp only [List.append_assoc]
      have hsq : ∀ i, s ≤ i → i < s + p → (fillW P Q a c v)[i]? = (fillW P Q a c v)[i + p]? := by
        intro i hi hi'
        have := sq_getElem? hW (i := i) (by omega) (by omega)
        rwa [hu] at this
      have hsq' : ∀ i, s ≤ i → i < s + p → (fillW P Q a c v')[i]? = (fillW P Q a c v')[i + p]? := by
        intro i hi hi'
        have := sq_getElem? hW' (i := i) (by omega) (by omega)
        rwa [hu'] at this
      rw [form] at hsq hsq'
      rw [← hvv.1, ← hvv.2] at hsq'
      have hb := block_unique (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
        hsq hsq'
      rw [split v, split v', hb, hvv.1, hvv.2]
  have c1 := E.card_paths_le hP y
  have c2 := E.card_paths_le hQ (g - 140 - y)
  have hH := H_pos
  calc _ ≤ ((paths E.h (P ++ [a]) y ×ˢ paths E.h (Q ++ [c]) (g - 140 - y)).card : ℚ) *
        (118 / 1000) ^ 2 := by
        gcongr
    _ = ((paths E.h (P ++ [a]) y).card * (118 / 1000) : ℚ) *
        ((paths E.h (Q ++ [c]) (g - 140 - y)).card * (118 / 1000)) := by
        rw [card_product]; push_cast; ring
    _ ≤ (H ^ y * E.h (P ++ [a])) * (H ^ (g - 140 - y) * E.h (Q ++ [c])) := by gcongr
    _ = _ := by
        rw [show g - 140 = y + (g - 140 - y) by omega, pow_add, Nat.add_sub_cancel_left]
        ring

/-- `v` contains a square with second half inside the gap and at least 100 letters after it. -/
def BadHalf (P : Word) (a : Fin 3) (g : ℕ) (v : Word) : Prop :=
  ∃ r p, 47 ≤ p ∧ p ≤ r ∧ r + 100 ≤ g ∧ ∃ X u, u.length = p ∧ P ++ [a] ++ v.take r = X ++ (u ++ u)

/-- `v` contains a square of period below 100000 that covers 140 letters of the gap. -/
def BadBlock (P Q : Word) (a c : Fin 3) (g : ℕ) (v : Word) : Prop :=
  ∃ p s y, 140 ≤ p ∧ p < 100000 ∧ y + 140 ≤ g ∧ s ≤ P.length + 1 + y ∧
    P.length + 1 + y + 140 ≤ s + 2 * p ∧
    ∃ X u Y, X.length = s ∧ u.length = p ∧ fillW P Q a c v = X ++ (u ++ u) ++ Y

theorem geom_tail (n : ℕ) :
    ∑ p ∈ Ico 47 (47 + n), 1 / H ^ p + 1 / (H ^ (46 + n) * (H - 1)) = 1 / (H ^ 46 * (H - 1)) := by
  have h1 : H - 1 ≠ 0 := by norm_num [H]
  have h2 : H ≠ 0 := H_pos.ne'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← add_assoc, sum_Ico_succ_top (by omega), show 46 + (n + 1) = 46 + n + 1 by ring,
      show 47 + n = 46 + n + 1 by ring, add_assoc, add_right_inj, pow_succ]
    field_simp
    ring

/-- Union bound over two indices. -/
theorem card_le_sum₂ {ι κ β : Type*} {s : Finset β} {I : Finset ι} {U : ι → Finset κ}
    {F : ι → κ → Finset β} (h : ∀ v ∈ s, ∃ p ∈ I, ∃ u ∈ U p, v ∈ F p u) :
    (s.card : ℚ) ≤ ∑ p ∈ I, ∑ u ∈ U p, ((F p u).card : ℚ) := by
  classical
  have hsub : s ⊆ I.biUnion fun p => (U p).biUnion fun u => F p u := by
    intro v hv
    simpa only [mem_biUnion, exists_prop] using h v hv
  have : s.card ≤ ∑ p ∈ I, ∑ u ∈ U p, (F p u).card :=
    (card_le_card hsub).trans <| card_biUnion_le.trans <| sum_le_sum fun p _ => card_biUnion_le
  exact_mod_cast this

open Classical in
theorem loss_half (hP : 0 < E.h (P ++ [a])) (hQ : 0 < E.h (Q ++ [c])) {g : ℕ}
    (hPl : 100 ≤ P.length) (hQl : 100 ≤ Q.length) (hg : g ≤ 1080) :
    (((words g).filter fun v => Legal 24 (fillW P Q a c v) ∧ BadHalf P a g v).card : ℚ) ≤
      45 / 10000 * (H ^ g * E.h (P ++ [a]) * E.h (Q ++ [c])) := by
  set N := H ^ g * E.h (P ++ [a]) * E.h (Q ++ [c]) with hN
  have hH := H_pos
  have hN0 : 0 ≤ N := by positivity
  have hG : (0 : ℚ) < 1 / (H ^ 46 * (H - 1)) := by norm_num [H]
  have h1 := card_le_sum₂ (s := (words g).filter fun v => Legal 24 (fillW P Q a c v) ∧
    BadHalf P a g v) (I := range 981) (U := fun r => Ico 47 (47 + r))
    (F := fun r p => (words g).filter fun v => Legal 24 (fillW P Q a c v) ∧
      (p ≤ r ∧ r + 100 ≤ g) ∧ ∃ X u, u.length = p ∧ P ++ [a] ++ v.take r = X ++ (u ++ u)) (by
      intro v hv
      obtain ⟨hv, hl, r, p, h47, hpr, hr, hX⟩ := mem_filter.1 hv
      exact ⟨r, mem_range.2 (by omega), p, mem_Ico.2 ⟨h47, by omega⟩,
        mem_filter.2 ⟨hv, hl, ⟨hpr, hr⟩, hX⟩⟩)
  refine h1.trans ?_
  calc _ ≤ ∑ r ∈ range 981, ∑ p ∈ Ico 47 (47 + r), 225 / 1000 * N * (1 / H ^ p) := by
        refine sum_le_sum fun r _ => sum_le_sum fun p hp => ?_
        rw [mem_Ico] at hp
        by_cases hc : p ≤ r ∧ r + 100 ≤ g
        · refine le_trans ?_ (le_trans (card_forced_half hP hQ hPl hQl hp.1 hc.1 hc.2) (le_of_eq ?_))
          · refine Nat.cast_le.2 (card_le_card fun v hv => ?_)
            obtain ⟨h1, h2, -, h3⟩ := mem_filter.1 hv
            exact mem_filter.2 ⟨h1, h2, h3⟩
          · rw [hN]; ring
        · rw [card_eq_zero.2]
          · push_cast; positivity
          · exact filter_eq_empty_iff.2 fun v _ h => hc h.2.1
    _ ≤ ∑ _r ∈ range 981, 225 / 1000 * N * (1 / (H ^ 46 * (H - 1))) := by
        refine sum_le_sum fun r _ => ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h2 := geom_tail r
        have h3 : (0 : ℚ) < 1 / (H ^ (46 + r) * (H - 1)) := by
          have : (0 : ℚ) < H - 1 := by norm_num [H]
          positivity
        linarith
    _ = (981 * (225 / 1000) * (1 / (H ^ 46 * (H - 1)))) * N := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [H]) hN0

open Classical in
theorem loss_block (hP : 0 < E.h (P ++ [a])) (hQ : 0 < E.h (Q ++ [c])) {g : ℕ}
    (hPl : 100 ≤ P.length) (hQl : 100 ≤ Q.length) (hg : g ≤ 1080) :
    (((words g).filter fun v => Legal 24 (fillW P Q a c v) ∧ BadBlock P Q a c g v).card : ℚ) ≤
      2 / 10000 * (H ^ g * E.h (P ++ [a]) * E.h (Q ++ [c])) := by
  set N := H ^ g * E.h (P ++ [a]) * E.h (Q ++ [c]) with hN
  have hH := H_pos
  have hN0 : 0 ≤ N := by positivity
  set K : ℚ := 1 / (H ^ 140 * (118 / 1000) ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 := card_le_sum₂ (s := (words g).filter fun v => Legal 24 (fillW P Q a c v) ∧
    BadBlock P Q a c g v) (I := range 100000) (U := fun _ => range 202000)
    (F := fun p e => (words g).filter fun v => Legal 24 (fillW P Q a c v) ∧
      (140 ≤ p ∧ ∃ s y, s + 2 * p = P.length + e ∧ y + 140 ≤ g ∧ s ≤ P.length + 1 + y ∧
        P.length + 1 + y + 140 ≤ s + 2 * p) ∧
      ∃ X u Y, X.length + 2 * p = P.length + e ∧ u.length = p ∧
        fillW P Q a c v = X ++ (u ++ u) ++ Y) (by
      intro v hv
      obtain ⟨hv, hl, p, s, y, h140, hp, hy, hs, hs', X, u, Y, hX, hu, hW⟩ := mem_filter.1 hv
      refine ⟨p, mem_range.2 hp, s + 2 * p - P.length, mem_range.2 (by omega),
        mem_filter.2 ⟨hv, hl, ⟨h140, s, y, by omega, hy, hs, hs'⟩, X, u, Y, by omega, hu, hW⟩⟩)
  refine h1.trans ?_
  calc _ ≤ ∑ _p ∈ range 100000, ∑ _e ∈ range 202000, N * K := by
        refine sum_le_sum fun p _ => sum_le_sum fun e _ => ?_
        by_cases hc : 140 ≤ p ∧ ∃ s y, s + 2 * p = P.length + e ∧ y + 140 ≤ g ∧
            s ≤ P.length + 1 + y ∧ P.length + 1 + y + 140 ≤ s + 2 * p
        · obtain ⟨hp, s, y, he, hy, hs, hs'⟩ := hc
          have h2 := card_block (a := a) (c := c) hP hQ hPl hQl hp hy hs hs'
          have h3 : N * K = H ^ (g - 140) * E.h (P ++ [a]) * E.h (Q ++ [c]) / (118 / 1000) ^ 2 := by
            rw [hN, hK, show g = g - 140 + 140 by omega, pow_add,
              show g - 140 + 140 - 140 = g - 140 by omega]
            field_simp
          rw [h3, le_div_iff₀ (by norm_num)]
          refine le_trans (mul_le_mul_of_nonneg_right ?_ (by norm_num)) h2
          refine Nat.cast_le.2 (card_le_card fun v hv => ?_)
          obtain ⟨h1, h2, -, X, u, Y, h3, h4⟩ := mem_filter.1 hv
          exact mem_filter.2 ⟨h1, h2, X, u, Y, by omega, h4⟩
        · rw [card_eq_zero.2]
          · push_cast; positivity
          · exact filter_eq_empty_iff.2 fun v _ h => hc h.2.1
    _ = (100000 * 202000 * K) * N := by
        simp only [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hK]; norm_num [H]) hN0

/-- A square ending in the gap, with at least 99 further places, is of one of the two kinds. -/
theorem end_inside {v u X Y : Word} (hS : Side E P a A S) (hPs : SquareFree P) (hA : 191 ≤ A)
    {g : ℕ} (hv : v.length = g) (htk : v.take A ∈ S) (h47 : 47 ≤ u.length)
    (hu : u.length < 100000) (h : fillW P Q a c v = X ++ (u ++ u) ++ Y)
    (he : X.length + 2 * u.length + 99 ≤ P.length + g) :
    BadHalf P a g v ∨ BadBlock P Q a c g v := by
  have pre : ∀ n, X.length + 2 * u.length = n → (fillW P Q a c v).take n = X ++ (u ++ u) := by
    intro n hn
    rw [h, List.take_left' (by simp; omega)]
  have hpos : P.length < X.length + 2 * u.length := by
    by_contra hcon
    refine hPs u (by rintro rfl; simp at h47) ?_
    have h1 := pre _ rfl
    rw [fillW, List.append_assoc, List.append_assoc, List.take_append_of_le_length (by omega)] at h1
    exact List.IsInfix.trans ⟨X, [], by rw [h1]; simp⟩ (List.take_prefix _ _).isInfix
  obtain ⟨e, he'⟩ := Nat.exists_eq_add_of_lt hpos
  have hcut : ∀ n, n = e → (fillW P Q a c v).take (P.length + n + 1) = P ++ [a] ++ v.take e := by
    rintro n rfl
    rw [fillW, List.append_assoc, List.take_append, List.take_of_length_le (by simp)]
    rw [List.take_append_of_le_length (by simp; omega)]
    congr 2; simp
  have h1 : P ++ [a] ++ v.take e = X ++ (u ++ u) := by rw [← hcut e rfl, pre _ he']
  by_cases hr : u.length ≤ e
  · exact Or.inl ⟨e, u.length, h47, hr, by omega, X, u, rfl, h1⟩
  · by_cases h141 : e + 1 ≤ 141
    · exfalso
      refine hS.noPre _ htk u h47 (e + 1) (by omega) h141 (by omega) ⟨X, ?_⟩
      rw [← h1, List.take_succ_cons, List.take_take, min_eq_left (by omega)]
      simp
    · exact Or.inr ⟨u.length, X.length, e - 140, by omega, hu, by omega, by omega, by omega,
        X, u, Y, rfl, rfl, h⟩

/-- **Some filling is square-free.** -/
theorem exists_fill (hS : Side E P a A S) (hT : Side E Q c B T) (hPs : SquareFree P)
    (hQs : SquareFree Q) (hPl : 100 ≤ P.length) (hQl : 100 ≤ Q.length) (hA : 191 ≤ A)
    (hB : 191 ≤ B) (hA' : A ≤ 490) (hB' : B ≤ 490)
    (huge : ∀ v u : Word, v.length = A + 100 + B → 100000 ≤ u.length →
      ¬ (u ++ u) <:+: fillW P Q a c v) :
    ∃ v : Word, v.length = A + 100 + B ∧ SquareFree (fillW P Q a c v) := by
  classical
  by_contra hcon
  push Not at hcon
  set g := A + 100 + B with hg
  set F := fills P Q a c A B S T
  set N := H ^ g * E.h (P ++ [a]) * E.h (Q ++ [c]) with hN
  have hN0 : 0 < N := by
    have := H_pos; have := hS.pos; have := hT.pos; positivity
  set F₁ := F.filter fun v => ∃ u, MinSq u ∧ 25 ≤ u.length ∧ u.length ≤ 46 ∧
      (u ++ u) <:+: fillW P Q a c v
  set F₂ := (words g).filter fun v => Legal 24 (fillW P Q a c v) ∧ BadHalf P a g v
  set F₃ := (words g).filter fun v => Legal 24 (fillW P Q a c v) ∧ BadBlock P Q a c g v
  set F₄ := (words g).filter fun v => Legal 24 (fillW Q P c a v) ∧ BadHalf Q c g v
  set F₅ := (words g).filter fun v => Legal 24 (fillW Q P c a v) ∧ BadBlock Q P c a g v
  have hcover : F ⊆ F₁ ∪ (F₂ ∪ (F₃ ∪ (F₄.image List.reverse ∪ F₅.image List.reverse))) := by
    intro v hv
    obtain ⟨hvl, hl, hvS, hvT⟩ := mem_fills.1 hv
    have hbad := hcon v hvl
    -- a shortest square
    have hex : ∃ n, ∃ u : Word, u.length = n ∧ u ≠ [] ∧ (u ++ u) <:+: fillW P Q a c v := by
      rw [SquareFree] at hbad
      push Not at hbad
      obtain ⟨u, h1, h2⟩ := hbad
      exact ⟨_, u, rfl, h1, h2⟩
    obtain ⟨u, hun, hu0, hu⟩ := Nat.find_spec hex
    have hmin : MinSq u := by
      refine ⟨hu0, fun w hw hwu hws => ?_⟩
      exact Nat.find_min hex (hun ▸ hwu) ⟨w, rfl, hw, hws.trans hu⟩
    have hmem : v ∈ words g := mem_words.2 hvl
    have hrl : Legal 24 (fillW Q P c a v.reverse) := by rw [← fillW_reverse]; exact hl.reverse
    have hrm : v.reverse ∈ words g := mem_words.2 (by simpa using hvl)
    by_cases h24 : u.length ≤ 24
    · exact absurd hu (hl u hu0 h24)
    by_cases h46 : u.length ≤ 46
    · exact mem_union_left _ (mem_filter.2 ⟨hv, u, hmin, by omega, h46, hu⟩)
    have h5 : u.length < 100000 := by
      by_contra h; exact huge v u hvl (by omega) hu
    refine mem_union_right _ ?_
    obtain ⟨X, Y, hXY⟩ := hu
    have hlen := congrArg List.length hXY
    simp only [fillW, List.length_append, List.length_reverse, List.length_singleton] at hlen
    by_cases h1 : X.length + 2 * u.length + 99 ≤ P.length + g
    · rcases end_inside hS hPs hA hvl hvS (by omega) h5 hXY.symm h1 with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hmem, hl, h⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hmem, hl, h⟩))
    refine mem_union_right _ ?_
    by_cases h2 : Y.length + 2 * u.length + 99 ≤ Q.length + g
    · have hXY' : fillW Q P c a v.reverse = Y.reverse ++ (u.reverse ++ u.reverse) ++ X.reverse := by
        rw [← fillW_reverse, ← hXY]; simp
      refine mem_union_right _ ?_
      rcases end_inside hT hQs hB (by simpa using hvl) hvT (by simp; omega)
        (by simpa using h5) hXY' (by simpa using h2) with h | h
      · exact mem_union_left _ (mem_image.2 ⟨_, mem_filter.2 ⟨hrm, hrl, h⟩, List.reverse_reverse v⟩)
      · exact mem_union_right _ (mem_image.2 ⟨_, mem_filter.2 ⟨hrm, hrl, h⟩, List.reverse_reverse v⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hmem, hl, u.length, X.length, 99, by omega, h5,
        by omega, by omega, by omega, X, u, Y, rfl, rfl, hXY.symm⟩)
  have hc : F.card ≤ F₁.card + (F₂.card + (F₃.card + (F₄.card + F₅.card))) := by
    refine (card_le_card hcover).trans <| (card_union_le _ _).trans <| Nat.add_le_add_left ?_ _
    refine (card_union_le _ _).trans <| Nat.add_le_add_left ?_ _
    refine (card_union_le _ _).trans <| Nat.add_le_add_left ?_ _
    exact (card_union_le _ _).trans <| Nat.add_le_add card_image_le card_image_le
  have hc' : (F.card : ℚ) ≤ F₁.card + (F₂.card + (F₃.card + (F₄.card + F₅.card))) := by
    exact_mod_cast hc
  have b0 := card_fills (P := P) (Q := Q) hS hT
  have b1 := loss_small hS hT hA hB
  have b2 := loss_half hS.pos hT.pos hPl hQl (g := g) (by omega)
  have b3 := loss_block hS.pos hT.pos hPl hQl (g := g) (by omega)
  have b4 := loss_half hT.pos hS.pos hQl hPl (g := g) (by omega)
  have b5 := loss_block hT.pos hS.pos hQl hPl (g := g) (by omega)
  have e1 : H ^ g * E.h (Q ++ [c]) * E.h (P ++ [a]) = N := by rw [hN]; ring
  rw [e1] at b4 b5
  have e0 : 221 / 1000 * (42 / 100) ^ 2 * H ^ g * E.h (P ++ [a]) * E.h (Q ++ [c]) =
      221 / 1000 * (42 / 100) ^ 2 * N := by rw [hN]; ring
  have e2 : (225 / 1000) ^ 2 * (4 / 10) * H ^ g * E.h (P ++ [a]) * E.h (Q ++ [c]) =
      (225 / 1000) ^ 2 * (4 / 10) * N := by rw [hN]; ring
  rw [e0] at b0
  rw [e2] at b1
  change _ ≤ (F.card : ℚ) at b0
  change (F₁.card : ℚ) ≤ _ at b1
  change (F₂.card : ℚ) ≤ _ at b2
  change (F₃.card : ℚ) ≤ _ at b3
  change (F₄.card : ℚ) ≤ _ at b4
  change (F₅.card : ℚ) ≤ _ at b5
  linarith

end Delicate.Ternary

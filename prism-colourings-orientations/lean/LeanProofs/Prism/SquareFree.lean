import Mathlib

/-!
# Stanley EC1 supplement 4.7(b): square-free orientations of the prism (Lemma 2 of the note)

The prism `C_n × K_2` has rungs `u_i v_i`, top edges `u_i u_{i+1}` and bottom edges `v_i v_{i+1}` (indices mod `n`).
An orientation is a rung word `r : Fin n → Bool` (`true` = up, `v_i → u_i`) and a gap word
`g : Fin n → Bool × Bool` (top forward `u_i → u_{i+1}`, bottom forward `v_i → v_{i+1}`).

Square `i` (`u_i u_{i+1} v_{i+1} v_i`) is a directed cycle exactly when it is traversed
`v_i → u_i → u_{i+1} → v_{i+1} → v_i` (up, top forward, down, bottom backward) or the reverse. Lemma 2: the
orientations with no directed square number `7^n + 1`.
-/

namespace Prism

variable {n : ℕ}

/-- Next index, cyclically. -/
def nxt (hn : 0 < n) (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Square `i` is a directed cycle. -/
def dirSquare (hn : 0 < n) (r : Fin n → Bool) (g : Fin n → Bool × Bool) (i : Fin n) : Prop :=
  (r i = true ∧ (g i).1 = true ∧ r (nxt hn i) = false ∧ (g i).2 = false) ∨
  (r i = false ∧ (g i).2 = true ∧ r (nxt hn i) = true ∧ (g i).1 = false)

instance (hn : 0 < n) r g i : Decidable (dirSquare (n := n) hn r g i) := by unfold dirSquare; infer_instance

/-- Square-free orientations. -/
def squareFree (hn : 0 < n) : Finset ((Fin n → Bool) × (Fin n → Bool × Bool)) :=
  Finset.univ.filter fun p => ∀ i, ¬ dirSquare hn p.1 p.2 i

/-- Admissible gap choices given the two rungs. -/
def gapOK (a b : Bool) (x : Bool × Bool) : Prop :=
  ¬ ((a = true ∧ x.1 = true ∧ b = false ∧ x.2 = false) ∨ (a = false ∧ x.2 = true ∧ b = true ∧ x.1 = false))

instance (a b : Bool) (x : Bool × Bool) : Decidable (gapOK a b x) := by unfold gapOK; infer_instance

/-- A gap whose rungs agree has 4 admissible choices, otherwise 3. -/
lemma card_gapOK (a b : Bool) :
    (Finset.univ.filter (gapOK a b)).card = if a = b then 4 else 3 := by
  cases a <;> cases b <;> decide

/-- Weight of a gap given its rungs. -/
def wt (a b : Bool) : ℕ := if a = b then 4 else 3

/-- Step 1: the gaps factor. -/
lemma card_squareFree_eq (hn : 0 < n) :
    (squareFree hn).card = ∑ r : Fin n → Bool, ∏ i, wt (r i) (r (nxt hn i)) := by
  unfold squareFree
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.card_filter]
  have : (Finset.univ.filter fun g : Fin n → Bool × Bool => ∀ i, ¬ dirSquare hn r g i) =
      Fintype.piFinset fun i => Finset.univ.filter (gapOK (r i) (r (nxt hn i))) := by
    ext g; simp [Fintype.mem_piFinset, gapOK, dirSquare]
  rw [this, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [card_gapOK]; rfl

/-! ## Step 2: rung words and change sets -/

/-- Number of changes among positions `< m`. -/
def chg (δ : Fin n → Bool) (m : ℕ) : ℕ := (Finset.univ.filter fun j : Fin n => j.val < m ∧ δ j = true).card

lemma chg_succ (δ : Fin n → Bool) (i : Fin n) : chg δ (i.val + 1) = chg δ i.val + if δ i = true then 1 else 0 := by
  unfold chg
  have : (Finset.univ.filter fun j : Fin n => j.val < i.val + 1 ∧ δ j = true) =
      (if δ i = true then insert i else id) (Finset.univ.filter fun j : Fin n => j.val < i.val ∧ δ j = true) := by
    ext j; split_ifs with h
    · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hj, hd⟩; by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr ⟨by have : j.val ≠ i.val := fun e => hji (Fin.ext e); omega, hd⟩
      · rintro (rfl | ⟨hj, hd⟩)
        · exact ⟨by omega, h⟩
        · exact ⟨by omega, hd⟩
    · simp only [id, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hj, hd⟩
        have : j ≠ i := fun e => h (e ▸ hd)
        exact ⟨by have : j.val ≠ i.val := fun e => this (Fin.ext e); omega, hd⟩
      · rintro ⟨hj, hd⟩; exact ⟨by omega, hd⟩
  rw [this]; split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- The changes of a rung word. -/
def delta (hn : 0 < n) (r : Fin n → Bool) (i : Fin n) : Bool := r i != r (nxt hn i)

lemma wt_eq (a b : Bool) : wt a b = if (a != b) = true then 3 else 4 := by
  cases a <;> cases b <;> rfl

/-- Parity of the number of changes among positions `< m`. -/
def par (δ : Fin n → Bool) (m : ℕ) : Bool := decide (chg δ m % 2 = 1)

lemma par_succ (δ : Fin n → Bool) (i : Fin n) : par δ (i.val + 1) = xor (par δ i.val) (δ i) := by
  unfold par; rw [chg_succ]
  cases δ i <;> rcases Nat.mod_two_eq_zero_or_one (chg δ i.val) with h | h <;> simp [h, Nat.add_mod]

lemma chg_zero (δ : Fin n → Bool) : chg δ 0 = 0 := by simp [chg]

lemma par_zero (δ : Fin n → Bool) : par δ 0 = false := by simp [par, chg_zero]

/-- The rung word with start `a` and changes `δ`. -/
def build (a : Bool) (δ : Fin n → Bool) (i : Fin n) : Bool := xor a (par δ i.val)

lemma nxt_of_lt (hn : 0 < n) (i : Fin n) (h : i.val + 1 < n) : nxt hn i = ⟨i.val + 1, h⟩ := by
  ext; simp [nxt, Nat.mod_eq_of_lt h]

lemma nxt_last (hn : 0 < n) (i : Fin n) (h : i.val + 1 = n) : nxt hn i = ⟨0, hn⟩ := by
  ext; simp [nxt, h]

/-- A rung word is determined by its first rung and its changes. -/
lemma eq_build (hn : 0 < n) (r : Fin n → Bool) : r = build (r ⟨0, hn⟩) (delta hn r) := by
  funext i
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => simp [build, par_zero]
  | succ m ih =>
    have hm' : m < n := by omega
    have ih' := ih hm'
    have hp := par_succ (delta hn r) ⟨m, hm'⟩
    simp only at hp
    simp only [build] at ih' ⊢
    rw [hp]
    have hd : delta hn r ⟨m, hm'⟩ = (r ⟨m, hm'⟩ != r ⟨m + 1, hm⟩) := by simp [delta, nxt_of_lt hn ⟨m, hm'⟩ hm]
    rw [hd, ← Bool.xor_assoc, ← ih']
    cases r ⟨m, hm'⟩ <;> cases r ⟨m + 1, hm⟩ <;> rfl

/-- The built word has changes `δ` exactly when `δ` has an even number of changes. -/
lemma delta_build (hn : 0 < n) (a : Bool) (δ : Fin n → Bool) :
    delta hn (build a δ) = δ ↔ par δ n = false := by
  have hmid : ∀ i : Fin n, i.val + 1 < n → delta hn (build a δ) i = δ i := by
    intro i hi
    simp only [delta, build, nxt_of_lt hn i hi]
    have hp := par_succ δ i
    rw [hp]
    cases a <;> cases par δ i.val <;> cases δ i <;> rfl
  have hlast : ∀ i : Fin n, i.val + 1 = n → (delta hn (build a δ) i = δ i ↔ par δ n = false) := by
    intro i hi
    simp only [delta, build, nxt_last hn i hi]
    rw [par_zero, Bool.xor_false]
    have hp := par_succ δ i
    rw [hi] at hp; rw [hp]
    cases a <;> cases par δ i.val <;> cases δ i <;> simp
  obtain ⟨l, hl⟩ : ∃ l : Fin n, l.val + 1 = n := ⟨⟨n - 1, by omega⟩, by simp; omega⟩
  constructor
  · intro h; exact (hlast l hl).1 (by rw [h])
  · intro h; funext i
    by_cases hi : i.val + 1 < n
    · exact hmid i hi
    · exact (hlast i (by have := i.isLt; omega)).2 h

/-- Fibres of the change map. -/
lemma card_fibre (hn : 0 < n) (δ : Fin n → Bool) :
    (Finset.univ.filter fun r : Fin n → Bool => delta hn r = δ).card = if par δ n = false then 2 else 0 := by
  split_ifs with he
  · have : (Finset.univ.filter fun r : Fin n → Bool => delta hn r = δ) = {build true δ, build false δ} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro rfl
        have h := eq_build hn r
        cases hr0 : r ⟨0, hn⟩
        · right; rw [hr0] at h; exact h
        · left; rw [hr0] at h; exact h
      · rintro (rfl | rfl) <;> exact (delta_build hn _ δ).2 he
    rw [this, Finset.card_pair]
    intro h; have := congrFun h ⟨0, hn⟩; simp [build, par_zero] at this
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr
    apply he
    have := (delta_build hn (r ⟨0, hn⟩) (delta hn r)).1
    rw [← eq_build hn r] at this; rw [← hr]; exact this rfl

lemma chg_full (δ : Fin n → Bool) : chg δ n = (Finset.univ.filter fun j => δ j = true).card := by
  unfold chg; congr 1; ext j; simp [j.isLt]

/-- **Lemma 2.** The square-free orientations of the prism `C_n × K_2` number `7^n + 1`. -/
theorem card_squareFree (hn : 0 < n) : (squareFree hn).card = 7 ^ n + 1 := by
  rw [card_squareFree_eq hn]
  set G : (Fin n → Bool) → ℕ := fun δ => ∏ i, if δ i = true then 3 else 4
  have h1 : (∑ r : Fin n → Bool, ∏ i, wt (r i) (r (nxt hn i))) = ∑ r : Fin n → Bool, G (delta hn r) := by
    refine Finset.sum_congr rfl fun r _ => Finset.prod_congr rfl fun i _ => ?_
    rw [wt_eq]; rfl
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := delta hn) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have h2 : ∀ δ : Fin n → Bool, (∑ r ∈ Finset.univ.filter fun r => delta hn r = δ, G (delta hn r)) =
      (if par δ n = false then 2 else 0) * G δ := by
    intro δ
    rw [Finset.sum_congr rfl (g := fun _ => G δ) (fun r hr => by rw [(Finset.mem_filter.1 hr).2]),
      Finset.sum_const, card_fibre, smul_eq_mul]
  simp only [h2]
  -- evaluate with signs, in ℤ
  have hall : (∑ δ : Fin n → Bool, (G δ : ℤ)) = 7 ^ n := by
    have := (Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset Bool))
      (f := fun _ (b : Bool) => (if b = true then (3 : ℤ) else 4))).symm
    rw [Fintype.piFinset_univ] at this
    simp only [G, Nat.cast_prod]
    rw [show (∑ δ : Fin n → Bool, ∏ i, ((if δ i = true then 3 else 4 : ℕ) : ℤ)) =
        ∑ δ : Fin n → Bool, ∏ i, (if δ i = true then (3 : ℤ) else 4) by
      refine Finset.sum_congr rfl fun δ _ => Finset.prod_congr rfl fun i _ => ?_; split_ifs <;> rfl]
    rw [this]; simp [Fintype.sum_bool]
  have hsign : (∑ δ : Fin n → Bool, (-1 : ℤ) ^ (chg δ n) * G δ) = 1 := by
    have := (Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset Bool))
      (f := fun _ (b : Bool) => (if b = true then (-3 : ℤ) else 4))).symm
    rw [Fintype.piFinset_univ] at this
    have hterm : ∀ δ : Fin n → Bool, (-1 : ℤ) ^ (chg δ n) * G δ = ∏ i, (if δ i = true then (-3 : ℤ) else 4) := by
      intro δ
      rw [chg_full, Finset.card_filter, ← Finset.prod_pow_eq_pow_sum]
      simp only [G, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun δ _ => hterm δ, this]; simp [Fintype.sum_bool]
  have hpar : ∀ δ : Fin n → Bool, (if par δ n = false then (2 : ℤ) else 0) = 1 + (-1) ^ (chg δ n) := by
    intro δ
    unfold par
    rcases Nat.even_or_odd (chg δ n) with he | ho
    · rw [he.neg_one_pow]; have : chg δ n % 2 = 0 := Nat.even_iff.1 he; simp [this]
    · rw [ho.neg_one_pow]; have : chg δ n % 2 = 1 := Nat.odd_iff.1 ho; simp [this]
  have key : ((∑ δ : Fin n → Bool, (if par δ n = false then 2 else 0) * G δ : ℕ) : ℤ) = 7 ^ n + 1 := by
    push_cast
    rw [Finset.sum_congr rfl fun δ _ => by rw [hpar δ]]
    rw [Finset.sum_congr rfl fun δ _ => (add_mul (1 : ℤ) _ _), Finset.sum_add_distrib]
    simp only [one_mul]
    rw [hall, hsign]
  exact_mod_cast key

end Prism

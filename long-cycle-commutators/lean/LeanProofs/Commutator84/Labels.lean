import LeanProofs.Commutator84.Cycles

/-!
# Labelled cycles and the rotation count

Section 2 labels the vertices of a map (the cycles of `α` and of `β`), and Lemma 3 lists the cycles of `π` in order.
Both are a labelling of the cycles of a permutation by `0, …, ℓ - 1`, written here as a function on the points:
`IsLab π f` says that `f` takes one value on each cycle, different values on different cycles, and uses every label.

* `card_carry` (**the rotation count**): if `f` labels the cycles of `π` and `f'` those of `π'` with the same sizes,
  the permutations `v` with `v π v⁻¹ = π'` carrying `f` to `f'` number `∏_j i_j`, where `i_j` is the size of the
  cycle labelled `j`. Such a `v` is fixed by the image of one base point of each cycle, and that image can be any
  point of the matching cycle: the "rotation" of the note's Section 2.
* `sum_card_carry`: every `v` with `v π v⁻¹ = π'` carries `f` to exactly one labelling of `π'`.
* `card_labs`: a permutation with `ℓ` cycles has `ℓ!` labellings, and none by any other number of labels.
* `card_const`: the functions constant along `π` (signs, decorations) are the functions of the label: `2^ℓ` of them.
-/

namespace Commutator84

open Finset Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α] {ℓ : ℕ}

/-- `f` labels the cycles of `π` by `0, …, ℓ - 1`. -/
def IsLab (π : Perm α) (f : α → Fin ℓ) : Prop :=
  Function.Surjective f ∧ ∀ x y, f x = f y ↔ π.SameCycle x y

instance (π : Perm α) : DecidablePred (IsLab (ℓ := ℓ) π) := fun _ => by unfold IsLab; infer_instance

/-- The labellings of the cycles of `π` by `ℓ` labels. -/
def labs (π : Perm α) (ℓ : ℕ) : Finset (α → Fin ℓ) := univ.filter (IsLab π)

/-- The points with label `j`. -/
def fib (f : α → Fin ℓ) (j : Fin ℓ) : Finset α := univ.filter fun x => f x = j

/-- The sizes of the labelled cycles. -/
def sizes (f : α → Fin ℓ) : Fin ℓ → ℕ := fun j => (fib f j).card

lemma mem_labs {π : Perm α} {f : α → Fin ℓ} : f ∈ labs π ℓ ↔ IsLab π f := by simp [labs]

lemma cyc_eq_iff {π : Perm α} {x y : α} : cyc π x = cyc π y ↔ π.SameCycle x y := by
  constructor
  · intro h
    have : y ∈ cyc π x := h ▸ mem_cyc.2 (SameCycle.refl _ _)
    exact mem_cyc.1 this
  · intro h
    ext z
    rw [mem_cyc, mem_cyc]
    exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

lemma fib_eq_cyc {π : Perm α} {f : α → Fin ℓ} (hf : IsLab π f) (x : α) : fib f (f x) = cyc π x := by
  ext y
  simp only [fib, mem_filter, mem_univ, true_and, mem_cyc]
  rw [hf.2]
  exact sameCycle_comm

omit [Fintype α] [DecidableEq α] in
lemma IsLab.apply_eq {π : Perm α} {f : α → Fin ℓ} (hf : IsLab π f) (x : α) : f (π x) = f x :=
  (hf.2 _ _).2 (sameCycle_apply_left.2 (SameCycle.refl _ _))

/-- A cycle, as a set, is a cycle of `π` in Mathlib's sense. -/
lemma isCycleOn_cyc (π : Perm α) (x : α) : π.IsCycleOn (cyc π x : Set α) := by
  refine ⟨?_, fun a ha b hb => ?_⟩
  · have hmap : ∀ g : Perm α, (∀ a, π.SameCycle x a → π.SameCycle x (g a)) →
        Set.MapsTo g (cyc π x : Set α) (cyc π x : Set α) := fun g hg a ha => by
      simp only [coe_filter, cyc, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      exact hg a ha
    refine Set.InvOn.bijOn (f' := ⇑(π⁻¹)) ⟨fun a _ => by simp, fun a _ => by simp⟩
      (hmap π fun a h => sameCycle_apply_right.2 h)
      (hmap π⁻¹ fun a h => sameCycle_apply_right.1 (by simpa using h))
  · simp only [coe_filter, cyc, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    exact ha.symm.trans hb

omit [Fintype α] [DecidableEq α] in
lemma semiconj_apply {v π π' : Perm α} (h : v * π = π' * v) (k : ℕ) (x : α) :
    v ((π ^ k) x) = (π' ^ k) (v x) := by
  have hs : SemiconjBy v π π' := h
  exact congrArg (· x) (hs.pow_right k).eq

/-- The permutations `v` with `v π = π' v` carrying the labelling `f` of `π` to the labelling `f'` of `π'`. -/
def carry (π π' : Perm α) (f f' : α → Fin ℓ) : Finset (Perm α) :=
  univ.filter fun v => v * π = π' * v ∧ ∀ x, f' (v x) = f x

/-- **The rotation count.** Labellings of the same sizes are carried into each other by `∏_j i_j` permutations. -/
theorem card_carry {π π' : Perm α} {f f' : α → Fin ℓ} (hf : IsLab π f) (hf' : IsLab π' f')
    (hs : sizes f = sizes f') : (carry π π' f f').card = ∏ j, sizes f j := by
  set b : Fin ℓ → α := Function.surjInv hf.1
  have hbf : ∀ j, f (b j) = j := Function.surjInv_eq hf.1
  have hreach : ∀ x, ∃ k : ℕ, (π ^ k) (b (f x)) = x := fun x =>
    ((hf.2 _ _).1 (hbf (f x))).exists_nat_pow_eq
  have hlen : ∀ j y, f' y = j → (cyc π (b j)).card = (cyc π' y).card := by
    intro j y hy
    rw [← fib_eq_cyc hf, ← fib_eq_cyc hf', hbf, hy]
    exact congrFun hs j
  have hself : ∀ (σ : Perm α) z, z ∈ cyc σ z := fun σ z => mem_cyc.2 (SameCycle.refl _ _)
  rw [show ∏ j, sizes f j = ∏ j, (fib f' j).card from by rw [hs]; rfl, ← Fintype.card_piFinset]
  refine Finset.card_bij (fun v _ => fun j => v (b j)) ?_ ?_ ?_
  · intro v hv
    simp only [carry, mem_filter, mem_univ, true_and] at hv
    simp only [Fintype.mem_piFinset, fib, mem_filter, mem_univ, true_and]
    intro j
    rw [hv.2, hbf]
  · intro v hv w hw h
    simp only [carry, mem_filter, mem_univ, true_and] at hv hw
    ext x
    obtain ⟨k, hk⟩ := hreach x
    rw [← hk, semiconj_apply hv.1, semiconj_apply hw.1, congrFun h (f x)]
  · intro y hy
    simp only [Fintype.mem_piFinset, fib, mem_filter, mem_univ, true_and] at hy
    choose k hk using hreach
    let g : α → α := fun x => (π' ^ k x) (y (f x))
    have key : ∀ x m, (π ^ m) (b (f x)) = x → g x = (π' ^ m) (y (f x)) := by
      intro x m hm
      show (π' ^ k x) (y (f x)) = _
      rw [(isCycleOn_cyc π' (y (f x))).pow_apply_eq_pow_apply (hself _ _), ← hlen (f x) _ (hy _),
        ← (isCycleOn_cyc π (b (f x))).pow_apply_eq_pow_apply (hself _ _), hk x, hm]
    have hg' : ∀ x, f' (g x) = f x := by
      intro x
      have hsc : π'.SameCycle (y (f x)) (g x) := ⟨(k x : ℤ), by simp [g, zpow_natCast]⟩
      rw [← (hf'.2 _ _).2 hsc, hy]
    have hinj : Function.Injective g := by
      intro x x' hxx
      have hj : f x = f x' := by rw [← hg' x, ← hg' x', hxx]
      have h1 : (π' ^ k x) (y (f x)) = (π' ^ k x') (y (f x)) := by
        have : g x' = (π' ^ k x') (y (f x)) := by simp only [g, hj]
        rw [← this]; exact hxx
      rw [(isCycleOn_cyc π' (y (f x))).pow_apply_eq_pow_apply (hself _ _), ← hlen (f x) _ (hy _),
        ← (isCycleOn_cyc π (b (f x))).pow_apply_eq_pow_apply (hself _ _)] at h1
      have hk' := hk x'
      rw [← hj] at hk'
      rw [← hk x, ← hk', h1]
    have hsemi : ∀ x, g (π x) = π' (g x) := by
      intro x
      have hfp : f (π x) = f x := hf.apply_eq x
      have h1 : (π ^ (k x + 1)) (b (f (π x))) = π x := by
        rw [hfp, pow_succ', Perm.mul_apply, hk x]
      rw [key (π x) (k x + 1) h1, hfp, pow_succ', Perm.mul_apply]
    let v : Perm α := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj)
    refine ⟨v, ?_, ?_⟩
    · simp only [carry, mem_filter, mem_univ, true_and]
      exact ⟨Equiv.ext fun x => hsemi x, hg'⟩
    · funext j
      show g (b j) = y j
      have h0 : (π ^ 0) (b (f (b j))) = b j := by rw [hbf, pow_zero, Perm.one_apply]
      rw [key (b j) 0 h0, pow_zero, Perm.one_apply, hbf]

/-- Every `v` with `v π = π' v` carries `f` to exactly one labelling of `π'`, namely `f ∘ v⁻¹`. -/
theorem sum_card_carry {π : Perm α} {f : α → Fin ℓ} (hf : IsLab π f) (π' : Perm α) :
    ∑ g ∈ labs π' ℓ, (carry π π' f g).card = (univ.filter fun v : Perm α => v * π = π' * v).card := by
  have H : ((univ.filter fun v : Perm α => v * π = π' * v : Finset (Perm α)) : Set (Perm α)).MapsTo
      (fun v => f ∘ v.symm) (labs π' ℓ) := by
    intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
    have hconj : π' = v * π * v⁻¹ := by rw [hv, mul_inv_cancel_right]
    rw [mem_coe, mem_labs]
    refine ⟨hf.1.comp v.symm.surjective, fun x y => ?_⟩
    rw [hconj, sameCycle_conj]
    exact hf.2 _ _
  rw [card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  ext v
  simp only [carry, mem_filter, mem_univ, true_and]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h; funext y; simpa using (h (v.symm y)).symm
  · intro h x; rw [← h]; simp

/-- A labelling by the cycles themselves. -/
lemma exists_lab (π : Perm α) : ∃ f : α → Fin (ncyc π), IsLab π f := by
  unfold ncyc
  have hmem : ∀ x, cyc π x ∈ cycles π := fun x => mem_image_of_mem _ (mem_univ x)
  refine ⟨fun x => (cycles π).equivFin ⟨cyc π x, hmem x⟩, ?_, fun x y => ?_⟩
  · intro j
    have hC := ((cycles π).equivFin.symm j).2
    simp only [cycles, mem_image, mem_univ, true_and] at hC
    obtain ⟨x, hx⟩ := hC
    refine ⟨x, ?_⟩
    have : (⟨cyc π x, hmem x⟩ : {C // C ∈ cycles π}) = (cycles π).equivFin.symm j := Subtype.ext hx
    simp only [this, Equiv.apply_symm_apply]
  · show (cycles π).equivFin _ = (cycles π).equivFin _ ↔ _
    rw [(cycles π).equivFin.injective.eq_iff, Subtype.mk.injEq, cyc_eq_iff]

/-- A labelling uses as many labels as there are cycles. -/
lemma IsLab.card_eq {π : Perm α} {f : α → Fin ℓ} (hf : IsLab π f) : ℓ = ncyc π := by
  have hbf : ∀ j, f (Function.surjInv hf.1 j) = j := Function.surjInv_eq hf.1
  rw [ncyc, ← Finset.card_fin ℓ]
  refine Finset.card_bij (fun j _ => cyc π (Function.surjInv hf.1 j)) (fun j _ => mem_image_of_mem _ (mem_univ _))
    ?_ ?_
  · intro j _ j' _ h
    rw [← hbf j, ← hbf j', (hf.2 _ _).2 (cyc_eq_iff.1 h)]
  · intro C hC
    simp only [cycles, mem_image, mem_univ, true_and] at hC
    obtain ⟨x, rfl⟩ := hC
    refine ⟨f x, mem_univ _, cyc_eq_iff.2 ((hf.2 _ _).1 (hbf (f x)))⟩

/-- Given one labelling, the others are its relabellings `σ ∘ f₀`. -/
lemma card_labs_of {π : Perm α} {f₀ : α → Fin ℓ} (h₀ : IsLab π f₀) : (labs π ℓ).card = ℓ.factorial := by
  have hb : ∀ j, f₀ (Function.surjInv h₀.1 j) = j := Function.surjInv_eq h₀.1
  have hc : (univ : Finset (Perm (Fin ℓ))).card = ℓ.factorial := by simp [Fintype.card_perm]
  rw [← hc]
  symm
  refine Finset.card_bij (fun σ _ => σ ∘ f₀) ?_ ?_ ?_
  · intro σ _
    rw [mem_labs]
    refine ⟨σ.surjective.comp h₀.1, fun x y => ?_⟩
    simp only [Function.comp_apply, σ.injective.eq_iff]
    exact h₀.2 x y
  · intro σ _ τ _ h
    ext j
    obtain ⟨x, rfl⟩ := h₀.1 j
    exact congrArg Fin.val (congrFun h x)
  · intro f hf
    rw [mem_labs] at hf
    let s : Fin ℓ → Fin ℓ := fun j => f (Function.surjInv h₀.1 j)
    have hs : Function.Injective s := by
      intro j j' h
      rw [← hb j, ← hb j', (h₀.2 _ _).2 ((hf.2 _ _).1 h)]
    refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs), mem_univ _, ?_⟩
    funext x
    show f (Function.surjInv h₀.1 (f₀ x)) = f x
    exact (hf.2 _ _).2 ((h₀.2 _ _).1 (hb (f₀ x)))

/-- **The labellings.** `ℓ!` of them when `π` has `ℓ` cycles, none otherwise. -/
theorem card_labs (π : Perm α) (ℓ : ℕ) :
    (labs π ℓ).card = if ℓ = ncyc π then ℓ.factorial else 0 := by
  split_ifs with h
  · subst h
    obtain ⟨f, hf⟩ := exists_lab π
    exact card_labs_of hf
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro f hf
    exact h (mem_labs.1 hf).card_eq

lemma ncyc_le (π : Perm α) : ncyc π ≤ Fintype.card α := by
  rw [ncyc, cycles, ← card_univ]; exact card_image_le

/-- Averaging over the labellings: `∑_ℓ |labs π ℓ| / ℓ! = 1`. -/
theorem sum_labs_div (π : Perm α) :
    ∑ ℓ ∈ range (Fintype.card α + 1), ((labs π ℓ).card : ℚ) / ℓ.factorial = 1 := by
  rw [Finset.sum_eq_single (ncyc π)]
  · rw [card_labs]; simp only [↓reduceIte]
    have : (ncyc π).factorial ≠ 0 := Nat.factorial_ne_zero _
    field_simp
  · intro ℓ _ h; simp [card_labs, h]
  · intro h; exact absurd (mem_range.2 (Nat.lt_succ_of_le (ncyc_le π))) h

omit [DecidableEq α] in
lemma IsLab.const {π : Perm α} {f : α → Fin ℓ} (hf : IsLab π f) {ε : α → Bool} (hε : ∀ x, ε (π x) = ε x)
    {x y : α} (hxy : f x = f y) : ε x = ε y := by
  obtain ⟨k, rfl⟩ := ((hf.2 x y).1 hxy).exists_nat_pow_eq
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, hε, ih (by rw [hxy, pow_succ', Perm.mul_apply, hf.apply_eq])]

/-- **Signs on cycles.** The functions constant along `π` are the functions of the label. -/
theorem card_const {π : Perm α} {f : α → Fin ℓ} (hf : IsLab π f) :
    (univ.filter fun ε : α → Bool => ∀ x, ε (π x) = ε x).card = 2 ^ ℓ := by
  have hb : ∀ j, f (Function.surjInv hf.1 j) = j := Function.surjInv_eq hf.1
  have hc : (univ : Finset (Fin ℓ → Bool)).card = 2 ^ ℓ := by simp
  rw [← hc]
  symm
  refine Finset.card_nbij' (fun h => h ∘ f) (fun ε => ε ∘ Function.surjInv hf.1) ?_ ?_ ?_ ?_
  · intro h _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Function.comp_apply]
    intro x; rw [hf.apply_eq]
  · intro _ _; simp
  · intro h _; funext j; simp [hb]
  · intro ε hε
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hε
    funext x
    exact hf.const hε (hb (f x))

end Commutator84

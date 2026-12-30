import LeanProofs.SortTime.Block

/-! Conditional independence by swapping an unexposed rectangle with a fresh copy. -/
namespace SortTime
noncomputable section
variable {m n b a : ℕ}

def replace (A : Mat m n) (f : Fin b → Fin m) (g : Fin a → Fin n) (B : Mat b a) :
    Mat m n :=
  fun i j => Function.extend (Prod.map f g) (fun t => B t.1 t.2)
    (fun t => A t.1 t.2) (i, j)

variable {f : Fin b → Fin m} {g : Fin a → Fin n}

theorem replace_inside (hf : Function.Injective f) (hg : Function.Injective g)
    (A : Mat m n) (B : Mat b a) : slice (replace A f g B) f g = B := by
  have inj : Function.Injective (Prod.map f g) :=
    fun _ _ h => Prod.ext (hf (congrArg Prod.fst h)) (hg (congrArg Prod.snd h))
  funext i j
  exact inj.extend_apply (fun t => B t.1 t.2) (fun t => A t.1 t.2) (i, j)

theorem replace_outside (A : Mat m n) (B : Mat b a) (i : Fin m) (j : Fin n)
    (h : ∀ x y, f x = i → g y = j → False) :
    replace A f g B i j = A i j := by
  apply Function.extend_apply'
  rintro ⟨⟨x, y⟩, he⟩
  exact h x y (congrArg Prod.fst he) (congrArg Prod.snd he)

def exchange (f : Fin b → Fin m) (g : Fin a → Fin n) (x : Mat m n × Mat b a) :=
  (replace x.1 f g x.2, slice x.1 f g)

theorem exchange_twice (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Involutive (exchange f g) := by
  rintro ⟨A, B⟩
  refine Prod.ext ?_ (replace_inside hf hg A B)
  change replace (replace A f g B) f g (slice A f g) = A
  funext i j
  by_cases h : ∃ x y, f x = i ∧ g y = j
  · obtain ⟨x, y, rfl, rfl⟩ := h
    exact congrFun (congrFun (replace_inside hf hg (replace A f g B) (slice A f g)) x) y
  have he : ∀ x y, f x = i → g y = j → False :=
    fun x y hx hy => h ⟨x, y, hx, hy⟩
  rw [replace_outside _ _ _ _ he, replace_outside _ _ _ _ he]

/-- W can be the indicator of any exposure fibre. D can be any statistic
of the selected matrix, including a statistic of its transpose. -/
theorem conditional_slice (hf : Function.Injective f) (hg : Function.Injective g)
    (W : Mat m n → ℝ) (D : Mat b a → ℝ)
    (hw : ∀ A B, W (replace A f g B) = W A) :
    (∑ A, W A * D (slice A f g)) =
      (∑ A, W A) * ((∑ B, D B) / (Fintype.card (Mat b a) : ℝ)) := by
  let e : (Mat m n × Mat b a) ≃ (Mat m n × Mat b a) :=
    ⟨exchange f g, exchange f g, exchange_twice hf hg, exchange_twice hf hg⟩
  have he := Fintype.sum_equiv e (fun x => W x.1 * D (slice x.1 f g))
    (fun x => W x.1 * D x.2) (by
      intro x
      change _ = W (replace x.1 f g x.2) * D (slice x.1 f g)
      rw [hw])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_mul] at he
  have hpos : (Fintype.card (Mat b a) : ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc, eq_div_iff hpos, mul_comm]
  exact he

theorem exposure_independent (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ℕ) (P : Set (Fin m)) (ha : ∀ i, f i ∉ P) (hb : ∀ j, h ≤ (g j).val)
    (W : Mat m n → ℝ) (D : Mat a b → ℝ)
    (hw : ∀ A B, (∀ i j, j.val < h ∨ i ∈ P → A i j = B i j) → W A = W B) :
    (∑ A, W A * D (tr (slice A f g))) =
      (∑ A, W A) * ((∑ B, D B) / 2 ^ (a * b)) := by
  have he := conditional_slice hf hg W (fun B => D (tr B)) (by
    intro A B
    apply hw
    intro i j hij
    apply replace_outside
    rintro x y rfl rfl
    exact hij.elim (fun hj => (hb y).not_gt hj) (ha x))
  let e : Mat b a ≃ Mat a b := ⟨tr, tr, fun _ => rfl, fun _ => rfl⟩
  have hs : (∑ B : Mat b a, D (tr B)) = ∑ B, D B :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hc : (Fintype.card (Mat b a) : ℝ) = 2 ^ (a * b) := by
    simp [Mat, ← pow_mul]
  rw [hs, hc] at he
  exact he

end
end SortTime

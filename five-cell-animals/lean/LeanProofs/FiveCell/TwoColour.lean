import LeanProofs.FiveCell.Defs

/-!
# Two copies and two colours (Lemmas 4, 6 and 7 of the paper)
-/

namespace FiveCell

variable {G : Type*} [AddCommGroup G]

/-- A homomorphism `χ` on a subgroup `H` extends to a colouring of the whole group that changes by
`χ x` along every step `x ∈ H`. -/
theorem exists_colouring (H : AddSubgroup G) (χ : H →+ ZMod 2) :
    ∃ c : G → ZMod 2, ∀ g (x : H), c (g + x) = c g + χ x := by
  have key : ∀ g : G, g - (QuotientAddGroup.mk (s := H) g).out ∈ H := fun g ↦ by
    have := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (QuotientAddGroup.mk (s := H) g))
    simpa [sub_eq_neg_add] using this
  refine ⟨fun g ↦ χ ⟨_, key g⟩, fun g x ↦ ?_⟩
  rw [← map_add]
  refine congrArg χ (Subtype.ext ?_)
  have : (QuotientAddGroup.mk (g + x) : G ⧸ H) = QuotientAddGroup.mk g :=
    QuotientAddGroup.eq.2 (by simp)
  simp only [this, AddSubgroup.coe_add]
  abel

/-- The two cells `p`, `q` (each with the index of its copy) are the only ones with label `r`, and
the colouring `c` changes along `p.2 - q.2` exactly when they lie in the same copy. -/
def GoodPair (f : G →+ ZMod 5) (c : G → ZMod 2) (B : ZMod 2 → Finset G) (r : ZMod 5)
    (p q : ZMod 2 × G) : Prop :=
  p ≠ q ∧ (p.2 ∈ B p.1 ∧ f p.2 = r) ∧ (q.2 ∈ B q.1 ∧ f q.2 = r) ∧
  (∀ t : ZMod 2 × G, t.2 ∈ B t.1 → f t.2 = r → t = p ∨ t = q) ∧
  ∀ g, c (g + (p.2 - q.2)) = c g + if p.1 = q.1 then 1 else 0

theorem tilesBy_of_colouring (f : G →+ ZMod 5) (c : G → ZMod 2) (B : ZMod 2 → Finset G)
    (h : ∀ r, ∃ p q, GoodPair f c B r p q) : TilesBy B := by
  refine ⟨fun i ↦ {k | f k = 0 ∧ c k = i}, fun g ↦ ?_⟩
  obtain ⟨p, q, hpq, ⟨hp, hfp⟩, ⟨hq, hfq⟩, hall, hc⟩ := h (f g)
  have hstep := hc (g - p.2)
  rw [show g - p.2 + (p.2 - q.2) = g - q.2 by abel] at hstep
  have bits : ∀ x y i j : ZMod 2, y = x + (if i = j then 1 else 0) →
      (x = i ∧ y ≠ j) ∨ (x ≠ i ∧ y = j) := by decide
  rcases bits _ _ _ _ hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨p, ⟨hp, by simp [hfp], h1⟩, fun t ⟨ht, hft, hct⟩ ↦ ?_⟩
    rcases hall t ht (sub_eq_zero.1 (by simpa using hft)).symm with rfl | rfl
    · rfl
    · exact absurd hct h2
  · refine ⟨q, ⟨hq, by simp [hfq], h2⟩, fun t ⟨ht, hft, hct⟩ ↦ ?_⟩
    rcases hall t ht (sub_eq_zero.1 (by simpa using hft)).symm with rfl | rfl
    · exact absurd hct h1
    · rfl

/-- **Lemma 4.** Every label is taken exactly twice on `B 0` and `B 1` together, and `χ` is `1` on
the difference of the two cells if they lie in the same set and `0` otherwise. -/
theorem lemma_four (f : G →+ ZMod 5) (B : ZMod 2 → Finset G) (H : AddSubgroup G) (χ : H →+ ZMod 2)
    (h : ∀ r, ∃ p q : ZMod 2 × G, p ≠ q ∧ (p.2 ∈ B p.1 ∧ f p.2 = r) ∧ (q.2 ∈ B q.1 ∧ f q.2 = r) ∧
      (∀ t : ZMod 2 × G, t.2 ∈ B t.1 → f t.2 = r → t = p ∨ t = q) ∧
      ∃ x : H, (x : G) = p.2 - q.2 ∧ χ x = if p.1 = q.1 then 1 else 0) : TilesBy B := by
  obtain ⟨c, hc⟩ := exists_colouring H χ
  refine tilesBy_of_colouring f c B fun r ↦ ?_
  obtain ⟨p, q, h1, h2, h3, h4, x, hx, hχ⟩ := h r
  exact ⟨p, q, h1, h2, h3, h4, fun g ↦ by rw [← hx, hc, hχ]⟩

/-- Prescribed colour changes along independent vectors. -/
theorem exists_colouring_of_linearIndependent {ι : Type*} (v : ι → G)
    (hv : LinearIndependent ℤ v) (w : ι → ZMod 2) :
    ∃ c : G → ZMod 2, ∀ g i, c (g + v i) = c g + w i := by
  let χ : Submodule.span ℤ (Set.range v) →+ ZMod 2 :=
    ((Finsupp.linearCombination ℤ w).comp (hv.repr : _ →ₗ[ℤ] ι →₀ ℤ)).toAddMonoidHom
  obtain ⟨c, hc⟩ := exists_colouring (Submodule.span ℤ (Set.range v)).toAddSubgroup χ
  refine ⟨c, fun g i ↦ ?_⟩
  have hi : v i ∈ Submodule.span ℤ (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
  have h1 : c (g + v i) = c g + χ ⟨v i, hi⟩ := hc g ⟨v i, hi⟩
  have hr : hv.repr ⟨v i, hi⟩ = Finsupp.single i 1 := hv.repr_eq_single i _ rfl
  have h2 : χ ⟨v i, hi⟩ = Finsupp.linearCombination ℤ w (hv.repr ⟨v i, hi⟩) := rfl
  rw [h1, h2, hr]
  simp

variable [DecidableEq G]

/-- `A` tiles the group by translations and half-turns. -/
def TilesHalf (A : Finset G) : Prop :=
  TilesBy fun i : ZMod 2 ↦ if i = 0 then A else A.image fun a ↦ -a

theorem mem_five {a b c d e : ZMod 5} (h : [a, b, c, d, e].Nodup) (r : ZMod 5) :
    r = a ∨ r = b ∨ r = c ∨ r = d ∨ r = e := by
  have : [a, b, c, d, e].toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup h]; rfl)
  have h1 : r ∈ [a, b, c, d, e].toFinset := by rw [this]; exact Finset.mem_univ r
  simpa using h1

/-- The five elements of `ZMod 5` sum to `0`. -/
theorem sum_five {a b c d e : ZMod 5} (h : [a, b, c, d, e].Nodup) : a + b + c + d + e = 0 := by
  have h1 : [a, b, c, d, e].toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup h]; rfl)
  have h2 := List.sum_toFinset (fun x : ZMod 5 ↦ x) h
  rw [h1] at h2
  have h3 : ∑ x : ZMod 5, x = 0 := by decide
  rw [h3] at h2
  simpa [add_assoc] using h2.symm

omit [DecidableEq G] in
theorem step_neg {c : G → ZMod 2} {x : G} {e : ZMod 2} (h : ∀ g, c (g + x) = c g + e) (g : G) :
    c (g + -x) = c g + e := by
  have h1 := h (g + -x)
  rw [neg_add_cancel_right] at h1
  have : ∀ a b e : ZMod 2, a = b + e → b = a + e := by decide
  exact this _ _ _ h1

/-- **Lemma 6**, one pair: `f` agrees on `p, q` and takes three further values on `u, v, w`; the
missing value is `h`, and `2 f w = f p + h`. -/
theorem lemma_six (f : G →+ ZMod 5) (p q u v w : G) (h : ZMod 5) (hpq : f p = f q)
    (hd : [f p, f u, f v, f w, h].Nodup) (hw : 2 * f w = f p + h)
    (hind : LinearIndependent ℤ ![q - p, u + v - 2 • w] ∨
      LinearIndependent ℤ ![q - p] ∧ u + v - 2 • w = 0) :
    TilesHalf {p, q, u, v, w} := by
  -- the colouring changes along `q - p` and not along `u + v - 2w`
  obtain ⟨c, hc1, hc0, hne⟩ : ∃ c : G → ZMod 2, (∀ g, c (g + (q - p)) = c g + 1) ∧
      (∀ g, c (g + (u + v - 2 • w)) = c g + 0) ∧ q - p ≠ 0 := by
    rcases hind with hi | ⟨hi, he⟩
    · obtain ⟨c, hc⟩ := exists_colouring_of_linearIndependent _ hi ![1, 0]
      exact ⟨c, fun g ↦ hc g 0, fun g ↦ hc g 1, hi.ne_zero 0⟩
    · obtain ⟨c, hc⟩ := exists_colouring_of_linearIndependent _ hi ![1]
      exact ⟨c, fun g ↦ hc g 0, fun g ↦ by simp [he], hi.ne_zero 0⟩
  have hsum := sum_five hd
  have huv : f u + f v = f p + h := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    linear_combination hsum - 3 * hw + (f w - f p - h) * h5
  have hne' : p ≠ q := fun e ↦ hne (by simp [e])
  have hd' := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hd'
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hd'
  have lp : f (2 • w - p) = h := by
    simp only [map_sub, map_nsmul, nsmul_eq_mul]; push_cast; linear_combination hw
  have lq : f (2 • w - q) = h := by rw [map_sub, ← hpq, ← map_sub, lp]
  have lu : f (2 • w - u) = f v := by
    simp only [map_sub, map_nsmul, nsmul_eq_mul]; push_cast; linear_combination hw - huv
  have lv : f (2 • w - v) = f u := by
    simp only [map_sub, map_nsmul, nsmul_eq_mul]; push_cast; linear_combination hw - huv
  have lw : f (2 • w - w) = f w := by congr 1; abel
  have main : TilesBy fun i : ZMod 2 ↦
      if i = 0 then ({p, q, u, v, w} : Finset G)
      else ({p, q, u, v, w} : Finset G).image (2 • w - ·) := by
    refine tilesBy_of_colouring f c _ fun r ↦ ?_
    have two : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    -- the cells with a given label, by inspection
    have cells : ∀ t : ZMod 2 × G, t.2 ∈ (if t.1 = 0 then ({p, q, u, v, w} : Finset G)
        else ({p, q, u, v, w} : Finset G).image (2 • w - ·)) →
        (f t.2 = f p ∧ (t = (0, p) ∨ t = (0, q))) ∨
        (f t.2 = f u ∧ (t = (0, u) ∨ t = (1, 2 • w - v))) ∨
        (f t.2 = f v ∧ (t = (0, v) ∨ t = (1, 2 • w - u))) ∨
        (f t.2 = f w ∧ (t = (0, w) ∨ t = (1, 2 • w - w))) ∨
        (f t.2 = h ∧ (t = (1, 2 • w - p) ∨ t = (1, 2 • w - q))) := by
      rintro ⟨i, x⟩ hx
      rcases two i with rfl | rfl
      · simp only [ite_true, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [hpq]
      · simp only [one_ne_zero, ite_false, Finset.mem_image, Finset.mem_insert,
          Finset.mem_singleton] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact .inr (.inr (.inr (.inr ⟨lp, .inl rfl⟩)))
        · exact .inr (.inr (.inr (.inr ⟨lq, .inr rfl⟩)))
        · exact .inr (.inr (.inl ⟨lu, .inr rfl⟩))
        · exact .inr (.inl ⟨lv, .inr rfl⟩)
        · exact .inr (.inr (.inr (.inl ⟨lw, .inr rfl⟩)))
    rcases mem_five hd r with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(0, p), (0, q), by simp [hne'], by simp, by simp [hpq], fun t ht hf ↦ ?_, fun g ↦ ?_⟩
      · have := cells t ht
        rw [hf] at this
        simpa [n1, n2, n3, n4] using this
      · simpa using step_neg hc1 g
    · refine ⟨(0, u), (1, 2 • w - v), by simp, by simp, by simp [lv], fun t ht hf ↦ ?_, fun g ↦ ?_⟩
      · have := cells t ht
        rw [hf] at this
        simpa [Ne.symm n1, n5, n6, n7] using this
      · rw [show u - (2 • w - v) = u + v - 2 • w by abel]
        simpa using hc0 g
    · refine ⟨(0, v), (1, 2 • w - u), by simp, by simp, by simp [lu], fun t ht hf ↦ ?_, fun g ↦ ?_⟩
      · have := cells t ht
        rw [hf] at this
        simpa [Ne.symm n2, Ne.symm n5, n8, n9] using this
      · rw [show v - (2 • w - u) = u + v - 2 • w by abel]
        simpa using hc0 g
    · refine ⟨(0, w), (1, 2 • w - w), by simp, by simp, ⟨by simp, lw⟩, fun t ht hf ↦ ?_, fun g ↦ ?_⟩
      · have := cells t ht
        rw [hf] at this
        simpa only [Ne.symm n3, Ne.symm n6, Ne.symm n8, n10, false_and, false_or, or_false,
          true_and] using this
      · rw [show w - (2 • w - w) = 0 by abel]
        simp
    · refine ⟨(1, 2 • w - p), (1, 2 • w - q), by simp [hne'], ⟨by simp, lp⟩, ⟨by simp, lq⟩,
        fun t ht hf ↦ ?_, fun g ↦ ?_⟩
      · have := cells t ht
        rw [hf] at this
        simpa only [Ne.symm n4, Ne.symm n7, Ne.symm n9, Ne.symm n10, false_and, false_or, or_false,
          true_and] using this
      · rw [show 2 • w - p - (2 • w - q) = q - p by abel]
        simpa using hc1 g
  have := main.translate fun i ↦ if i = 0 then 0 else -(2 • w)
  refine this.extend id fun i ↦ ?_
  by_cases hi : i = 0
  · simp [hi]
  · simp only [id, hi, ite_false, Finset.image_image]
    refine Finset.image_congr fun x _ ↦ ?_
    simp only [Function.comp]; abel

/-- Two sets, each made of `0` and two pairs, whose five labels are different; the colouring changes
along all four pair differences. -/
theorem two_copies (f : G →+ ZMod 5) (a b c d a' b' c' d' : G) (hab : f a = f b) (hcd : f c = f d)
    (hab' : f a' = f b') (hcd' : f c' = f d') (hd : [0, f a, f c, f a', f c'].Nodup)
    (φ : G → ZMod 2) (h1 : ∀ g, φ (g + (b - a)) = φ g + 1) (h2 : ∀ g, φ (g + (d - c)) = φ g + 1)
    (h3 : ∀ g, φ (g + (b' - a')) = φ g + 1) (h4 : ∀ g, φ (g + (d' - c')) = φ g + 1) :
    TilesBy fun i : ZMod 2 ↦
      if i = 0 then ({0, a, b, c, d} : Finset G) else {0, a', b', c', d'} := by
  refine tilesBy_of_colouring f φ _ fun r ↦ ?_
  have two : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have ne : ∀ {x y : G}, (∀ g, φ (g + (y - x)) = φ g + 1) → x ≠ y := by
    rintro x _ h rfl
    have := h 0
    rw [sub_self, add_zero, left_eq_add] at this
    exact one_ne_zero this
  have hd' := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hd'
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hd'
  have cells : ∀ t : ZMod 2 × G, t.2 ∈ (if t.1 = 0 then ({0, a, b, c, d} : Finset G)
      else {0, a', b', c', d'}) →
      (f t.2 = 0 ∧ (t = (0, 0) ∨ t = (1, 0))) ∨ (f t.2 = f a ∧ (t = (0, a) ∨ t = (0, b))) ∨
      (f t.2 = f c ∧ (t = (0, c) ∨ t = (0, d))) ∨ (f t.2 = f a' ∧ (t = (1, a') ∨ t = (1, b'))) ∨
      (f t.2 = f c' ∧ (t = (1, c') ∨ t = (1, d'))) := by
    rintro ⟨i, x⟩ hx
    rcases two i with rfl | rfl
    · simp only [ite_true, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [hab, hcd]
    · simp only [one_ne_zero, ite_false, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [hab', hcd']
  rcases mem_five hd r with rfl | rfl | rfl | rfl | rfl
  · refine ⟨(0, 0), (1, 0), by simp, by simp, by simp, fun t ht hf ↦ ?_, fun g ↦ by simp⟩
    have := cells t ht
    rw [hf] at this
    simpa only [n1, n2, n3, n4, false_and, or_false, true_and] using this
  · refine ⟨(0, a), (0, b), by simp [ne h1], by simp, by simp [hab], fun t ht hf ↦ ?_, fun g ↦ ?_⟩
    · have := cells t ht
      rw [hf] at this
      simpa only [Ne.symm n1, n5, n6, n7, false_and, or_false, false_or, true_and] using this
    · simpa using step_neg h1 g
  · refine ⟨(0, c), (0, d), by simp [ne h2], by simp, by simp [hcd], fun t ht hf ↦ ?_, fun g ↦ ?_⟩
    · have := cells t ht
      rw [hf] at this
      simpa only [Ne.symm n2, Ne.symm n5, n8, n9, false_and, or_false, false_or, true_and]
        using this
    · simpa using step_neg h2 g
  · refine ⟨(1, a'), (1, b'), by simp [ne h3], by simp, by simp [hab'], fun t ht hf ↦ ?_,
      fun g ↦ ?_⟩
    · have := cells t ht
      rw [hf] at this
      simpa only [Ne.symm n3, Ne.symm n6, Ne.symm n8, n10, false_and, or_false, false_or,
        true_and] using this
    · simpa using step_neg h3 g
  · refine ⟨(1, c'), (1, d'), by simp [ne h4], by simp, by simp [hcd'], fun t ht hf ↦ ?_,
      fun g ↦ ?_⟩
    · have := cells t ht
      rw [hf] at this
      simpa only [Ne.symm n4, Ne.symm n7, Ne.symm n9, Ne.symm n10, false_and, or_false, false_or,
        true_and] using this
    · simpa using step_neg h4 g

/-- Lemma 7 for any colouring that changes along both pair differences. -/
theorem lemma_seven_colour (f : G →+ ZMod 5) (a b c d : G) (hab : f a = f b) (hcd : f c = f d)
    (hr : f a ≠ 0) (hs : f c ≠ 0) (hrs : f a ≠ f c) (hsum : f a + f c ≠ 0) (φ : G → ZMod 2)
    (h1 : ∀ g, φ (g + (b - a)) = φ g + 1) (h2 : ∀ g, φ (g + (d - c)) = φ g + 1) :
    TilesHalf {0, a, b, c, d} := by
  have labels : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → x ≠ y → x + y ≠ 0 →
      [0, x, y, -x, -y].Nodup := by decide
  have flip : ∀ {x y : G}, (∀ g, φ (g + (y - x)) = φ g + 1) → ∀ g, φ (g + (-y - -x)) = φ g + 1 :=
    fun {x y} h g ↦ by
      have := step_neg h g
      rwa [show -(y - x) = -y - -x by abel] at this
  have := two_copies f a b c d (-a) (-b) (-c) (-d) hab hcd (by simp [hab]) (by simp [hcd])
    (by simpa using labels _ _ hr hs hrs hsum) φ h1 h2 (flip h1) (flip h2)
  simpa [TilesHalf, Finset.image_insert] using this

/-- **Lemma 7**, two pairs with labels `r, r, s, s` and a single cell `0`. -/
theorem lemma_seven (f : G →+ ZMod 5) (a b c d : G) (hab : f a = f b) (hcd : f c = f d)
    (hr : f a ≠ 0) (hs : f c ≠ 0) (hrs : f a ≠ f c) (hsum : f a + f c ≠ 0)
    (hind : LinearIndependent ℤ ![b - a, d - c]) : TilesHalf {0, a, b, c, d} := by
  obtain ⟨φ, hφ⟩ := exists_colouring_of_linearIndependent _ hind ![1, 1]
  have h1 : ∀ g, φ (g + (b - a)) = φ g + 1 := fun g ↦ hφ g 0
  have h2 : ∀ g, φ (g + (d - c)) = φ g + 1 := fun g ↦ hφ g 1
  exact lemma_seven_colour f a b c d hab hcd hr hs hrs hsum φ h1 h2

end FiveCell

import LeanProofs.SortTime.FibreRisk

/-! Reading columns in an arbitrary fixed row order and splitting the sample. -/
namespace SortTime
noncomputable section
open Finset
open scoped Classical
variable {m n s : ℕ}

theorem full_sample {a b : ℕ} (f : Fin a → Fin m) (g : Fin b → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g) (P : Mat b a → Prop) :
    prob (fun M : Mat m n => P (tr (slice M f g))) = prob P := by
  have h := slice_risk (h := 0) f g hf hg (fun _ => 1) P ∅ (by simp)
    (by intros; omega) (by intros; rfl)
  simp only [one_mul, avg_const] at h
  exact h

def halves : Mat (s + s) m ≃ Mat s m × Mat s m :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem half_left (A : Mat (s + s) m) (i : Fin s) :
    (halves A).1 i = A (finSumFinEquiv (.inl i)) := rfl
theorem half_right (A : Mat (s + s) m) (i : Fin s) :
    (halves A).2 i = A (finSumFinEquiv (.inr i)) := rfl

theorem half_sample (ρ : Equiv.Perm (Fin m)) (hs : s + s ≤ n)
    (P : Mat s m × Mat s m → Prop) :
    prob (fun M : Mat m n => P (halves (tr (slice M ρ (Fin.castLE hs))))) = prob P := by
  rw [full_sample ρ (Fin.castLE hs) ρ.injective (Fin.castLE_injective hs) (fun X => P (halves X))]
  unfold prob avg
  rw [Fintype.card_congr (halves (s := s) (m := m))]
  exact congrArg (fun t : ℝ => t / Fintype.card (Mat s m × Mat s m))
    (Fintype.sum_equiv halves _ _ (fun _ => rfl))

def Opposite (A : Mat m n) (q : ℕ) (i y : Fin m) : Prop :=
  ∃ a b, ZeroOn (tr A a) q ∧ ZeroOn (tr A b) q ∧ (∀ t < i, A t a = A t b) ∧
    A i a = false ∧ A i b = true ∧ A y a = true ∧ A y b = false

def coords (i y : Fin m) (j : Fin (i.val + 2)) : Fin m :=
  if h : j.val ≤ i.val then ⟨j.val, by omega⟩ else y

theorem coords_inj {i y : Fin m} (hiy : i < y) : Function.Injective (coords i y) := by
  intro u v h
  unfold coords at h
  split at h <;> split at h <;> have he := congrArg Fin.val h <;> try dsimp at he
  all_goals omega

def word (q : ℕ) (i : Fin m) (b : Bool) (v : Fin (i.val - q) → Bool)
    (j : Fin (i.val + 2)) : Bool :=
  if hq : j.val < q then false
  else if h : j.val < i.val then v ⟨j.val - q, by omega⟩
  else if j.val = i.val then b else !b

theorem word_inj (q : ℕ) (i : Fin m) (b : Bool) : Function.Injective (word q i b) := by
  intro u v h
  funext j
  let t : Fin (i.val + 2) := ⟨q + j.val, by omega⟩
  have he := congrFun h t
  have h1 : ¬ t.val < q := by dsimp [t]; omega
  have h2 : t.val < i.val := by dsimp [t]; omega
  have h3 : (⟨t.val - q, by omega⟩ : Fin (i.val - q)) = j := by ext; simp [t]
  simpa only [word, dite_eq_right h1, dite_eq_left h2, h3] using he

theorem word_values {q : ℕ} {i y : Fin m} {b : Bool} {v : Fin (i.val - q) → Bool}
    {x : Fin m → Bool} (hi : q ≤ i.val) (hx : x ∘ coords i y = word q i b v) :
    ZeroOn x q ∧ x i = b ∧ x y = (!b) ∧
      ∀ j, ∀ hj : j < i, x j = if hq : j.val < q then false else v ⟨j.val - q, by omega⟩ := by
  have ht (j : Fin m) (hj : j < i) : x j =
      if hq : j.val < q then false else v ⟨j.val - q, by omega⟩ := by
    have e := congrFun hx ⟨j.val, by omega⟩
    simpa [coords, word, show j.val < i.val from hj, show j.val ≤ i.val from hj.le] using e
  refine ⟨fun j hj => (ht j (by omega)).trans (dite_eq_left hj),?_,?_, ht⟩
  · have e := congrFun hx ⟨i.val, by omega⟩
    simpa [coords, word, hi.not_gt] using e
  · have e := congrFun hx ⟨i.val + 1, by omega⟩
    simpa [coords, word, show ¬ i.val + 1 < q by omega] using e

def pairRate (n i q : ℕ) : ℝ :=
  let x : ℝ := ((n / 2 : ℕ) : ℝ) * (1 / 2) ^ (i + 2)
  (2 : ℝ) ^ (i - q) * (min (x ^ 2) x / 4)

theorem pair_risk {q : ℕ} (ρ : Equiv.Perm (Fin m)) {i y : Fin m} (hi : q ≤ i.val)
    (hiy : i < y) :
    prob (fun M : Mat m n => ¬ Opposite (M ∘ ρ) q i y) ≤ Real.exp (-pairRate n i.val q) := by
  let f := coords i y
  let P := fun b v (x : Fin m → Bool) => x ∘ f = word q i b v
  let t := n / 2
  let miss := fun z : Mat t m × Mat t m => ∀ v, Miss (P false) z.1 v ∨ Miss (P true) z.2 v
  have hs : t + t ≤ n := by unfold t; omega
  let g := Fin.castLE hs
  have hb : prob miss ≤ Real.exp (-pairRate n i.val q) := by
    have hh (b) : Types (P b) ((1 / 2 : ℝ) ^ (i.val + 2)) :=
      pattern_types _ (coords_inj hiy) _ (word_inj q i b)
    refine le_trans (prob_change_instance (detection_bound (ι := Fin t) (by positivity) (hh false) (hh true))) ?_
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, neg_mul]
    refine (detection_exp _ (by positivity) _).trans ?_
    apply le_of_eq
    unfold pairRate
    dsimp
    push_cast
    unfold t
    congr 1
    ring
  rw [← half_sample ρ hs] at hb
  refine le_trans (prob_mono ?_) hb
  intro M hn v
  let A := tr (slice M ρ g)
  by_contra! h
  obtain ⟨ha, hb⟩ := h
  unfold Miss at ha hb
  push Not at ha hb
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  let l := g (finSumFinEquiv (Sum.inl a))
  let r := g (finSumFinEquiv (Sum.inr b))
  obtain ⟨hl0, hl1, hl2, hl3⟩ := word_values (x := tr (M ∘ ρ) l) (b := false)
    (v := v) (y := y) hi ha
  obtain ⟨hr0, hr1, hr2, hr3⟩ := word_values (x := tr (M ∘ ρ) r) (b := true)
    (v := v) (y := y) hi hb
  exact hn ⟨l, r, hl0, hr0, fun j hj => (hl3 j hj).trans (hr3 j hj).symm, hl1, hr1, hl2, hr2⟩

end
end SortTime

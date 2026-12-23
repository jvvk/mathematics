/-
The edges between protected vertices and windows (Section 2) and the end of the proof (Section 6): a
successful labelling of the shape given by the random edges belongs to one of the prescribed values.
-/
import LeanProofs.SlaterSeq.Frame
import LeanProofs.SlaterSeq.Hubs
import LeanProofs.SlaterSeq.Endgame

namespace SlaterSeq

open Finset Classical

/-- The protected end of edge `i`: each of `N, …, N + w` and `2 N - 1` is used `w + 1` times. -/
def aPt (N : ℤ) (w i : ℕ) : ℤ := if i / (w + 1) ≤ w then N + (i / (w + 1) : ℕ) else 2 * N - 1

/-- The other end, the last element of window `i`. -/
def zPt (N M : ℤ) (w i : ℕ) : ℤ := N + M + 4 * (w * i)

/-- The length of edge `i`. -/
def lenPt (M : ℤ) (w i : ℕ) : ℤ :=
  if i / (w + 1) ≤ w then M + 4 * (w * i) - (i / (w + 1) : ℕ) else M - 1 - 4 * (w * i)

lemma lenPt_bound {M : ℤ} {w i m : ℕ} (hi : i < m) : |lenPt M w i - M| ≤ 4 * (w * m) + w + 1 := by
  have h1 : (w : ℤ) * i ≤ w * m := by gcongr
  have h2 : (0 : ℤ) ≤ w * i := by positivity
  unfold lenPt
  generalize i / (w + 1) = v
  split_ifs with h <;> rw [abs_le] <;> constructor <;> omega

lemma lenPt_sep {M : ℤ} {w i i' : ℕ} (hw : 1 ≤ w) (h : i ≠ i') : (w : ℤ) < |lenPt M w i - lenPt M w i'| := by
  have h0 : ∀ a : ℕ, (0 : ℤ) ≤ w * a := fun a ↦ by positivity
  have h1 : ∀ a b : ℕ, a < b → (w : ℤ) * a + w ≤ w * b := fun a b hab ↦ by
    have : (a : ℤ) + 1 ≤ b := by exact_mod_cast hab
    nlinarith
  have h2 : ∀ a : ℕ, ¬ a / (w + 1) ≤ w → (w : ℤ) ≤ w * a := fun a ha ↦ by
    have : 0 < a := by
      by_contra h3
      obtain rfl : a = 0 := by omega
      exact ha (by simp)
    have := h1 0 a this
    simpa using this
  have h3 := h0 i
  have h4 := h0 i'
  have h5 := h2 i
  have h6 := h2 i'
  clear h2
  rw [lt_abs]
  unfold lenPt
  generalize i / (w + 1) = v at *
  generalize i' / (w + 1) = v' at *
  split_ifs with g1 g2 g2
  · rcases lt_or_gt_of_ne h with h7 | h7
    · have := h1 _ _ h7; right; omega
    · have := h1 _ _ h7; left; omega
  · have := h6 g2; left; omega
  · have := h5 g1; right; omega
  · rcases lt_or_gt_of_ne h with h7 | h7
    · have := h1 _ _ h7; left; omega
    · have := h1 _ _ h7; right; omega

lemma lenPt_eq {N M : ℤ} {w i m : ℕ} (hi : i < m) (hNM : N = 2 * M) (hM : 4 * (w * m : ℤ) + w + 1 < M) :
    |zPt N M w i - aPt N w i| = lenPt M w i := by
  have h1 : (w : ℤ) * i ≤ w * m := by gcongr
  have h2 : (0 : ℤ) ≤ w * i := by positivity
  unfold lenPt zPt aPt
  split_ifs with h
  · rw [abs_of_nonneg (by omega)]; ring
  · rw [abs_of_neg (by omega), hNM]; ring

/-- **The end of the proof.** -/
theorem value_mem {n : ℕ} {s : ℕ → ℤ} {T R : ℤ} (hV : Vals n s T R) {X Y : Finset ℤ} {N M : ℤ} {C : Type}
    [Fintype C] (F : Frame n s X Y N C) {S : Finset ℕ} (hS : ∀ i ≤ n, ∃ k ∈ S, (k : ℤ) = s i) {w : ℕ}
    (hw : (w : ℤ) = 2 * R ^ 4) (hwN : 2 * (w : ℤ) < N) (hM : 0 ≤ M) (hNX : N - 1 ∈ X)
    (hnY : 2 * N - 1 ∈ Y) (hstart : ∀ y, N ≤ y → y ≤ N + w → y ∈ Y)
    (hwin : ∀ i < (w + 2) * (w + 1), ∀ y, zPt N M w i - w ≤ y → y ≤ zPt N M w i → y ∈ Y)
    (hedge : ∀ i < (w + 2) * (w + 1), ∃ b, F.val b ∉ X ∧ 0 < F.val b ∧ F.e₁ b = aPt N w i ∧
      F.e₂ b = zPt N M w i)
    {ω : Outcome X Y F.H N} {k : ℕ} {f : ℤ → ℤ} (hs : Success X Y F.H N f k ω)
    (hin : ∀ b, F.val b ∉ X → 0 < F.val b → ∀ z ∈ X ∪ Y, |f (F.e₁ b) - f (F.e₂ b)| ≠ f z)
    {u : ℤ} (hu : u ∈ Uset n s R) (hfX : ∀ x ∈ X, f x = x) (hfY : ∀ y ∈ Y, f y = y - u ∨ f y ≤ w) :
    k ∈ S := by
  have hR1 : 1 ≤ R := by have := hV.big; have := hV.T1; omega
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR1
  have huR : |u| ≤ R ^ 4 := by
    obtain ⟨p, -, rfl⟩ := mem_image.1 hu
    exact hV.off_abs 0 false p
  have hu' := abs_le.1 huR
  let bad : Finset ℤ := Y.filter fun y ↦ f y ≤ w
  have hbad : #bad ≤ w := by
    have h1 : #bad ≤ #(Icc (1 : ℤ) w) := by
      refine card_le_card_of_injOn f (fun y hy ↦ ?_) fun y hy y' hy' he ↦ ?_
      · obtain ⟨h2, h3⟩ := mem_filter.1 hy
        have := (hs.range y (mem_union_right _ h2)).1
        have := hs.k1
        exact mem_Icc.2 ⟨by omega, h3⟩
      · exact hs.inj (coe_subset.2 subset_union_right (mem_filter.1 hy).1)
          (coe_subset.2 subset_union_right (mem_filter.1 hy').1) he
    rw [Int.card_Icc] at h1
    omega
  -- protected vertices are good
  have prot : ∀ v ≤ w + 1, ∀ a, a = aPt N w (v * (w + 1)) → a ∈ Y → f a = a - u := by
    intro v hv a ha haY
    rcases hfY a haY with h | h
    · exact h
    exfalso
    have hidx : ∀ r : Fin (w + 1), v * (w + 1) + r < (w + 2) * (w + 1) := fun r ↦ by
      have := r.2
      calc v * (w + 1) + r < v * (w + 1) + (w + 1) := by omega
        _ = (v + 1) * (w + 1) := by ring
        _ ≤ (w + 2) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
    have hdiv : ∀ r : Fin (w + 1), (v * (w + 1) + r) / (w + 1) = v * (w + 1) / (w + 1) := fun r ↦ by
      rw [Nat.mul_div_cancel _ (by omega), mul_comm, Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt r.2, add_zero]
    have haP : ∀ r : Fin (w + 1), aPt N w (v * (w + 1) + r) = a := fun r ↦ by
      rw [ha]; unfold aPt; rw [hdiv]
    have ha1 := (hs.range a (mem_union_right _ haY)).1
    refine no_small_protected (ι := Fin (w + 1)) (I := univ) (z := fun r ↦ zPt N M w (v * (w + 1) + r))
      (W := w) (u := u) (v := f a) (Y := Y) (g := f) (bad := bad) (fun y hy hyb ↦ ?_) hbad (by simp)
      (fun r _ y hy ↦ ?_) (fun r _ r' _ hne ↦ ?_) (by have := hs.k1; omega) h (fun r _ ↦ ?_)
      fun r _ y hy ↦ ?_
    · exact (hfY y hy).resolve_right fun h2 ↦ hyb (mem_filter.2 ⟨hy, h2⟩)
    · exact hwin _ (hidx r) y hy.1 hy.2
    · have hw1 : (1 : ℤ) ≤ w := by omega
      have key : ∀ i i' : ℕ, i < i' → Disjoint (Set.Icc (zPt N M w i - w) (zPt N M w i))
          (Set.Icc (zPt N M w i' - w) (zPt N M w i')) := by
        intro i i' hi
        refine Set.disjoint_left.2 fun y hy hy' ↦ ?_
        have h2 : (i : ℤ) + 1 ≤ i' := by exact_mod_cast hi
        have h3 : (w : ℤ) * i + w ≤ w * i' := by nlinarith
        have h4 := hy.2
        have h5 := hy'.1
        unfold zPt at h4 h5
        omega
      have hne' : v * (w + 1) + (r : ℕ) ≠ v * (w + 1) + (r' : ℕ) := fun h2 ↦ hne (Fin.ext (by omega))
      rcases lt_or_gt_of_ne hne' with h2 | h2
      · exact key _ _ h2
      · exact (key _ _ h2).symm
    · have h2 : (0 : ℤ) ≤ (w : ℤ) * ((v * (w + 1) + (r : ℕ) : ℕ) : ℤ) := by positivity
      unfold zPt
      omega
    · obtain ⟨b, h2, h3, h4, h5⟩ := hedge _ (hidx r)
      have h6 := hin b h2 h3 y (mem_union_right _ hy)
      rw [h4, h5, haP r, abs_sub_comm] at h6
      exact h6
  have hNY : N ∈ Y := hstart N le_rfl (by omega)
  have aP1 : ∀ v ≤ w, aPt N w (v * (w + 1)) = N + v := fun v hv ↦ by
    unfold aPt; rw [Nat.mul_div_cancel _ (by omega), ite_eq_left hv]
  have aP2 : aPt N w ((w + 1) * (w + 1)) = 2 * N - 1 := by
    unfold aPt; rw [Nat.mul_div_cancel _ (by omega), ite_eq_right (by omega)]
  refine k_mem_of_shape (S := S) (U := (Uset n s R : Set ℤ)) (g := f) (N := N) (n := 2 * N - 1) (u := u)
    (k := k) (fun x hx hx0 ↦ ?_) hu (hfX _ hNX) (prot 0 (by omega) N (by rw [aP1 0 (by omega)]; simp) hNY)
    (prot (w + 1) le_rfl _ aP2.symm hnY) (fun hu0 ↦ ?_) (fun hu0 he ↦ ?_) ?_ ?_
  · obtain ⟨i, hi, rfl⟩ := hV.U_nonpos hx hx0
    obtain ⟨k', hk', he⟩ := hS i hi
    exact ⟨k', hk', by rw [he]⟩
  · have h1 : ((u - 1).toNat : ℤ) = u - 1 := Int.toNat_of_nonneg (by omega)
    exact prot (u - 1).toNat (by omega) _ (by rw [aP1 _ (by omega), h1]; ring)
      (hstart _ (by omega) (by omega))
  · have := hs.inj (coe_subset.2 subset_union_right (hstart (N + u - 1) (by omega) (by omega)))
      (coe_subset.2 subset_union_left hNX) he
    omega
  · let d : slots F.H N := ⟨1, mem_sdiff.2 ⟨mem_Icc.2 (by omega), F.one_notMem (by omega)⟩⟩
    have h1 := Frame.row_sub (ω d)
    have h2 := mem_Icc.1 (F.subX (Frame.row_fst (ω d)))
    have h3 := mem_Icc.1 (F.subY (Frame.row_snd (ω d)))
    have h4 := (hs.rangeE d).1
    have h1' : (ω d : ℤ × ℤ).2 - (ω d : ℤ × ℤ).1 = 1 := h1
    have h5 : (ω d : ℤ × ℤ).1 = N - 1 := by omega
    have h6 : (ω d : ℤ × ℤ).2 = N := by omega
    rw [len, h5, h6] at h4
    exact h4
  · have := (hs.range (2 * N - 1) (mem_union_right _ hnY)).2
    omega

end SlaterSeq

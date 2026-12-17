import PathDefs
open Classical Finset
noncomputable section
namespace KN
open Rooted
lemma shift_key (s r i : ℕ) (hs : 0 < s) :
    s - r % s + (r + i) = i + s * (r / s + 1) := by
  rw [mul_add, mul_one]
  have h1 := Nat.div_add_mod r s
  have h2 := Nat.mod_lt r hs
  omega

lemma sum_shift_aux {s : ℕ} (hs : 0 < s) (r : ℕ) (a : Row) :
    ∑ i ∈ range s, a ((r + i) % s) = ∑ i ∈ range s, a i := by
  apply Finset.sum_nbij' (fun i => (r + i) % s) (fun j => (s - r % s + j) % s)
  · intro i _
    simp only [Finset.mem_range]
    exact Nat.mod_lt _ hs
  · intro i _
    simp only [Finset.mem_range]
    exact Nat.mod_lt _ hs
  · intro i hi
    simp only [Finset.mem_range] at hi
    show (s - r % s + (r + i) % s) % s = i
    rw [Nat.add_mod_mod, shift_key s r i hs, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hi]
  · intro j hj
    simp only [Finset.mem_range] at hj
    show (r + (s - r % s + j) % s) % s = j
    rw [Nat.add_mod_mod, show r + (s - r % s + j) = s - r % s + (r + j) by omega,
      shift_key s r j hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  · intro i _
    rfl

lemma word_shift {s k : ℕ} {a : Row} (hs : 0 < s) (h : Word s k a) (r : ℕ) :
    Word s k (shift s r a) := by
  obtain ⟨hb, ht, hsum⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold shift
    split_ifs
    · exact hb _
    · exact Or.inl rfl
  · intro i hi
    unfold shift
    rw [ite_eq_right (by omega)]
  · rw [← hsum, ← sum_shift_aux hs r a]
    apply Finset.sum_congr rfl
    intro i hi
    simp [shift, Finset.mem_range.mp hi]

theorem turn_pair {L x y r : ℕ} {w : Rows} (hL : 0 < L) (hw : Pair L x y w) :
    Pair L x y (turn L r w) := by
  obtain ⟨h1, h2⟩ := hw
  exact ⟨word_shift hL h1 r, word_shift (by omega) h2 r⟩

lemma shift_cancel {s t r : ℕ} {a : Row} (hs : 0 < s) (hd : s ∣ t) (hr : r ≤ t)
    (ha : ∀ i, s ≤ i → a i = 0) : shift s (t - r) (shift s r a) = a := by
  obtain ⟨c, hc⟩ := hd
  funext i
  by_cases hi : i < s
  · have h1 : (t - r + i) % s < s := Nat.mod_lt _ hs
    simp only [shift, ite_eq_left hi, ite_eq_left h1]
    rw [Nat.add_mod_mod, show r + (t - r + i) = i + s * c by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · simp only [shift, ite_eq_right hi]
    exact (ha i (by omega)).symm

theorem turn_cancel {L x y r : ℕ} {w : Rows} (hL : 0 < L) (hr : r ≤ 2*L)
    (hw : Pair L x y w) : turn L (2*L-r) (turn L r w) = w := by
  obtain ⟨⟨_, h1, _⟩, ⟨_, h2, _⟩⟩ := hw
  refine Prod.ext ?_ ?_
  · exact shift_cancel hL (dvd_mul_left L 2) hr h1
  · exact shift_cancel (by omega) (dvd_refl _) hr h2

lemma shift_add {s t r k : ℕ} {a : Row} (hs : 0 < s) (hd : s ∣ t) :
    shift s k (shift s r a) = shift s ((r + k) % t) a := by
  funext i
  by_cases hi : i < s
  · have h1 : (k + i) % s < s := Nat.mod_lt _ hs
    simp only [shift, ite_eq_left hi, ite_eq_left h1]
    congr 1
    rw [Nat.add_mod_mod, Nat.add_mod ((r + k) % t), Nat.mod_mod_of_dvd _ hd,
      ← Nat.add_mod, add_assoc]
  · simp only [shift, ite_eq_right hi]

theorem turn_add {L x y r k : ℕ} {w : Rows} (hL : 0 < L) (_hw : Pair L x y w) :
    turn L k (turn L r w) = turn L ((r + k) % (2*L)) w := by
  refine Prod.ext ?_ ?_
  · exact shift_add hL (dvd_mul_left L 2)
  · exact shift_add (by omega) (dvd_refl _)

end KN

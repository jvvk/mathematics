/-
# No binary word is 480-delicate cube-free

The compiled checks give the finite estimates `CEst`, so the theorems of `CubeFreeMain` hold outright.
-/
import LeanProofs.Delicate.CubeCounts
import LeanProofs.Delicate.CubeFreeMain
import LeanProofs.Delicate.Cert.CubeSmall
import LeanProofs.Delicate.Cert.CubePlaces
import LeanProofs.Delicate.Cert.CubeColumns0
import LeanProofs.Delicate.Cert.CubeColumns1
import LeanProofs.Delicate.Cert.CubeColumns2
import LeanProofs.Delicate.Cert.CubeColumns3

namespace DelicateCompute

open Delicate.Binary List

/-- Everything that the compiled checks say about the two automata. -/
structure CubeCert (A B : Aut) (P : Array ℕ) : Prop where
  good13 : A.GoodC 13
  good23 : B.GoodC 23
  pos : 0 < (counts A).getD 0 0
  growth : ∀ h ≤ 500, ∀ v < A.n, heavy (counts A) v = true →
    (A.up h).getD v 0 * (counts A).getD 0 0 ≤ 20 * ((counts A).getD v 0 * 1000000000000) ∧
    (12 ≤ h → (A.up h).getD v 0 * (counts A).getD 0 0 ≤ 3 * ((counts A).getD v 0 * 1000000000000)) ∧
    (100 ≤ h → 28 * ((counts A).getD v 0 * 1000000000000) ≤
      10 * ((A.down h).getD v 0 * (counts A).getD 0 0))
  column : ∀ t < A.n, columnOk A.n (A.next false) (A.next true) (counts A) t = true
  proj_zero : P.getD 0 0 = 0
  proj_go : ∀ v < B.n, ∀ e, P.getD (B.go v e) 0 = A.go (P.getD v 0) e
  places : ∀ v < B.n, 45 ≤ (iter (placeStep B.n (B.next false) (B.next true)
    (goodTab B P (counts A) (counts B))) 120 (tab B.n fun _ => 0)).getD v 0

theorem growth_of {A : Aut} {c : Array ℕ} : ∀ (k h : ℕ),
    growthOk A.n (A.next false) (A.next true) c k h (A.up h) (A.down h) = true →
    ∀ j, h ≤ j → j < h + k → ∀ v < A.n, heavy c v = true →
      (A.up j).getD v 0 * c.getD 0 0 ≤ 20 * (c.getD v 0 * 1000000000000) ∧
      (12 ≤ j → (A.up j).getD v 0 * c.getD 0 0 ≤ 3 * (c.getD v 0 * 1000000000000)) ∧
      (100 ≤ j → 28 * (c.getD v 0 * 1000000000000) ≤ 10 * ((A.down j).getD v 0 * c.getD 0 0))
  | 0, h, _, j, h1, h2 => by omega
  | k + 1, h, hg, j, h1, h2 => by
    rw [growthOk, Bool.and_eq_true] at hg
    by_cases hj : j = h
    · subst hj
      intro v hv hh
      have := allB_iff.1 hg.1 v hv
      simp only [hh, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at this
      exact ⟨this.1.1, fun h3 => this.1.2.resolve_left (by omega),
        fun h3 => this.2.resolve_left (by omega)⟩
    · have e1 : upStep A.n (A.next false) (A.next true) (A.up h) = A.up (h + 1) :=
        (iter_succ _ _ _).symm
      have e2 : downStep A.n (A.next false) (A.next true) (A.down h) = A.down (h + 1) :=
        (iter_succ _ _ _).symm
      rw [e1, e2] at hg
      exact growth_of k (h + 1) hg.2 j (by omega) (by omega)

theorem exists_cubeCert {d D N a₁ a₂ a₃ m : ℕ} (hN : N = 501) (h : cubeSmallOk d = true)
    (hp : placesOk d D = true)
    (c₀ : columnsOk d 0 m = true) (c₁ : columnsOk d a₁ m = true) (c₂ : columnsOk d a₂ m = true)
    (c₃ : columnsOk d a₃ m = true) (h₁ : a₁ ≤ m) (h₂ : a₂ ≤ a₁ + m) (h₃ : a₃ ≤ a₂ + m)
    (h₄ : 10000 ≤ a₃ + m) (hd : d = 13) (hD : D = 23) : ∃ A B P, CubeCert A B P := by
  have hc : ∀ a, columnsOk d a m = true → ∀ t < (buildC d).n, a ≤ t → t < a + m →
      columnOk (buildC d).n ((buildC d).next false) ((buildC d).next true) (counts (buildC d)) t
        = true := by
    intro a ha t ht h5 h6
    have := allB_iff.1 ha (t - a) (by omega)
    rw [Nat.add_sub_cancel' h5, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left (by omega)
  simp only [cubeSmallOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩ := h
  simp only [placesOk, Bool.and_eq_true, allB_iff, decide_eq_true_eq, projOk, beq_iff_eq] at hp
  obtain ⟨⟨p1, p2, p3⟩, p4⟩ := hp
  refine ⟨buildC d, buildC D, proj (buildC D) (buildC d), hd ▸ Aut.goodC_of_ok h5,
    hD ▸ Aut.goodC_of_ok p1, h6, ?_, ?_, p2, ?_, p4⟩
  · intro j hj
    exact growth_of (A := buildC d) N 0 (hN ▸ h8) j (by omega) (by omega)
  · intro t ht
    by_cases b1 : t < m
    · exact hc 0 c₀ t ht (by omega) (by omega)
    by_cases b2 : t < a₁ + m
    · exact hc a₁ c₁ t ht (by omega) b2
    by_cases b3 : t < a₂ + m
    · exact hc a₂ c₂ t ht (by omega) b3
    · exact hc a₃ c₃ t ht (by omega) (by omega)
  · intro v hv e
    cases e
    exacts [(p3 v hv).1, (p3 v hv).2]

namespace CubeCert
variable {A B : Aut} {P : Array ℕ}

/-- Freedom of a word: its number of continuations by 100 letters over that of the empty word. -/
noncomputable def fr (A : Aut) (S : Word) : ℚ := (counts A).getD (A.run 0 S) 0 / (counts A).getD 0 0

/-- Good contexts. -/
def Gd (A B : Aut) (P : Array ℕ) (S : Word) : Prop :=
  Legal 23 S ∧ (goodTab B P (counts A) (counts B)).getD (B.run 0 S) 0 = 1

variable (C : CubeCert A B P)
include C

theorem lt13 (S : Word) : A.run 0 S < A.n := (C.good13.ls_run S).1
theorem lt23 (S : Word) : B.run 0 S < B.n := (C.good23.ls_run S).1

theorem proj_run (S : Word) : P.getD (B.run 0 S) 0 = A.run 0 S := by
  induction S using reverseRecOn with
  | nil => exact C.proj_zero
  | append_singleton S e ih =>
    rw [Aut.run_append, Aut.run_append, ← ih]
    exact C.proj_go _ (C.lt23 S) e

theorem gd_iff {S : Word} : Gd A B P S ↔ Legal 23 S ∧
    3 * (counts A).getD 0 0 ≤ 20 * (counts A).getD (A.run 0 S) 0 ∧
    99 * (counts A).getD (A.run 0 S) 0 ≤ 100 * (counts B).getD (B.run 0 S) 0 := by
  rw [Gd, goodTab, tab_getD, ite_eq_left (C.lt23 S), C.proj_run]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h; by_contra h1; rw [ite_eq_right h1] at h; simp at h
  · intro h; rw [ite_eq_left h]

theorem ctx {S : Word} (h : S = [] ∨ Gd A B P S) :
    Legal 13 S ∧ heavy (counts A) (A.run 0 S) = true := by
  rcases h with rfl | h
  · exact ⟨C.good13.legal_iff.2 rfl, by simp [heavy, Aut.run]⟩
  · obtain ⟨h1, h2, -⟩ := C.gd_iff.1 h
    exact ⟨fun u hu hl => h1 u hu (by omega), by simp only [heavy, Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr h2⟩

theorem ext_eq {S : Word} (h : Legal 13 S) (j : ℕ) : ext S j = A.num (A.run 0 S) j := by
  rw [ext, Aut.num_eq]
  congr 1
  ext x
  simp only [Finset.mem_filter, C.good13.legal_iff, Aut.acc_append, C.good13.legal_iff.1 h, Bool.true_and]

theorem c0_pos : (0 : ℚ) < (counts A).getD 0 0 := by exact_mod_cast C.pos

theorem ext_le {S : Word} (h : S = [] ∨ Gd A B P S) {j K : ℕ}
    (hK : (A.up j).getD (A.run 0 S) 0 * (counts A).getD 0 0 ≤
      K * ((counts A).getD (A.run 0 S) 0 * 1000000000000)) :
    (ext S j : ℚ) ≤ K * fr A S * lam ^ j := by
  have h1 := C.good13.up_ge j _ (C.lt13 S)
  rw [C.ext_eq (C.ctx h).1]
  have h2 : ((A.up j).getD (A.run 0 S) 0 : ℚ) * (counts A).getD 0 0 ≤
      K * ((counts A).getD (A.run 0 S) 0 * 1000000000000) := by exact_mod_cast hK
  have h3 : ((A.up j).getD (A.run 0 S) 0 : ℚ) ≤ K * fr A S * 1000000000000 := by
    rw [fr, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ C.c0_pos]
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg lam_pos.le j)
  linarith

theorem le_ext {S : Word} (h : S = [] ∨ Gd A B P S) {j : ℕ} (h1 : 100 ≤ j) (h2 : j ≤ 500) :
    28 / 10 * fr A S * lam ^ j ≤ (ext S j : ℚ) := by
  have h3 := C.good13.down_le j _ (C.lt13 S)
  rw [C.ext_eq (C.ctx h).1]
  have h4 := ((C.growth j h2 _ (C.lt13 S) (C.ctx h).2).2.2 h1)
  have h5 : 28 * (((counts A).getD (A.run 0 S) 0 : ℚ) * 1000000000000) ≤
      10 * ((A.down j).getD (A.run 0 S) 0 * (counts A).getD 0 0) := by exact_mod_cast h4
  have h6 : 28 / 10 * fr A S * 1000000000000 ≤ ((A.down j).getD (A.run 0 S) 0 : ℚ) := by
    rw [fr, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ C.c0_pos]
    linarith
  have h7 := mul_le_mul_of_nonneg_right h6 (pow_nonneg lam_pos.le j)
  linarith

theorem col {v t : ℕ} (hv : v < A.n) (ht : t < A.n) :
    99 * A.walks 0 100 (fun s => if s = t then 1 else 0) * A.num v 100 ≤
      100 * A.num 0 100 * A.walks v 100 (fun s => if s = t then 1 else 0) := by
  have h := C.column t ht
  simp only [columnOk, C.good13.table _ _ _ C.good13.pos, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rw [h]; simp
  · have := allB_iff.1 h v hv
    rw [decide_eq_true_eq, C.good13.table _ _ _ hv, C.good13.counts_eq hv,
      C.good13.counts_eq C.good13.pos] at this
    exact this

open Classical in
theorem join {S T : Word} (hS : S = [] ∨ Gd A B P S) (hT : T = [] ∨ Gd A B P T) {g : ℕ}
    (h1 : 240 ≤ g) (h2 : g ≤ 480) : 277 / 100 * fr A S * fr A T * lam ^ g ≤
      (((words g).filter fun x => Legal 13 (S ++ x ++ T.reverse)).card : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 100 ≤ g by omega)
  have h3 := C.good13.join (C.lt13 S) (fun t ht => C.col (C.lt13 S) ht) m
    (fun t => if A.acc t T.reverse = true then 1 else 0)
  rw [Aut.walks_tail, Aut.walks_tail] at h3
  have e1 : ((words (100 + m)).filter fun x => A.acc 0 (x ++ T.reverse) = true).card =
      ext T (100 + m) := by
    rw [ext]
    refine Finset.card_bij (fun x _ => x.reverse) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨by simpa using hx.1, ?_⟩
      have := (C.good13.legal_iff.2 hx.2).reverse
      simpa using this
    · intro x _ y _ h; exact reverse_injective h
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨y.reverse, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨by simpa using hy.1, C.good13.legal_iff.1 ?_⟩
      have := hy.2.reverse
      simpa using this
  have e2 : ((words (100 + m)).filter fun x => A.acc (A.run 0 S) (x ++ T.reverse) = true) =
      (words (100 + m)).filter fun x => Legal 13 (S ++ x ++ T.reverse) := by
    refine Finset.filter_congr fun x _ => ?_
    rw [C.good13.legal_iff, append_assoc, Aut.acc_append 0 S, C.good13.legal_iff.1 (C.ctx hS).1,
      Bool.true_and]
  rw [e1, e2, ← C.good13.counts_eq (C.lt13 S), ← C.good13.counts_eq C.good13.pos] at h3
  set X := ((words (100 + m)).filter fun x => Legal 13 (S ++ x ++ T.reverse)).card
  have h4 : 99 * (ext T (100 + m) : ℚ) * (counts A).getD (A.run 0 S) 0 ≤
      100 * (counts A).getD 0 0 * X := by exact_mod_cast h3
  have h5 : 99 / 100 * fr A S * (ext T (100 + m) : ℚ) ≤ X := by
    rw [fr, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ C.c0_pos]
    linarith
  have h6 := C.le_ext hT (j := 100 + m) (by omega) (by omega)
  have h7 : (0 : ℚ) ≤ fr A S := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h8 : (0 : ℚ) ≤ fr A T := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h9 := mul_le_mul_of_nonneg_left h6 h7
  have h10 : (0 : ℚ) ≤ fr A S * (fr A T * lam ^ (100 + m)) :=
    mul_nonneg h7 (mul_nonneg h8 (pow_nonneg lam_pos.le _))
  linarith

theorem fr_nil : fr A [] = 1 := div_self C.c0_pos.ne'

open Classical in
/-- A legal word is continued without a short cube, or meets one of period above 13. -/
theorem split_ext {S : Word} (h1 : Legal 23 S) (j : ℕ) :
    ((words j).filter fun x => Legal 13 (S ++ x) ∧ ¬ Legal 23 (S ++ x)).card +
      B.num (B.run 0 S) j = ext S j := by
  rw [Aut.num_eq, ext, ← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    have h4 : B.acc (B.run 0 S) x = true ↔ Legal 23 (S ++ x) := by
      rw [C.good23.legal_iff, Aut.acc_append, C.good23.legal_iff.1 h1, Bool.true_and]
    have h5 : Legal 23 (S ++ x) → Legal 13 (S ++ x) := fun h u hu hl => h u hu (by omega)
    simp only [Finset.mem_union, Finset.mem_filter, h4]
    tauto
  · rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_filter] at hx hy
    refine hx.2.2 ?_
    rw [C.good23.legal_iff, Aut.acc_append, C.good23.legal_iff.1 h1, Bool.true_and]
    exact hy.2

open Classical in
theorem few {S : Word} (h : Gd A B P S) :
    (((words 100).filter fun x => Legal 13 (S ++ x) ∧ ¬ Legal 23 (S ++ x)).card : ℚ) ≤
      3 / 100 * fr A S * lam ^ 100 := by
  obtain ⟨h1, h2, h3⟩ := C.gd_iff.1 h
  have e := C.split_ext h1 100
  rw [C.ext_eq (C.ctx (Or.inr h)).1, ← C.good23.counts_eq (C.lt23 S),
    ← C.good13.counts_eq (C.lt13 S)] at e
  set Y := ((words 100).filter fun x => Legal 13 (S ++ x) ∧ ¬ Legal 23 (S ++ x)).card
  have h6 : 100 * Y ≤ (counts A).getD (A.run 0 S) 0 := by omega
  have h7 := C.ext_le (Or.inl rfl) (j := 100) (K := 3)
    ((C.growth 100 (by norm_num) _ (C.lt13 []) (C.ctx (Or.inl rfl)).2).2.1 (by norm_num))
  rw [C.ext_eq (C.ctx (Or.inl rfl)).1, C.fr_nil, ← C.good13.counts_eq (C.lt13 [])] at h7
  have h8 : ((counts A).getD 0 0 : ℚ) ≤ 3 * lam ^ 100 := by simpa [Aut.run] using h7
  have h9 : (0 : ℚ) ≤ fr A S := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h10 : ((counts A).getD (A.run 0 S) 0 : ℚ) = fr A S * (counts A).getD 0 0 := by
    rw [fr, div_mul_cancel₀ _ C.c0_pos.ne']
  have h11 : 100 * (Y : ℚ) ≤ (counts A).getD (A.run 0 S) 0 := by exact_mod_cast h6
  have h12 := mul_le_mul_of_nonneg_left h8 h9
  linarith

open Classical in
theorem dense (w : Word) (b : ℕ) (hw : CubeFree w) (hb : b + 120 ≤ w.length) :
    45 ≤ ((Finset.Ico b (b + 120)).filter fun i => Gd A B P (w.take i ++ [!w.getD i false])).card := by
  have ha : B.acc 0 (w.take b ++ w.drop b) = true := by
    rw [take_append_drop]; exact C.good23.legal_iff.1 (hw.legal 23)
  rw [Aut.acc_append, Bool.and_eq_true] at ha
  have h1 := C.good23.places (goodTab B P (counts A) (counts B))
    (by rw [goodTab, tab_getD, ite_eq_right (lt_irrefl _)])
    (fun v => by rw [goodTab, tab_getD]; dsimp only; split <;> [split; skip] <;> omega)
    120 _ (C.lt23 (w.take b)) (w.drop b) (by simp; omega) ha.2
  refine (C.places _ (C.lt23 (w.take b))).trans (h1.trans ?_)
  refine Finset.card_le_card_of_injOn (fun i => b + i) ?_ (fun x _ y _ h => by simpa using h)
  intro i hi
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.mem_Ico] at hi ⊢
  obtain ⟨h2, h3, h4⟩ := hi
  have e1 : w.take b ++ (w.drop b).take i = w.take (b + i) := by rw [take_add]
  have e2 : (w.drop b).getD i false = w.getD (b + i) false := by simp [getD_eq_getElem?_getD]
  rw [← Aut.run_append, e1, e2] at h3 h4
  refine ⟨⟨by omega, by omega⟩, C.good23.legal_iff.2 ?_, ?_⟩
  · rw [Aut.acc_append, Bool.and_eq_true]
    refine ⟨C.good23.legal_iff.1 ((hw.legal 23).infix (take_prefix _ _).isInfix), ?_⟩
    simp only [Aut.acc, h3, Bool.not_false, Bool.and_self]
  · rw [Aut.run_append]; exact h4

/-- The finite estimates. -/
noncomputable def cest : CEst where
  f := fr A
  Good := Gd A B P
  f_nil := C.fr_nil
  f_good S h := by
    have : 3 * ((counts A).getD 0 0 : ℚ) ≤ 20 * (counts A).getD (A.run 0 S) 0 := by
      exact_mod_cast (C.gd_iff.1 h).2.1
    rw [fr, le_div_iff₀ C.c0_pos]; linarith
  upper S j h h1 h2 := by
    simpa using C.ext_le h (K := 3) ((C.growth j h2 _ (C.lt13 S) (C.ctx h).2).2.1 h1)
  upper_short S j h h2 := by
    simpa using C.ext_le h (K := 20) (C.growth j h2 _ (C.lt13 S) (C.ctx h).2).1
  lower S T g hS hT h1 h2 := C.join hS hT h1 h2
  middle S h := C.few h
  dense := C.dense

end CubeCert

theorem cube_cert : ∃ A B P, CubeCert A B P :=
  exists_cubeCert rfl cube_small_ok places_ok columns_ok_0 columns_ok_1 columns_ok_2 columns_ok_3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl

end DelicateCompute

namespace Delicate.Binary

/-- **Every nonempty cube-free binary word can be changed inside an interval of 480 letters into another
cube-free word of the same length.** -/
theorem exists_cubeFree_interval {w : Word} (hw : CubeFree w) (hn : w ≠ []) :
    ∃ v : Word, v.length = w.length ∧ CubeFree v ∧ v ≠ w ∧
      ∃ a, ∀ k, k < a ∨ a + 480 ≤ k → v[k]? = w[k]? := by
  obtain ⟨_, _, _, C⟩ := DelicateCompute.cube_cert
  exact exists_near C.cest hw hn

/-- **Every nonempty cube-free binary word has a different cube-free word of the same length at Hamming
distance at most 480.** -/
theorem exists_cubeFree_near {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) (hw : CubeFree (List.ofFn w)) :
    ∃ v : Fin n → Bool, v ≠ w ∧ CubeFree (List.ofFn v) ∧ hammingDist v w ≤ 480 := by
  obtain ⟨_, _, _, C⟩ := DelicateCompute.cube_cert
  exact exists_hammingDist_le C.cest hn w hw

/-- **No binary word is 480-delicate cube-free.** -/
theorem not_isDelicate_cubeFree {n : ℕ} (w : Fin n → Bool) : ¬ IsDelicate 480 w := by
  obtain ⟨_, _, _, C⟩ := DelicateCompute.cube_cert
  exact not_isDelicate C.cest w

end Delicate.Binary

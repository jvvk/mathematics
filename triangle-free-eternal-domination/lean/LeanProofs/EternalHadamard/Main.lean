import LeanProofs.EternalHadamard.Graph

/-!
# Triangle-free graphs with `α = γ^∞ < θ` from Hadamard matrices

This answers Question 7.2 of W. F. Klostermeyer and C. M. Mynhardt, *Domination, eternal domination and clique covering*,
Discuss. Math. Graph Theory 35 (2015).
-/

namespace EternalHadamard
open Finset

/-- A Hadamard matrix: entries `±1`, distinct columns orthogonal. -/
structure IsHadamard {ι : Type*} [Fintype ι] (H : ι → ι → ℤ) : Prop where
  entry : ∀ r i, H r i = 1 ∨ H r i = -1
  orth : ∀ i j, i ≠ j → ∑ r, H r i * H r j = 0

/-- `1` for `true`, `-1` for `false`. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- The word of a signed row: digit `i` records whether the entry of `± row` at `i` is `1`. -/
def digit {ι : Type*} (H : ι → ι → ℤ) (p : Bool × ι) (i : ι) : Bool := decide (sgn p.1 * H p.2 i = 1)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → ι → ℤ}

lemma IsHadamard.sgn_digit (h : IsHadamard H) (p : Bool × ι) (i : ι) :
    sgn (digit H p i) = sgn p.1 * H p.2 i := by
  rcases h.entry p.2 i with e | e <;> rcases p with ⟨_ | _, r⟩ <;> simp_all [digit, sgn]

/-- All signed rows except one form a code. -/
theorem IsHadamard.code (h : IsHadamard H) (p₀ : Bool × ι) :
    Code (fun (p : {p : Bool × ι // p ≠ p₀}) => digit H p.1) (Fintype.card ι) := by
  refine ⟨rfl, ?_, ?_⟩
  · have h1 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨p₀.2⟩
    have : Fintype.card {p : Bool × ι // p ≠ p₀} = Fintype.card (Bool × ι) - 1 := by
      simp [Fintype.card_subtype_compl]
    rw [this, Fintype.card_prod, Fintype.card_bool]; omega
  · intro C A f hA
    rcases C.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp
    have hval : ∀ p ∈ A, ∀ i ∈ C, H p.1.2 i = sgn p.1.1 * sgn (f i) := by
      intro p hp i hi
      rw [← hA p hp i hi, h.sgn_digit, ← mul_assoc]
      cases p.1.1 <;> simp [sgn]
    let S : ι → ℤ := fun r => ∑ i ∈ C, sgn (f i) * H r i
    have hsq : ∀ b, sgn b * sgn b = 1 := by intro b; cases b <;> simp [sgn]
    have hS : ∀ p ∈ A, S p.1.2 ^ 2 = (#C : ℤ) ^ 2 := by
      intro p hp
      have : S p.1.2 = sgn p.1.1 * #C := by
        simp only [S]
        rw [sum_congr rfl (fun i hi => by
          rw [hval p hp i hi, mul_left_comm, hsq, mul_one]), sum_const, nsmul_eq_mul, mul_comm]
      rw [this, mul_pow, sq (sgn _), hsq, one_mul]
    have hinj : Set.InjOn (fun p : {p : Bool × ι // p ≠ p₀} => p.1.2) A := by
      intro p hp q hq hpq
      simp only [mem_coe] at hp hq hpq
      have e1 := hval p hp i₀ hi₀
      have e2 := hval q hq i₀ hi₀
      rw [hpq, e2] at e1
      refine Subtype.ext (Prod.ext ?_ hpq)
      revert e1
      cases p.1.1 <;> cases q.1.1 <;> cases f i₀ <;> simp [sgn]
    have htot : ∑ r, S r ^ 2 = Fintype.card ι * #C := by
      have h1 : ∀ r, S r ^ 2 = ∑ i ∈ C, ∑ j ∈ C, sgn (f i) * sgn (f j) * (H r i * H r j) := by
        intro r
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      simp_rw [h1]
      rw [sum_comm]
      have h2 : ∀ i ∈ C, ∑ r, ∑ j ∈ C, sgn (f i) * sgn (f j) * (H r i * H r j) = Fintype.card ι := by
        intro i hi
        rw [sum_comm, sum_eq_single i]
        · rw [← mul_sum, hsq, one_mul, sum_congr rfl (fun r _ => by
            show H r i * H r i = 1
            rcases h.entry r i with e | e <;> simp [e])]
          simp
        · intro j _ hj
          rw [← mul_sum, h.orth i j hj.symm, mul_zero]
        · exact fun h' => absurd hi h'
      rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm]
    have hle : (#A : ℤ) * (#C : ℤ) ^ 2 ≤ Fintype.card ι * #C := by
      rw [← htot, ← nsmul_eq_mul, ← sum_const, ← sum_congr rfl hS,
        ← sum_image (f := fun r => S r ^ 2) hinj]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ => sq_nonneg _
    have hC : (0 : ℤ) < #C := by exact_mod_cast card_pos.2 ⟨i₀, hi₀⟩
    have : (#C : ℤ) * #A ≤ Fintype.card ι := by nlinarith
    exact_mod_cast this

/-- **Main theorem.** A Hadamard matrix of order `t ≥ 28` gives a triangle-free graph on `4 t - 1` vertices with
independence number and eternal domination number `2 t - 1` and clique covering number `2 t`. -/
theorem exists_graph_of_hadamard {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → ι → ℤ}
    (h : IsHadamard H) (ht : 28 ≤ Fintype.card ι) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      Fintype.card V + 1 = 4 * Fintype.card ι ∧ G.CliqueFree 3 ∧
      G.indepNum = 2 * Fintype.card ι - 1 ∧ eternalDomNum G = 2 * Fintype.card ι - 1 ∧
      cliqueCoverNum G = (2 * Fintype.card ι : ℕ) := by
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hc := h.code (true, i)
  exact ⟨_, inferInstance, inferInstance, graph _, hc.card_vertices, graph_cliqueFree _, hc.indepNum_eq ht,
    hc.eternalDomNum_eq ht, hc.cliqueCoverNum_eq ht⟩

/-- Sylvester's doubling. -/
theorem IsHadamard.double (h : IsHadamard H) :
    IsHadamard (fun (r i : ι × Bool) => H r.1 i.1 * if r.2 && i.2 then -1 else 1) := by
  refine ⟨fun r i => ?_, ?_⟩
  · rcases h.entry r.1 i.1 with e | e <;> simp only [e] <;> split_ifs <;> simp
  · rintro ⟨i, a⟩ ⟨j, b⟩ hne
    rw [Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      refine sum_eq_zero fun r _ => ?_
      cases a <;> cases b <;> simp_all
    · have := h.orth i j hij
      calc _ = ∑ r, H r i * H r j * (1 + if a = b then 1 else -1) := by
            refine sum_congr rfl fun r _ => ?_
            cases a <;> cases b <;> simp <;> ring
        _ = 0 := by rw [← sum_mul, this, zero_mul]

/-- Hadamard matrices of every order `2 ^ m`. -/
theorem exists_hadamard (m : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (H : ι → ι → ℤ),
    IsHadamard H ∧ Fintype.card ι = 2 ^ m := by
  induction m with
  | zero => exact ⟨Unit, inferInstance, inferInstance, fun _ _ => 1, ⟨by simp, fun i j h => absurd rfl h⟩, rfl⟩
  | succ m ih =>
    obtain ⟨ι, _, _, H, h, hc⟩ := ih
    exact ⟨ι × Bool, inferInstance, inferInstance, _, h.double, by simp [hc, pow_succ]⟩

/-- **Infinitely many answers.** For every `m ≥ 5` there is a triangle-free graph on `2 ^ (m + 2) - 1` vertices with
`α = γ^∞ = 2 ^ (m + 1) - 1` and `θ = 2 ^ (m + 1)`. -/
theorem infinitely_many (m : ℕ) (hm : 5 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      Fintype.card V + 1 = 2 ^ (m + 2) ∧ G.CliqueFree 3 ∧
      G.indepNum = 2 ^ (m + 1) - 1 ∧ eternalDomNum G = 2 ^ (m + 1) - 1 ∧
      cliqueCoverNum G = (2 ^ (m + 1) : ℕ) := by
  obtain ⟨ι, _, _, H, h, hc⟩ := exists_hadamard m
  have h32 : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  obtain ⟨V, i1, i2, G, h1, h2, h3, h4, h5⟩ := exists_graph_of_hadamard h (by rw [hc]; omega)
  rw [hc] at h1 h3 h4 h5
  have e1 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
  have e2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  exact ⟨V, i1, i2, G, by rw [h1, e1], h2, by rw [h3, e2], by rw [h4, e2], by rw [h5, e2]⟩

end EternalHadamard

#print axioms EternalHadamard.exists_graph_of_hadamard
#print axioms EternalHadamard.infinitely_many

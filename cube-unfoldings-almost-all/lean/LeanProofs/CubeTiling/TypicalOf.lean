import LeanProofs.CubeTiling.Room

/-!
# Small clusters, few crossings: the tree is typical (Section 11, deterministic part)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {p : V → Option V} {o : V} {μ : V → V} {ax : V → I}

/-- The vertices with more than `K` descendants. -/
def skel (p : V → Option V) (K : ℕ) : Finset V := univ.filter fun v => K + 1 ≤ #(desc p v)

/-- The pairs of siblings. -/
def sib (p : V → Option V) : ℕ := #(univ.filter fun z : V × V => ∃ a, p z.1 = some a ∧ p z.2 = some a)

theorem chi_sq (p : V → Option V) : ∑ a, chi p a ^ 2 = sib p := by
  have h : (univ.filter fun z : V × V => ∃ a, p z.1 = some a ∧ p z.2 = some a) =
      univ.biUnion fun a => (univ.filter fun z => p z = some a) ×ˢ (univ.filter fun z => p z = some a) := by
    ext z; simp
  rw [sib, h, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_product, chi, pow_two]
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro z h1 h2
    simp only [mem_product, mem_filter, mem_univ, true_and] at h1 h2
    exact hab (Option.some.inj (h1.1.symm.trans h2.1))

theorem sum_desc (p : V → Option V) : ∑ v, #(desc p v) = ∑ v, dep p v := by
  simp only [desc, dep, Finset.card_filter]
  rw [Finset.sum_comm]

theorem below_sq (hheads : ∀ i, #(univ.filter fun z => ax z = i) ≤ 6) {h : ℕ} (hh : ∀ v, dep p v ≤ h) :
    ∑ a, below p ax a ^ 2 ≤ 36 * (Fintype.card V * (Fintype.card V * h)) := by
  have h1 : ∀ a, below p ax a ^ 2 ≤ 6 * ∑ y, if ax y = ax a then #(desc p y) ^ 2 else 0 := by
    intro a
    refine (sq_sum_le_card_mul_sum_sq (s := univ.filter fun y => ax y = ax a)
      (f := fun y => #(desc p y))).trans ?_
    rw [← Finset.sum_filter]
    exact Nat.mul_le_mul_right _ (hheads _)
  calc _ ≤ ∑ a, 6 * ∑ y, (if ax y = ax a then #(desc p y) ^ 2 else 0) := Finset.sum_le_sum fun a _ => h1 a
    _ = 6 * ∑ y, ∑ a, (if ax y = ax a then #(desc p y) ^ 2 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 6 * ∑ y, 6 * #(desc p y) ^ 2 := by
        gcongr with y _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card fun a ha => ?_) (hheads (ax y)))
        simpa [eq_comm] using ha
    _ = 36 * ∑ y, #(desc p y) ^ 2 := by rw [← Finset.mul_sum]; ring
    _ ≤ 36 * ∑ y, Fintype.card V * #(desc p y) := by
        gcongr with y _
        rw [pow_two]; exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    _ ≤ _ := by
        rw [← Finset.mul_sum, sum_desc]
        gcongr
        refine (Finset.sum_le_card_nsmul _ _ h fun v _ => hh v).trans ?_
        rw [Finset.card_univ, smul_eq_mul]

theorem skel_ok (H : RT p o) {K M : ℕ} (hK : K + 1 ≤ Fintype.card V)
    (hcl : ∀ v, #(cl p (fl p (skel p K) μ) v) ≤ M) :
    Skel p μ (skel p K) o (fl p (skel p K) μ) M where
  oS := by
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have : desc p o = univ := by ext v; simp [mem_desc, H.root_le]
    rw [this, Finset.card_univ]; exact hK
  up u v h hv := by
    refine mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2.trans (Finset.card_le_card fun w hw => ?_)⟩
    exact mem_desc.2 (h.trans (mem_desc.1 hw))
  fl1 v h := Or.inl h
  fl2 v h := Or.inr h
  cl_le := hcl

/-- What the pairs of a typical tree satisfy. -/
structure Few (N K h C : ℕ) (p : V → Option V) (μ : V → V) : Prop where
  sib : sib p ≤ C * N
  dep : ∀ v, dep p v ≤ h
  copies : nPart (above p) μ ≤ C * h
  near : (nPart (near p (skel p K)) μ : ℝ) ≤ log N
  cross : #(cross p μ (skel p K)) ≤ C * h

theorem total_num {K C B1 B2 B3 N h : ℕ} {β η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : η * (36 * K ^ 3 + 12 * K ^ 5 * (C + 1) + 6 * K ^ 4 * (C + 1) + 6 * K * C) ≤ β)
    (h1 : (1 : ℝ) ≤ η ^ 2 * N) (hh : (h : ℝ) ≤ η ^ 2 * N)
    (b1 : B1 ^ 2 ≤ (C * N) * (36 * (N * (N * h)))) (b2 : B2 ^ 2 ≤ (C * N) * (C * h + 1)) (b3 : B3 ≤ C * h) :
    ((6 * K * N * (6 * K ^ 2) + 2 * K ^ 5 * B1 + (K ^ 3 * B2 + B3) * (6 * K * N) : ℕ) : ℝ) ≤ β * N ^ 2 := by
  have hη2 : η ^ 2 ≤ η := by nlinarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have b1' : (B1 : ℝ) ≤ 6 * (C + 1) * η * N ^ 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (B1 : ℝ) ^ 2 ≤ (C * N) * (36 * (N * (N * h))) := by exact_mod_cast b1
      _ ≤ (C * N) * (36 * (N * (N * (η ^ 2 * N)))) := by gcongr
      _ = 36 * C * (η ^ 2 * N ^ 4) := by ring
      _ ≤ 36 * (C + 1) ^ 2 * (η ^ 2 * N ^ 4) := by gcongr; nlinarith
      _ = _ := by ring
  have b2' : (B2 : ℝ) ≤ (C + 1) * η * N := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (B2 : ℝ) ^ 2 ≤ (C * N) * (C * h + 1) := by exact_mod_cast b2
      _ ≤ (C * N) * (C * (η ^ 2 * N) + η ^ 2 * N) := by gcongr
      _ = C * (C + 1) * (η ^ 2 * N ^ 2) := by ring
      _ ≤ (C + 1) * (C + 1) * (η ^ 2 * N ^ 2) := by gcongr; linarith
      _ = _ := by ring
  have b3' : (B3 : ℝ) ≤ C * (η * N) := by
    calc (B3 : ℝ) ≤ C * h := by exact_mod_cast b3
      _ ≤ C * (η ^ 2 * N) := by gcongr
      _ ≤ _ := by gcongr
  have h1' : (N : ℝ) ≤ η * N ^ 2 := by
    calc (N : ℝ) = 1 * N := (one_mul _).symm
      _ ≤ (η ^ 2 * N) * N := by gcongr
      _ ≤ (η * N) * N := by gcongr
      _ = _ := by ring
  push_cast
  calc _ ≤ 36 * (K : ℝ) ^ 3 * (η * N ^ 2) + 2 * K ^ 5 * (6 * (C + 1) * η * N ^ 2) +
        (K ^ 3 * ((C + 1) * η * N) + C * (η * N)) * (6 * K * N) := by
        have : 6 * (K : ℝ) * N * (6 * K ^ 2) = 36 * (K : ℝ) ^ 3 * N := by ring
        rw [this]; gcongr
    _ = (η * (36 * K ^ 3 + 12 * K ^ 5 * (C + 1) + 6 * K ^ 4 * (C + 1) + 6 * K * C)) * N ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem typical_of {N K h C M A : ℕ} {θ κ σ β η : ℝ} (hV : Fintype.card V = N) (H : RT p o)
    (F : Few N K h C p μ) (T : Small N p (skel p K) (fl p (skel p K) μ) M A θ κ σ)
    (hheads : ∀ i, #(univ.filter fun z => ax z = i) ≤ 6)
    (hcopy : ∀ v, Le p (μ v) v → ∃ z, p z = some (μ v) ∧ Le p z v ∧ ax z = ax v)
    (hKN : K + 1 ≤ N) (hM : 1 ≤ M) (hA : 1 ≤ A) (h0 : 0 < θ) (h1 : θ ≤ 1) (hκ : 0 < κ)
    (hκA : A * κ ≤ θ / 100) (hσ : 0 ≤ σ) (hs : 144 * (σ + 2 * κ ^ 12) ≤ θ ^ 12)
    (hMl : (6 * M : ℝ) ≤ log N)
    (hroom : ∀ g ≤ 6 * M, 12 * (48 * M ^ 2 : ℝ) + 2 * (N : ℝ) ^ (15 / 16 : ℝ) ≤ θ ^ g * N / 2)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : η * (36 * K ^ 3 + 12 * K ^ 5 * (C + 1) + 6 * K ^ 4 * (C + 1) + 6 * K * C) ≤ β)
    (hN1 : (1 : ℝ) ≤ η ^ 2 * N) (hh : (h : ℝ) ≤ η ^ 2 * N) :
    Skel p μ (skel p K) o (fl p (skel p K) μ) M ∧ ∃ nc B1 B2 B3,
      Typical N p o μ ax (skel p K) (fl p (skel p K) μ) K M nc B1 B2 B3 θ β := by
  obtain ⟨r1, r2, r3⟩ := T.room H hheads hM hA h0 h1 hκ hκA hσ hs
  refine ⟨skel_ok H (hV ▸ hKN) r1, nPart (near p (skel p K)) μ,
    ∑ a ∈ skel p K, chi p a * below p ax a,
    ∑ a ∈ (skel p K).filter (fun a => a = o ∨ Le p (μ a) a), chi p a, #(cross p μ (skel p K)), ?_⟩
  refine ⟨fun v hv => ?_, Finset.card_le_card fun v hv => ?_, F.near, hMl, fun g hg => ?_, r2, le_rfl, le_rfl,
    le_rfl, total_num hη0 hη1 hη hN1 hh ?_ ?_ F.cross⟩
  · by_contra hcon
    exact hv (mem_filter.2 ⟨mem_univ _, by omega⟩)
  · obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 hv
    obtain ⟨z, z1, z2, z3⟩ := hcopy v a2
    exact mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, z, z1, z2, fun hz =>
      a3 (z3 ▸ mem_image_of_mem _ hz)⟩⟩
  · have := r3 g
    have := hroom g hg
    linarith
  · refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (Nat.mul_le_mul ?_ ?_)
    · refine le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) ?_
      rw [chi_sq]; exact F.sib
    · refine le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) ?_
      have := below_sq hheads F.dep
      rwa [hV] at this
  · let Q := (skel p K).filter fun a => a = o ∨ Le p (μ a) a
    have hQ : #Q ≤ C * h + 1 := by
      have : Q ⊆ insert o (univ.filter fun v => μ v ∈ above p v) := by
        intro a ha
        rcases (mem_filter.1 ha).2 with rfl | h
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h⟩⟩)
      refine (Finset.card_le_card this).trans ((Finset.card_insert_le _ _).trans ?_)
      exact Nat.add_le_add_right F.copies 1
    have h2 : (∑ a ∈ Q, chi p a) ^ 2 ≤ #Q * ∑ a ∈ Q, chi p a ^ 2 := sq_sum_le_card_mul_sum_sq
    refine h2.trans ?_
    rw [mul_comm]
    refine Nat.mul_le_mul ?_ hQ
    refine le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) ?_
    rw [chi_sq]; exact F.sib

end CubeTiling

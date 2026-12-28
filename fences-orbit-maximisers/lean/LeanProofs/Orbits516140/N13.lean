import LeanProofs.Orbits516140.Sums
import LeanProofs.Orbits516140.Posets

/-!
# `n = 13`: a union of fences attains `g(13) = 54954900`

The enumerations enter as the hypothesis `Search`: the largest `f` over connected posets with
3 to 11 points (with the runner-up at 4 and 6 points), and the families grown from the trees on 12
and 13 points. Everything else is proved here:

* `F13 = Z₆ + Z₄ + Z₂ + •` is a disjoint union of fences with `f = 54954900` (`orbits_F13`,
  no hypothesis);
* `orbitCount_le_13`: given `Search`, every 13-point poset has `f ≤ 54954900`;
* `orbitCount_eq_13_iff`: given `Search`, equality holds only for posets isomorphic to `F13`.
-/

namespace Orbits516140

open Finset

set_option linter.unusedFintypeInType false

/-! ## The four fences and their union -/

/-- Sizes of the parts. -/
def zs : Fin 4 → ℕ := ![6, 4, 2, 1]

/-- Down-sets of `Z₂`: `0 < 1`. -/
def DZ2 : Fin 2 → List (Fin 2) := ![[], [0]]
instance : Bip.Ok DZ2 := ⟨by decide⟩
/-- The point. -/
def DZ1 : Fin 1 → List (Fin 1) := ![[]]
instance : Bip.Ok DZ1 := ⟨by decide⟩

/-- Down-sets of the parts `Z₆, Z₄, Z₂, •`. -/
def zd : ∀ i : Fin 4, Fin (zs i) → List (Fin (zs i))
  | 0 => DZ6
  | 1 => DZ4
  | 2 => DZ2
  | 3 => DZ1

instance zd_ok : ∀ i, Bip.Ok (zd i)
  | 0 => inferInstanceAs (Bip.Ok DZ6)
  | 1 => inferInstanceAs (Bip.Ok DZ4)
  | 2 => inferInstanceAs (Bip.Ok DZ2)
  | 3 => inferInstanceAs (Bip.Ok DZ1)

/-- The parts. -/
abbrev Z (i : Fin 4) : Type := Bip (zs i) (zd i)

theorem e_Z : ∀ i, Nat.card (LinExt (Z i)) = ![61, 5, 1, 1] i
  | 0 => e_Z6
  | 1 => e_Z4
  | 2 => by rw [Bip.card_linExt]; decide
  | 3 => by rw [Bip.card_linExt]; decide

/-- Down-sets of `Z₆ + Z₄ + Z₂ + •`: `0<1>2<3>4<5`, `6<7>8<9`, `10<11`, `12`. -/
def DF13 : Fin 13 → List (Fin 13) :=
  ![[], [0, 2], [], [2, 4], [], [4], [], [6, 8], [], [8], [], [10], []]
instance : Bip.Ok DF13 := ⟨by decide⟩

/-- `Z₆ + Z₄ + Z₂ + •`. -/
abbrev F13 := Bip 13 DF13

theorem F13_isFenceUnion : IsFenceUnion F13 := ⟨Equiv.refl _, by decide⟩

/-- Where each part sits in `F13`. -/
def place (y : Σ i, Z i) : F13 :=
  Bip.mk (Fin.ofNat 13 ((![0, 6, 10, 12] : Fin 4 → ℕ) y.1 + (y.2 : Fin (zs y.1)).val))

theorem place_bij : Function.Bijective place := by decide +kernel

theorem place_le : ∀ a b : Σ i, Z i,
    place a ≤ place b ↔ ∃ h : a.1 = b.1, (h ▸ a.2 : Z b.1) ≤ b.2 := by decide +kernel

/-- `F13` is the disjoint sum of the four fences. -/
noncomputable def sigmaF13 : (Σ i, Z i) ≃o F13 where
  toEquiv := Equiv.ofBijective place place_bij
  map_rel_iff' := by
    intro a b
    exact (place_le a b).trans Sigma.le_def.symm

theorem e_F13 : Nat.card (LinExt F13) = 54954900 := by
  have h := card_linExt_sigma (β := Z)
  have hc : Fintype.card (Σ i, Z i) = 13 := by
    rw [Fintype.card_congr sigmaF13.toEquiv]; exact Bip.card_eq
  have hk : ∏ i, (Fintype.card (Z i)).factorial = 34560 := by
    simp only [Bip.card_eq]; decide
  have he : ∏ i, Nat.card (LinExt (Z i)) = 305 := by
    simp only [e_Z]; decide
  rw [hc, hk, he, card_linExt_congr sigmaF13] at h
  have h13 : Nat.factorial 13 = 6227020800 := by decide
  rw [h13] at h
  exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 34560) (h.trans (by norm_num))

/-- A table of candidate images in `F13`. -/
def tab (L : Fin 13 → List (Fin 13)) (x : F13) : Finset F13 := ((L x).map Bip.mk).toFinset

/-- Candidates after 1 round of refinement. -/
def T13_1 : F13 → Finset F13 := tab
  ![[0, 6], [1, 7], [2, 4, 8], [1, 3, 7], [4, 8], [5, 9], [0, 6], [1, 7], [4, 8], [5, 9],
    [10], [11], [12]]

/-- Candidates after 2 rounds of refinement. -/
def T13_2 : F13 → Finset F13 := tab
  ![[0, 6], [1, 7], [2, 8], [3, 7], [4, 8], [5, 9], [0, 6], [7], [8], [5, 9],
    [10], [11], [12]]

/-- Candidates after 3 rounds of refinement. -/
def T13_3 : F13 → Finset F13 := tab
  ![[0, 6], [1, 7], [2, 8], [3, 7], [4, 8], [5, 9], [6], [7], [8], [9],
    [10], [11], [12]]

theorem aut_F13 : Nat.card (F13 ≃o F13) = 1 := by
  have h1 : ∀ (φ : F13 ≃o F13) x, φ x ∈ T13_1 x := fun φ x =>
    (by decide +kernel : ∀ x, refine sig x ⊆ T13_1 x) x (mem_refine φ (mem_sig φ) x)
  have h2 : ∀ (φ : F13 ≃o F13) x, φ x ∈ T13_2 x := fun φ x =>
    (by decide +kernel : ∀ x, refine T13_1 x ⊆ T13_2 x) x (mem_refine φ (h1 φ) x)
  have h3 : ∀ (φ : F13 ≃o F13) x, φ x ∈ T13_3 x := fun φ x =>
    (by decide +kernel : ∀ x, refine T13_2 x ⊆ T13_3 x) x (mem_refine φ (h2 φ) x)
  -- a second candidate for `x` is a point already known to be fixed
  have h4 : ∀ x y : F13, y ∈ T13_3 x → y = x ∨ T13_3 y = {y} := by decide +kernel
  have hid : ∀ (φ : F13 ≃o F13) x, φ x = x := fun φ x => by
    rcases h4 x (φ x) (h3 φ x) with h | h
    · exact h
    · have h5 := h3 φ (φ x)
      rw [h, mem_singleton] at h5
      exact φ.injective h5
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun φ ψ => OrderIso.ext (funext fun x => (hid φ x).trans (hid ψ x).symm)⟩, ⟨1⟩⟩

/-- `f(Z₆ + Z₄ + Z₂ + •) = 54954900`. -/
theorem orbits_F13 : orbitCount F13 = 54954900 := by
  rw [orbitCount_eq_div, e_F13, aut_F13]

/-! ## What the enumerations supply -/

/-- `k` labelled points, carrying no order (unlike `Fin k`). -/
def Pt (k : ℕ) : Type := Fin k

instance (k : ℕ) : Fintype (Pt k) := inferInstanceAs (Fintype (Fin k))

/-- Every connected order on `k` points has `f ≤ C`. -/
def Cap (k C : ℕ) : Prop :=
  ∀ P : PartialOrder (Pt k), @Conn _ P → @orbitCount (Pt k) _ P ≤ C

/-- Every connected order on `zs i` points is the fence `Z i` or has `f ≤ C`. -/
def CapTop (i : Fin 4) (C : ℕ) : Prop :=
  ∀ P : PartialOrder (Pt (zs i)), @Conn _ P →
    Nonempty (@OrderIso (Pt (zs i)) (Z i) P.toLE _) ∨ @orbitCount (Pt (zs i)) _ P ≤ C

/-- A family grown from the trees on `n` points with threshold `t` has all `f < t`. -/
def GrownCap (n t : ℕ) : Prop :=
  ∃ S : Set (PartialOrder (Pt n)), Grown t S ∧ ∀ P ∈ S, @orbitCount (Pt n) _ P < t

/-- The results of the computer enumerations, used as a hypothesis. Sizes 3 to 11 come from the
list of all posets on at most 11 points; sizes 12 and 13 from the growth of trees. -/
structure Search : Prop where
  c3 : Cap 3 1
  c4 : CapTop 1 3
  c5 : Cap 5 11
  c6 : CapTop 0 57
  c7 : Cap 7 298
  c8 : Cap 8 1613
  c9 : Cap 9 9348
  c10 : Cap 10 61658
  c11 : Cap 11 465590
  c12 : GrownCap 12 4227300
  c13 : GrownCap 13 54954900

/-! ## The arithmetic of the parts -/

/-- Sizes of the fifteen types of part: the fences `Z₆, Z₄, Z₂, •`, then the others. -/
def sz (t : ℕ) : ℕ := [6, 4, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].getD t 0

/-- The bound on `f` for each type. -/
def cap (t : ℕ) : ℕ :=
  [61, 5, 1, 1, 1, 3, 11, 57, 298, 1613, 9348, 61658, 465590, 4227299, 54954899].getD t 0

/-- Repeated copies count only for the four fences, whose copies are isomorphic. -/
def pen (t m : ℕ) : ℕ := if t < 4 then m.factorial else 1

/-- Search over multiplicities of the types `< k` with total size `r`. -/
def chk : ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0, r, N, D, ok => decide (r ≠ 0) || decide (N < D) || (ok && decide (N ≤ D))
  | k + 1, r, N, D, ok => (List.range (r / sz k + 1)).all fun j =>
      chk k (r - j * sz k) (N * cap k ^ j) (D * ((sz k).factorial ^ j * pen k j))
        (ok && decide (j = if k < 4 then 1 else 0))

theorem sz_pos {t : ℕ} (h : t < 15) : 0 < sz t := by
  interval_cases t <;> decide

theorem chk_sound : ∀ (k r N D : ℕ) (ok : Bool), k ≤ 15 → chk k r N D ok = true →
    ∀ m : ℕ → ℕ, ∑ t ∈ range k, m t * sz t = r →
      N * ∏ t ∈ range k, cap t ^ m t < D * ∏ t ∈ range k, ((sz t).factorial ^ m t * pen t (m t)) ∨
      (ok = true ∧ (∀ t < k, m t = if t < 4 then 1 else 0) ∧
        N * ∏ t ∈ range k, cap t ^ m t ≤ D * ∏ t ∈ range k, ((sz t).factorial ^ m t * pen t (m t)))
  | 0, r, N, D, ok, _, h, m, hm => by
    simp only [range_zero, sum_empty] at hm
    subst hm
    simp only [chk, ne_eq, not_true_eq_false, decide_false, Bool.false_or, Bool.or_eq_true,
      decide_eq_true_eq, Bool.and_eq_true] at h
    simpa using h
  | k + 1, r, N, D, ok, hk, h, m, hm => by
    rw [sum_range_succ] at hm
    simp only [chk, List.all_eq_true, List.mem_range] at h
    have hj : m k < r / sz k + 1 :=
      Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (sz_pos (by omega))).2 (by omega))
    have ih := chk_sound k _ _ _ _ (by omega) (h (m k) hj) m (by omega)
    rw [prod_range_succ, prod_range_succ]
    have e1 : ∀ A : ℕ, N * (A * cap k ^ m k) = N * cap k ^ m k * A := fun A => by ring
    have e2 : ∀ B : ℕ, D * (B * ((sz k).factorial ^ m k * pen k (m k))) =
        D * ((sz k).factorial ^ m k * pen k (m k)) * B := fun B => by ring
    rw [e1, e2]
    rcases ih with ih | ⟨hok, hall, hle⟩
    · exact Or.inl ih
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      refine Or.inr ⟨hok.1, fun t ht => ?_, hle⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h' | rfl
      · exact hall t h'
      · exact hok.2

theorem chk_13 : chk 15 13 (Nat.factorial 13) 54954900 true = true := by decide +kernel

/-! ## Types of connected posets -/

section Types

/-- Any poset on `k` points is a poset on `Pt k`. -/
theorem exists_pt (β : Type*) [Fintype β] [PartialOrder β] {k : ℕ} (hk : Fintype.card β = k) :
    ∃ _ : PartialOrder (Pt k), Nonempty (β ≃o Pt k) := by
  let e : β ≃ Pt k := Fintype.equivFinOfCardEq hk
  let P : PartialOrder (Pt k) := PartialOrder.lift e.symm e.symm.injective
  refine ⟨P, ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩⟩
  intro a b
  change e.symm (e a) ≤ e.symm (e b) ↔ a ≤ b
  simp

variable {β : Type*} [Fintype β] [PartialOrder β]

theorem Cap.le {k C : ℕ} (h : Cap k C) (hk : Fintype.card β = k) (hc : Conn β) :
    orbitCount β ≤ C := by
  obtain ⟨P, ⟨φ⟩⟩ := exists_pt β hk
  let _ := P
  rw [orbitCount_congr φ]
  exact h P (hc.congr φ)

theorem CapTop.le {i : Fin 4} {C : ℕ} (h : CapTop i C) (hk : Fintype.card β = zs i)
    (hc : Conn β) : Nonempty (β ≃o Z i) ∨ orbitCount β ≤ C := by
  obtain ⟨P, ⟨φ⟩⟩ := exists_pt β hk
  let _ := P
  rw [orbitCount_congr φ]
  exact (h P (hc.congr φ)).imp_left fun ⟨ψ⟩ => ⟨φ.trans ψ⟩

theorem GrownCap.cap {n t : ℕ} (h : GrownCap n t) : Cap n (t - 1) := by
  obtain ⟨S, hS, hf⟩ := h
  intro P hP
  exact Nat.le_sub_one_of_lt (hS.orbitCount_lt hf P hP)

theorem iso_point (hk : Fintype.card β = 1) : Nonempty (β ≃o Z 3) := by
  have : Subsingleton β := Fintype.card_le_one_iff_subsingleton.1 hk.le
  let e : β ≃ Z 3 := Fintype.equivOfCardEq (hk.trans Bip.card_eq.symm)
  have : Subsingleton (Z 3) := e.symm.subsingleton
  exact ⟨{ toEquiv := e, map_rel_iff' := fun {a b} =>
    ⟨fun _ => (Subsingleton.elim a b).le, fun _ => (Subsingleton.elim (e a) (e b)).le⟩ }⟩

theorem iso_pair (hk : Fintype.card β = 2) (hc : Conn β) : Nonempty (β ≃o Bip 2 DZ2) := by
  classical
  have hnt : Nontrivial β := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨a, b, hab⟩ : ∃ a b : β, a < b := by
    obtain ⟨x⟩ := hc.nonempty
    obtain ⟨y, hy⟩ := hc.preconnected.exists_adj_of_nontrivial x
    exact hy.elim (fun h => ⟨x, y, h⟩) fun h => ⟨y, x, h⟩
  have hall : ∀ z : β, z = a ∨ z = b := by
    intro z
    by_contra hz
    push Not at hz
    have : ({z, a, b} : Finset β).card = 3 := by
      rw [card_insert_of_notMem (by simp [hz.1, hz.2]), card_pair hab.ne]
    have h2 := card_le_univ ({z, a, b} : Finset β)
    omega
  let g : β → Bip 2 DZ2 := fun z => if z = a then Bip.mk 0 else Bip.mk 1
  have ga : g a = Bip.mk 0 := ite_eq_left rfl
  have gb : g b = Bip.mk 1 := ite_eq_right hab.ne'
  have h01 : (Bip.mk 0 : Bip 2 DZ2) ≠ Bip.mk 1 := by decide
  have hle : (Bip.mk 0 : Bip 2 DZ2) ≤ Bip.mk 1 := by decide
  have hnle : ¬ (Bip.mk 1 : Bip 2 DZ2) ≤ Bip.mk 0 := by decide
  have hinj : Function.Injective g := by
    intro x y h
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
    · rfl
    · rw [ga, gb] at h; exact absurd h h01
    · rw [ga, gb] at h; exact absurd h.symm h01
    · rfl
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨hinj, hk.trans Bip.card_eq.symm⟩
  refine ⟨{ toEquiv := Equiv.ofBijective g hbij, map_rel_iff' := ?_ }⟩
  intro x y
  change g x ≤ g y ↔ x ≤ y
  rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
  · simp
  · rw [ga, gb]; exact ⟨fun _ => hab.le, fun _ => hle⟩
  · rw [ga, gb]; exact ⟨fun h => absurd h hnle, fun h => absurd h hab.not_ge⟩
  · simp

/-- A type `t` for the connected poset `β`: size, bound on `f`, and the isomorphism with the fence
when `t < 4`. -/
def HasType (β : Type*) [Fintype β] [PartialOrder β] (t : Fin 15) : Prop :=
  Fintype.card β = sz t ∧ orbitCount β ≤ cap t ∧
    ∀ i : Fin 4, i.val = t.val → Nonempty (β ≃o Z i)

theorem f_Z_le (i : Fin 4) : orbitCount (Z i) ≤ cap i := by
  refine (orbitCount_eq_div (α := Z i)).le.trans ((Nat.div_le_self _ _).trans ?_)
  rw [e_Z]
  fin_cases i <;> decide

theorem hasType_of_iso (i : Fin 4) (h : Nonempty (β ≃o Z i)) :
    HasType β ⟨i.val, by omega⟩ := by
  obtain ⟨φ⟩ := h
  refine ⟨?_, (orbitCount_congr φ).le.trans (f_Z_le i), fun j hj => ?_⟩
  · rw [Fintype.card_congr φ.toEquiv, Bip.card_eq]
    fin_cases i <;> rfl
  · obtain rfl : j = i := Fin.ext hj
    exact ⟨φ⟩

theorem hasType_of_le {t : Fin 15} (ht : 4 ≤ t.val) (hk : Fintype.card β = sz t)
    (hf : orbitCount β ≤ cap t) : HasType β t :=
  ⟨hk, hf, fun i hi => absurd i.isLt (by omega)⟩

/-- Every connected poset with at most 13 points has a type. -/
theorem Search.exists_type (H : Search) (hc : Conn β) (hk : Fintype.card β ≤ 13) :
    ∃ t, HasType β t := by
  have hpos : 0 < Fintype.card β := Fintype.card_pos_iff.2 hc.nonempty
  obtain ⟨k, hk'⟩ : ∃ k, Fintype.card β = k := ⟨_, rfl⟩
  rw [hk'] at hpos hk
  interval_cases k
  · exact ⟨_, hasType_of_iso 3 (iso_point hk')⟩
  · exact ⟨_, hasType_of_iso 2 (iso_pair hk' hc)⟩
  · exact ⟨4, hasType_of_le (by decide) hk' (H.c3.le hk' hc)⟩
  · rcases H.c4.le hk' hc with h | h
    · exact ⟨_, hasType_of_iso 1 h⟩
    · exact ⟨5, hasType_of_le (by decide) hk' h⟩
  · exact ⟨6, hasType_of_le (by decide) hk' (H.c5.le hk' hc)⟩
  · rcases H.c6.le hk' hc with h | h
    · exact ⟨_, hasType_of_iso 0 h⟩
    · exact ⟨7, hasType_of_le (by decide) hk' h⟩
  · exact ⟨8, hasType_of_le (by decide) hk' (H.c7.le hk' hc)⟩
  · exact ⟨9, hasType_of_le (by decide) hk' (H.c8.le hk' hc)⟩
  · exact ⟨10, hasType_of_le (by decide) hk' (H.c9.le hk' hc)⟩
  · exact ⟨11, hasType_of_le (by decide) hk' (H.c10.le hk' hc)⟩
  · exact ⟨12, hasType_of_le (by decide) hk' (H.c11.le hk' hc)⟩
  · exact ⟨13, hasType_of_le (by decide) hk' (H.c12.cap.le hk' hc)⟩
  · exact ⟨14, hasType_of_le (by decide) hk' (H.c13.cap.le hk' hc)⟩

end Types

/-! ## Assembly -/

section Assembly

variable {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, PartialOrder (β i)]

/-- Number of parts of type `t`. -/
noncomputable def mult (ty : ι → Fin 15) (t : ℕ) : ℕ :=
  Nat.card {i // (ty i).val = t}

theorem prod_type (ty : ι → Fin 15) (h : ℕ → ℕ) :
    ∏ i, h (ty i) = ∏ t ∈ range 15, h t ^ mult ty t := by
  classical
  rw [← Fin.prod_univ_eq_prod_range (fun t => h t ^ mult ty t) 15,
    ← Finset.prod_fiberwise univ ty fun i => h (ty i)]
  refine prod_congr rfl fun t _ => ?_
  rw [prod_congr rfl (g := fun _ => h t) (by simp +contextual), prod_const]
  congr 1
  rw [mult, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Fin.ext_iff]

theorem sum_type (ty : ι → Fin 15) (h : ℕ → ℕ) :
    ∑ i, h (ty i) = ∑ t ∈ range 15, mult ty t * h t := by
  classical
  rw [← Fin.sum_univ_eq_sum_range (fun t => mult ty t * h t) 15,
    ← Finset.sum_fiberwise univ ty fun i => h (ty i)]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl (g := fun _ => h t) (by simp +contextual), sum_const, smul_eq_mul]
  congr 1
  rw [mult, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Fin.ext_iff]

/-- For parts with types and total size 13: `f ≤ 54954900`, and equality forces one part of each of
the types `Z₆, Z₄, Z₂, •` and no other part. -/
theorem sigma_bound [∀ i, Nonempty (β i)] (ty : ι → Fin 15) (hty : ∀ i, HasType (β i) (ty i))
    (h13 : Fintype.card (Σ i, β i) = 13) :
    orbitCount (Σ i, β i) ≤ 54954900 ∧
      (orbitCount (Σ i, β i) = 54954900 → ∀ t < 15, mult ty t = if t < 4 then 1 else 0) := by
  classical
  -- parts of the same fence type get the same colour, all other parts their own
  let c : ι → Fin 15 ⊕ ι := fun i => if (ty i).val < 4 then Sum.inl (ty i) else Sum.inr i
  have hc : ∀ i j, c i = c j → Nonempty (β i ≃o β j) := by
    intro i j hij
    by_cases hi : (ty i).val < 4 <;> by_cases hj : (ty j).val < 4
    · simp only [c, ite_eq_left hi, ite_eq_left hj, Sum.inl.injEq] at hij
      obtain ⟨φ⟩ := (hty i).2.2 ⟨_, hi⟩ rfl
      obtain ⟨ψ⟩ := (hty j).2.2 ⟨_, hi⟩ (congrArg Fin.val hij)
      exact ⟨φ.trans ψ.symm⟩
    · simp [c, hi, hj] at hij
    · simp [c, hi, hj] at hij
    · simp only [c, ite_eq_right hi, ite_eq_right hj, Sum.inr.injEq] at hij
      subst hij; exact ⟨OrderIso.refl _⟩
  have hcol : ∏ k, (Fintype.card {i // c i = k}).factorial =
      ∏ t ∈ range 15, pen t (mult ty t) := by
    rw [Fintype.prod_sum_type, ← Fin.prod_univ_eq_prod_range (fun t => pen t (mult ty t)) 15]
    have h2 : ∏ j : ι, (Fintype.card {i // c i = Sum.inr j}).factorial = 1 := by
      refine prod_eq_one fun j _ => Nat.factorial_eq_one.2 ?_
      rw [Fintype.card_le_one_iff_subsingleton]
      refine ⟨fun x y => Subtype.ext ?_⟩
      have key : ∀ i, c i = Sum.inr j → i = j := by
        intro i hi
        by_cases h : (ty i).val < 4
        · simp [c, h] at hi
        · simpa [c, h] using hi
      rw [key _ x.2, key _ y.2]
    rw [h2, mul_one]
    refine prod_congr rfl fun t _ => ?_
    by_cases ht : t.val < 4
    · rw [pen, ite_eq_left ht, mult, Nat.card_eq_fintype_card]
      congr 1
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
      by_cases h : (ty i).val < 4
      · simp [c, h, Fin.ext_iff]
      · simp only [c, ite_eq_right h, reduceCtorEq, false_iff]; omega
    · rw [pen, ite_eq_right ht]
      apply Nat.factorial_eq_one.2
      rw [Fintype.card_le_one_iff_subsingleton]
      refine ⟨fun x => absurd x.2 ?_⟩
      by_cases h : (ty x.1).val < 4
      · simp only [c, ite_eq_left h, Sum.inl.injEq]; rintro h'; rw [h'] at h; exact ht h
      · simp [c, h]
  have hsum : ∑ t ∈ range 15, mult ty t * sz t = 13 := by
    rw [← sum_type, ← h13, Fintype.card_sigma]
    exact sum_congr rfl fun i _ => (hty i).1.symm
  have hfac : ∏ i, (Fintype.card (β i)).factorial =
      ∏ t ∈ range 15, (sz t).factorial ^ mult ty t := by
    rw [← prod_type ty fun t => (sz t).factorial]
    exact prod_congr rfl fun i _ => by rw [(hty i).1]
  have hcap : ∏ i, orbitCount (β i) ≤ ∏ t ∈ range 15, cap t ^ mult ty t := by
    rw [← prod_type ty cap]
    exact prod_le_prod fun i _ => (hty i).2.1
  have hmain := orbitCount_sigma_le c hc
  rw [h13, hfac, hcol, ← prod_mul_distrib] at hmain
  set W := ∏ t ∈ range 15, ((sz t).factorial ^ mult ty t * pen t (mult ty t)) with hW
  have hWpos : 0 < W := prod_pos fun t _ => Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) (by
    unfold pen; split_ifs
    · exact Nat.factorial_pos _
    · exact one_pos)
  have hle : orbitCount (Σ i, β i) * W ≤ Nat.factorial 13 * ∏ t ∈ range 15, cap t ^ mult ty t :=
    hmain.trans (Nat.mul_le_mul_left _ hcap)
  rcases chk_sound 15 13 _ _ true le_rfl chk_13 (mult ty) hsum with h | ⟨-, hall, h⟩
  · have hlt : orbitCount (Σ i, β i) < 54954900 := lt_of_mul_lt_mul_right (hle.trans_lt h) hWpos.le
    exact ⟨hlt.le, fun h' => absurd h' hlt.ne⟩
  · exact ⟨Nat.le_of_mul_le_mul_right (hle.trans h) hWpos, fun _ => hall⟩

/-- One part of each of the four fence types and nothing else: the sum is `F13`. -/
theorem iso_of_mult (ty : ι → Fin 15) (hty : ∀ i, HasType (β i) (ty i))
    (hm : ∀ t < 15, mult ty t = if t < 4 then 1 else 0) : Nonempty ((Σ i, β i) ≃o F13) := by
  have hlt : ∀ i, (ty i).val < 4 := by
    intro i
    by_contra h
    have h0 := hm (ty i).val (ty i).isLt
    rw [ite_eq_right h, mult, Nat.card_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact h0.elim ⟨i, rfl⟩
    · exact h0.not_finite inferInstance
  let g : ι → Fin 4 := fun i => ⟨(ty i).val, hlt i⟩
  have hone : ∀ t : Fin 4, ∃! i, g i = t := by
    intro t
    have h1 := hm t.val (by omega)
    rw [ite_eq_left t.isLt, mult, Nat.card_eq_one_iff_unique] at h1
    obtain ⟨hs, ⟨x⟩⟩ := h1
    refine ⟨x.1, Fin.ext x.2, fun j hj => ?_⟩
    exact congrArg Subtype.val (hs.elim ⟨j, congrArg Fin.val hj⟩ x)
  have hbij : Function.Bijective g := Function.bijective_iff_existsUnique g |>.2 hone
  exact ⟨(sigmaIso (Equiv.ofBijective g hbij) fun i => ((hty i).2.2 (g i) rfl).some).trans
    sigmaF13⟩

end Assembly

section Main

variable {α : Type*} [Fintype α] [PartialOrder α]

theorem Search.main (H : Search) (hα : Fintype.card α = 13) :
    orbitCount α ≤ 54954900 ∧ (orbitCount α = 54954900 → Nonempty (α ≃o F13)) := by
  classical
  let _ : Fintype (compG α).ConnectedComponent := Fintype.ofFinite _
  let φ := isoSigma α
  have h13 : Fintype.card (Σ c, Part α c) = 13 := by rw [← Fintype.card_congr φ.toEquiv, hα]
  have hty : ∀ c : (compG α).ConnectedComponent, ∃ t, HasType (Part α c) t := fun c =>
    H.exists_type (conn_part α c) ((Fintype.card_subtype_le _).trans hα.le)
  choose ty hty using hty
  have hne : ∀ c, Nonempty (Part α c) := fun c => (conn_part α c).nonempty
  obtain ⟨h1, h2⟩ := sigma_bound ty hty h13
  rw [orbitCount_congr φ]
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨ψ⟩ := iso_of_mult ty hty (h2 h)
  exact ⟨φ.trans ψ⟩

/-- **`g(13) = 54954900`, upper bound**, given the enumerations. -/
theorem orbitCount_le_13 (H : Search) (hα : Fintype.card α = 13) : orbitCount α ≤ 54954900 :=
  (H.main hα).1

/-- **The maximiser at `n = 13` is unique**, given the enumerations: it is `Z₆ + Z₄ + Z₂ + •`. -/
theorem orbitCount_eq_13_iff (H : Search) (hα : Fintype.card α = 13) :
    orbitCount α = 54954900 ↔ Nonempty (α ≃o F13) :=
  ⟨(H.main hα).2, fun ⟨φ⟩ => (orbitCount_congr φ).trans orbits_F13⟩

/-- **A disjoint union of fences attains `g(13)`**, given the enumerations. -/
theorem fence_union_max_13 (H : Search) :
    IsFenceUnion F13 ∧ Fintype.card F13 = 13 ∧
      ∀ (γ : Type*) [Fintype γ] [PartialOrder γ], Fintype.card γ = 13 →
        orbitCount γ ≤ orbitCount F13 :=
  ⟨F13_isFenceUnion, Bip.card_eq, fun _ _ _ h => (orbitCount_le_13 H h).trans orbits_F13.ge⟩

end Main

end Orbits516140

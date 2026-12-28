/-
# The largest cyclic critical group on a star or a complete graph

Archer, Diaz-Lopez, Glass and Louwsma (EJC 31(1) (2024) P1.5, Conjecture 25): for `n ≥ 4` the
largest cyclic group that is the critical group of an arithmetical structure on the star `S_n`
(or on `K_n`) is `ℤ/a_{n-1}ℤ`, where `a_1 = 1`, `a_{k+1} = a_k² + a_k`. In Lean the index starts
at 0, so their `a_{n-1}` is `a (n-2)`.
-/
import LeanProofs.StarCritical.Core
import LeanProofs.StarCritical.Group

namespace StarCritical
open Finset

variable {n : ℕ}

namespace SD
variable {D r : Fin n → ℕ} {D₀ L : ℕ}

/-- The upper bound for star data. -/
theorem upper (h : SD D r D₀ L) (hn : 4 ≤ n)
    [IsAddCyclic (CriticalGroup (Star n) (el D₀ D) (el L r))] :
    Nat.card (CriticalGroup (Star n) (el D₀ D) (el L r)) ≤ a (n - 2) := by
  let σ := Tuple.sort D
  have σm : Monotone (D ∘ σ) := Tuple.monotone_sort D
  let d : ℕ → ℕ := fun i => if h : i < n then D (σ ⟨i, h⟩) else 1
  have dv : ∀ i (hi : i < n), d i = D (σ ⟨i, hi⟩) := fun i hi => dite_eq_left hi
  have LR : (0 : ℝ) < L := by exact_mod_cast h.Lpos
  refine core_general (D := D₀) (d := d) (L := L) h.D0pos (fun i hi => ?_) (fun i hi => ?_) ?_ hn ?_
    (fun i hi => ?_) h.Lpos ?_
  · rw [dv i hi]; exact h.Dpos _
  · rw [dv i (by omega), dv (i + 1) hi]; exact σm (Fin.mk_le_mk.mpr (Nat.le_succ i))
  · rw [Finset.sum_range (fun i => (1 / d i : ℝ)),
      sum_congr rfl fun (i : Fin n) _ => by rw [dv i i.2]]
    change ∑ i : Fin n, (1 / D (σ i) : ℝ) = D₀
    rw [Equiv.sum_comp σ fun i => (1 / D i : ℝ)]
    have e : ∀ i, (1 / D i : ℝ) = r i / L := fun i => by
      have h1 : (D i : ℝ) * r i = L := by exact_mod_cast h.eq i
      have h2 : (0 : ℝ) < D i := by exact_mod_cast h.Dpos i
      rw [div_eq_div_iff h2.ne' LR.ne']; linarith
    have s : (D₀ : ℝ) * L = ∑ i, (r i : ℝ) := by exact_mod_cast h.sum
    rw [sum_congr rfl fun i _ => e i, ← sum_div, ← s]; field_simp
  · intro p hp i j k l hi hj hk hl h1 h2 h3 h4 h5 h6 d1 d2 d3 d4
    rw [dv _ hi] at d1; rw [dv _ hj] at d2; rw [dv _ hk] at d3; rw [dv _ hl] at d4
    refine h.noFour hp ![σ ⟨i, hi⟩, σ ⟨j, hj⟩, σ ⟨k, hk⟩, σ ⟨l, hl⟩] ?_ ?_
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all
    · intro x; fin_cases x <;> assumption
  · rw [dv i hi]; exact ⟨_, (h.eq _).symm⟩
  · rw [h.card, Finset.prod_range (fun i => d i), ← Equiv.prod_comp σ D]
    exact prod_congr rfl fun i _ => (dv i i.2).symm

end SD

/-! ### The extremal structure -/

theorem prod_s (k : ℕ) : ∏ i ∈ range k, (a i + 1) = a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prod_range_succ, ih, a_succ]; ring

theorem s_dvd {i k : ℕ} (h : i < k) : a i + 1 ∣ a k :=
  prod_s k ▸ dvd_prod_of_mem (fun i => a i + 1) (mem_range.mpr h)

theorem sum_s (k : ℕ) : ∑ i ∈ range k, a k / (a i + 1) + 1 = a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : a (k + 1) = (a k + 1) * a k := by rw [a_succ]; ring
    rw [sum_range_succ, e, Nat.mul_div_cancel_left _ (Nat.succ_pos _),
      sum_congr rfl fun i hi => Nat.mul_div_assoc (a k + 1) (s_dvd (mem_range.mp hi)), ← mul_sum]
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ range k, a k / (a i + 1) := ⟨_, rfl⟩
    rw [← hS] at ih ⊢
    rw [← ih]; ring

/-- Chinese remainders for Sylvester's numbers, explicitly. -/
theorem crt (x : ℕ → ℤ) (k : ℕ) : ∃ t : ℤ, ∀ i < k, ((a i + 1 : ℕ) : ℤ) ∣ x i + t := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + a k * (x k + t), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [← add_assoc]
      exact dvd_add (ht i h) ((Int.natCast_dvd_natCast.mpr (s_dvd h)).mul_right _)
    · exact ⟨x i + t, by push_cast; ring⟩

/-- Leaf entries `a 0 + 1, ..., a (k-1) + 1, 2 a k, 2 a k`. -/
def Dx (k : ℕ) (i : Fin (k + 2)) : ℕ := if i.1 < k then a i + 1 else 2 * a k
def rx (k : ℕ) (i : Fin (k + 2)) : ℕ := if i.1 < k then 2 * (a k / (a i + 1)) else 1

theorem sum_split {M : Type*} [AddCommMonoid M] {k : ℕ} (f : Fin (k + 2) → M) :
    ∑ i, f i = ∑ i : Fin k, f i.castSucc.castSucc + f (Fin.last k).castSucc + f (Fin.last (k + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]

theorem sdx (k : ℕ) : SD (Dx k) (rx k) 1 (2 * a k) := by
  have ap := a_pos k
  refine ⟨fun i => ?_, one_pos, by omega, fun i => ?_, ?_, ?_⟩
  · unfold Dx; split_ifs <;> omega
  · unfold Dx rx; split_ifs with h
    · rw [mul_left_comm, Nat.mul_div_cancel' (s_dvd h)]
    · ring
  · rw [sum_split]
    simp only [rx, Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl, ite_false,
      show ¬ k + 1 < k by omega]
    rw [← mul_sum, ← Finset.sum_range (fun i => a k / (a i + 1))]
    have := sum_s k
    omega
  · refine Nat.dvd_one.mp ?_
    have := gcd_dvd (f := rx k) (mem_univ (Fin.last (k + 1)))
    simpa [rx] using this

theorem card_x (k : ℕ) :
    Nat.card (CriticalGroup (Star (k + 2)) (el 1 (Dx k)) (el (2 * a k) (rx k))) = a k := by
  have h := (sdx k).card
  have ap := a_pos k
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc] at h
  simp only [Dx, Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl, ite_false,
    show ¬ k + 1 < k by omega] at h
  rw [← Finset.prod_range (fun i => a i + 1), prod_s] at h
  refine Nat.eq_of_mul_eq_mul_right (show 0 < (2 * a k) ^ 2 by positivity) ?_
  rw [h]; ring

theorem cyclic_x (k : ℕ) :
    IsAddCyclic (CriticalGroup (Star (k + 2)) (el 1 (Dx k)) (el (2 * a k) (rx k))) := by
  let u : Option (Fin (k + 2)) → ℤ :=
    el 0 fun i => if i.1 < k then 0 else if i.1 = k then -1 else 1
  have hu : rho (el (2 * a k) (rx k)) u = 0 := by
    rw [SD.rho_eq, sum_split]
    simp [u, rx]
  refine ⟨⟨Submodule.Quotient.mk ⟨u, LinearMap.mem_ker.mpr hu⟩, fun y => ?_⟩⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hx0 := LinearMap.mem_ker.mp hx
  obtain ⟨t, ht⟩ := crt (fun i => if h : i < k + 2 then x (some ⟨i, h⟩) else 0) k
  have ht' : ∀ i : Fin k, ((a i + 1 : ℕ) : ℤ) ∣ x (some i.castSucc.castSucc) + t := fun i => by
    have := ht i i.2
    rwa [dite_eq_left (show i.1 < k + 2 by omega)] at this
  set p := x (some (Fin.last k).castSucc) with hp
  set q := x (some (Fin.last (k + 1))) with hq
  -- the sum of the last two coordinates
  have key : ((2 * a k : ℕ) : ℤ) ∣ p + q + 2 * t := by
    have h1 := hx0
    rw [SD.rho_eq, sum_split] at h1
    have s := (sdx k).sum
    rw [sum_split] at s
    simp only [rx, Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl, ite_false,
      show ¬ k + 1 < k by omega] at h1 s
    have h2 : ((2 * a k : ℕ) : ℤ) ∣ ∑ i : Fin k, ((2 * (a k / (a i + 1)) : ℕ) : ℤ) *
        (x (some i.castSucc.castSucc) + t) := by
      refine dvd_sum fun i _ => ?_
      obtain ⟨m, hm⟩ := ht' i
      refine ⟨m, ?_⟩
      rw [hm, ← mul_assoc, ← Nat.cast_mul, mul_assoc 2, Nat.div_mul_cancel (s_dvd i.2)]
    simp only [mul_add, sum_add_distrib, ← sum_mul] at h2
    have s' : ((2 * a k : ℕ) : ℤ) = ∑ i : Fin k, ((2 * (a k / (a i + 1)) : ℕ) : ℤ) + 1 + 1 := by
      rw [one_mul] at s; exact_mod_cast s
    obtain ⟨m, hm⟩ := h2
    refine ⟨t - m - x none, ?_⟩
    rw [← hp, ← hq] at h1
    push_cast at h1 hm s' ⊢
    linear_combination h1 - hm - t * s'
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨q + t, ?_⟩
  rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq, Submodule.submoduleOf,
    Submodule.mem_comap]
  have hz : rho (el (2 * a k) (rx k)) (x - (q + t) • u) = 0 := by
    rw [map_sub, map_smul, hx0, hu]; simp
  refine ((sdx k).mem_range_iff hz).mpr ⟨t, fun i => ?_⟩
  change ((Dx k i : ℕ) : ℤ) ∣ (x (some i) - (q + t) * u (some i)) + t
  by_cases h1 : i.1 < k
  · have := ht' ⟨i, h1⟩
    rw [show (⟨i, h1⟩ : Fin k).castSucc.castSucc = i from rfl] at this
    simpa [Dx, u, h1] using this
  by_cases h2 : i.1 = k
  · have e : i = (Fin.last k).castSucc := Fin.ext h2
    have : x (some i) = p := by rw [hp, e]
    rw [this]
    simp only [Dx, u, h2, lt_irrefl, ite_false, el_some, ite_true]
    convert key using 1; ring
  · have e : i = Fin.last (k + 1) := Fin.ext (by have := i.2; simp; omega)
    have : x (some i) = q := by rw [hq, e]
    rw [this]
    simp only [Dx, u, h1, h2, ite_false, el_some]
    exact ⟨0, by ring⟩

/-! ### Complete graphs -/

abbrev Kn (n : ℕ) : SimpleGraph (Fin n) := ⊤

theorem kn_nbr (f : Fin n → ℤ) (v : Fin n) : ∑ w ∈ (Kn n).neighborFinset v, f w = ∑ w, f w - f v := by
  rw [show (Kn n).neighborFinset v = univ.erase v by ext w; simp [eq_comm],
    ← add_sum_erase univ f (mem_univ v)]; ring

theorem kn_isArith {d r : Fin n → ℕ} (hn : 0 < n) :
    IsArith (Kn n) d r ↔ (∀ i, 0 < d i) ∧ SD (fun i => d i + 1) r 1 (∑ i, r i) := by
  have e : ∀ v, (d v * r v = ∑ w ∈ (Kn n).neighborFinset v, r w) ↔
      (d v + 1) * r v = ∑ i, r i := fun v => by
    have := kn_nbr (fun i => (r i : ℤ)) v
    zify; rw [this]; constructor <;> intro h <;> linarith
  constructor
  · intro h
    exact ⟨h.dpos, fun i => Nat.succ_pos _, one_pos,
      sum_pos (fun i _ => h.rpos i) ⟨⟨0, hn⟩, mem_univ _⟩, fun i => (e i).mp (h.eq i), by simp,
      h.prim⟩
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun i => Nat.pos_of_ne_zero fun h1 => ?_, fun i => (e i).mpr (h.eq i), h.prim⟩
    have h2 := h.eq i
    have h3 := h.Lpos
    rw [h1, mul_zero] at h2
    omega

/-- The critical group of `(d, r)` on `K_n` is that of a structure on the star. -/
theorem kn_equiv {d r : Fin n → ℕ} (h : SD (fun i => d i + 1) r 1 (∑ i, r i)) :
    Nonempty (CriticalGroup (Kn n) d r ≃+
      CriticalGroup (Star n) (el 1 fun i => d i + 1) (el (∑ i, r i) r)) := by
  let ι : (Fin n → ℤ) →ₗ[ℤ] (Option (Fin n) → ℤ) :=
    { toFun := fun x => el 0 x
      map_add' := fun x y => by funext v; cases v <;> simp
      map_smul' := fun c x => by funext v; cases v <;> simp }
  have hι : ∀ x ∈ LinearMap.ker (rho r), ι x ∈ LinearMap.ker (rho (el (∑ i, r i) r)) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [SD.rho_eq]
    simpa [ι, rho] using hx
  let S := (LinearMap.range (lap (Star n) (el 1 fun i => d i + 1)).mulVecLin).submoduleOf
      (LinearMap.ker (rho (el (∑ i, r i) r)))
  let φ : ↥(LinearMap.ker (rho r)) →ₗ[ℤ]
      CriticalGroup (Star n) (el 1 fun i => d i + 1) (el (∑ i, r i) r) := S.mkQ ∘ₗ ι.restrict hι
  have ker : LinearMap.ker φ =
      (LinearMap.range (lap (Kn n) d).mulVecLin).submoduleOf (LinearMap.ker (rho r)) := by
    ext x
    rw [LinearMap.mem_ker]
    change S.mkQ (ι.restrict hι x) = 0 ↔ x.1 ∈ LinearMap.range _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change ι x.1 ∈ LinearMap.range _ ↔ x.1 ∈ LinearMap.range _
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun i => w (some i), funext fun i => ?_⟩
      have h0 := congrFun hw none
      have h1 := congrFun hw (some i)
      rw [SD.lap_none] at h0
      rw [SD.lap_some] at h1
      change _ = (0 : ℤ) at h0
      change _ = x.1 i at h1
      rw [lap_apply, kn_nbr, ← h1]
      push_cast at h0 ⊢
      linarith
    · rintro ⟨w, hw⟩
      refine ⟨el (∑ i, w i) w, funext fun v => ?_⟩
      cases v with
      | none => rw [SD.lap_none]; simp [ι]
      | some i =>
        have h1 := congrFun hw i
        rw [lap_apply, kn_nbr] at h1
        rw [SD.lap_some]
        change _ = x.1 i
        rw [← h1]; simp only [el_some, el_none]; push_cast; ring
  have surj : Function.Surjective φ := by
    intro y
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hy0 := LinearMap.mem_ker.mp hy
    rw [SD.rho_eq] at hy0
    refine ⟨⟨fun i => y (some i) + y none, LinearMap.mem_ker.mpr ?_⟩, ?_⟩
    · change ∑ i, (r i : ℤ) * (y (some i) + y none) = 0
      simp only [mul_add, sum_add_distrib, ← sum_mul]
      push_cast at hy0; linarith
    · change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq]
      refine ⟨el (-y none) 0, funext fun v => ?_⟩
      cases v with
      | none => rw [SD.lap_none]; simp [ι]
      | some i => rw [SD.lap_some]; simp [ι]
  exact ⟨((Submodule.quotEquivOfEq _ _ ker.symm).trans
    (φ.quotKerEquivOfSurjective surj)).toAddEquiv⟩

/-! ### The theorem -/

/-- `m` is the order of a cyclic critical group of an arithmetical structure on `G`. -/
def CyclicOrder {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) : Prop :=
  ∃ d r : V → ℕ, IsArith G d r ∧ Nonempty (CriticalGroup G d r ≃+ ZMod m)

theorem equiv_x (k : ℕ) :
    Nonempty (CriticalGroup (Star (k + 2)) (el 1 (Dx k)) (el (2 * a k) (rx k)) ≃+ ZMod (a k)) := by
  have := cyclic_x k
  have e := (zmodAddCyclicAddEquiv this).symm
  rw [card_x] at e
  exact ⟨e⟩

theorem SD.le_of_equiv {D r : Fin n → ℕ} {D₀ L m : ℕ} (h : SD D r D₀ L) (hn : 4 ≤ n)
    (e : CriticalGroup (Star n) (el D₀ D) (el L r) ≃+ ZMod m) : m ≤ a (n - 2) := by
  have := isAddCyclic_of_surjective e.symm e.symm.surjective
  have := h.upper hn
  rwa [Nat.card_congr e.toEquiv, Nat.card_zmod] at this

/-- **Conjecture 25, stars.** -/
theorem largest_cyclic_star (hn : 4 ≤ n) : IsGreatest {m | CyclicOrder (Star n) m} (a (n - 2)) := by
  constructor
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact ⟨_, _, (isArith_iff (by omega)).mpr (sdx k), equiv_x k⟩
  · rintro m ⟨d, r, h, ⟨e⟩⟩
    rw [← el_eta d, ← el_eta r] at h e
    exact ((isArith_iff (by omega)).mp h).le_of_equiv hn e

/-- **Conjecture 25, complete graphs.** -/
theorem largest_cyclic_complete (hn : 4 ≤ n) :
    IsGreatest {m | CyclicOrder (Kn n) m} (a (n - 2)) := by
  constructor
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hs : ∑ i, rx k i = 2 * a k := by have := (sdx k).sum; omega
    have hd : (fun i => (Dx k i - 1) + 1) = Dx k := funext fun i => by
      have := (sdx k).Dpos i; omega
    have h : SD (fun i => (Dx k i - 1) + 1) (rx k) 1 (∑ i, rx k i) := by rw [hd, hs]; exact sdx k
    obtain ⟨e⟩ := kn_equiv h
    refine ⟨fun i => Dx k i - 1, rx k, (kn_isArith (by omega)).mpr ⟨fun i => ?_, h⟩, ?_⟩
    · have := a_pos i; have := a_pos k
      simp only [Dx]; split_ifs <;> omega
    · rw [hd, hs] at e
      obtain ⟨e'⟩ := equiv_x k
      exact ⟨e.trans e'⟩
  · rintro m ⟨d, r, h, ⟨e⟩⟩
    have h' := ((kn_isArith (by omega)).mp h).2
    obtain ⟨e'⟩ := kn_equiv h'
    exact h'.le_of_equiv hn (e'.symm.trans e)

end StarCritical

import Mathlib
import LeanProofs.InvolutionGrothendieck.IGOp
import LeanProofs.InvolutionGrothendieck.IGAsc
import LeanProofs.InvolutionGrothendieck.IGBase

open IGF

namespace IG

section Fixed

variable {S : Type*} [CommRing S] [IsDomain S]


/-- D_{a+k-1} ∘ ... ∘ D_a. -/
noncomputable def chainD (β : S) (a : ℕ) : ℕ → P S → P S
  | 0, f => f
  | k+1, f => Dop β (a+k) (chainD β a k f)

noncomputable def Fpoly (β : S) (a k : ℕ) : P S :=
  MvPolynomial.X a * ∏ h ∈ Finset.Ioc a (a+k), xsP β a h

/-- H_{a,a+k}, with `1 + β H = ∏ (1 + β x_h)`. -/
noncomputable def Hrec (β : S) (a : ℕ) : ℕ → P S
  | 0 => MvPolynomial.X a
  | k+1 => Hrec β a k + MvPolynomial.X (a+k+1)
      + MvPolynomial.C β * Hrec β a k * MvPolynomial.X (a+k+1)

/-- The single-arc identity `𝔇_{a+k-1} ⋯ 𝔇_a (x_a ∏_{a<h≤a+k} (x_a ⊕ x_h)) = x_a ⊕ ⋯ ⊕ x_{a+k}`, for every
chain that fits in `[N]` (the paper, Section 6, proof of the base family). Derived in IGSimple.lean. -/
def DChainIdN (β : S) (N : ℕ) : Prop :=
  ∀ a k, 1 ≤ a → k + 2 ≤ N → chainD β a k (Fpoly β a k) = Hrec β a k

lemma swap_of_asc {β : S} {N : ℕ} {G : Inv → P S} (hG : IsInvGroth β N G)
    {d : ℕ} (h1 : 1 ≤ d) (h2 : d < N) {v : Inv} (hv : v ∈ allInvs N)
    (hasc : ev v d < ev v (d+1)) : swapP d (G v) = G v := by
  have h := hG.asc d h1 h2 v hv hasc
  unfold IsD at h
  have h3 : (1 + MvPolynomial.C β * MvPolynomial.X d : P S) * (G v - swapP d (G v)) = 0 := by
    linear_combination -h
  have hne : (1 + MvPolynomial.C β * MvPolynomial.X d : P S) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun _ : ℕ => (0:S))) h0
    simp at this
  have h4 := (mul_eq_zero.1 h3).resolve_left hne
  exact (sub_eq_zero.1 h4).symm

lemma Dop_mul_symm (β : S) (d : ℕ) {Q : P S} (hQ : swapP d Q = Q) (f : P S) :
    Dop β d (Q * f) = Q * Dop β d f := by
  apply Dop_eq_of_IsD
  have h := Dop_spec β d f
  unfold IsD at h ⊢
  rw [swapP_mul, hQ]
  linear_combination Q * h

lemma chainD_mul (β : S) (a : ℕ) {Q : P S} (k : ℕ)
    (hQ : ∀ i, i < k → swapP (a+i) Q = Q) (f : P S) :
    chainD β a k (Q * f) = Q * chainD β a k f := by
  induction k with
  | zero => simp [chainD]
  | succ k ih =>
    have h1 := ih (fun i hi => hQ i (by omega))
    show Dop β (a+k) (chainD β a k (Q * f)) = Q * Dop β (a+k) (chainD β a k f)
    rw [h1]
    exact Dop_mul_symm β (a+k) (hQ k (by omega)) _

/-- Cells (a,a) and (h,a), a<h≤a+k. -/
def cellsF (a k : ℕ) : Finset (ℕ × ℕ) :=
  insert (a,a) ((Finset.Ioc a (a+k)).image fun h => (h,a))

/-- Certificate: dominant `u` whose diagram is that of `y` plus the cells,
followed by k descending θ-steps at a, a+1, ..., ending at `z`. -/
structure ChainCert (N : ℕ) (y : Inv) (a k : ℕ) (z : Inv) : Type where
  u : Inv
  hu : u ∈ allInvs N
  domu : Dominant N u
  disj : Disjoint (cellsF a k) (invDiag N y)
  diag : invDiag N u = cellsF a k ∪ invDiag N y
  vs : ℕ → Inv
  vs0 : vs 0 = u
  vsk : vs k = z
  mem : ∀ i, i ≤ k → vs i ∈ allInvs N
  pos : ∀ i, i < k → 1 ≤ a + i ∧ a + i + 1 ≤ N
  desc : ∀ i, i < k → ev (vs i) (a+i+1) < ev (vs i) (a+i)
  step : ∀ i, i < k → vs (i+1) = theta N (a+i) (vs i)
  asc : ∀ i, i < k → ev y (a+i) < ev y (a+i+1)
  /-- the chain stays inside `[N]` with room for the final arc `(a+k, a+k+1)` -/
  top : 1 ≤ a ∧ a + k + 1 ≤ N

lemma ChainCert.G_vs {β : S} {N : ℕ} {G : Inv → P S} (hG : IsInvGroth β N G)
    {y : Inv} {a k : ℕ} {z : Inv} (c : ChainCert N y a k z) :
    ∀ i, i ≤ k → G (c.vs i) = chainD β a i (G c.u) := by
  intro i
  induction i with
  | zero => intro _; simp [chainD, c.vs0]
  | succ i ih =>
    intro hi
    have hp := c.pos i (by omega)
    have h1 := hG.desc (a+i) hp.1 (by omega) (c.vs i) (c.mem i (by omega))
      (c.desc i (by omega))
    have h2 := Dop_eq_of_IsD h1
    rw [c.step i (by omega), ← h2, ih (by omega)]
    try rfl

/-- Along a chain certificate, `Ĝ_z = Ĝ_y · 𝔇_{a+k-1} ⋯ 𝔇_a (x_a ∏ (x_a ⊕ x_h))`. -/
lemma ChainCert.G_z_chain {β : S} {N : ℕ} {G : Inv → P S} (hG : IsInvGroth β N G)
    {y : Inv} {a k : ℕ} {z : Inv} (hy : y ∈ allInvs N) (hdy : Dominant N y)
    (c : ChainCert N y a k z) : G z = G y * chainD β a k (Fpoly β a k) := by
  have hdom := hG.dom c.u c.hu c.domu
  rw [c.diag, Finset.prod_union c.disj] at hdom
  have hnm : (a,a) ∉ (Finset.Ioc a (a+k)).image (fun h => (h,a)) := by
    intro hm
    simp only [Finset.mem_image, Finset.mem_Ioc, Prod.mk.injEq] at hm
    obtain ⟨h, ⟨h1, h2⟩, h3, _⟩ := hm
    omega
  have hinj : Set.InjOn (fun h : ℕ => (h,a)) (Finset.Ioc a (a+k) : Set ℕ) := by
    intro p _ q _ h
    simpa using h
  have hcell : ∏ x ∈ cellsF a k, xsP β x.2 x.1 = Fpoly β a k := by
    unfold cellsF Fpoly
    rw [Finset.prod_insert hnm, Finset.prod_image hinj]
    simp [xsP]
  rw [hcell] at hdom
  have hGy := hG.dom y hy hdy
  have hu : G c.u = G y * Fpoly β a k := by
    rw [hdom, hGy]
    exact mul_comm _ _
  have hsym : ∀ i, i < k → swapP (a+i) (G y) = G y := by
    intro i hi
    have hp := c.pos i hi
    exact swap_of_asc hG hp.1 (by omega) hy (c.asc i hi)
  have hv := c.G_vs hG k le_rfl
  rw [c.vsk] at hv
  rw [hv, hu, chainD_mul β a k hsym]

lemma ChainCert.G_z {β : S} {N : ℕ} {G : Inv → P S} (hG : IsInvGroth β N G)
    {y : Inv} {a k : ℕ} {z : Inv} (hy : y ∈ allInvs N) (hdy : Dominant N y)
    (hD : DChainIdN β N)
    (c : ChainCert N y a k z) : G z = G y * Hrec β a k := by
  rw [c.G_z_chain hG hy hdy, hD a k c.top.1 (by have := c.top; omega)]

end Fixed

end IG

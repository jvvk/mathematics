import Mathlib
import LeanProofs.InvolutionGrothendieck.IGAssembly
import LeanProofs.InvolutionGrothendieck.IGFixedChain
import LeanProofs.InvolutionGrothendieck.IGTauComplete

open IGF

namespace IG

/-!
# The base family

The paper (Section 6) proves the single-arc identities
`𝔇_{a+k-1} ⋯ 𝔇_a (x_a ∏_{a<h≤a+k} (x_a ⊕ x_h)) = x_a ⊕ ⋯ ⊕ x_{a+k}` from the cited value
`Ĝ_{s_m} = x_1 ⊕ ⋯ ⊕ x_m`. Here: the chain certificate from the identity involution to `s_{k+1}`
(`chain_core`) gives the case `a = 1`, and the shift `x_i ↦ x_{i+s}`, which commutes with the
operators, gives every `a`.
-/

section Simple

variable {S : Type*} [CommRing S] [IsDomain S]

/-- **The base family (cited).** `Ĝ_{s_m} = x_1 ⊕ ⋯ ⊕ x_m` for the simple transposition `s_m = (m, m+1)`:
Marberg, Mehta and Yu, eq. (2.16), with Fomin and Kirillov's `G_{s_m} = x_1 ⊕ ⋯ ⊕ x_m`. The paper (Section 6)
cites it for the base family; here it is the only input used, and `dChainIdN_of` derives every single-arc
identity from it. -/
def SimpleTransLaw (β : S) (N : ℕ) (G : Inv → P S) : Prop :=
  ∀ m, 1 ≤ m → m < N → ∀ z ∈ allInvs N,
    (∀ i, 1 ≤ i → i ≤ N → ev z i = Equiv.swap m (m + 1) i) → G z = Hrec β 1 (m - 1)

/-- Shift of variables `x_i ↦ x_{i+s}`. -/
noncomputable def shiftP (s : ℕ) (f : P S) : P S := MvPolynomial.rename (fun i => i + s) f

lemma shiftP_swapP (s i : ℕ) (f : P S) : shiftP s (swapP i f) = swapP (i + s) (shiftP s f) := by
  unfold shiftP swapP
  rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  have e : ((fun j => j + s) ∘ ⇑(Equiv.swap i (i + 1)))
      = (⇑(Equiv.swap (i + s) (i + s + 1)) ∘ fun j => j + s) := by
    funext x
    simp only [Function.comp, Equiv.swap_apply_def]
    split_ifs <;> omega
  rw [e]

lemma isD_shift {β : S} {i : ℕ} {f g : P S} (s : ℕ) (h : IsD β i f g) :
    IsD β (i + s) (shiftP s f) (shiftP s g) := by
  unfold IsD at *
  have h' := congrArg (MvPolynomial.rename (fun j => j + s)) h
  have e : i + 1 + s = i + s + 1 := by omega
  have hs := shiftP_swapP s i f
  unfold shiftP at hs ⊢
  simp only [map_sub, map_mul, map_add, map_neg, map_one, MvPolynomial.rename_X,
    MvPolynomial.rename_C, e] at h'
  rw [← hs]
  linear_combination h'

lemma chainD_shift (β : S) (s a : ℕ) (f : P S) :
    ∀ k, chainD β (a + s) k (shiftP s f) = shiftP s (chainD β a k f) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show Dop β (a + s + k) (chainD β (a + s) k (shiftP s f)) = _
    rw [ih]
    have e : a + s + k = a + k + s := by omega
    rw [e]
    exact Dop_eq_of_IsD (isD_shift s (Dop_spec β (a + k) (chainD β a k f)))

lemma Hrec_shift (β : S) (s a : ℕ) : ∀ k, shiftP s (Hrec β a k) = Hrec β (a + s) k := by
  intro k
  induction k with
  | zero => simp [Hrec, shiftP]
  | succ k ih =>
    have e : a + k + 1 + s = a + s + k + 1 := by omega
    show shiftP s (Hrec β a k + MvPolynomial.X (a + k + 1)
        + MvPolynomial.C β * Hrec β a k * MvPolynomial.X (a + k + 1))
      = Hrec β (a + s) k + MvPolynomial.X (a + s + k + 1)
        + MvPolynomial.C β * Hrec β (a + s) k * MvPolynomial.X (a + s + k + 1)
    rw [← ih]
    simp only [shiftP, map_add, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C, e]

lemma Fpoly_shift (β : S) (s a k : ℕ) : shiftP s (Fpoly β a k) = Fpoly β (a + s) k := by
  unfold Fpoly shiftP
  rw [map_mul, map_prod, MvPolynomial.rename_X]
  have e : Finset.Ioc (a + s) (a + s + k) = (Finset.Ioc a (a + k)).map (addRightEmbedding s) := by
    rw [Finset.map_add_right_Ioc]; congr 1; omega
  rw [e, Finset.prod_map]
  refine congrArg _ (Finset.prod_congr rfl fun h _ => ?_)
  simp only [xsP, addRightEmbedding_apply]
  split_ifs with h1 h2 h2 <;> first | omega | simp [MvPolynomial.rename_C]

/-- The identity involution `1 2 ⋯ N`. -/
def idInv (N : ℕ) : Inv := (List.range N).map (· + 1)

lemma ev_idInv {N i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ N) : ev (idInv N) i = i := by
  simp [ev, idInv, List.getD_eq_getElem?_getD, show i - 1 < N by omega]
  omega

lemma idInv_mem (N : ℕ) : idInv N ∈ allInvs N :=
  mem_allInvs_of (by simp [idInv])
    (fun i h1 h2 => by rw [ev_idInv h1 h2]; exact ⟨h1, h2⟩)
    (fun i h1 h2 => by rw [ev_idInv h1 h2, ev_idInv h1 h2])

lemma idInv_dominant (N : ℕ) : Dominant N (idInv N) := by
  intro a b c ha hab hbc hc h
  rw [ev_idInv ha (by omega), ev_idInv (by omega) hc, ev_idInv (by omega) (by omega)] at h
  omega

lemma invDiag_idInv (N : ℕ) : invDiag N (idInv N) = ∅ := by
  ext c
  simp only [invDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.notMem_empty, iff_false, not_and]
  intro h1 h2 h3
  rw [ev_idInv h1.1.1 h1.1.2] at h2
  rw [ev_idInv h1.2.1 h1.2.2] at h3
  omega

/-- The single-arc identity starting at `x_1`, read off the chain from the identity to `s_{k+1}`. -/
lemma chain_one {β : S} {N : ℕ} {G : Inv → P S} (hg : IsInvGroth β N G)
    (hS : SimpleTransLaw β N G) {k : ℕ} (hk : k + 2 ≤ N) :
    chainD β 1 k (Fpoly β 1 k) = Hrec β 1 k := by
  have hw : WForm (N - 1) N 0 (idInv N) :=
    ⟨idInv_mem N, by omega, by omega, fun i h1 h2 => by
      rw [ev_idInv h1 h2]; split_ifs <;> omega⟩
  obtain ⟨c⟩ := chain_core (t := k + 1) (r := k + 2) hw (by omega) (by omega)
    (by split_ifs <;> omega)
  have hz := c.G_z_chain hg (idInv_mem N) (idInv_dominant N)
  have hG1 : G (idInv N) = 1 := by
    rw [hg.dom _ (idInv_mem N) (idInv_dominant N), invDiag_idInv, Finset.prod_empty]
  have hp : tau (idInv N) (k + 1) (k + 2) = pairUp (idInv N) (k + 1) (k + 2) :=
    tau_eq_pairUp (by omega) (ev_idInv (by omega) (by omega)) (ev_idInv (by omega) hk)
  have hmem : tau (idInv N) (k + 1) (k + 2) ∈ allInvs N :=
    tau_mem (idInv_mem N) (by omega) (by omega) hk
  have hsw := hS (k + 1) (by omega) (by omega) _ hmem (fun i h1 h2 => by
    rw [hp, ev_pairUp (idInv_mem N) (by omega) h1 h2, ev_idInv h1 h2, Equiv.swap_apply_def])
  have e : k + 1 - (0 + 1) = k := by omega
  rw [e, hG1, one_mul] at hz
  rw [← hz, hsw]
  rfl

/-- The single-arc identities, derived from the cited base family by translation. -/
theorem dChainIdN_of {β : S} {N : ℕ} {G : Inv → P S} (hg : IsInvGroth β N G)
    (hS : SimpleTransLaw β N G) : DChainIdN β N := by
  intro a k ha hk
  obtain ⟨s, rfl⟩ : ∃ s, a = 1 + s := ⟨a - 1, by omega⟩
  rw [← Fpoly_shift, chainD_shift, chain_one hg hS hk, Hrec_shift]

/-- Final conclusion. -/
theorem transition_of_family (β : S) (G : Inv → P S) (N : ℕ)
    (hg : IsInvGroth β N G) (hS : SimpleTransLaw β N G) (hc : Coverage N) :
    TransitionGoal β G N := by
  have hD := dChainIdN_of hg hS
  exact combine β G N hg hc
    (fun hy hdy c => ChainCert.G_z hg hy hdy hD c)

end Simple

#print axioms dChainIdN_of
#print axioms transition_of_family

end IG

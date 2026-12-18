import Mathlib
import LeanProofs.InvolutionGrothendieck.FCore

open IGF

namespace IG

section Defs

variable {S : Type*} [CommRing S] [IsDomain S]

/-- Polynomial ring in x_0, x_1, ... (one-based indices used). -/
abbrev P (S : Type*) [CommRing S] := MvPolynomial ℕ S

/-- Swap of x_d and x_{d+1}. -/
noncomputable def swapP (d : ℕ) (f : P S) : P S :=
  MvPolynomial.rename (Equiv.swap d (d + 1)) f

/-- x_{jk}: x_j if j = k, else x_j ⊕ x_k. -/
noncomputable def xsP (β : S) (j k : ℕ) : P S :=
  if j = k then MvPolynomial.X j
  else MvPolynomial.X j + MvPolynomial.X k
        + MvPolynomial.C β * MvPolynomial.X j * MvPolynomial.X k

/-- Cross-multiplied statement `g = 𝔇_d f`:
(x_d - x_{d+1}) g = -β (x_d - x_{d+1}) f + (1 + β x_d)(f - s_d f). -/
noncomputable def IsD (β : S) (d : ℕ) (f g : P S) : Prop :=
  (MvPolynomial.X d - MvPolynomial.X (d + 1)) * g
    = -(MvPolynomial.C β) * (MvPolynomial.X d - MvPolynomial.X (d + 1)) * f
      + (1 + MvPolynomial.C β * MvPolynomial.X d) * (f - swapP d f)

/-- Involution diagram: Rothe cells (i,h), h < z(i), i < z(h), with i ≥ h. -/
def invDiag (N : ℕ) (z : Inv) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
    fun c => c.2 < ev z c.1 ∧ c.1 < ev z c.2 ∧ c.2 ≤ c.1

/-- Dominant = 132-avoiding. -/
def Dominant (N : ℕ) (z : Inv) : Prop :=
  ∀ a b c, 1 ≤ a → a < b → b < c → c ≤ N → ¬ (ev z a < ev z c ∧ ev z c < ev z b)

/-- The two published defining properties (Marberg–Wen Thms 3.3 and 3.6), at level N: the dominant product and the
descent recursion. The ascent identity is derived from them (`IsInvGroth.asc`, IGAsc.lean). -/
structure IsInvGroth (β : S) (N : ℕ) (G : Inv → P S) : Prop where
  dom : ∀ z ∈ allInvs N, Dominant N z →
    G z = ∏ c ∈ invDiag N z, xsP β c.2 c.1
  desc : ∀ d, 1 ≤ d → d < N → ∀ v ∈ allInvs N, ev v (d + 1) < ev v d →
    IsD β d (G v) (G (theta N d v))

/-- Index sets as finsets. -/
def KmFin (N : ℕ) (y : Inv) (j : ℕ) : Finset Inv := (Kminus N y j).toFinset
def KpFin (N : ℕ) (y : Inv) (k : ℕ) : Finset Inv := (Kplus N y k).toFinset

/-- S_y[T] = ∑_{v∈T} β^{linv v - linv y} G_v. -/
noncomputable def Sy (β : S) (G : Inv → P S) (N : ℕ) (y : Inv) (T : Finset Inv) : P S :=
  ∑ v ∈ T, MvPolynomial.C β ^ (linv N v - linv N y) * G v

/-- The goal (Theorem 2.3) for one y and marked orbit y(j)=k, j ≤ k. -/
noncomputable def Main (β : S) (G : Inv → P S) (N : ℕ) (y : Inv) (j k : ℕ) : Prop :=
  y ∈ allInvs N → ev y j = k → j ≤ k →
    (1 + MvPolynomial.C β * xsP β j k) * Sy β G N y (KmFin N y j)
      = Sy β G N y (KpFin N y k)

/-- Admissible triple for `n < N`: `y` is an involution of `[N]` fixing every
index in `(n, N]`, with marked orbit `y j = k`, `1 ≤ j ≤ k ≤ n`. -/
def Admissible (n N : ℕ) (y : Inv) (j k : ℕ) : Prop :=
  n < N ∧ y ∈ allInvs N ∧ (∀ i, n < i → i ≤ N → ev y i = i) ∧
    1 ≤ j ∧ j ≤ k ∧ k ≤ n ∧ ev y j = k

/-- Transition theorem for fixed N (host: n+1 ≤ N): all admissible triples. -/
noncomputable def TransitionGoal (β : S) (G : Inv → P S) (N : ℕ) : Prop :=
  ∀ n y j k, Admissible n N y j k → Main β G N y j k

end Defs

/-! Combinatorial certificates (finset equations). -/

def Desc (N d : ℕ) (K : Finset Inv) : Finset Inv :=
  K.filter fun u => ev u (d + 1) < ev u d

/-- (TD) -/
def StepTD (N d : ℕ) (Kv Kw : Finset Inv) : Prop :=
  (∀ u ∈ Kv, ev u d < ev u (d + 1) → theta N d u ∈ Kv) ∧
  ((Desc N d Kv).filter (fun u => theta N d u ∉ Kv)).image (theta N d) = Kw

/-- (TDb) -/
def StepTDb (N d : ℕ) (Kv Kw : Finset Inv) : Prop :=
  Desc N d Kv ∪ (Desc N d Kv).image (theta N d) = Kw

/-- Step certificate for v descending at d with marked orbit (j,k), w = θ v
marked (s j, s k): minus is TDb iff d marked, plus is TDb iff d+1 marked. -/
def StepCert (N d : ℕ) (v : Inv) (j k : ℕ) : Prop :=
  let w := theta N d v
  (if j = d ∨ k = d then StepTDb N d (KmFin N v j) (KmFin N w (sv d j))
   else StepTD N d (KmFin N v j) (KmFin N w (sv d j))) ∧
  (if j = d + 1 ∨ k = d + 1 then StepTDb N d (KpFin N v k) (KpFin N w (sv d k))
   else StepTD N d (KpFin N v k) (KpFin N w (sv d k)))

/-- Per-element data for `u` in the index sets of `v` at step `d`. -/
structure EdgeElem (N d : ℕ) (v u : Inv) : Prop where
  mem : u ∈ allInvs N
  linv_le : linv N v ≤ linv N u
  theta_invol : theta N d (theta N d u) = u
  /-- strict ascent at `u` becomes strict descent at `θ u`, and conversely -/
  flip_asc : ev u d < ev u (d + 1) →
    ev (theta N d u) (d + 1) < ev (theta N d u) d
  flip_desc : ev u (d + 1) < ev u d →
    ev (theta N d u) d < ev (theta N d u) (d + 1)
  strict : ev u d < ev u (d + 1) ∨ ev u (d + 1) < ev u d
  /-- rank shift by one: the descending side has linv one larger -/
  shift_asc : ev u d < ev u (d + 1) →
    linv N (theta N d u) = linv N u + 1
  shift_desc : ev u (d + 1) < ev u d →
    linv N u = linv N (theta N d u) + 1

/-- A valid step edge `v → θ v` with marked orbit `(j,k)` of `v`
(purely combinatorial, no polynomial hypotheses). -/
structure Edge (N : ℕ) (v : Inv) (j k d : ℕ) : Prop where
  d_pos : 1 ≤ d
  d_lt : d < N
  v_mem : v ∈ allInvs N
  mark : ev v j = k
  jk : j ≤ k
  not_dd : ¬ (j = d ∧ k = d + 1)
  linv_step : linv N v = linv N (theta N d v) + 1
  cert : StepCert N d v j k
  elems : ∀ u ∈ KmFin N v j ∪ KpFin N v k, EdgeElem N d v u

end IG

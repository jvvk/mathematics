import LeanProofs.CubeTiling.Swap
import LeanProofs.CubeTiling.HiddenFinal
import LeanProofs.CubeTiling.OutsideFinal

/-!
# From the outside labelling to a labelling of all cells

The outside cells have been labelled; the bijection between the `x i` and the `y i` is random.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset Real SimpleGraph RandomTree.Colour
open scoped Classical

variable {V : Type} [Fintype V] {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The coefficient vector of a cell: `1` for the root variable, then the position. -/
def cvec {opp : V → V} {T : SimpleGraph V} (R : Rolling opp T ι) (v : V) : Option ι → ℤ
  | none => 1
  | some i => R.pos v i

theorem val_cvec {opp : V → V} {T : SimpleGraph V} (R : Rolling opp T ι) (v : V) {N : ℕ} [NeZero N]
    (t : Option ι → ZMod N) : val t (cvec R v) = t none + val (fun i => t (some i)) (R.pos v) := by
  simp [val, Fintype.sum_option, cvec]

theorem dbl_val {N : ℕ} [NeZero N] (t : ι → ZMod N) (f : ι → ℤ) :
    dbl N (val t f) = val (fun i => dbl N (t i)) f := by
  unfold val
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

/-- `val` as a homomorphism. -/
def valHom {M : ℕ} [NeZero M] (t : ι → ZMod M) : (ι → ℤ) →+ ZMod M where
  toFun := val t
  map_zero' := by simp [val]
  map_add' f g := by simp [val, add_mul, Finset.sum_add_distrib]

/-- The permutation of the cells that permutes the `y i`. -/
def mv (y : Fin m → V) (τ : Equiv.Perm (Fin m)) : Equiv.Perm V :=
  if h : Function.Injective y then τ.viaEmbedding ⟨y, h⟩ else 1

theorem mv_y {y : Fin m → V} (h : Function.Injective y) (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    mv y τ (y i) = y (τ i) := by
  rw [mv, dif_pos h]; exact Equiv.Perm.viaEmbedding_apply τ ⟨y, h⟩ i

theorem mv_ne (y : Fin m → V) (τ : Equiv.Perm (Fin m)) {v : V} (hv : ∀ i, v ≠ y i) : mv y τ v = v := by
  unfold mv
  split_ifs with h
  · exact Equiv.Perm.viaEmbedding_apply_of_notMem τ ⟨y, h⟩ v (by rintro ⟨i, hi⟩; exact hv i hi.symm)
  · rfl

/-- The property we want: some rolling has a labelling that meets each slot once. -/
def Good (ι : Type) [DecidableEq ι] (M : ℕ) (p : V → Option V) (opp : V → V) : Prop :=
  ∃ R : Rolling opp (gr p) ι, ∃ (c : ZMod M) (φ : (ι → ℤ) →+ ZMod M), SlotOnce fun v => c + φ (R.pos v)

section Swapped
variable {p : V → Option V} {opp : V → V} {x l y q a b c : Fin m → V}
  (G : Grp p opp x l y q a b c) {o : V} (H : RT p o) (hopp : IsPairing opp) (τ : Equiv.Perm (Fin m))
include G hopp

theorem cj_mv_x (i) : cj opp (mv y τ) (x i) = y (τ i) := by
  have h1 : (mv y τ).symm (x i) = x i := by
    rw [Equiv.symm_apply_eq, mv_ne y τ (G.x_ne_y i)]
  rw [cj, h1, G.oxy, mv_y (G.injy hopp)]

theorem cj_mv_ne {v : V} (h : ∀ i, v ≠ x i) (h' : ∀ i, v ≠ y i) : cj opp (mv y τ) v = opp v := by
  have h1 : (mv y τ).symm v = v := by rw [Equiv.symm_apply_eq, mv_ne y τ h']
  rw [cj, h1, mv_ne y τ fun i e => h i (by rw [← hopp.invol v, e, G.oyx hopp])]

theorem Grp.swap : Grp p (cj opp (mv y τ)) x l (y ∘ τ) q a (b ∘ τ) c where
  px := G.px
  pl := G.pl
  py i := G.py (τ i)
  pq := G.pq
  cx := G.cx
  cl := G.cl
  cy i := G.cy (τ i)
  cq := G.cq
  oxy := cj_mv_x G hopp τ
  olq i := by rw [cj_mv_ne G hopp τ (fun j => (G.x_ne_l j i).symm) (G.l_ne_y i), G.olq]
  injx := G.injx
  oa := G.oa
  ob i := G.ob (τ i)
  oc := G.oc

include H in
theorem swap_legal (hL : Legal opp (gr p)) : Legal (cj opp (mv y τ)) (gr p) := by
  have key : ∀ i j, ¬ (gr p).Adj (x i) (y j) := fun i j h => by
    rcases H.adj.1 h with h | h
    · exact G.cy j _ h
    · rw [G.py] at h; exact G.ob j i (Option.some.inj h)
  refine ⟨hL.tree, fun v h => ?_⟩
  by_cases h1 : ∃ i, v = x i
  · obtain ⟨i, rfl⟩ := h1
    rw [cj_mv_x G hopp] at h; exact key _ _ h
  by_cases h2 : ∃ i, v = y i
  · obtain ⟨i, rfl⟩ := h2
    have : cj opp (mv y τ) (y i) = x (τ.symm i) := by
      have h3 := cj_mv_x G hopp τ (τ.symm i)
      rw [Equiv.apply_symm_apply] at h3
      rw [← h3, (cj_pairing hopp _).invol]
    rw [this] at h; exact key _ _ h.symm
  · push Not at h1 h2
    rw [cj_mv_ne G hopp τ h1 h2] at h; exact hL.noOpp v h

end Swapped

theorem finish {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N0 : ℕ,
    ∀ (N m : ℕ) [NeZero N], N0 ≤ N → ∀ {V : Type} [Fintype V] {ι : Type} [Fintype ι] [DecidableEq ι]
      {p : V → Option V} {o : V} {opp : V → V} {x l y q a b c : Fin m → V}, Fintype.card V = N →
      RT p o → IsPairing opp → Legal opp (gr p) → Grp p opp x l y q a b c → Function.Injective a →
      Function.Injective b → Function.Injective c → ∀ (R : Rolling opp (gr p) ι), R.pos o = 0 →
      ∀ (t : Option ι → ZMod N) (U : Finset (ZMod N)) (S : ZMod (2 * N) → ℝ),
      (∀ v w, Out x l y q v → Out x l y q w → val t (cvec R v) = val t (cvec R w) → v = w) →
      (∀ j, j ∈ U ↔ ∃ v, Out x l y q v ∧ val t (cvec R v) = j) → Reg S r ε → #(unused U) = 4 * m →
      ∑ z, |S z - ind (unused U) z| ≤ ε * (2 * N : ℕ) →
      prob (unif (Equiv.Perm (Fin m))) (fun τ => ¬ Good ι (2 * N) p (cj opp (mv y τ))) ≤ δ := by
  obtain ⟨ε, hε, hext⟩ := random_extension hr0 hr1
  refine ⟨ε, hε, fun δ hδ => ?_⟩
  obtain ⟨M0, hM0⟩ := hext δ hδ
  refine ⟨M0, ?_⟩
  intro N m _ hN V _ ι _ _ p o opp x l y q a b c hcard H hopp hL G ha hb hc R h0 t U S hinj hU hS hUc hclose
  let w : V → ZMod (2 * N) := fun v => dbl N (val t (cvec R v))
  have hinjA : ∀ (f : Fin m → V), Function.Injective f → (∀ i, Out x l y q (f i)) →
      Function.Injective fun i => w (f i) := fun f hf ho i j h =>
    hf (hinj _ _ (ho i) (ho j) (dbl_injective h))
  have h1 := hM0 (2 * N) m S (unused U) (fun i => w (a i)) (fun i => w (b i)) (fun i => w (c i))
    (dvd_mul_right _ _) hS (fun h hh => (mem_filter.1 hh).2.1) hUc hclose (hinjA a ha G.out_a)
    (hinjA b hb G.out_b) (hinjA c hc G.out_c) (fun i j => by
      have := dbl_ne (val t (cvec R (a i)) + val t (cvec R (b j))) 0
      rw [map_add, map_zero, sub_zero] at this; exact this)
    (fun i => by
      rw [rep_mem_unused, not_not]; simp only [w]; rw [posn_dbl]; exact (hU _).2 ⟨_, G.out_c i, rfl⟩)
    (by omega)
  refine (prob_mono _ fun τ hτ hcov => hτ ?_).trans h1
  obtain ⟨u, -, -, hu⟩ := hcov
  have G' := G.swap hopp τ
  have hL' := swap_legal G H hopp τ hL
  obtain ⟨R', h0', hR'⟩ := exists_swapped H hopp R h0
    (show ∀ v u, p v = some u → mv y τ u = u from fun v u h => mv_ne y τ (G.has_child h).2.1) (mv_ne y τ fun i => (G.out_root H i).2.2.1) hL'
  let t2 : ι → ZMod (2 * N) := fun i => dbl N (t (some i))
  let c0 : ZMod (2 * N) := dbl N (t none)
  have hw : ∀ v, w v = c0 + val t2 (R.pos v) := fun v => by
    simp only [w]; rw [val_cvec, map_add, dbl_val]
  obtain ⟨t', e1, e2⟩ := G'.relabel H (cj_pairing hopp _) R' hL' h0' t2 (fun i => (u i).1 - c0)
    (fun i => (u i).2 - c0)
  have hout : ∀ v, Out x l y q v → val t2 (R'.pos v) = w v - c0 := fun v hv => by
    rw [hR' v (mv_ne y τ fun i => (hv i).2.2.1), hw]; ring
  have hout' : ∀ v, Out x l (y ∘ τ) q v ↔ Out x l y q v := fun v => by
    constructor
    · intro h i
      have := h (τ.symm i); have h' := h i
      simp only [Function.comp, Equiv.apply_symm_apply] at this
      exact ⟨h'.1, h'.2.1, this.2.2.1, h'.2.2.2⟩
    · exact fun h i => ⟨(h i).1, (h i).2.1, (h (τ i)).2.2.1, (h i).2.2.2⟩
  refine ⟨R', c0, valHom t', ?_⟩
  let f : V → ZMod (2 * N) := fun v => c0 + valHom t' (R'.pos v)
  have hf : ∀ v, f v = c0 + val t' (R'.pos v) := fun _ => rfl
  have hsurj : Function.Surjective fun v => posn (f v) := by
    intro j
    by_cases hj : j ∈ U
    · obtain ⟨v, hv, h⟩ := (hU j).1 hj
      refine ⟨v, ?_⟩
      simp only [hf]
      rw [e1 v ((hout' v).2 hv), hout v hv, add_sub_cancel]
      simp only [w]; rw [posn_dbl, h]
    · have h2 : rep (dbl N j) ∈ unused U := by rw [rep_mem_unused, posn_dbl]; exact hj
      rw [← hu] at h2
      obtain ⟨i, -, h3⟩ := mem_biUnion.1 h2
      obtain ⟨k, -, h4⟩ := mem_image.1 h3
      have key : ∀ v, f v = lab (w (a i) + w (b (τ i))) (w (c i)) k (u i) → ∃ v, posn (f v) = j :=
        fun v hv => ⟨v, by rw [hv, ← posn_rep, h4, posn_rep, posn_dbl]⟩
      obtain ⟨g1, g2, g3, g4⟩ := e2 i
      have oa := hout _ (G.out_a i)
      have ob := hout _ (G.out_b (τ i))
      have oc := hout _ (G.out_c i)
      simp only [Function.comp] at g3
      fin_cases k
      · exact key (x i) (by rw [hf, g1]; simp [lab])
      · exact key (y (τ i)) (by rw [hf, g3, oa, ob]; simp [lab]; ring)
      · exact key (l i) (by rw [hf, g2]; simp [lab])
      · exact key (q i) (by rw [hf, g4, oc]; simp [lab]; ring)
  have hbij : Function.Bijective fun v => posn (f v) :=
    (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by rw [hcard, ZMod.card]⟩
  intro z
  obtain ⟨v, hv, huniq⟩ := hbij.existsUnique (posn z)
  exact ⟨v, posn_same.1 hv, fun v' hv' => huniq v' (posn_same.2 hv')⟩

end CubeTiling

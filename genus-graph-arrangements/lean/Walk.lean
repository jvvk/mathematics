import Four
import Mathlib.Tactic.Abel

/-!
A member has a set of allowed steps, labelled by their oriented 1-chains.
Walk values add under concatenation and change sign under reversal. This
allows arbitrary repeated edges and shared vertices. The coefficient space
can be the full edge space or its projection to cycle coordinates.
-/
namespace Genus
open LinearMap Submodule Module

variable {ι X V : Type} [AddCommGroup V] [Module ℚ V]
abbrev Arcs (ι X V : Type) := ι → X → X → V → Prop

inductive Walk (A : Arcs ι X V) (s : Finset ι) : X → X → V → Prop
  | nil (v : X) : Walk A s v v 0
  | edge {i u v x} : i ∈ s → A i u v x → Walk A s u v x
  | join {u v w x y} : Walk A s u v x → Walk A s v w y → Walk A s u w (x+y)
  | rev {u v x} : Walk A s u v x → Walk A s v u (-x)

variable {A : Arcs ι X V} {s t : Finset ι} {u v : X} {x : V}
omit [Module ℚ V] in
theorem Walk.weaken (w : Walk A s u v x) (le : s ⊆ t) : Walk A t u v x := by
  induction w with
  | nil => exact .nil _
  | edge hi e => exact .edge (le hi) e
  | join _ _ f g => exact .join f g
  | rev _ f => exact .rev f

def cycles (A : Arcs ι X V) (s : Finset ι) : Submodule ℚ V :=
  span ℚ { x | ∃ v, Walk A s v v x }

theorem cycles_mono (A : Arcs ι X V) : Monotone (cycles A) := by
  intro s t le
  apply Submodule.span_mono
  rintro x ⟨v,w⟩
  exact ⟨v,w.weaken le⟩

theorem Walk.closed (w : Walk A s v v x) : x ∈ cycles A s :=
  subset_span (show ∃ u, Walk A s u u x from ⟨v,w⟩)

variable [LinearOrder ι]
/-- Each member is connected on its endpoints. Vertices outside the union
are omitted. A meeting is a common reachable vertex. -/
structure Cover (A : Arcs ι X V) where
  b : ι → X
  covers : ∀ v, ∃ i x, Walk A {i} (b i) v x
  connected : ∀ i u v x, A i u v x → ∃ y, Walk A {i} (b i) u y
  meet : ∀ i j, ∃ v x y, Walk A {i} (b i) v x ∧ Walk A {j} (b j) v y

namespace Cover
variable (C : Cover A)
include C

omit [Module ℚ V] in
theorem connectors : ∃ P : ι → ι → V, (∀ i j, Walk A {i,j} (C.b i) (C.b j) (P i j)) ∧
    (∀ i j, P j i = -P i j) := by
  classical
  have h (i j : ι) : ∃ x, Walk A {i,j} (C.b i) (C.b j) x := by
    obtain ⟨v,x,y,f,g⟩ := C.meet i j
    exact ⟨_,(f.weaken (by simp)).join (g.rev.weaken (by simp))⟩
  choose p hp using h
  let P (i j : ι) := if i < j then p i j else if j < i then -p j i else 0
  refine ⟨P,?_,?_⟩
  · intro i j
    rcases lt_trichotomy i j with e | e | e
    · simpa [P,e] using hp i j
    · subst j
      simp only [P,lt_self_iff_false, ite_false]
      exact .nil _
    · simp only [P,not_lt.mpr e.le,e,ite_true,ite_false]
      simpa only [Finset.pair_comm j i] using (hp j i).rev
  · intro i j
    rcases lt_trichotomy i j with e | e | e
    · simp [P,e,not_lt.mpr e.le]
    · subst j; simp [P]
    · simp [P,e,not_lt.mpr e.le]

/-- An annihilator proof of generation by short cycles and rooted triangles.
The potential at a vertex is well defined because two paths through different
members differ by a two-member loop and a rooted triangle. -/
theorem generate (P : ι → ι → V)
    (path : ∀ i j, Walk A {i,j} (C.b i) (C.b j) (P i j)) (r : ι)
    (f : V →ₗ[ℚ] ℚ)
    (pair : ∀ i j, ∀ x ∈ cycles A {i,j}, f x = 0)
    (triangle : ∀ i j, f (P r i + P i j - P r j) = 0) :
    ∀ x ∈ cycles A s, f x = 0 := by
  classical
  choose k q hq using C.covers
  let F (v : X) := f (P r (k v) + q v)
  have potential (i : ι) (v : X) (x : V) (w : Walk A {i} (C.b i) v x) :
      f (P r i + x) = F v := by
    have w' : Walk A {i,k v} (C.b i) (C.b i) (P i (k v) + q v + -x) :=
      ((path i (k v)).join ((hq v).weaken (by simp))).join (w.rev.weaken (by simp))
    have a := pair i (k v) _ w'.closed
    have b := triangle i (k v)
    unfold F
    simp only [map_add, map_neg, map_sub] at a b ⊢
    linarith only [a,b]
  have telescope {u v : X} {x : V} (w : Walk A s u v x) : f x = F v - F u := by
    induction w with
    | nil => simp
    | @edge i u v x _ e =>
      obtain ⟨z,hz⟩ := C.connected i u v x e
      have a := potential i u z hz
      have b := potential i v (z+x) (hz.join (.edge (by simp) e))
      simp only [map_add] at a b
      linarith only [a,b]
    | join _ _ a b => rw [map_add,a,b]; abel
    | rev _ a => rw [map_neg,a]; abel
  change cycles A s ≤ LinearMap.ker f
  apply span_le.mpr
  rintro x ⟨v,w⟩
  exact LinearMap.mem_ker.mpr ((telescope w).trans (sub_self _))

end Cover

variable [Fintype ι]

/-- Cycle space of a subfamily, inside that of the full graph. -/
def localCycles (A : Arcs ι X V) (s : Finset ι) : Submodule ℚ (cycles A Finset.univ) :=
  (cycles A s).comap (cycles A Finset.univ).subtype

omit [LinearOrder ι] in
theorem local_mono (A : Arcs ι X V) : Monotone (localCycles A) :=
  fun _ _ h _ hx => cycles_mono A h hx

namespace Cover
variable (C : Cover A)
include C

theorem four (r : ι) : Four (localCycles A) := by
  obtain ⟨P,path,rev⟩ := C.connectors
  let T (a b c : ι) := P a b + P b c - P a c
  have on3 (i j k : ι) : T i j k ∈ cycles A {i,j,k} := by
    unfold T
    rw [sub_eq_add_neg]
    exact ((((path i j).weaken (by simp)).join ((path j k).weaken (by simp))).join
      ((path i k).rev.weaken (by simp))).closed
  let D (a b c : ι) : cycles A Finset.univ :=
    ⟨T a b c, cycles_mono A (Finset.subset_univ _) (on3 a b c)⟩
  have data : Triangles (localCycles A) := by
    refine ⟨D, on3, ?_,?_,?_⟩
    · intro a b c
      apply Subtype.ext
      change T a c b = -T a b c
      unfold T
      rw [rev b c]
      abel
    · intro a b c d
      apply Subtype.ext
      change T b c d = T a b c + T a c d - T a b d
      unfold T
      abel
    · intro a f hf ht x
      obtain ⟨g,hg⟩ := LinearMap.exists_extend f
      have ef (y : cycles A Finset.univ) : g y = f y := LinearMap.congr_fun hg y
      rw [← ef]
      refine C.generate P path a g ?_ ?_ x x.property
      · intro i j z hz
        let w : cycles A Finset.univ := ⟨z,cycles_mono A (Finset.subset_univ _) hz⟩
        exact (ef w).trans (hf i j w hz)
      · intro i j
        exact (ef (D a i j)).trans (ht i j)
  exact data.four (local_mono A) r

variable [FiniteDimensional ℚ V]
variable {B : LinearMap.BilinForm ℚ (cycles A Finset.univ)}

theorem witness (r : ι) (alt : B.IsAlt) (h : ℕ)
    (rank : 2*h ≤ finrank ℚ (LinearMap.range B)) :
    ∃ s : Finset ι, s.card ≤ 4*h ∧
      2*h ≤ finrank ℚ (LinearMap.range (B.restrict (localCycles A s))) :=
  rank_witness (local_mono A) (C.four r) alt h rank

/-- The surface application, conditional on the rank formula for the
global intersection form and its restrictions to each subfamily. -/
theorem genus_witness (r : ι) (alt : B.IsAlt) (genus : Finset ι → ℕ)
    (globalRank : finrank ℚ (LinearMap.range B) = 2 * genus Finset.univ)
    (localRank : ∀ s, finrank ℚ (LinearMap.range (B.restrict (localCycles A s))) =
        2 * genus s)
    (g : ℕ) (obstruction : g < genus Finset.univ) :
    ∃ s : Finset ι, s.card ≤ 4*g + 4 ∧ g < genus s := by
  obtain ⟨s,hs,hr⟩ := C.witness r alt (g+1) (by omega)
  rw [localRank] at hr
  exact ⟨s,by omega,by omega⟩

end Cover
end Genus

#print axioms Genus.Cover.witness
#print axioms Genus.Cover.genus_witness

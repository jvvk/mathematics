import Parity
import Optimal

/-! A finite description of an orientable completion. Each boundary circle
of the ribbon graph goes to one complementary region. Each region is a
sphere with holes and handles, encoded by its incident circles and genus.
Connectivity refers to the entire glued surface. -/
namespace Genus.Rotation
open Module
noncomputable section
variable {ι X E R : Type} (G : Rotation ι X E) (s : Finset ι)

def seam (a : G.Face s → R) (x y : G.Component s ⊕ R) : Prop :=
  ∃ f, x = .inl (G.owner s f) ∧ y = .inr (a f)

def Joined (a : G.Face s → R) : Prop := Subsingleton (Quot (G.seam s a))

variable [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]

/-- The Euler equation adds the characteristics of the ribbon neighbourhood
and of the complementary regions. Gluing along circles has zero correction. -/
def Completion (g : ℕ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (a : G.Face s → P) (h : P → ℕ),
    Function.Surjective a ∧ G.Joined s a ∧
      2*g + Fintype.card X + 2*Fintype.card P =
        2 + G.edges s + Nat.card (G.Face s) + 2 * ∑ p, h p

omit [DecidableEq E] [DecidableEq X] in
theorem seam_bound [Nonempty X] [Fintype R] (a : G.Face s → R) (j : G.Joined s a) :
    Nat.card (G.Component s) + Fintype.card R ≤ Nat.card (G.Face s) + 1 := by
  classical
  let := Fintype.ofFinite (G.Component s)
  let := Fintype.ofFinite (G.Face s)
  let c := G.compOf s (Classical.arbitrary X)
  let D : ((G.Component s → ℚ) × (R → ℚ)) →ₗ[ℚ] ((G.Face s → ℚ) × ℚ) :=
    { toFun := fun p => (fun f => p.1 (G.owner s f) - p.2 (a f), p.1 c)
      map_add' := by intros; ext <;> simp; abel
      map_smul' := by intros; ext <;> simp [mul_sub] }
  have inj : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro p hp
    have z := LinearMap.mem_ker.mp hp
    have zero : p.1 c = 0 := congrArg Prod.snd z
    let t : Quot (G.seam s a) → ℚ := Quot.lift (Sum.elim p.1 p.2) (by
      rintro _ _ ⟨f,rfl,rfl⟩
      exact sub_eq_zero.mp (congrFun (congrArg Prod.fst z) f))
    have all (x) : Sum.elim p.1 p.2 x = 0 :=
      (congrArg t (j.allEq (Quot.mk _ x) (Quot.mk _ (.inl c)))).trans zero
    exact Prod.ext (funext fun x => all (.inl x)) (funext fun y => all (.inr y))
  have b := (LinearMap.range D).finrank_le
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod,Module.finrank_prod,
    Module.finrank_pi,Module.finrank_pi,Module.finrank_pi,Module.finrank_self] at b
  simpa only [Nat.card_eq_fintype_card] using b

omit [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] in
theorem owner_onto : Function.Surjective (G.owner s) := by
  intro c
  induction c using Quot.ind with
  | _ v => exact ⟨G.corner s v 0,rfl⟩

/-- Join one selected circle from each component to a common region.
Cap the others separately. Put any extra handles on the common region. -/
theorem minimum [Nonempty X] (g : ℕ) : G.Completion s g ↔ G.ribbonGenus s ≤ g := by
  classical
  have eq := G.twice s
  constructor
  · rintro ⟨P,fi,a,h,_,j,e⟩
    have b := G.seam_bound s a j
    omega
  intro ge
  let := Fintype.ofFinite (G.Face s)
  let := Fintype.ofFinite (G.Component s)
  choose t ht using G.owner_onto s
  have inj : Function.Injective t := Function.LeftInverse.injective ht
  let P := Option {f : G.Face s // f ∉ Set.range t}
  let a (f : G.Face s) : P := if h : f ∈ Set.range t then none else some ⟨f,h⟩
  have sel (c) : a (t c) = none := dite_eq_left (Set.mem_range_self c)
  have other (f : {f : G.Face s // f ∉ Set.range t}) : a f.val = some f :=
    dite_eq_right f.property
  refine ⟨P,inferInstance,a,fun p => if none = p then g - G.ribbonGenus s else 0,?_,?_,?_⟩
  · rintro (_|f)
    · exact ⟨_,sel (G.compOf s (Classical.arbitrary X))⟩
    · exact ⟨_,other f⟩
  · let q : G.Component s ⊕ P → Quot (G.seam s a) := Quot.mk _
    have join (f) : q (.inl (G.owner s f)) = q (.inr (a f)) :=
      Quot.sound (show G.seam s a _ _ from ⟨f,rfl,rfl⟩)
    have left (c) : q (.inl c) = q (.inr none) := by
      simpa only [ht,sel] using join (t c)
    have all (x : Quot (G.seam s a)) : x = q (.inr none) := by
      induction x using Quot.ind with
      | _ x =>
        rcases x with c|(_|f)
        · exact left c
        · rfl
        · have w := join f.val
          rw [other] at w
          exact w.symm.trans (left _)
    exact ⟨fun x y => (all x).trans (all y).symm⟩
  · have count : Fintype.card P =
        Fintype.card (G.Face s) - Fintype.card (G.Component s) + 1 := by
      unfold P
      rw [Fintype.card_option, Fintype.card_subtype_compl (fun f => f ∈ Set.range t),
        ← Fintype.card_congr (Equiv.ofInjective t inj)]
    have le := Fintype.card_le_of_injective _ inj
    rw [Fintype.sum_ite_eq,count,Nat.card_eq_fintype_card]
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at eq
    omega
end
end Genus.Rotation

namespace Genus
def LocalTest (g k : ℕ) : Prop :=
  ∀ {ι X E : Type} [Fintype ι] [Fintype E] [Fintype X] [DecidableEq E] [DecidableEq X]
    [Nonempty X], ∀ (G : Rotation ι X E), Nonempty (Cover G.arcs) →
    (∀ s : Finset ι, s.card ≤ k → G.Completion s g) → G.Completion Finset.univ g

theorem sharp_test (g k : ℕ) : LocalTest g k ↔ 4*g+4 ≤ k := by
  rw [← optimal]
  constructor
  · intro H ι X E fi fe fx de dx G c above
    cases isEmpty_or_nonempty ι with
    | inl e => exact ⟨Finset.univ,by simp,above⟩
    | inr n =>
      obtain ⟨C⟩ := c
      obtain ⟨r⟩ := n
      let : Nonempty X := ⟨C.b r⟩
      by_contra! small
      exact (Nat.not_le_of_lt above) ((G.minimum _ _).mp
        (H G ⟨C⟩ (fun s hs => (G.minimum s g).mpr (small s hs))))
  · intro H ι X E fi fe fx de dx nx G c small
    apply (G.minimum _ _).mpr
    by_contra! above
    obtain ⟨s,hs,h⟩ := H G c above
    exact (Nat.not_le_of_lt h) ((G.minimum _ _).mp (small s hs))
end Genus
#print axioms Genus.sharp_test

namespace Genus.Rotation
variable {ι X E : Type} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
  (G : Rotation ι X E)

/-- Deleting members cannot increase genus, even when the remaining
subgraph disconnects or some of its vertices become isolated. -/
theorem monotone_genus : Monotone (fun s : Finset ι => G.ribbonGenus s) := by
  intro s t h
  change G.ribbonGenus s ≤ G.ribbonGenus t
  rw [← G.bridge,← G.bridge]
  apply Nat.div_le_div_right
  exact pullback_rank (G.skew.restrict (cycles G.arcs t))
    (Submodule.inclusion (cycles_mono G.arcs h))

theorem test_iff [Fintype ι] [Nonempty X] (C : Cover G.arcs) (g : ℕ) :
    G.Completion Finset.univ g ↔
    ∀ s : Finset ι, s.card ≤ 4*g+4 → G.Completion s g := by
  constructor
  · intro h s _
    exact (G.minimum _ _).mpr
      ((G.monotone_genus (Finset.subset_univ s)).trans ((G.minimum _ _).mp h))
  · exact (sharp_test g _).mpr le_rfl G ⟨C⟩
end Genus.Rotation
#print axioms Genus.Rotation.test_iff

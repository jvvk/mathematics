import SawBound.Cut
import SawBound.Strict
import SawBound.Positive

open scoped ENNReal
open Finset
noncomputable section
namespace SawBound

abbrev Gap := Fin 48 × Fin 48
-- false for a bottom free strand, true for top. Gaps are in traversal order.
abbrev Port := Bool × Gap
abbrev Side := Option Port
def jump (t : Bool) (i : Fin 48) : ℤ :=
  if t then -((i.val : ℤ)+1) else (i.val : ℤ)+1

def ordered (w : List Step) (k : ℕ) (p : Port) : Prop :=
  let rows := ((crossSet w k).sort (· ≤ ·)).map (fun j => (endPt (w.take j)).2)
  ∃ y : ℤ, rows = [y, y + jump p.1 p.2.1, y + jump p.1 p.2.1 + jump p.1 p.2.2]

def seam (w : List Step) (k : ℕ) : Prop := ∃ p, ordered w k p

def pad : Side → ℕ
  | none => 0
  | some _ => 1

-- Close an exposed triple by one auxiliary column. Exactly one vertex
-- belongs to the free strand, the others form the straight vertical arc.
def cap (w : List Step) (k col : ℕ) (p : Port) (g : Fin 48) : Prop :=
  ordered w k p ∧ ((path w).tail.filter fun v => v.1 == (col : ℤ)).length = g.val + 3

def Valid (l r : Side) (d : ℕ) (w : List Step) : Prop :=
  IsBridge w ∧ endX w = ((pad l + d + pad r : ℕ) : ℤ) ∧
  (∀ p, l = some p → cap w 1 1 p p.2.2) ∧
  (∀ p, r = some p → cap w (pad l + d) (pad l + d + 1) p p.2.1)

abbrev Block (l r : Side) (d : ℕ) := {w // Valid l r d w}
variable {l r : Side} {d : ℕ}
def cost (b : Block l r d) : ℕ :=
  b.val.length - (l.elim 0 fun p => p.2.2.val + 3) - (r.elim 0 fun p => p.2.1.val + 3)
def single (b : Block l r d) (i : ℕ) : Prop := crossings b.val (pad l + i : ℕ) = 1
def triple (b : Block l r d) (i : ℕ) : Prop := seam b.val (pad l + i)
def clean (b : Block l r d) : Prop := ∀ i, 1 ≤ i → i < d → ¬ single b i
def avoid (s n : ℕ) (b : Block l r d) : Prop :=
  ∀ i, s ≤ i → i < n → ¬ triple b i

def weigh (x : E) (P : Block l r d → Prop) : E := ∑' b : {b // P b}, x ^ cost b.val
def raw (x : E) (l r : Side) (d : ℕ) := weigh x (fun _ : Block l r d => True)
def free (x : E) (l r : Side) (d : ℕ) := weigh x (@clean l r d)
def first (x : E) (s : ℕ) (l r : Side) (d : ℕ) :=
  weigh x (fun b : Block l r d => clean b ∧ avoid s d b)

def B (x : E) := raw x none none
def C (x : E) (d : ℕ) (p : Port) := raw x none (some p) d
def A (x : E) (d : ℕ) (p q : Port) := raw x (some p) (some q) d
def I (x : E) := free x none none
def F (x : E) (d : ℕ) (p : Port) := free x none (some p) d
def suffixMass (x : E) (d : ℕ) (p : Port) := free x (some p) none d
def T (x : E) (d : ℕ) (p q : Port) := free x (some p) (some q) d
def K (x : E) (d : ℕ) (p q : Port) := first x 1 (some p) (some q) d
def V (x : E) (d : ℕ) (p : Port) := first x 7 none (some p) d

theorem clean_iff (b : Block none none d) : clean b ↔ IsIrredBridge b.val := by
  refine Iff.trans (b := ¬¬ IsIrredBridge b.val) ?_ not_not
  rw [ reducible_iff_interiorSingleCut b.property.1, hasInteriorSingleCut_iff]
  have hw : endX b.val = d := by simpa [pad] using b.property.2.1
  simp only [clean, single, pad, zero_add, HasInteriorSingleCut, hw, not_exists, not_and]
  constructor
  · intro h y h1 h2
    specialize h y.toNat (by omega) (by omega)
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ y)] at h
  · intro h i h1 h2
    exact h i (by omega) (by omega)

theorem all_widths (x : E) : (∑' d, I x d) = mass x := by
  let e : (Σ d, {b : Block none none d // clean b}) ≃ Irred :=
    { toFun := fun a => ⟨a.2.val.val, (clean_iff _).mp a.2.property⟩
      invFun := fun w =>
        let b : Block none none (endX w.val).toNat :=
          ⟨w.val, w.property.1, by
            have := endX_pos w.property.1
            simp [pad, Int.toNat_of_nonneg this.le], by simp, by simp⟩
        ⟨_, b, (clean_iff b).mpr w.property⟩
      left_inv := by
        rintro ⟨n,⟨b,hb⟩⟩
        have hn : (endX b.val).toNat = n := by simp [b.property.2.1,pad]
        rcases b with ⟨w,h⟩
        change (endX w).toNat = n at hn
        subst n
        rfl
      right_inv := by intro w; rfl }
  unfold I free weigh mass
  rw [← tsum_sigma]
  exact e.tsum_eq (fun w => x ^ w.val.length)

-- A symmetry-reduced vector has the same two entries in traversal coordinates.
def liftGap (u : Vec Gap) : Vec Port := fun p => u p.2
def paired (u : Vec Gap) : Vec Port := fun p => u p.2.swap
theorem pairing (u v : Vec Gap) :
    dot (liftGap u) (paired v) = 2 * ∑ g, u g * v g.swap := by
  simp [dot, liftGap, paired, Fintype.sum_prod_type, two_mul]
end SawBound

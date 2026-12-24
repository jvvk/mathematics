import SawBound.Tests
import SawBound.Certificate
import SawBound.Recovery
open scoped ENNReal
open Finset
noncomputable section
namespace SawBound

-- Unrestricted transfer claims. The width tables give both endpoints.
def BCounts : Prop := ∀ d ∈ Ico 1 18, unit (Blo d) ≤ B X d ∧ B X d ≤ unit (Bhi d)
def StartCounts : Prop := ∀ i ∈ Ico 7 18,
  unit (startLo i) ≤ dot (vVal X i) (rVal X i) ∧
  dot (vVal X i) (rVal X i) ≤ unit (startHi i)

def trial (u : Gap → ℕ) := liftGap (fun a => unit (u a))
def DistanceCounts (u : Gap → ℕ) : Prop := ∀ i ∈ Ico 1 11,
  unit (gainLo i) ≤ dot (act (kVal X i) (trial u)) (rVal X i) ∧
  dot (act (kVal X i) (trial u)) (rVal X i) ≤ unit (gainHi i)

def ComponentCounts (u v y : Gap → ℕ) : Prop :=
  (∀ a, 0 < u a ∧ 0 < v a ∧ factor * u a + 39981395150000 ≤ S * v a + factor * y a) ∧
  (∀ p : Port, unit (v p.2) ≤ ∑ i ∈ Ico 7 18, vVal X i p) ∧
  (∀ p : Port, unit (y p.2) ≤ act (fun a b => ∑ i ∈ Ico 1 11, kVal X i a b) (trial u) p)


open Pack
-- Raw outputs of triple.cpp are in units of 2^-57. State the
-- endpoints for twice the weight so that unit still means 2^-56.
def BridgeEntry (i : ℕ) : Prop :=
  unit (rawB i).lo ≤ 2 * B X i ∧ 2 * B X i ≤ unit (rawB i).hi

def HalfEntry (i : ℕ) (g : Gap) : Prop :=
  unit (entry (rawC i).lo g) ≤ 2 * C X i (false,g) ∧
  2 * C X i (false,g) ≤ unit (entry (rawC i).hi g)

-- The two kernel runs take different *explicit* endpoint inputs.
-- j = 0 is U, 1..10 are K_j U, 11..21 are V_{j-4}.
def ImageEntry (j d : ℕ) (g : Gap) : Prop :=
  unit (entry (imageA j d).lo g) ≤ act (A X d) (trial (entry (vec j).lo)) (false,g) ∧
  act (A X d) (trial (entry (vec j).hi)) (false,g) ≤ unit (entry (imageA j d).hi g)

structure ComputedFacts : Prop where
  bridge : ∀ i ∈ Ico 1 18, BridgeEntry i
  half : ∀ i ∈ Ico 1 18, ∀ g : Gap, HalfEntry i g
  image : ∀ j ∈ range 22, ∀ d ∈ Ico 1 (stop j+1), ∀ g : Gap, ImageEntry j d g
end SawBound

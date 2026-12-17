import ExchangeCuts
import Pack
import Unpack
import WordCount
import Formula

/-! # Stanley's Bijective Proof Problem 235

An explicit equivalence for every pair of natural numbers m,n, with the
Kreweras–Niederhausen enumeration as its cardinality consequence.
Binary paths have m east steps (zero) and n north steps (one).
-/
namespace KN

def pairEquiv (L x y : ℕ) : Pairs L x y ≃ (W L x × W (2*L) y) where
  toFun w := (⟨w.val.1, w.property.1⟩, ⟨w.val.2, w.property.2⟩)
  invFun p := ⟨(p.1.val, p.2.val), p.1.property, p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def tripleEquiv (m n : ℕ) : Opposite m n ≃ X m n where
  toFun w := ⟨unpack (m+n) w.val, opp_paths w.property⟩
  invFun t := ⟨pack (m+n) t.val, paths_opp t.property⟩
  left_inv w := Subtype.ext (pack_unpack w.property)
  right_inv t := Subtype.ext (unpack_pack t.property)

/-- Decide the extra-copy branch by checking the halfway height of the
rotated word, with one scan of L steps. -/
def surplusDec (m n : ℕ) (z : Star m n) : Decidable (surplus m n z) := by
  unfold surplus extra
  exact decidable_of_iff
    (len m n ≤ z.val.2.val ∧
      (scan (len m n) (turn (len m n) z.val.2.val z.val.1.val) 0 (len m n)).height = 1)
    (by rw [scan_height])

/-- The bit exchange, followed by the ordinary or marked-triple branch. -/
def bijection (m n : ℕ) :
    (W (len m n) n × W (2*len m n) (2*n+1)) ≃
      (W (len m n) (n+1) × W (2*len m n) (2*n)) ⊕ (Fin (len m n) × X m n) :=
  letI : DecidablePred (surplus m n) := surplusDec m n
  (pairEquiv _ _ _).symm.trans <|
    (swap m n).trans <|
    (Equiv.sumCompl (surplus m n)).symm.trans <|
    (Equiv.sumComm _ _).trans <|
    Equiv.sumCongr ((ordinary m n).trans (pairEquiv _ _ _))
      ((bonus m n).trans (Equiv.prodCongr (Equiv.refl _) (tripleEquiv m n)))

theorem identity (m n : ℕ) :
    (len m n).choose n * (2*len m n).choose (2*n+1) =
      (len m n).choose (n+1) * (2*len m n).choose (2*n) + len m n * Nat.card (X m n) := by
  have h := Nat.card_congr (bijection m n)
  rw [Nat.card_sum] at h
  simpa only [Nat.card_prod, Nat.card_fin, word_card] using h

theorem kreweras_niederhausen (m n : ℕ) :
    Nat.card (X m n) = (m+n+1).factorial * (2*m+2*n+1).factorial /
      ((m+1).factorial * (2*m+1).factorial * (n+1).factorial * (2*n+1).factorial) :=
  product_formula m n _ (identity m n)

#print axioms bijection
#print axioms identity
#print axioms kreweras_niederhausen
end KN

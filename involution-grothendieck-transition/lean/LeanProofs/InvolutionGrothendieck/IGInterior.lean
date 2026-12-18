import Mathlib
import LeanProofs.InvolutionGrothendieck.IGFreeTop
import LeanProofs.InvolutionGrothendieck.IGCover

open IGF

namespace IG

/-- Interior-branch shape: every position left of `j` maps beyond `k`,
and every position in `(k,n]` maps below `j`. -/
def Interior (n j k : ℕ) (y : Inv) : Prop :=
  (∀ i, 1 ≤ i → i < j → k < ev y i) ∧ (∀ l, k < l → l ≤ n → ev y l < j)

/-- Support of a minus generator `τ_{ij}` (fact T0). -/
def SuppMinus (y : Inv) (i j : ℕ) : Finset ℕ := {i, j, ev y i, ev y j}

/-- Support of a plus generator `τ_{kl}` (fact T0). -/
def SuppPlus (y : Inv) (k l : ℕ) : Finset ℕ := {k, l, ev y k, ev y l}

/-- Minus generators with `i < j` have support disjoint from the open interval `(j,k)`. -/
theorem minus_support_disjoint {n N : ℕ} {y : Inv} {j k : ℕ}
    (hA : Admissible n N y j k) (hI : Interior n j k y)
    {i : ℕ} (h1 : 1 ≤ i) (hij : i < j) {x : ℕ} (hx1 : j < x) (hx2 : x < k) :
    x ∉ SuppMinus y i j := by
  have hev := hA.2.2.2.2.2.2
  have hi := hI.1 i h1 hij
  simp only [SuppMinus, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Plus generators with `k < l ≤ N` have support disjoint from `(j,k)`.
Indices beyond `n` are fixed, so `ev y l = l > k`. -/
theorem plus_support_disjoint {n N : ℕ} {y : Inv} {j k : ℕ}
    (hA : Admissible n N y j k) (hI : Interior n j k y)
    {l : ℕ} (hkl : k < l) (hlN : l ≤ N) {x : ℕ} (hx1 : j < x) (hx2 : x < k) :
    x ∉ SuppPlus y k l := by
  have hmk := Adm_mark_inv hA
  have hl : ev y l < j ∨ ev y l = l := by
    by_cases hln : l ≤ n
    · exact Or.inl (hI.2 l hkl hln)
    · exact Or.inr (hA.2.2.1 l (by omega) hlN)
  simp only [SuppPlus, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Descent at `d` is preserved by any generator `g` agreeing with `y` off the support
(T0 supplied as the hypothesis `hag`), when `d, d+1` avoid the support. -/
theorem descent_preserved {y g : Inv} {S : Finset ℕ} {d : ℕ}
    (hag : ∀ x, x ∉ S → ev g x = ev y x)
    (hd : d ∉ S) (hd1 : d + 1 ∉ S) (hdesc : ev y (d + 1) < ev y d) :
    ev g (d + 1) < ev g d := by
  rw [hag d hd, hag (d + 1) hd1]; exact hdesc

/-- Combined interior claim for minus generators: descent at any `d` with `j<d`, `d+1<k`. -/
theorem minus_descends {n N : ℕ} {y g : Inv} {j k : ℕ}
    (hA : Admissible n N y j k) (hI : Interior n j k y)
    {i : ℕ} (h1 : 1 ≤ i) (hij : i < j)
    (hag : ∀ x, x ∉ SuppMinus y i j → ev g x = ev y x)
    {d : ℕ} (hd1 : j < d) (hd2 : d + 1 < k) (hdesc : ev y (d + 1) < ev y d) :
    ev g (d + 1) < ev g d :=
  descent_preserved hag (minus_support_disjoint hA hI h1 hij hd1 (by omega))
    (minus_support_disjoint hA hI h1 hij (by omega) hd2) hdesc

/-- Combined interior claim for plus generators. -/
theorem plus_descends {n N : ℕ} {y g : Inv} {j k : ℕ}
    (hA : Admissible n N y j k) (hI : Interior n j k y)
    {l : ℕ} (hkl : k < l) (hlN : l ≤ N)
    (hag : ∀ x, x ∉ SuppPlus y k l → ev g x = ev y x)
    {d : ℕ} (hd1 : j < d) (hd2 : d + 1 < k) (hdesc : ev y (d + 1) < ev y d) :
    ev g (d + 1) < ev g d :=
  descent_preserved hag (plus_support_disjoint hA hI hkl hlN hd1 (by omega))
    (plus_support_disjoint hA hI hkl hlN (by omega) hd2) hdesc

#print axioms minus_support_disjoint
#print axioms plus_support_disjoint
#print axioms minus_descends
#print axioms plus_descends

end IG

import Stanley235
open KN Finset

/-! Executable regression checks. Each result gives input count, ordinary
outputs, marked triples, and whether every forward/inverse round trip
recovered the original pair. These checks are independent of the proof. -/
namespace CheckKN

def words (s k : ℕ) : List (W s k) :=
  (List.range s).sublists.filterMap fun a =>
    if h : a.toFinset ⊆ range s ∧ a.toFinset.card = k then some ((wordEquiv s k).symm ⟨a.toFinset, mem_powersetCard.mpr h⟩)
    else none

def bits (n : ℕ) (a : Row) := (List.range n).map a

def test (m n : ℕ) : ℕ × ℕ × ℕ × Bool :=
  let L := len m n
  let inputs := (words L n).product (words (2*L) (2*n+1))
  let f := bijection m n
  let xs := inputs.map f
  let ordinary := xs.filter Sum.isLeft
  let triples := xs.filterMap fun y => match y with
    | .inl _ => none
    | .inr (j,t) => some (j.val, bits (m+n) t.val.1, bits (m+n) t.val.2.1, bits (m+n) t.val.2.2)
  let ok := inputs.all fun p =>
    let q := f.symm (f p)
    bits L p.1.val == bits L q.1.val && bits (2*L) p.2.val == bits (2*L) q.2.val
  (inputs.length, ordinary.length, triples.length, ok)

/-- info: (2, 1, 1, true) -/
#guard_msgs in
#eval test 0 0
/-- info: (18, 15, 3, true) -/
#guard_msgs in
#eval test 0 2
/-- info: (6, 3, 3, true) -/
#guard_msgs in
#eval test 2 0
/-- info: (60, 45, 15, true) -/
#guard_msgs in
#eval test 1 1
/-- info: (336, 280, 56, true) -/
#guard_msgs in
#eval test 1 2
/-- info: (224, 168, 56, true) -/
#guard_msgs in
#eval test 2 1
/-- info: (2520, 2100, 420, true) -/
#guard_msgs in
#eval test 2 2
end CheckKN

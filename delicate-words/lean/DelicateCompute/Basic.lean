/-
# Computation for the square-free case

Tables of two automata that track short squares in words over three letters, and the checks that make
them trustworthy. `build` is not verified and need not be: everything proved later uses only the
checks. This library does not import Mathlib, so that it can be compiled to native code.
-/

namespace DelicateCompute

abbrev Letter := Fin 3

/-- `f v` for all `v < n`. -/
@[specialize] def allB (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allB f n

/-- The table of `f` on `[0, n)`. -/
@[inline] def tab (n : Nat) (f : Nat → Nat) : Array Nat := Array.ofFn fun i : Fin n => f i.1

/-- An automaton over bits. Node `0` is the empty string. -/
structure Aut where
  n : Nat
  par : Array Nat
  lab : Array Bool
  fail : Array Nat
  g0 : Array Nat
  g1 : Array Nat
  own0 : Array Bool
  own1 : Array Bool
  r0 : Array Bool
  r1 : Array Bool
  /-- `0` for live nodes, else the round in which the node is deleted. -/
  rank : Array Nat
  /-- Deleted for want of a successor (`true`) or of a predecessor. -/
  kind : Array Bool
  deriving Inhabited

namespace Aut
variable (A : Aut)

@[inline] def go (v : Nat) (e : Bool) : Nat := if e then A.g1.getD v 0 else A.g0.getD v 0
@[inline] def own (v : Nat) (e : Bool) : Bool := if e then A.own1.getD v false else A.own0.getD v false
@[inline] def rej (v : Nat) (e : Bool) : Bool := if e then A.r1.getD v true else A.r0.getD v true
@[inline] def pa (v : Nat) : Nat := A.par.getD v 0
@[inline] def la (v : Nat) : Bool := A.lab.getD v false
@[inline] def fa (v : Nat) : Nat := A.fail.getD v 0
@[inline] def rk (v : Nat) : Nat := A.rank.getD v 1

/-- `go v e` is a child of `v` in the tree. -/
@[inline] def isChild (v : Nat) (e : Bool) : Bool :=
  let m := A.go v e
  m != 0 && A.pa m == v && A.la m == e

/-- The string of a node, last letter first. -/
def rstr : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, v => if v = 0 then [] else A.la v :: rstr k (A.pa v)

/-- Conditions on one node other than the root. -/
def nodeOk (v : Nat) : Bool :=
  v == 0 || (decide (A.pa v < v) && decide (A.fa v < v) && A.go (A.pa v) (A.la v) == v &&
    A.fa v == (if A.pa v = 0 then 0 else A.go (A.fa (A.pa v)) (A.la v)))

/-- Conditions on one transition. -/
def edgeOk (v : Nat) (e : Bool) : Bool :=
  decide (A.go v e < A.n) &&
  (A.isChild v e || A.go v e == (if v = 0 then 0 else A.go (A.fa v) e)) &&
  A.rej v e == (A.own v e || (v != 0 && A.rej (A.fa v) e))

end Aut

/-- The next letter after `a, b`: `a` again, or the third letter. -/
@[inline] def nxt (a b : Letter) (e : Bool) : Letter := if e then -(a + b) else a

/-- The word that starts with `a, b` and continues by the given bits. -/
def dec (a b : Letter) : List Bool → List Letter
  | [] => [a, b]
  | e :: l => a :: dec b (nxt a b e) l

/-- Bits of a word: whether each letter differs from the one two places before. -/
def bits : List Letter → List Bool
  | a :: b :: c :: l => (a != c) :: bits (b :: c :: l)
  | _ => []

/-- The bits spell a square of period between 2 and `d`. -/
def isPat (d : Nat) (β : List Bool) : Bool :=
  let w := dec 0 1 β
  let p := w.length / 2
  decide (2 ≤ p) && decide (p ≤ d) && w.take p == w.drop p

/-- Every node marked as the end of a pattern really is one. -/
def Aut.ownOk (A : Aut) (d : Nat) (v : Nat) (e : Bool) : Bool :=
  !A.own v e || isPat d ((e :: A.rstr (2 * d) v).reverse)

/-- First `p` letters exist in both lists and agree. -/
def pre : Nat → List Letter → List Letter → Bool
  | 0, _, _ => true
  | p + 1, a :: l, b :: r => a == b && pre p l r
  | _ + 1, _, _ => false

/-- `r` is `w` without its first `p` letters; looks for a square at the front of `w` with period in
`[p, p + k)`. -/
def front : Nat → Nat → List Letter → List Letter → Bool
  | 0, _, _, _ => false
  | k + 1, p, w, r => pre p w r || (match r with | [] => false | _ :: r' => front k (p + 1) w r')

/-- The word, last letter first, ends in a square of period at most `k`. -/
@[inline] def endsSq (k : Nat) (w : List Letter) : Bool := front k 1 w w.tail

/-- Appending the letters of `u` to the reversed word `w` never completes a square of period
at most `k`. -/
def appendOk (k : Nat) : List Letter → List Letter → Bool
  | _, [] => true
  | w, c :: u => !endsSq k (c :: w) && appendOk k (c :: w) u

/-- `u ++ u` has no square of period less than that of `u`; `rw` is `u` reversed and `p` its length. -/
def minB (p : Nat) (rw : List Letter) : Bool := appendOk (p - 1) rw rw.reverse

/-- Follow the tree along `β` and end at a marked place. -/
def Aut.walkOwn (A : Aut) : Nat → List Bool → Bool
  | _, [] => false
  | v, [e] => A.own v e
  | v, e :: β => A.isChild v e && A.walkOwn (A.go v e) β

/-- Every minimal square of period `p`, given by its reversed root, is in the tree. -/
def Aut.rootOk (A : Aut) (p : Nat) (rw : List Letter) : Bool :=
  let u := rw.reverse
  A.walkOwn 0 (bits (u ++ u)) || !minB p rw

/-- Checks `chk` at all square-free words that extend `rw` by at most `k` letters. -/
@[specialize] def dfs (chk : Nat → List Letter → Bool) : Nat → Nat → List Letter → Bool
  | 0, p, rw => chk p rw
  | k + 1, p, rw => chk p rw && ([0, 1, 2] : List Letter).all fun c =>
      endsSq (p + 1) (c :: rw) || dfs chk k (p + 1) (c :: rw)

/-- Sum of `f` over the same words. -/
@[specialize] def dfsSum (f : Nat → List Letter → Nat) : Nat → Nat → List Letter → Nat
  | 0, p, rw => f p rw
  | k + 1, p, rw => f p rw + ((if endsSq (p + 1) (0 :: rw) then 0 else dfsSum f k (p + 1) (0 :: rw)) +
      ((if endsSq (p + 1) (1 :: rw) then 0 else dfsSum f k (p + 1) (1 :: rw)) +
       (if endsSq (p + 1) (2 :: rw) then 0 else dfsSum f k (p + 1) (2 :: rw))))

/-- The automaton tracks all squares of period from 2 to `d`. -/
def Aut.ok (A : Aut) (d : Nat) : Bool :=
  decide (0 < A.n) &&
  allB (fun v => A.nodeOk v && A.edgeOk v false && A.edgeOk v true &&
    A.ownOk d v false && A.ownOk d v true) A.n &&
  dfs A.rootOk (d - 2) 2 [1, 0]

/-- Deleted nodes cannot lie on long walks. -/
def Aut.rankOk (A : Aut) (v : Nat) : Bool :=
  let r := A.rk v
  decide (r ≤ 98) &&
  (r == 0 || !(A.kind.getD v false) ||
    ((A.rej v false || (A.rk (A.go v false) != 0 && decide (A.rk (A.go v false) < r))) &&
     (A.rej v true || (A.rk (A.go v true) != 0 && decide (A.rk (A.go v true) < r))))) &&
  (let chk := fun e => A.rej v e || A.rk (A.go v e) == 0 || A.kind.getD (A.go v e) false ||
      (r != 0 && decide (r < A.rk (A.go v e)))
   chk false && chk true)

/-! ### Building the tables (not verified) -/

structure Trie where
  c0 : Array Nat := #[0]
  c1 : Array Nat := #[0]
  o0 : Array Bool := #[false]
  o1 : Array Bool := #[false]

def Trie.insert (T : Trie) : Nat → List Bool → Trie
  | _, [] => T
  | v, [e] => if e then { T with o1 := T.o1.setIfInBounds v true }
      else { T with o0 := T.o0.setIfInBounds v true }
  | v, e :: β =>
    let c := if e then T.c1.getD v 0 else T.c0.getD v 0
    if c != 0 then T.insert c β else
      let m := T.c0.size
      let ⟨c0, c1, o0, o1⟩ := T
      let T : Trie := if e then ⟨c0.push 0, (c1.push 0).setIfInBounds v m, o0.push false, o1.push false⟩
        else ⟨(c0.push 0).setIfInBounds v m, c1.push 0, o0.push false, o1.push false⟩
      T.insert m β

def collect : Nat → Nat → List Letter → Trie → Trie
  | k, p, rw, T =>
    let T := if minB p rw then let u := rw.reverse; T.insert 0 (bits (u ++ u)) else T
    match k with
    | 0 => T
    | k + 1 => ([0, 1, 2] : List Letter).foldl (init := T) fun T c =>
        if endsSq (p + 1) (c :: rw) then T else collect k (p + 1) (c :: rw) T

/-- Breadth-first numbering, failure links, transitions, and the deletion rounds. -/
def Trie.toAut (T : Trie) : Aut := Id.run do
  let n := T.c0.size
  let mut ord : Array Nat := Array.mkEmpty n
  let mut par : Array Nat := Array.mkEmpty n
  let mut lab : Array Bool := Array.mkEmpty n
  ord := ord.push 0; par := par.push 0; lab := lab.push false
  let mut fail : Array Nat := Array.replicate n 0
  let mut g0 : Array Nat := Array.mkEmpty n
  let mut g1 : Array Nat := Array.mkEmpty n
  let mut own0 : Array Bool := Array.mkEmpty n
  let mut own1 : Array Bool := Array.mkEmpty n
  let mut r0 : Array Bool := Array.mkEmpty n
  let mut r1 : Array Bool := Array.mkEmpty n
  for v in [0:n] do
    let o := ord.getD v 0
    let f := fail.getD v 0
    let a := T.o0.getD o false
    let b := T.o1.getD o false
    own0 := own0.push a; own1 := own1.push b
    r0 := r0.push (a || (v != 0 && r0.getD f false)); r1 := r1.push (b || (v != 0 && r1.getD f false))
    let c := T.c0.getD o 0
    let t := if v == 0 then 0 else g0.getD f 0
    if c != 0 then
      let m := ord.size
      ord := ord.push c; par := par.push v; lab := lab.push false
      fail := fail.setIfInBounds m t
      g0 := g0.push m
    else g0 := g0.push t
    let c := T.c1.getD o 0
    let t := if v == 0 then 0 else g1.getD f 0
    if c != 0 then
      let m := ord.size
      ord := ord.push c; par := par.push v; lab := lab.push true
      fail := fail.setIfInBounds m t
      g1 := g1.push m
    else g1 := g1.push t
  -- deletion rounds
  let mut rank : Array Nat := Array.replicate n 0
  let mut kind : Array Bool := Array.replicate n false
  let mut going := true
  let mut round := 1
  while going do
    going := false
    let mut inn : Array Bool := Array.replicate n false
    let mut out : Array Bool := Array.replicate n false
    for v in [0:n] do
      if rank.getD v 1 == 0 then
        if !r0.getD v true && rank.getD (g0.getD v 0) 1 == 0 then
          out := out.setIfInBounds v true; inn := inn.setIfInBounds (g0.getD v 0) true
        if !r1.getD v true && rank.getD (g1.getD v 0) 1 == 0 then
          out := out.setIfInBounds v true; inn := inn.setIfInBounds (g1.getD v 0) true
    for v in [0:n] do
      if rank.getD v 1 == 0 then
        if !out.getD v false then
          rank := rank.setIfInBounds v round; kind := kind.setIfInBounds v true; going := true
        else if !inn.getD v false then
          rank := rank.setIfInBounds v round; going := true
    round := round + 1
  return { n, par, lab, fail, g0, g1, own0, own1, r0, r1, rank, kind }

/-- The automaton for squares of period from 2 to `d`. -/
def build (d : Nat) : Aut := (collect (d - 2) 2 [1, 0] {}).toAut

end DelicateCompute

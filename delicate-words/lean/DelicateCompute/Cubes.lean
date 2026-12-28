import DelicateCompute.Numbers

/-
# The cube-free case

Two automata that track cubes in binary words, of period up to 13 and up to 23, and the numerical checks.
The bits are now the letters themselves. As before the tables are used only through the checks.
-/

namespace DelicateCompute

/-! ### Minimal cubes -/

/-- First `p` letters exist in both lists and agree. -/
def preB : Nat → List Bool → List Bool → Bool
  | 0, _, _ => true
  | p + 1, a :: l, b :: r => a == b && preB p l r
  | _ + 1, _, _ => false

/-- `r` is `w` without its first `p` letters; looks for a cube at the front of `w` with period in
`[p, p + k)`. -/
def frontC : Nat → Nat → List Bool → List Bool → Bool
  | 0, _, _, _ => false
  | k + 1, p, w, r => preB (2 * p) w r || (match r with | [] => false | _ :: r' => frontC k (p + 1) w r')

/-- The word, last letter first, ends in a cube of period at most `k`. -/
@[inline] def endsCube (k : Nat) (w : List Bool) : Bool := frontC k 1 w w.tail

/-- Appending the letters of `u` to the reversed word `w` never completes a cube of period at most `k`. -/
def appendOkC (k : Nat) : List Bool → List Bool → Bool
  | _, [] => true
  | w, c :: u => !endsCube k (c :: w) && appendOkC k (c :: w) u

/-- `u ++ u ++ u` has no cube of smaller period; `rw` is `u` reversed and `p` its length. -/
def minC (p : Nat) (rw : List Bool) : Bool := appendOkC (p - 1) rw (rw.reverse ++ rw.reverse)

/-- Checks `chk` at all cube-free words that extend `rw` by at most `k` letters. -/
@[specialize] def dfsC (chk : Nat → List Bool → Bool) : Nat → Nat → List Bool → Bool
  | 0, p, rw => chk p rw
  | k + 1, p, rw => chk p rw && ([false, true] : List Bool).all fun c =>
      endsCube (p + 1) (c :: rw) || dfsC chk k (p + 1) (c :: rw)

/-- The bits are a cube of period from 1 to `d`. -/
def isCube (d : Nat) (β : List Bool) : Bool :=
  let p := β.length / 3
  decide (1 ≤ p) && decide (p ≤ d) && decide (β.length = 3 * p) && β.take (2 * p) == β.drop p

def Aut.ownOkC (A : Aut) (d : Nat) (v : Nat) (e : Bool) : Bool :=
  !A.own v e || isCube d ((e :: A.rstr (3 * d) v).reverse)

/-- Every minimal cube of period `p`, given by its reversed root, is in the tree. -/
def Aut.rootOkC (A : Aut) (p : Nat) (rw : List Bool) : Bool :=
  let u := rw.reverse
  p == 0 || A.walkOwn 0 (u ++ u ++ u) || !minC p rw

/-- The automaton tracks all cubes of period from 1 to `d`. -/
def Aut.okC (A : Aut) (d : Nat) : Bool :=
  decide (0 < A.n) &&
  allB (fun v => A.nodeOk v && A.edgeOk v false && A.edgeOk v true &&
    A.ownOkC d v false && A.ownOkC d v true) A.n &&
  dfsC A.rootOkC d 0 []

def collectC : Nat → Nat → List Bool → Trie → Trie
  | k, p, rw, T =>
    let T := if p != 0 && minC p rw then let u := rw.reverse; T.insert 0 (u ++ u ++ u) else T
    match k with
    | 0 => T
    | k + 1 => ([false, true] : List Bool).foldl (init := T) fun T c =>
        if endsCube (p + 1) (c :: rw) then T else collectC k (p + 1) (c :: rw) T

def buildC (d : Nat) : Aut := (collectC d 0 [] {}).toAut

/-! ### Counting walks -/

/-- Transitions as tables; `n` stands for a forbidden one. -/
def Aut.next (A : Aut) (e : Bool) : Array Nat :=
  tab A.n fun v => if A.rej v e then A.n else A.go v e

/-- Number of walks: one step. -/
def walkCount (n : Nat) (n0 n1 x : Array Nat) : Array Nat :=
  tab n fun v => x.getD (n0.getD v 0) 0 + x.getD (n1.getD v 0) 0

/-- Bounds for the number of walks of length `h` divided by `λ ^ h`, in units of `10⁻¹²`. -/
def upStep (n : Nat) (n0 n1 x : Array Nat) : Array Nat :=
  tab n fun v => ((x.getD (n0.getD v 0) 0 + x.getD (n1.getD v 0) 0) * 100000 + 145757) / 145758
def downStep (n : Nat) (n0 n1 x : Array Nat) : Array Nat :=
  tab n fun v => (x.getD (n0.getD v 0) 0 + x.getD (n1.getD v 0) 0) * 100000 / 145758

/-- A state that is empty or has weight at least `0.15`. -/
@[inline] def heavy (c : Array Nat) (v : Nat) : Bool := v == 0 || decide (3 * c.getD 0 0 ≤ 20 * c.getD v 0)

/-- Checks the bounds for `k` more lengths, starting from length `h`. -/
def growthOk (n : Nat) (n0 n1 c : Array Nat) : Nat → Nat → Array Nat → Array Nat → Bool
  | 0, _, _, _ => true
  | k + 1, h, u, l =>
    allB (fun v => !heavy c v ||
      (let b := c.getD v 0 * 1000000000000
       let x := u.getD v 0 * c.getD 0 0
       decide (x ≤ 20 * b) && (decide (h < 12) || decide (x ≤ 3 * b)) &&
        (decide (h < 100) || decide (28 * b ≤ 10 * (l.getD v 0 * c.getD 0 0))))) n &&
    growthOk n n0 n1 c k (h + 1) (upStep n n0 n1 u) (downStep n n0 n1 l)

/-- Walks of length 100 that end in `t`: from every state at least `0.99` of the expected number. -/
def columnOk (n : Nat) (n0 n1 c : Array Nat) (t : Nat) : Bool :=
  let x := iter (walkCount n n0 n1) 100 (tab n fun v => if v = t then 1 else 0)
  let a := 99 * x.getD 0 0
  let b := 100 * c.getD 0 0
  x.getD 0 0 == 0 || allB (fun v => decide (a * c.getD v 0 ≤ b * x.getD v 0)) n

def counts (A : Aut) : Array Nat :=
  iter (walkCount A.n (A.next false) (A.next true)) 100 (tab A.n fun _ => 1)

@[noinline] def cubeSmallOk (d : Nat) : Bool :=
  let A := buildC d
  let c := counts A
  A.okC d && decide (0 < c.getD 0 0) && decide (A.n ≤ 10000) &&
  growthOk A.n (A.next false) (A.next true) c 501 0 (tab A.n fun _ => 1000000000000)
    (tab A.n fun _ => 1000000000000)

@[noinline] def columnsOk (d a m : Nat) : Bool :=
  let A := buildC d
  let c := counts A
  let n0 := A.next false
  let n1 := A.next true
  allB (fun i => decide (A.n ≤ a + i) || columnOk A.n n0 n1 c (a + i)) m

/-! ### Good places -/

/-- State of the automaton for periods up to 23 that is a good context. -/
def goodTab (B : Aut) (P c c' : Array Nat) : Array Nat :=
  tab B.n fun v => let p := P.getD v 0
    if 3 * c.getD 0 0 ≤ 20 * c.getD p 0 ∧ 99 * c.getD p 0 ≤ 100 * c'.getD v 0 then 1 else 0

/-- Least number of good places along walks, one step longer. -/
def placeStep (n : Nat) (n0 n1 q x : Array Nat) : Array Nat :=
  tab n fun v =>
    let i := n0.getD v 0
    let j := n1.getD v 0
    min (q.getD j 0 + x.getD i 1000) (q.getD i 0 + x.getD j 1000)

@[noinline] def placesOk (d D : Nat) : Bool :=
  let A := buildC d
  let B := buildC D
  let P := proj B A
  let n0 := B.next false
  let n1 := B.next true
  let q := goodTab B P (counts A) (counts B)
  let x := iter (placeStep B.n n0 n1 q) 120 (tab B.n fun _ => 0)
  B.okC D && projOk B A P && allB (fun v => decide (45 ≤ x.getD v 0)) B.n

end DelicateCompute

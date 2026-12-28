import DelicateCompute.Basic

/-
# The numerical estimates, computed from the two automata

As in `DelicateCompute.Basic`, whatever is built here is used later only through the checks.
-/

namespace DelicateCompute

/-! ### Live nodes, renumbered -/

/-- The live nodes numbered from `0`, with their transitions inside the live part. The number `M`
stands for a missing transition. -/
structure Live where
  M : Nat
  /-- Node with a given number. -/
  lv : Array Nat
  /-- Number of a live node. -/
  ix : Array Nat
  n0 : Array Nat
  n1 : Array Nat
  deriving Inhabited

/-- Whether the transition is allowed and stays in the live part. -/
@[inline] def Aut.liveEdge (A : Aut) (v : Nat) (e : Bool) : Bool := !A.rej v e && A.rk (A.go v e) == 0

def Aut.numbering (A : Aut) : Array Nat × Array Nat := Id.run do
  let mut lv : Array Nat := #[]
  let mut ix : Array Nat := Array.mkEmpty A.n
  for v in [0:A.n] do
    ix := ix.push lv.size
    if A.rk v == 0 then lv := lv.push v
  return (lv, ix)

def Aut.view (A : Aut) : Live :=
  let p := A.numbering
  let M := p.1.size
  { M, lv := p.1, ix := p.2,
    n0 := tab M fun k => let v := p.1.getD k 0
      if A.liveEdge v false then p.2.getD (A.go v false) 0 else M
    n1 := tab M fun k => let v := p.1.getD k 0
      if A.liveEdge v true then p.2.getD (A.go v true) 0 else M }

/-- The numbering is consistent. -/
def Live.ok (L : Live) (A : Aut) : Bool :=
  allB (fun v => A.rk v != 0 || (decide (L.ix.getD v 0 < L.M) && L.lv.getD (L.ix.getD v 0) 0 == v)) A.n &&
  allB (fun k => decide (L.lv.getD k 0 < A.n) && A.rk (L.lv.getD k 0) == 0) L.M

/-- For each live node a live predecessor and the bit that leads from it. -/
def Aut.preds (A : Aut) : Array Nat × Array Bool := Id.run do
  let mut p : Array Nat := Array.replicate A.n 0
  let mut b : Array Bool := Array.replicate A.n false
  for v in [0:A.n] do
    if A.rk v == 0 then
      if A.liveEdge v false then
        p := p.setIfInBounds (A.go v false) v; b := b.setIfInBounds (A.go v false) false
      if A.liveEdge v true then
        p := p.setIfInBounds (A.go v true) v; b := b.setIfInBounds (A.go v true) true
  return (p, b)

/-- Strings of the tree have at most 45 bits and contain no pattern, and live nodes have live predecessors. -/
def Aut.predOk (A : Aut) (p : Array Nat × Array Bool) (v : Nat) : Bool :=
  decide ((A.rstr 46 v).length ≤ 45) &&
  (v == 0 || !A.rej (A.pa v) (A.la v)) &&
  (A.rk v != 0 || (let u := p.1.getD v 0; let e := p.2.getD v false
    decide (u < A.n) && A.rk u == 0 && !A.rej u e && A.go u e == v))

/-! ### Weights -/

@[specialize] def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

/-- Weights of the live nodes in units of `10⁻⁸`: numbers of walks of 130 steps, scaled. -/
def Live.weights (L : Live) : Array Nat :=
  let c := iter (fun x : Array Nat => tab L.M fun k => x.getD (L.n0.getD k 0) 0 + x.getD (L.n1.getD k 0) 0)
    130 (tab L.M fun _ => 1)
  let m := c.foldl max 1
  tab L.M fun k => c.getD k 0 * 100000000 / m

def Live.weightsOk (L : Live) (hs : Array Nat) : Bool :=
  allB (fun k => decide (11800000 ≤ hs.getD k 0) && decide (hs.getD k 0 ≤ 100000000) &&
    decide ((hs.getD (L.n0.getD k 0) 0 + hs.getD (L.n1.getD k 0) 0) * 1000000 ≤ 1301939 * hs.getD k 0) &&
    (L.n0.getD k 0 == L.M || decide (L.n0.getD k 0 < L.M)) &&
    (L.n1.getD k 0 == L.M || decide (L.n1.getD k 0 < L.M))) L.M &&
  hs.size == L.M

/-! ### Bridges -/

/-- Follow bits without completing a pattern. -/
def Aut.acc (A : Aut) : Nat → List Bool → Bool
  | _, [] => true
  | v, e :: β => !A.rej v e && A.acc (A.go v e) β

/-- State after a list of bits. -/
def Aut.run (A : Aut) (v : Nat) (β : List Bool) : Nat := β.foldl A.go v

/-- The six ordered pairs of letters are numbered `01, 10, 02, 20, 12, 21`; these are the effects of the two
bits on them. -/
def sw (e : Bool) (c : Nat) : Nat :=
  if e then #[4, 2, 5, 0, 3, 1].getD c 0 else #[1, 0, 3, 2, 5, 4].getD c 0

def bridge0 (A : Aut) (L : Live) (t : Nat) : Array (Array Nat) :=
  let r := A.rstr A.n (L.lv.getD t 0)
  Array.ofFn fun c : Fin 6 => tab L.M fun k => if c.1 = 0 && A.acc (L.lv.getD k 0) r then 1 else 0

def bridgeStep (L : Live) (G : Array (Array Nat)) : Array (Array Nat) :=
  Array.ofFn fun c : Fin 6 =>
    let X := G.getD (sw false c.1) #[]
    let Y := G.getD (sw true c.1) #[]
    tab L.M fun k => X.getD (L.n0.getD k 0) 0 + Y.getD (L.n1.getD k 0) 0

/-- `⌈0.221 H¹⁰⁰⌉` and `⌊0.225 H¹⁰⁰⌋`. -/
def loC : Nat := 221 * 1301939 ^ 100 / (1000 * 1000000 ^ 100) + 1
def hiC : Nat := 225 * 1301939 ^ 100 / (1000 * 1000000 ^ 100)

def bridgeOk (A : Aut) (L : Live) (hs : Array Nat) (lo hi t : Nat) : Bool :=
  let ht := hs.getD t 0
  let l := lo * ht / 100000000 + 1
  let u := hi * ht / 100000000
  let G := iter (bridgeStep L) 102 (bridge0 A L t)
  allB (fun c => let X := G.getD c #[]
    allB (fun k => let n := X.getD k 0 * 100000000; let w := hs.getD k 0
      decide (l * w ≤ n) && decide (n ≤ u * w)) L.M) 6

/-! In the checks below the largest periods `d = 24` and `D = 46` are arguments, so that the compiler
does not lift the tables out as constants and compute them more than once. -/

/-- The bridge estimate for right-hand states numbered from `a` to `a + m`. -/
@[noinline] def bridgesOk (d a m : Nat) : Bool :=
  let A := build d
  let L := A.view
  let hs := L.weights
  let lo := loC
  let hi := hiC
  allB (fun i => decide (L.M ≤ a + i) || bridgeOk A L hs lo hi (a + i)) m

/-! ### Minimal squares of periods 25 to 46 -/

/-- Weight of a node, `0` off the live part. -/
def nodeWt (A : Aut) (L : Live) (hs : Array Nat) (v : Nat) : Nat :=
  if A.rk v = 0 then hs.getD (L.ix.getD v 0) 0 else 0

/-- `(99 + 2p) H^(-2p)`, rounded up, in units of `10⁻²⁰`. -/
def sqCoef (p : Nat) : Nat := (99 + 2 * p) * 10 ^ 20 * 1000000 ^ (2 * p) / 1301939 ^ (2 * p) + 1

def sqTerm (A : Aut) (L : Live) (hs cf : Array Nat) (p : Nat) (rw : List Letter) : Nat :=
  if decide (p < 25) || !minB p rw then 0 else
    let u := rw.reverse
    let β := bits (u ++ u)
    nodeWt A L hs (A.run 0 β) * nodeWt A L hs (A.run 0 β.reverse) * cf.getD p 0

def sqLive (A : Aut) (p : Nat) (rw : List Letter) : Bool :=
  decide (p < 25) || !minB p rw ||
    (let u := rw.reverse
     let β := bits (u ++ u)
     A.rk (A.run 0 β) == 0 && A.rk (A.run 0 β.reverse) == 0)

@[noinline] def squaresLiveOk (d : Nat) : Bool :=
  let A := build d
  dfs (sqLive A) 44 2 [1, 0]

@[noinline] def squaresSumOk (d : Nat) : Bool :=
  let A := build d
  let L := A.view
  let hs := L.weights
  let cf := tab 47 sqCoef
  decide (6 * dfsSum (sqTerm A L hs cf) 44 2 [1, 0] * 10 < 4 * 10 ^ 36)

/-- The automaton for periods up to 24. -/
@[noinline] def smallOk (d : Nat) : Bool :=
  let A := build d
  let L := A.view
  let p := A.preds
  A.rk 0 != 0 && A.ok d && allB A.rankOk A.n && L.ok A && allB (A.predOk p) A.n && L.weightsOk L.weights &&
    decide (L.M ≤ 4000)

/-! ### Scores and walks in the automaton for periods up to 46 -/

/-- State of the small automaton that belongs to each state of the large one. -/
def proj (B A : Aut) : Array Nat := Id.run do
  let mut P : Array Nat := Array.mkEmpty B.n
  for v in [0:B.n] do
    P := P.push (if v == 0 then 0 else A.go (P.getD (B.pa v) 0) (B.la v))
  return P

def projOk (B A : Aut) (P : Array Nat) : Bool :=
  P.getD 0 0 == 0 && allB (fun v => P.getD (B.go v false) 0 == A.go (P.getD v 0) false &&
    P.getD (B.go v true) 0 == A.go (P.getD v 0) true) B.n

/-- Start of the iteration: the weights. -/
def val0 (K : Live) (L : Live) (hs P : Array Nat) : Array Nat :=
  tab K.M fun k => hs.getD (L.ix.getD (P.getD (K.lv.getD k 0) 0) 0) 0

def valStep (K : Live) (x : Array Nat) : Array Nat :=
  tab K.M fun k => (x.getD (K.n0.getD k 0) 0 + x.getD (K.n1.getD k 0) 0) * 1000000 / 1301939

/-- Scores in thousandths. -/
def scores (K : Live) (v0 v : Array Nat) : Array Nat :=
  tab K.M fun k => v.getD k 0 * 1000 / v0.getD k 0

/-- Least total excess of the scores over `420` along walks, one step longer. -/
def walkStep (K : Live) (g c : Array Nat) : Array Nat :=
  tab K.M fun k =>
    let i := K.n0.getD k 0
    let j := K.n1.getD k 0
    min ((g.getD j 0 - 420) + c.getD i 1000000000) ((g.getD i 0 - 420) + c.getD j 1000000000)

/-- The automaton for periods up to 46 is correct. -/
@[noinline] def largeOk (D : Nat) : Bool := (build D).ok D

@[noinline] def scoresOk (d D : Nat) : Bool :=
  let A := build d
  let L := A.view
  let hs := L.weights
  let B := build D
  let K := B.view
  let P := proj B A
  let v0 := val0 K L hs P
  let g := scores K v0 (iter (valStep K) 491 v0)
  let c := iter (walkStep K g) 300 (tab K.M fun _ => 0)
  B.rk 0 != 0 && allB B.rankOk B.n && K.ok B && projOk B A P &&
  allB (fun k => A.rk (P.getD (K.lv.getD k 0) 0) == 0) K.M &&
  allB (fun k => decide (35000 ≤ c.getD k 0)) K.M

end DelicateCompute

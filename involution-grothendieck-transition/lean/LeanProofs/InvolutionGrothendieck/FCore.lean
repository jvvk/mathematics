import Mathlib

namespace IGF

/-! Computable polynomials: sorted sparse lists, exponent vector (idx 0 = beta, i = x_i). -/
abbrev Mono := List ℕ
abbrev Poly := List (Mono × ℤ)

def cmpM : List ℕ → List ℕ → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compare a b with
    | .eq => cmpM as bs
    | o => o

def insertTerm (m : Mono) (c : ℤ) : Poly → Poly
  | [] => if c = 0 then [] else [(m, c)]
  | (m', c') :: r =>
    match cmpM m m' with
    | .lt => if c = 0 then (m', c') :: r else (m, c) :: (m', c') :: r
    | .eq => if c + c' = 0 then r else (m, c + c') :: r
    | .gt => (m', c') :: insertTerm m c r

def padd (p q : Poly) : Poly := p.foldr (fun t acc => insertTerm t.1 t.2 acc) q

def pscale (c : ℤ) (p : Poly) : Poly :=
  if c = 0 then [] else p.map (fun t => (t.1, c * t.2))

def mmul (a b : Mono) : Mono := List.zipWith (· + ·) a b

def pmul (p q : Poly) : Poly :=
  p.foldr (fun t acc => padd (q.map fun s => (mmul t.1 s.1, t.2 * s.2)) acc) []

def pconst (w : ℕ) (c : ℤ) : Poly :=
  if c = 0 then [] else [(List.replicate w 0, c)]

def pvar (w i : ℕ) : Poly := [((List.replicate w 0).set i 1, 1)]

def ppow (w e : ℕ) : Poly := (List.replicate e (pvar w 0)).foldr pmul (pconst w 1)

/-- a ⊕ b = a + b + β a b -/
def oplus (w : ℕ) (a b : Poly) : Poly :=
  padd (padd a b) (pmul (pmul (pvar w 0) a) b)

/-- x_{jk} -/
def xs (w j k : ℕ) : Poly :=
  if j = k then pvar w j else oplus w (pvar w j) (pvar w k)

/-- ∂_i on a single monomial, exact. -/
def ddMono (m : Mono) (i : ℕ) : Poly :=
  let a := m.getD i 0
  let b := m.getD (i + 1) 0
  let hi := max a b
  let lo := min a b
  let sgn : ℤ := if a < b then -1 else 1
  pscale sgn ((List.range (hi - lo)).foldr
    (fun t acc => insertTerm ((m.set i (hi - 1 - t)).set (i + 1) (lo + t)) 1 acc) [])

def pdd (p : Poly) (i : ℕ) : Poly :=
  p.foldr (fun t acc => padd (pscale t.2 (ddMono t.1 i)) acc) []

/-- isobaric divided difference 𝔇_i f = -β f + (1+β x_i) ∂_i f -/
def pD (w i : ℕ) (p : Poly) : Poly :=
  padd (pscale (-1) (pmul (pvar w 0) p))
       (pmul (padd (pconst w 1) (pmul (pvar w 0) (pvar w i))) (pdd p i))

/-! Involutions in 1-based one-line notation. -/
abbrev Inv := List ℕ

def ev (z : Inv) (i : ℕ) : ℕ := z.getD (i - 1) 0

def sv (d x : ℕ) : ℕ := if x = d then d + 1 else if x = d + 1 then d else x

def susL (N d : ℕ) (u : Inv) : Inv :=
  (List.range N).map fun i0 => sv d (ev u (sv d (i0 + 1)))

def suL (d : ℕ) (u : Inv) : Inv := u.map (sv d)

/-- θ_d -/
def theta (N d : ℕ) (u : Inv) : Inv :=
  if susL N d u = u then suL d u else susL N d u

def len (N : ℕ) (z : Inv) : ℕ :=
  ((List.range N).map fun a =>
    ((List.range N).filter fun b => decide (a < b ∧ ev z (a + 1) > ev z (b + 1))).length).sum

def kap (N : ℕ) (z : Inv) : ℕ :=
  ((List.range N).filter fun a => decide (ev z (a + 1) > a + 1)).length

def linv (N : ℕ) (z : Inv) : ℕ := (len N z + kap N z) / 2

/-- C_u(p,q) = #{s ≤ p | u(s) > q} -/
def crk (z : Inv) (p q : ℕ) : ℕ :=
  ((List.range p).filter fun s => decide (ev z (s + 1) > q)).length

def cells (N : ℕ) : List (ℕ × ℕ) :=
  (List.range (N + 1)).flatMap fun p => (List.range (N + 1)).map fun q => (p, q)

/-- Bruhat order via (R1) rank-matrix criterion. -/
def leB (N : ℕ) (y x : Inv) : Bool :=
  (cells N).all fun c => decide (crk y c.1 c.2 ≤ crk x c.1 c.2)

def allInvs (N : ℕ) : List Inv :=
  (((List.range N).map (· + 1)).permutations).filter fun z =>
    (List.range N).all fun i => decide (ev z (ev z (i + 1)) = i + 1)

/-! The six tau cases. -/
def lk (x : ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => none
  | (a, b) :: r => if a = x then some b else lk x r

def upd (z : Inv) (pairs : List (ℕ × ℕ)) : Inv :=
  (List.range z.length).map fun i0 =>
    match lk (i0 + 1) pairs with
    | some v => v
    | none => ev z (i0 + 1)

def tau (z : Inv) (i j : ℕ) : Inv :=
  match ([i, j, ev z i, ev z j].dedup).insertionSort (· ≤ ·) with
  | [a, b] =>
    if ev z a = a ∧ ev z b = b ∧ i = a ∧ j = b then upd z [(a, b), (b, a)] else z   -- (1)
  | [a, b, c] =>
    if ev z a = b ∧ ev z c = c ∧ ((i = b ∧ j = c) ∨ (i = a ∧ j = c)) then          -- (2)
      upd z [(a, c), (c, a), (b, b)]
    else if ev z b = c ∧ ev z a = a ∧ ((i = a ∧ j = b) ∨ (i = a ∧ j = c)) then     -- (3)
      upd z [(a, c), (c, a), (b, b)]
    else z
  | [a, b, c, d] =>
    if ev z a = b ∧ ev z c = d then
      if i = b ∧ j = c then upd z [(a, c), (c, a), (b, d), (d, b)]                   -- (4)
      else if (i = a ∧ j = c) ∨ (i = b ∧ j = d) ∨ (i = a ∧ j = d) then              -- (5)
        upd z [(a, d), (d, a), (b, b), (c, c)]
      else z
    else if ev z a = c ∧ ev z b = d then
      if (i = a ∧ j = b) ∨ (i = c ∧ j = d) ∨ (i = a ∧ j = d) then                   -- (6)
        upd z [(a, d), (d, a), (b, c), (c, b)]
      else z
    else z
  | _ => z

example : tau [3, 4, 1, 2, 7, 6, 5] 1 5 = [7, 4, 3, 2, 5, 6, 1] := by decide +kernel
example : tau [3, 4, 1, 2, 7, 6, 5] 3 7 = [7, 4, 3, 2, 5, 6, 1] := by decide +kernel
example : tau [3, 4, 1, 2, 7, 6, 5] 1 7 = [7, 4, 3, 2, 5, 6, 1] := by decide +kernel

/-! Monk generators and index sets. -/
def idxs (N : ℕ) : List ℕ := (List.range N).map (· + 1)

def phiMinus (N : ℕ) (y : Inv) (j : ℕ) : List Inv :=
  (((idxs N).filter (· < j)).map fun i => tau y i j).filter
    (fun v => linv N v == linv N y + 1) |>.dedup

def phiPlus (N : ℕ) (y : Inv) (k : ℕ) : List Inv :=
  (((idxs N).filter (· > k)).map fun l => tau y k l).filter
    (fun v => linv N v == linv N y + 1) |>.dedup

def Rset (N : ℕ) (y : Inv) (G : List Inv) : List (ℕ × ℕ) :=
  (G.flatMap fun g => (cells N).filter fun c => decide (crk g c.1 c.2 ≠ crk y c.1 c.2)).dedup

def Kset (N : ℕ) (y : Inv) (G : List Inv) : List Inv :=
  let R := Rset N y G
  (allInvs N).filter fun x =>
    leB N y x && (cells N).all fun c =>
      R.contains c || decide (crk x c.1 c.2 = crk y c.1 c.2)

def Kminus (N : ℕ) (y : Inv) (j : ℕ) : List Inv := Kset N y (phiMinus N y j)
def Kplus (N : ℕ) (y : Inv) (k : ℕ) : List Inv := Kset N y (phiPlus N y k)

/-! Involution Grothendieck polynomials: dominant top element + 𝔇 recursion. -/
def w0 (N : ℕ) : Inv := (List.range N).map fun i => N - i

def w0poly (N : ℕ) : Poly :=
  ((idxs N).flatMap fun i =>
      ((idxs N).filter fun h => decide (h ≤ i ∧ h < N + 1 - i)).map fun h => xs (N + 1) h i).foldr
    pmul (pconst (N + 1) 1)

def firstAsc (N : ℕ) (z : Inv) : Option ℕ :=
  ((List.range (N - 1)).map (· + 1)).find? fun d => decide (ev z d < ev z (d + 1))

def ghat (N : ℕ) : ℕ → Inv → Poly
  | 0, z => if z = w0 N then w0poly N else []
  | f + 1, z =>
    if z = w0 N then w0poly N else
    match firstAsc N z with
    | some d => pD (N + 1) d (ghat N f (theta N d z))
    | none => []

end IGF

import Std

/-! A kernel-checked finite certificate for the boundary orbits in Section 4.
No native_decide. A dart is 8*i + 2*k + side on segment k of arc i.
Here i and k start at zero, and side 0 is at the start of the segment. -/
namespace Block

def rows : List (List Nat) := [[1,2,3],[0,3,2],[0,1,3],[1,0,2]]
def positive (i j : Nat) : Bool := i == 1 && (j == 2 || j == 3)
def orders (L : List Nat) (i : Nat) := rows[i]!.filter (fun j => j ∈ L)
def back (L : List Nat) (i j : Nat) := 8*i + 2*((orders L i).idxOf j) + 1

def crossing (L : List Nat) (i j : Nat) :=
  let a := back L i j
  let b := back L j i
  if positive i j then [a+1,b+1,a,b] else [a+1,b,a,b+1]

def vertices (L : List Nat) (hub : Bool) :=
  let starts := L.map (fun i => 8*i)
  (if hub then [starts] else starts.map (fun x => [x])) ++
    L.map (fun i => [8*i + 2*L.length - 1]) ++
    L.flatMap (fun i => (L.filter (fun j => i < j)).map (crossing L i))

def reverseDart (d : Nat) := if d % 2 == 0 then d+1 else d-1

def check (L : List Nat) (hub : Bool) (faces : List (List Nat)) (lengths : List Nat)
    (g : Nat) : Bool :=
  let vs := vertices L hub
  let darts := L.flatMap (fun i => (List.range (2*L.length)).map (fun j => 8*i+j))
  let turns := vs.flatMap (fun v => (v.rotateLeft 1).zip v)
  vs.flatten.length == darts.length && faces.flatten.length == darts.length &&
    darts.all (fun d => vs.flatten.contains d && faces.flatten.contains d) &&
    faces.map List.length == lengths &&
    faces.all (fun f => !f.isEmpty && (f.zip (f.rotateLeft 1)).all
      (fun p => turns.contains (reverseDart p.1,p.2))) &&
    vs.length + faces.length + 2*g == 2 + L.length*L.length

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem table0 : check [0, 1, 2, 3] false
    [[7, 28, 22, 23, 30, 31, 21, 14, 15, 19, 3, 10, 26, 6],
     [0, 9, 8, 2, 17, 16, 4, 27, 12, 20, 29, 5, 18, 13, 25, 24, 11, 1]]
    [14, 18] 1 = true := by decide +kernel
#print axioms table0

theorem table1 : check [0, 1, 2, 3] true
    [[0, 9],
     [8, 2, 17],
     [24, 11, 1],
     [16, 4, 27, 12, 20, 29, 5, 18, 13, 25],
     [7, 28, 22, 23, 30, 31, 21, 14, 15, 19, 3, 10, 26, 6]]
    [2, 3, 3, 10, 14] 1 = true := by decide +kernel
#print axioms table1

theorem table2 : check [0, 1, 2] true
    [[0, 9],
     [8, 2, 17],
     [16, 4, 5, 18, 11, 1],
     [13, 19, 3, 10, 20, 21, 12]]
    [2, 3, 6, 7] 0 = true := by decide +kernel
#print axioms table2

theorem table3 : check [0, 1, 3] true
    [[0, 9],
     [24, 11, 1],
     [8, 2, 27, 12, 13, 25],
     [5, 28, 29, 3, 10, 26, 4]]
    [2, 3, 6, 7] 0 = true := by decide +kernel
#print axioms table3

theorem table4 : check [0, 2, 3] true
    [[0, 17],
     [16, 2, 25],
     [18, 27, 3],
     [24, 4, 5, 26, 20, 21, 28, 29, 19, 1]]
    [2, 3, 3, 10] 0 = true := by decide +kernel
#print axioms table4

theorem table5 : check [1, 2, 3] true
    [[24, 9],
     [16, 11, 25],
     [18, 27, 10],
     [8, 26, 20, 21, 28, 29, 19, 12, 13, 17]]
    [2, 3, 3, 10] 0 = true := by decide +kernel
#print axioms table5
end Block

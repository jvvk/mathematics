import LeanProofs.InvolutionGrothendieck.IGTheorem23
open IGF
namespace IG

/-- Bool mirror of `FreeIn` (IGFreeTop.lean). -/
def freeInB (y : Inv) (i j : ℕ) : Bool :=
  decide (1 ≤ i ∧ i < j ∧ ev y i < ev y j) &&
    !((List.range j).any fun s => decide (i < s ∧ s < j ∧ ev y i < ev y s ∧ ev y s < ev y j))

/-- Bool mirror of `FreeLaw N` (IGGenerators.lean): i, j, k, l range over [1, N]. -/
def freeLawB (N : ℕ) : Bool :=
  let I := idxs N
  (allInvs N).all fun y =>
    (I.all fun i => I.all fun j =>
      !(decide (i < j ∧ j ≤ ev y j)) ||
        ((linv N (tau y i j) == linv N y + 1) == freeInB y i j)) &&
    (I.all fun k => I.all fun l =>
      !(decide (k < l ∧ ev y k ≤ k)) ||
        ((linv N (tau y k l) == linv N y + 1) == (freeInB y k l && decide (l ≤ N))))

/-- Bool mirror of `RankLaws N` (IGPred.lean). -/
def rankLawsB (N : ℕ) : Bool :=
  ((allInvs N).all fun u => (allInvs N).all fun x =>
    !((cells N).all fun c => decide (crk u c.1 c.2 ≤ crk x c.1 c.2)) || decide (linv N u ≤ linv N x)) &&
  ((idxs N).all fun d => (allInvs N).all fun u =>
    !(decide (d < N ∧ ev u d < ev u (d + 1))) || (linv N (theta N d u) == linv N u + 1))

def dump (N : ℕ) : IO Unit := do
  IO.println s!"LAW {N} {freeLawB N} {rankLawsB N}"
  for z in allInvs N do
    IO.println s!"INV {N} {z} {linv N z}"
    for d in idxs N do
      if d < N then IO.println s!"TH {N} {d} {z} {theta N d z}"
  for n in List.range N do
    for y in allInvs N do
      if (List.range N).all (fun i0 => decide (n < i0 + 1 → ev y (i0 + 1) = i0 + 1)) then
        for j in idxs n do
          for k in idxs n do
            if j ≤ k ∧ ev y j = k then
              IO.println s!"ADM {n} {N} {y} {j} {k} {Kminus N y j} {Kplus N y k}"

#eval do for N in [2, 3, 4, 5, 6] do dump N
end IG

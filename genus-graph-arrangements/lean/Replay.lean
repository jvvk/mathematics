import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Nat.Log
import Lean.Replay

/- Standalone kernel replay in a single environment containing only the
library dependencies. No Genus proof module is imported above. -/
open Lean Elab Command
run_cmd do
  let mut env := (← getEnv).toKernelEnv
  for m in [`Rank, `Four, `Walk, `Rotation, `Incidence, `Flow, `Boundary, `Euler, `Parity, `Handles, `Optimal, `Surface, `Splice, `Tile, `Bundles, `Tensor, `Sharpness, `Block, `Genus] do
    let file ← findOLean m
    let parts ← readModuleDataParts #[file]
    let some (md, _) := parts[0]? | throwError "missing module data"
    let mut fresh : Std.HashMap Name ConstantInfo := {}
    for name in md.constNames, ci in md.constants do
      if (env.find? name).isSome then throwError "unexpected existing declaration {name}"
      fresh := fresh.insert name ci
    env ← env.replay fresh
    logInfo m!"Replayed {m} ({fresh.size} declarations)"
  for decl in [`Genus.Rotation.witness, `Genus.Rotation.twice, `Genus.optimal, `Genus.sharp_test, `Genus.Rotation.test_iff, `Ribbon.sharp_witness, `Ribbon.sharp_completion, `Block.table5] do
    if (env.find? decl).isNone then throwError "missing theorem {decl}"

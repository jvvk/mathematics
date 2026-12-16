import LeanProofs.Completion.Cyclic

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
namespace Many
/-- The first dimension and a list of subsequent dimensions specify a nonempty
collection of parties. Tuples use right-associated tensor coordinates. -/
def Index : ℕ → List ℕ → Type
  | m, [] => Fin m
  | m, n :: ds => Fin m × Index n ds
instance indexFinite : (m : ℕ) → (ds : List ℕ) → Fintype (Index m ds)
  | m, [] => inferInstanceAs (Fintype (Fin m))
  | m, n :: ds => @instFintypeProd (Fin m) (Index n ds) inferInstance (indexFinite n ds)
instance indexDec : (m : ℕ) → (ds : List ℕ) → DecidableEq (Index m ds)
  | m, [] => inferInstanceAs (DecidableEq (Fin m))
  | m, n :: ds => by
    letI := indexDec n ds
    exact inferInstanceAs (DecidableEq (Fin m × Index n ds))
def Factors : ℕ → List ℕ → Type
  | m, [] => Fin m → ℂ
  | m, n :: ds => (Fin m → ℂ) × Factors n ds
abbrev Herm (m : ℕ) := {A : Matrix (Fin m) (Fin m) ℂ // A.IsHermitian}
def LocalOps : ℕ → List ℕ → Type
  | m, [] => Herm m
  | m, n :: ds => Herm m × LocalOps n ds
def initial : (m : ℕ) → (ds : List ℕ) → Factors m ds → Index m ds → ℂ
  | _, [], a => a
  | _, n :: ds, (a,b) => pairState a (initial n ds b)
def independent : (m : ℕ) → (ds : List ℕ) → LocalOps m ds → Factors m ds → ℝ → Index m ds → ℂ
  | _, [], A, a, t => evolve A.val a t
  | _, n :: ds, (A,B), (a,b), t => pairState (evolve A.val a t) (independent n ds B b t)
def idle : (m : ℕ) → (ds : List ℕ) → LocalOps m ds
  | _, [] => ⟨0,isHermitian_zero⟩
  | _, n :: ds => (⟨0,isHermitian_zero⟩,idle n ds)
end Many
end ProductTrajectory
end

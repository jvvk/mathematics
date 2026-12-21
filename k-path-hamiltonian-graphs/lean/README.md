# Lean formalisation

A Lean 4 project (toolchain `leanprover/lean4:v4.36.0`, Mathlib pinned in `lake-manifest.json`) for Lemmas 3 and 4 and Theorem 1 of the paper, for $`3\le k\le n-1`$. The proof is in one file, `LeanProofs/Zhang31.lean`, and follows the paper's argument: slide, then append or rotate. There is no `sorry`, no added axiom and no `native_decide`. `CheckClaims.lean` prints the axioms of the three results below, and each depends only on `propext`, `Classical.choice` and `Quot.sound` (`axiom-validation.txt`, from an isolated build: `build-validation.log`). `SOURCE-SNAPSHOT.json` records the source commit and a hash of each source file it lists (not the toolchain or the validation logs). Comments in `Zhang31.lean` and one mutant name in `scripts/mutants.toml` call the paper's Lemma 3 "Lemma 1", the numbering of an earlier draft; they are left as built so that the hashes still match. The lakefile also declares the vendored `PaperLib` modules (Apache-2.0, see `NOTICE`) shared by the Lean project this was taken from; `Zhang31` imports only Mathlib.

## The definitions (the contract)

For a simple graph `G` on a vertex type `V`:

```lean
def IsPath (p : List V) : Prop := p.Nodup ∧ p.IsChain G.Adj

def FrontOpen (L : ℕ) : Prop :=
  ∀ q : List V, IsPath G q → q.length = L → ∀ a ∈ q.head?, ∃ w, w ∉ q ∧ G.Adj a w

def IsHamCycle (c : List V) : Prop :=
  IsPath G c ∧ (∀ v, v ∈ c) ∧ 3 ≤ c.length ∧ ∀ a ∈ c.head?, ∀ b ∈ c.getLast?, G.Adj b a

def OnHamCycle (p : List V) : Prop := ∃ r, IsHamCycle G (p ++ r)

def PathHamiltonian (k : ℕ) : Prop :=
  (∃ c, IsHamCycle G c) ∧ ∀ p, IsPath G p → p.length = k → OnHamCycle G p
```

A path is a list of distinct vertices with consecutive ones adjacent, and its order is its length. A Hamiltonian cycle is listed from one of its vertices. A path lies on a Hamiltonian cycle exactly when some rotation and orientation of the cycle starts with it, which is `OnHamCycle`. `PathHamiltonian G k` is the paper's "$`G`$ is Hamiltonian and $`k`$-path Hamiltonian".

## The statements

```lean
theorem Zhang31.zhang31 [Fintype V] (k : ℕ) (hk : 3 ≤ k) (hkn : k + 1 ≤ Fintype.card V)
    (h : PathHamiltonian G k) : PathHamiltonian G (k - 1)

theorem Zhang31.extension {m : ℕ} (hE : FrontOpen G (m + 1)) (P : List V) (hP : IsPath G P)
    (hPm : P.length = m) (Q₀ : List V) (hQ₀ : IsPath G Q₀) (hQ₀L : Q₀.length = m + 1)
    (v : V) (hvP : v ∈ P) (hvQ : v ∈ Q₀) :
    ∃ w, IsPath G (w :: P) ∨ IsPath G (P ++ [w])
```

`extension` assumes only that the *first* vertex of every path of order $`m+1`$ is open. Since a path reversed is a path, this is the paper's hypothesis that both ends are open.

## Paper to Lean (namespace `Zhang31`)

| paper | Lean |
|---|---|
| Lemma 3 (both ends of every $`k`$-path are open, $`k<n`$) | `frontOpen_of_pathHamiltonian` |
| Lemma 4, sliding | `slide` |
| Lemma 4, growing (append or rotate) | `grow`, `grow_step`, `grow_forward` |
| Lemma 4 (extension lemma) | `extension` |
| Theorem 1, $`3\le k\le n-1`$ | `zhang31` |
| helper facts | `IsPath.reverse`, `IsPath.infix`, `IsHamCycle.rotate`, `IsHamCycle.length_eq` |

Not formalised: the case $`k=2`$ of Theorem 1 (immediate), the remark that both ends of $`P`$ are open, and Corollary 5 for connected graphs.

## Mutation tests

`scripts/mutants.toml` holds 7 mutants. Each makes a stated result false: the conclusion at $`k+1`$, Lemma 3 at $`k=n`$, the extension lemma with no path of order $`m+1`$ meeting $`P`$, one vertex extending $`P`$ at both ends, a path of order $`m+2`$ extending, sliding without the open-front hypothesis, and growing without adjacency. Every one is rejected while the untouched file compiles (`mutation-validation.log`). Run after `lake build`: `cd scripts && python3 mutate.py mutants.toml`.

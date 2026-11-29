import LeanProofs.Prism.RingCount

/-!
# Stanley EC1 supplement 4.7(b): cutting words into blocks (paper, "Cutting words into blocks")

Words of length `n` in `u, v, w, z` written round the cycle. The paper cuts between two neighbours whenever the first
is `u` or `v` and the second is `v`, `w` or `z`; every block is then `v u…u` (grey), `(w|z)+ u u…u` (red) or
`(w|z)+ v u…u` (blue), and each letter takes the colour of its block.

Here the colouring is described by its local rules. `LocalW κ x` says that, cut into the arcs of `κ`, every grey arc is
a word in `u, v` starting with `v`, every red arc a word in `u, w, z` starting with `w` or `z` and ending with `u`, and
every blue arc starts with `w` or `z`, ends with `u` or `v`, has `u` only after `u` or `v` and `v` only after `w` or
`z` (a run of red blocks with the first `u` of each run changed to `v`). These are the arc descriptions of the
paper's Lemma on blocks.

`rec_of_localW`, `localW_of_rec`: the local rules say exactly how a letter's colour is read off its neighbours (`Rec`): a `v` is blue
after `w`/`z` and grey otherwise, a `u` has the colour of its left neighbour, and a `w`/`z` is red before a `u`, blue
before a `v`, and otherwise has the colour of its right neighbour. These are the block rules: a `u` continues its
block, and a run of `w`/`z` takes the colour of the block it begins.

`rec_existsUnique`: a word with a cut has exactly one colouring (`HasCut`: some `u` or `v`, and some letter other than
`u`; the other words, `2^n` in `w, z` and `u…u`, have no cut). Existence is the block colouring `blockCol`, read by
scanning to the nearest `u`/`v` on the right of a `w`/`z` and to the nearest non-`u` on the left of a `u`.
-/

namespace Prism

open Finset

/-- The four letters. -/
inductive Let
  | u
  | v
  | w
  | z
  deriving DecidableEq

instance : Fintype Let := ⟨{.u, .v, .w, .z}, fun x => by cases x <;> simp⟩

/-- `u` and `v`, the letters a block ends with. -/
def isUV : Let → Bool
  | .u => true
  | .v => true
  | _ => false

/-- The rule for one letter `l` of an arc of colour `c`, with left neighbour `p` (used only inside the arc). -/
def wRule : Col → Bool → Bool → Let → Let → Prop
  | .red, first, last, _, l => l ≠ .v ∧ (first = true → l ≠ .u) ∧ (last = true → l = .u)
  | .grey, first, _, _, l => isUV l = true ∧ (first = true → l = .v)
  | .blue, first, last, p, l => (first = true → isUV l = false) ∧ (last = true → isUV l = true) ∧
      (first = false → (l = .u → isUV p = true) ∧ (l = .v → isUV p = false))

instance (c : Col) (first last : Bool) (p l : Let) : Decidable (wRule c first last p l) := by
  cases c <;> unfold wRule <;> infer_instance

variable {n : ℕ} (hn : 0 < n)

/-- The local rules of a word coloured by `κ`. -/
def LocalW (κ : Fin n → Col) (x : Fin n → Let) : Prop := ∀ j,
  wRule (κ j) (decide (κ (prv hn j) ≠ κ j)) (decide (κ (nxt hn j) ≠ κ j)) (x (prv hn j)) (x j)

/-- Colour of a `w`/`z` from its right neighbour. -/
def wzNext : Let → Col → Col
  | .u, _ => .red
  | .v, _ => .blue
  | _, c => c

/-- The block rules at one position. -/
def recAt (xp xj xn : Let) (kp kj kn : Col) : Prop :=
  (xj = .v → kj = if isUV xp then .grey else .blue) ∧ (xj = .u → kj = kp) ∧
    (isUV xj = false → kj = wzNext xn kn)

instance (xp xj xn : Let) (kp kj kn : Col) : Decidable (recAt xp xj xn kp kj kn) := by
  unfold recAt; infer_instance

/-- The block rules. -/
def Rec (κ : Fin n → Col) (x : Fin n → Let) : Prop :=
  ∀ j, recAt (x (prv hn j)) (x j) (x (nxt hn j)) (κ (prv hn j)) (κ j) (κ (nxt hn j))

/-! ### Local rules and block rules: finite checks on a window of three positions -/

lemma rec_v : ∀ (kp kj : Col) (fp lj : Bool) (xpp xp : Let),
    wRule kp fp (decide (kj ≠ kp)) xpp xp → wRule kj (decide (kp ≠ kj)) lj xp .v →
      kj = if isUV xp then .grey else .blue := by
  intro kp kj fp lj xpp xp
  cases kp <;> cases kj <;> cases fp <;> cases lj <;> cases xpp <;> cases xp <;> decide

lemma rec_u : ∀ (kp kj : Col) (lj : Bool) (xp : Let), wRule kj (decide (kp ≠ kj)) lj xp .u → kj = kp := by
  intro kp kj lj xp
  cases kp <;> cases kj <;> cases lj <;> cases xp <;> decide

lemma rec_wz : ∀ (kj kn : Col) (fj ln : Bool) (xp xj xn : Let), isUV xj = false →
    wRule kj fj (decide (kn ≠ kj)) xp xj → wRule kn (decide (kj ≠ kn)) ln xj xn → kj = wzNext xn kn := by
  intro kj kn fj ln xp xj xn
  cases kj <;> cases kn <;> cases fj <;> cases ln <;> cases xp <;> cases xj <;> cases xn <;> decide

lemma w_of_rec : ∀ (kp kj kn : Col) (xp xj xn : Let), (isUV xj = false → kj ≠ .grey) →
    (isUV xp = false → kp = wzNext xj kj) →
    recAt xp xj xn kp kj kn → (xn = .u → kn = kj) → (xn = .v → kn = if isUV xj then .grey else .blue) →
      wRule kj (decide (kp ≠ kj)) (decide (kn ≠ kj)) xp xj := by
  intro kp kj kn xp xj xn
  cases kp <;> cases kj <;> cases kn <;> cases xp <;> cases xj <;> cases xn <;> decide

/-- The local rules give the block rules. -/
theorem rec_of_localW {κ : Fin n → Col} {x : Fin n → Let} (h : LocalW hn κ x) : Rec hn κ x := by
  intro j
  have hp := h (prv hn j)
  have hj := h j
  have hq := h (nxt hn j)
  rw [nxt_prv] at hp
  rw [prv_nxt] at hq
  refine ⟨fun hv => ?_, fun hu => ?_, fun hw => ?_⟩
  · rw [hv] at hj; exact rec_v _ _ _ _ _ _ hp hj
  · rw [hu] at hj; exact rec_u _ _ _ _ hj
  · exact rec_wz _ _ _ _ _ _ _ hw hj hq

/-- The block rules give the local rules, once no `w` or `z` is grey. (A run of `w`/`z` takes its colour from the
right, so this is the one fact not visible in a window of three letters.) -/
theorem localW_of_rec {κ : Fin n → Col} {x : Fin n → Let} (h : Rec hn κ x)
    (hg : ∀ j, isUV (x j) = false → κ j ≠ .grey) : LocalW hn κ x := by
  intro j
  have hp := (h (prv hn j)).2.2
  have hq := h (nxt hn j)
  rw [nxt_prv] at hp
  rw [prv_nxt] at hq
  exact w_of_rec _ _ _ _ _ _ (hg j) hp (h j) hq.2.1 hq.1

/-! ### A word with a cut has exactly one colouring -/

/-- Some `u` or `v`, and some letter other than `u`: exactly the words with at least one cut. -/
def HasCut (x : Fin n → Let) : Prop := (∃ i, isUV (x i) = true) ∧ ∃ i, x i ≠ .u

lemma exists_prv_iter (i j : Fin n) : ∃ k, (prv hn)^[k] j = i := by
  obtain ⟨k, hk⟩ := exists_iter hn j i
  exact ⟨k, by rw [← hk, iterate_prv_nxt]⟩

variable {hn}

lemma isUV_false_iff (l : Let) : isUV l = false ↔ l = .w ∨ l = .z := by cases l <;> decide

theorem rec_unique {x : Fin n → Let} (H : HasCut x) {κ κ' : Fin n → Col} (h1 : Rec hn κ x) (h2 : Rec hn κ' x) :
    κ = κ' := by
  have hV : ∀ j, x j = .v → κ j = κ' j := fun j hv => by rw [(h1 j).1 hv, (h2 j).1 hv]
  -- a `w`/`z`: follow the run of `w`/`z` to the right
  have hB : ∀ d j, isUV (x j) = false → isUV (x ((nxt hn)^[d + 1] j)) = true → κ j = κ' j := by
    intro d
    induction d with
    | zero =>
      intro j hj hd
      rw [(h1 j).2.2 hj, (h2 j).2.2 hj]
      change isUV (x (nxt hn j)) = true at hd
      cases hx : x (nxt hn j) <;> rw [hx] at hd <;> first | rfl | exact absurd hd (by decide)
    | succ d ih =>
      intro j hj hd
      rw [(h1 j).2.2 hj, (h2 j).2.2 hj]
      cases hx : x (nxt hn j) with
      | u => rfl
      | v => rfl
      | w => exact ih (nxt hn j) (by rw [hx]; rfl) hd
      | z => exact ih (nxt hn j) (by rw [hx]; rfl) hd
  have hWZ : ∀ j, isUV (x j) = false → κ j = κ' j := by
    intro j hj
    obtain ⟨i, hi⟩ := H.1
    obtain ⟨k, hk⟩ := exists_iter hn i j
    rcases k with _ | d
    · simp only [Function.iterate_zero, id_eq] at hk; rw [hk, hi] at hj; exact absurd hj (by decide)
    · exact hB d j hj (by rw [hk]; exact hi)
  have hA : ∀ p, x p ≠ .u → κ p = κ' p := by
    intro p hp
    cases hx : x p with
    | u => exact absurd hx hp
    | v => exact hV p hx
    | w => exact hWZ p (by rw [hx]; rfl)
    | z => exact hWZ p (by rw [hx]; rfl)
  -- a `u`: follow the run of `u` to the left
  have hU : ∀ d j, x j = .u → x ((prv hn)^[d + 1] j) ≠ .u → κ j = κ' j := by
    intro d
    induction d with
    | zero =>
      intro j hj hd
      rw [(h1 j).2.1 hj, (h2 j).2.1 hj]; exact hA _ hd
    | succ d ih =>
      intro j hj hd
      rw [(h1 j).2.1 hj, (h2 j).2.1 hj]
      by_cases hp : x (prv hn j) = .u
      · exact ih (prv hn j) hp hd
      · exact hA _ hp
  funext j
  by_cases hj : x j = .u
  · obtain ⟨i, hi⟩ := H.2
    obtain ⟨k, hk⟩ := exists_prv_iter hn i j
    rcases k with _ | d
    · simp only [Function.iterate_zero, id_eq] at hk; rw [hk] at hj; exact absurd hj hi
    · exact hU d j hj (by rw [hk]; exact hi)
  · exact hA j hj

/-! ### The block colouring -/

lemma existsR {x : Fin n → Let} (h : ∃ i, isUV (x i) = true) (j : Fin n) :
    ∃ d, isUV (x ((nxt hn)^[d + 1] j)) = true := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨k, hk⟩ := exists_iter hn i (nxt hn j)
  exact ⟨k, by change isUV (x ((nxt hn)^[k] (nxt hn j))) = true; rw [hk]; exact hi⟩

lemma existsL {x : Fin n → Let} (h : ∃ i, x i ≠ .u) (j : Fin n) : ∃ d, x ((prv hn)^[d + 1] j) ≠ .u := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨k, hk⟩ := exists_prv_iter hn i (prv hn j)
  exact ⟨k, by change x ((prv hn)^[k] (prv hn j)) ≠ .u; rw [hk]; exact hi⟩

variable (hn)

/-- The colour of a `v`. -/
def vCol (x : Fin n → Let) (j : Fin n) : Col := if isUV (x (prv hn j)) then .grey else .blue

open Classical in
/-- The colour of a `w`/`z`: red if the nearest `u`/`v` on its right is a `u`, blue if it is a `v`. -/
noncomputable def wzCol {x : Fin n → Let} (h : ∃ i, isUV (x i) = true) (j : Fin n) : Col :=
  if x ((nxt hn)^[Nat.find (existsR (hn := hn) h j) + 1] j) = .u then .red else .blue

open Classical in
/-- The colour of a `u`: that of the nearest other letter on its left (red if that is `w`/`z`). -/
noncomputable def uCol {x : Fin n → Let} (h : ∃ i, x i ≠ .u) (j : Fin n) : Col :=
  if x ((prv hn)^[Nat.find (existsL (hn := hn) h j) + 1] j) = .v then vCol hn x ((prv hn)^[Nat.find (existsL (hn := hn) h j) + 1] j)
  else .red

/-- **The block colouring** of a word with a cut. -/
noncomputable def blockCol {x : Fin n → Let} (H : HasCut x) (j : Fin n) : Col :=
  match x j with
  | .v => vCol hn x j
  | .u => uCol hn H.2 j
  | _ => wzCol hn H.1 j

variable {hn}

lemma wzCol_shift {x : Fin n → Let} (h : ∃ i, isUV (x i) = true) {j : Fin n} (hj : isUV (x (nxt hn j)) = false) :
    wzCol hn h j = wzCol hn h (nxt hn j) := by
  unfold wzCol
  have e : Nat.find (existsR (hn := hn) h j) = Nat.find (existsR (hn := hn) h (nxt hn j)) + 1 :=
    Nat.find_comp_succ _ (existsR h (nxt hn j)) (by change ¬ isUV (x (nxt hn j)) = true; rw [hj]; decide)
  rw [e]; rfl

lemma wzCol_base {x : Fin n → Let} (h : ∃ i, isUV (x i) = true) {j : Fin n} (hj : isUV (x (nxt hn j)) = true) :
    wzCol hn h j = if x (nxt hn j) = .u then .red else .blue := by
  unfold wzCol
  have e : Nat.find (existsR (hn := hn) h j) = 0 := (Nat.find_eq_zero _).2 hj
  rw [e]; rfl

lemma uCol_shift {x : Fin n → Let} (h : ∃ i, x i ≠ .u) {j : Fin n} (hj : x (prv hn j) = .u) :
    uCol hn h j = uCol hn h (prv hn j) := by
  unfold uCol
  have e : Nat.find (existsL (hn := hn) h j) = Nat.find (existsL (hn := hn) h (prv hn j)) + 1 :=
    Nat.find_comp_succ _ (existsL h (prv hn j)) (by change ¬ x (prv hn j) ≠ .u; rw [hj]; simp)
  rw [e]; rfl

lemma uCol_base {x : Fin n → Let} (h : ∃ i, x i ≠ .u) {j : Fin n} (hj : x (prv hn j) ≠ .u) :
    uCol hn h j = if x (prv hn j) = .v then vCol hn x (prv hn j) else .red := by
  unfold uCol
  have e : Nat.find (existsL (hn := hn) h j) = 0 := (Nat.find_eq_zero _).2 hj
  rw [e]; rfl

/-- The block colouring satisfies the block rules. -/
theorem rec_blockCol {x : Fin n → Let} (H : HasCut x) : Rec hn (blockCol hn H) x := by
  intro j
  refine ⟨fun hv => ?_, fun hu => ?_, fun hw => ?_⟩
  · simp only [blockCol, hv]; rfl
  · have lhs : blockCol hn H j = uCol hn H.2 j := by simp only [blockCol, hu]
    rw [lhs]
    cases hp : x (prv hn j) with
    | u => rw [uCol_shift H.2 hp]; simp only [blockCol, hp]
    | v => rw [uCol_base H.2 (by rw [hp]; decide), hp]; simp only [blockCol, hp, ite_true]
    | w =>
      rw [uCol_base H.2 (by rw [hp]; decide), hp]
      simp only [blockCol, hp]
      rw [wzCol_base H.1 (by rw [nxt_prv, hu]; rfl), nxt_prv, hu]; rfl
    | z =>
      rw [uCol_base H.2 (by rw [hp]; decide), hp]
      simp only [blockCol, hp]
      rw [wzCol_base H.1 (by rw [nxt_prv, hu]; rfl), nxt_prv, hu]; rfl
  · have lhs : blockCol hn H j = wzCol hn H.1 j := by
      rcases (isUV_false_iff _).1 hw with h | h <;> simp only [blockCol, h]
    rw [lhs]
    cases hq : x (nxt hn j) with
    | u => rw [wzCol_base H.1 (by rw [hq]; rfl), hq]; rfl
    | v => rw [wzCol_base H.1 (by rw [hq]; rfl), hq]; rfl
    | w => rw [wzCol_shift H.1 (by rw [hq]; rfl)]; simp only [wzNext, blockCol, hq]
    | z => rw [wzCol_shift H.1 (by rw [hq]; rfl)]; simp only [wzNext, blockCol, hq]

lemma blockCol_wz {x : Fin n → Let} (H : HasCut x) (j : Fin n) (hj : isUV (x j) = false) :
    blockCol hn H j ≠ .grey := by
  have lhs : blockCol hn H j = wzCol hn H.1 j := by
    rcases (isUV_false_iff _).1 hj with h | h <;> simp only [blockCol, h]
  rw [lhs]; unfold wzCol; split_ifs <;> decide

/-- **A word with a cut has exactly one colouring satisfying the local rules.** -/
theorem localW_existsUnique {x : Fin n → Let} (H : HasCut x) : ∃! κ, LocalW hn κ x :=
  ⟨blockCol hn H, localW_of_rec hn (rec_blockCol H) (blockCol_wz H),
    fun _ hκ => rec_unique H (rec_of_localW hn hκ) (rec_blockCol H)⟩

end Prism

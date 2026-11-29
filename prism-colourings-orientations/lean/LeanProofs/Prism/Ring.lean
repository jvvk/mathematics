import LeanProofs.Prism.SquareFree

/-!
# Stanley EC1 supplement 4.7(b): winding cycles and the labelled ring (Lemmas 3 and 4 of the note)

A *forward winding route* chooses a row `ρ i` (`false` = top, `true` = bottom) in each gap `i`, using an `F` edge
there, and changes row at column `nxt i` only through a rung pointing the right way (top to bottom needs `D`,
bottom to top needs `U`). `fwd` says such a route exists; `bwd` is `fwd` of the reversed orientation.

The labelled ring has one vertex per gap, labelled `H` (gap `FB`), `N` (`FF`) or `L` (`BF`), and one arc per rung:
the rung in column `nxt a` points `a → nxt a` when it is `U` and `nxt a → a` when it is `D` (`rarc`).

* `fwd_iff` (Lemma 4): with no `BB` gap, a forward route exists iff no directed ring path runs from an `H` to an `L`.
  The route is `0` exactly on the vertices reachable from an `H`.
* `card_Wf`: the square-free orientations with a forward route number `2^n + #good`, where the good rings are the
  labelled rings with no `H` sink, no `L` source, some label other than `N`, and no path from an `H` to an `L`.
* `card_Wb`: the same number have a backward route (reverse every arrow).
* `card_Wfb` (Lemma 3): exactly `4` square-free orientations have both.
-/

namespace Prism

open Finset Relation

variable {n : ℕ}

/-- Labels of ring vertices. -/
inductive Lab
  | H
  | N
  | L
  deriving DecidableEq

instance : Fintype Lab := ⟨{.H, .N, .L}, fun x => by cases x <;> simp⟩

/-- The gap type of a label: `H = FB`, `N = FF`, `L = BF`. -/
def gapOf : Lab → Bool × Bool
  | .H => (true, false)
  | .N => (true, true)
  | .L => (false, true)

/-- The label of a gap (`BB` is sent to `N`; it never occurs where this is used). -/
def labOf : Bool × Bool → Lab
  | (true, false) => .H
  | (false, true) => .L
  | _ => .N

lemma labOf_gapOf (x : Lab) : labOf (gapOf x) = x := by cases x <;> rfl

lemma gapOf_labOf (x : Bool × Bool) (h : x ≠ (false, false)) : gapOf (labOf x) = x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp_all [labOf, gapOf]

lemma eq_of_labOf {x : Bool × Bool} (h : x ≠ (false, false)) {l : Lab} (hl : labOf x = l) : x = gapOf l := by
  rw [← hl, gapOf_labOf x h]

/-- Ring arcs: the rung in column `nxt a` joins gap `a` and gap `nxt a`; `U` points `a → nxt a`, `D` points back. -/
def rarc (hn : 0 < n) (r : Fin n → Bool) (a b : Fin n) : Prop :=
  (b = nxt hn a ∧ r b = true) ∨ (a = nxt hn b ∧ r a = false)

/-- A forward winding route. -/
def fwdRoute (hn : 0 < n) (r : Fin n → Bool) (g : Fin n → Bool × Bool) (ρ : Fin n → Bool) : Prop :=
  ∀ i, (ρ i = false → (g i).1 = true) ∧ (ρ i = true → (g i).2 = true) ∧
    (ρ i = false → ρ (nxt hn i) = true → r (nxt hn i) = false) ∧
    (ρ i = true → ρ (nxt hn i) = false → r (nxt hn i) = true)

/-- The orientation has a directed forward winding cycle. -/
def fwd (hn : 0 < n) (r : Fin n → Bool) (g : Fin n → Bool × Bool) : Prop := ∃ ρ, fwdRoute hn r g ρ

/-- Reverse every arrow. -/
def revR (r : Fin n → Bool) : Fin n → Bool := fun i => !r i
def revG (g : Fin n → Bool × Bool) : Fin n → Bool × Bool := fun i => (!(g i).1, !(g i).2)

/-- The orientation has a directed backward winding cycle. -/
def bwd (hn : 0 < n) (r : Fin n → Bool) (g : Fin n → Bool × Bool) : Prop := fwd hn (revR r) (revG g)

/-- The route conditions say: `H` carries `0`, `L` carries `1`, and no ring arc runs from a `0` to a `1`. -/
lemma fwdRoute_iff (hn : 0 < n) (r : Fin n → Bool) (g : Fin n → Bool × Bool) (ρ : Fin n → Bool) :
    fwdRoute hn r g ρ ↔ (∀ i, ρ i = false → (g i).1 = true) ∧ (∀ i, ρ i = true → (g i).2 = true) ∧
      ∀ a b, rarc hn r a b → ρ a = false → ρ b = false := by
  constructor
  · intro h
    refine ⟨fun i => (h i).1, fun i => (h i).2.1, ?_⟩
    rintro a b (⟨rfl, hr⟩ | ⟨rfl, hr⟩) ha
    · by_contra hb; simp only [Bool.not_eq_false] at hb
      have := (h a).2.2.1 ha hb; rw [hr] at this; exact absurd this (by decide)
    · by_contra hb; simp only [Bool.not_eq_false] at hb
      have := (h b).2.2.2 hb ha; rw [hr] at this; exact absurd this (by decide)
  · rintro ⟨h1, h2, h3⟩ i
    refine ⟨h1 i, h2 i, fun hi hj => ?_, fun hi hj => ?_⟩
    · by_contra hr; simp only [Bool.not_eq_false] at hr
      have := h3 i _ (Or.inl ⟨rfl, hr⟩) hi; rw [hj] at this; exact absurd this (by decide)
    · by_contra hr; simp only [Bool.not_eq_true] at hr
      have := h3 _ i (Or.inr ⟨rfl, hr⟩) hj; rw [hi] at this; exact absurd this (by decide)

/-- **Lemma 4 (routes).** With no `BB` gap, a forward route exists iff no directed ring path runs from an `H` gap to
an `L` gap. -/
theorem fwd_iff (hn : 0 < n) (r : Fin n → Bool) (g : Fin n → Bool × Bool) (hBB : ∀ i, g i ≠ (false, false)) :
    fwd hn r g ↔ ¬ ∃ a b, g a = (true, false) ∧ g b = (false, true) ∧ ReflTransGen (rarc hn r) a b := by
  constructor
  · rintro ⟨ρ, hρ⟩ ⟨a, b, ha, hb, hab⟩
    rw [fwdRoute_iff] at hρ
    obtain ⟨h1, h2, h3⟩ := hρ
    have ha0 : ρ a = false := by
      by_contra h; simp only [Bool.not_eq_false] at h; have := h2 a h; rw [ha] at this; exact absurd this (by decide)
    have hb0 : ρ b = false := by
      clear hb
      induction hab with
      | refl => exact ha0
      | tail _ hst ih => exact h3 _ _ hst ih
    have := h1 b hb0; rw [hb] at this; exact absurd this (by decide)
  · intro hno
    classical
    refine ⟨fun v => !decide (∃ a, g a = (true, false) ∧ ReflTransGen (rarc hn r) a v), ?_⟩
    rw [fwdRoute_iff]
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun a b hab ha => ?_⟩
    · simp only [Bool.not_eq_false', decide_eq_true_eq] at hi
      obtain ⟨a, ha, hai⟩ := hi
      have := hBB i
      rcases h : g i with ⟨_ | _, _ | _⟩
      · exact absurd h this
      · exact absurd ⟨a, i, ha, h, hai⟩ hno
      · rfl
      · rfl
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and] at hi
      have := hBB i
      rcases h : g i with ⟨_ | _, _ | _⟩
      · exact absurd h this
      · rfl
      · exact absurd ReflTransGen.refl (hi i h)
      · rfl
    · simp only [Bool.not_eq_false', decide_eq_true_eq] at ha ⊢
      obtain ⟨c, hc, hca⟩ := ha
      exact ⟨c, hc, hca.tail hab⟩

lemma fwd_noBB {hn : 0 < n} {r : Fin n → Bool} {g : Fin n → Bool × Bool} (h : fwd hn r g) (i : Fin n) :
    g i ≠ (false, false) := by
  obtain ⟨ρ, hρ⟩ := h
  intro hg
  cases hρi : ρ i
  · have := (hρ i).1 hρi; rw [hg] at this; exact absurd this (by decide)
  · have := (hρ i).2.1 hρi; rw [hg] at this; exact absurd this (by decide)

/-! ## Good rings -/

/-- A good ring: no `H` sink, no `L` source, a label other than `N`, no directed path from an `H` to an `L`. -/
def Good (hn : 0 < n) (r : Fin n → Bool) (lab : Fin n → Lab) : Prop :=
  (∀ i, ¬ (lab i = .H ∧ r i = true ∧ r (nxt hn i) = false)) ∧
  (∀ i, ¬ (lab i = .L ∧ r i = false ∧ r (nxt hn i) = true)) ∧
  (∃ i, lab i ≠ .N) ∧
  ¬ ∃ a b, lab a = .H ∧ lab b = .L ∧ ReflTransGen (rarc hn r) a b

open Classical in
noncomputable def goodSet (hn : 0 < n) : Finset ((Fin n → Bool) × (Fin n → Lab)) :=
  univ.filter fun p => Good hn p.1 p.2

lemma dirSquare_iff (hn : 0 < n) (r : Fin n → Bool) (g : Fin n → Bool × Bool) (i : Fin n) :
    dirSquare hn r g i ↔ (g i = (true, false) ∧ r i = true ∧ r (nxt hn i) = false) ∨
      (g i = (false, true) ∧ r i = false ∧ r (nxt hn i) = true) := by
  unfold dirSquare
  rcases g i with ⟨_ | _, _ | _⟩ <;> simp <;> tauto

open Classical in
/-- **`W_F = 2^n + #good`.** -/
theorem card_Wf (hn : 0 < n) :
    ((squareFree hn).filter fun p => fwd hn p.1 p.2).card = 2 ^ n + (goodSet hn).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := (squareFree hn).filter fun p => fwd hn p.1 p.2)
    (fun p : (Fin n → Bool) × (Fin n → Bool × Bool) => ∀ i, p.2 i = (true, true)), Finset.filter_filter,
    Finset.filter_filter]
  congr 1
  · -- every gap `FF`: the top cycle is forward, and no square is directed
    have hcard : (univ.image fun r : Fin n → Bool => (r, fun _ : Fin n => (true, true))).card = 2 ^ n := by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).1), Finset.card_univ]; simp
    rw [← hcard]
    congr 1
    ext ⟨r, g⟩
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, -, hg⟩; exact ⟨r, Finset.mem_univ _, Prod.ext rfl (funext fun i => (hg i).symm)⟩
    · rintro ⟨r', -, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine ⟨?_, ⟨fun _ => false, fun i => ?_⟩, fun i => rfl⟩
      · simp only [squareFree, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i h; rw [dirSquare_iff] at h; simp at h
      · simp
  · refine Finset.card_nbij' (fun p => (p.1, fun i => labOf (p.2 i))) (fun q => (q.1, fun i => gapOf (q.2 i)))
      ?_ ?_ ?_ ?_
    · rintro ⟨r, g⟩ hp
      simp only [Finset.mem_coe, squareFree, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hsf, hf, hnot⟩ := hp
      have hBB := fwd_noBB hf
      have hg : ∀ i, gapOf (labOf (g i)) = g i := fun i => gapOf_labOf _ (hBB i)
      simp only [goodSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i ⟨hl, h1, h2⟩ => hsf i ?_, fun i ⟨hl, h1, h2⟩ => hsf i ?_, ?_, ?_⟩
      · rw [dirSquare_iff, eq_of_labOf (hBB i) hl]; exact Or.inl ⟨rfl, h1, h2⟩
      · rw [dirSquare_iff, eq_of_labOf (hBB i) hl]; exact Or.inr ⟨rfl, h1, h2⟩
      · obtain ⟨i, hi⟩ := not_forall.1 hnot
        exact ⟨i, fun hl => hi (eq_of_labOf (hBB i) hl)⟩
      · rintro ⟨a, b, ha, hb, hab⟩
        exact (fwd_iff hn r g hBB).1 hf ⟨a, b, eq_of_labOf (hBB a) ha, eq_of_labOf (hBB b) hb, hab⟩
    · rintro ⟨r, lab⟩ hq
      simp only [goodSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨hs, hl, hne, hp⟩ := hq
      have hBB : ∀ i, gapOf (lab i) ≠ (false, false) := fun i => by cases lab i <;> simp [gapOf]
      simp only [Finset.mem_coe, squareFree, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i h => ?_, (fwd_iff hn r _ hBB).2 ?_, ?_⟩
      · rw [dirSquare_iff] at h
        rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · refine hs i ⟨?_, h1, h2⟩; rw [← labOf_gapOf (lab i), h0]; rfl
        · refine hl i ⟨?_, h1, h2⟩; rw [← labOf_gapOf (lab i), h0]; rfl
      · rintro ⟨a, b, ha, hb, hab⟩
        refine hp ⟨a, b, ?_, ?_, hab⟩
        · rw [← labOf_gapOf (lab a), ha]; rfl
        · rw [← labOf_gapOf (lab b), hb]; rfl
      · obtain ⟨i, hi⟩ := hne
        intro hall; apply hi; rw [← labOf_gapOf (lab i), hall i]; rfl
    · rintro ⟨r, g⟩ hp
      simp only [Finset.mem_coe, squareFree, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hBB := fwd_noBB hp.2.1
      simp only [Prod.mk.injEq, true_and]
      exact funext fun i => gapOf_labOf _ (hBB i)
    · rintro ⟨r, lab⟩ _
      simp only [Prod.mk.injEq, true_and]
      exact funext fun i => labOf_gapOf _

/-! ## Backward cycles -/

lemma revR_revR (r : Fin n → Bool) : revR (revR r) = r := funext fun i => by simp [revR]
lemma revG_revG (g : Fin n → Bool × Bool) : revG (revG g) = g := funext fun i => by simp [revG]

lemma dirSquare_rev (hn : 0 < n) (r : Fin n → Bool) (g : Fin n → Bool × Bool) (i : Fin n) :
    dirSquare hn (revR r) (revG g) i ↔ dirSquare hn r g i := by
  unfold dirSquare revR revG; simp only [Bool.not_eq_true', Bool.not_eq_false']; tauto

open Classical in
/-- **`W_B = W_F`**: reversing every arrow. -/
theorem card_Wb (hn : 0 < n) :
    ((squareFree hn).filter fun p => bwd hn p.1 p.2).card =
      ((squareFree hn).filter fun p => fwd hn p.1 p.2).card := by
  refine Finset.card_nbij' (fun p => (revR p.1, revG p.2)) (fun p => (revR p.1, revG p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨r, g⟩ hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    simp only [squareFree, Finset.mem_filter, Finset.mem_univ, true_and, bwd] at hp ⊢
    exact ⟨fun i => by rw [dirSquare_rev]; exact hp.1 i, hp.2⟩
  · rintro ⟨r, g⟩ hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    simp only [squareFree, Finset.mem_filter, Finset.mem_univ, true_and, bwd] at hp ⊢
    refine ⟨fun i => by rw [dirSquare_rev]; exact hp.1 i, ?_⟩
    rw [revR_revR, revG_revG]; exact hp.2
  · rintro ⟨r, g⟩ _; simp [revR_revR, revG_revG]
  · rintro ⟨r, g⟩ _; simp [revR_revR, revG_revG]

/-! ## Lemma 3: both directions -/

lemma iter_nxt (hn : 0 < n) (a : Fin n) : ∀ k, (nxt hn)^[k] a = ⟨(a.val + k) % n, Nat.mod_lt _ hn⟩
  | 0 => by ext; simp [Nat.mod_eq_of_lt a.isLt]
  | k + 1 => by
      rw [Function.iterate_succ_apply', iter_nxt hn a k]
      ext; simp only [nxt]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

lemma exists_iter (hn : 0 < n) (a b : Fin n) : ∃ k, (nxt hn)^[k] b = a := by
  refine ⟨a.val + n - b.val, ?_⟩
  rw [iter_nxt]; ext
  simp only
  rw [show b.val + (a.val + n - b.val) = a.val + n by have := b.isLt; omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt a.isLt]

/-- Spreading a property rightwards round the cycle. -/
lemma spread_right (hn : 0 < n) {P : Fin n → Prop} {a : Fin n} (h0 : P a) (hs : ∀ x, P x → P (nxt hn x))
    (b : Fin n) : P b := by
  obtain ⟨k, hk⟩ := exists_iter hn b a
  rw [← hk]; clear hk
  induction k with
  | zero => exact h0
  | succ k ih => rw [Function.iterate_succ_apply']; exact hs _ ih

/-- Spreading a property leftwards round the cycle. -/
lemma spread_left (hn : 0 < n) {P : Fin n → Prop} {a : Fin n} (h0 : P a) (hs : ∀ x, P (nxt hn x) → P x)
    (b : Fin n) : P b := by
  obtain ⟨k, hk⟩ := exists_iter hn a b
  have key : ∀ j, j ≤ k → P ((nxt hn)^[k - j] b) := by
    intro j hj
    induction j with
    | zero => simpa [hk] using h0
    | succ j ih =>
        have e : k - j = (k - (j + 1)) + 1 := by omega
        have := ih (by omega)
        rw [e, Function.iterate_succ_apply'] at this
        exact hs _ this
  simpa using key k le_rfl

/-- With only `FB` and `BF` gaps, square-free and a forward route, one `FB` gap forces every gap to be `FB` and every
rung to be equal. -/
lemma all_FB (hn : 0 < n) {r : Fin n → Bool} {g : Fin n → Bool × Bool}
    (hsf : ∀ i, ¬ dirSquare hn r g i) (hf : fwd hn r g) (hg : ∀ i, g i = (true, false) ∨ g i = (false, true))
    {a : Fin n} (ha : g a = (true, false)) : (∀ i, g i = (true, false)) ∧ (∀ i, r i = r a) := by
  have hBB : ∀ i, g i ≠ (false, false) := fun i => by rcases hg i with h | h <;> rw [h] <;> decide
  have hno := (fwd_iff hn r g hBB).1 hf
  -- everything reachable from `a` is `FB`
  have hreach : ∀ x, ReflTransGen (rarc hn r) a x → g x = (true, false) := by
    intro x hx
    rcases hg x with h | h
    · exact h
    · exact absurd ⟨a, x, ha, h, hx⟩ hno
  have nosink : ∀ x, g x = (true, false) → ¬ (r x = true ∧ r (nxt hn x) = false) := fun x hx h =>
    hsf x ((dirSquare_iff hn r g x).2 (Or.inl ⟨hx, h⟩))
  cases hra : r (nxt hn a)
  · -- the rung right of `a` is `D`: arrows run leftwards from `a`
    have hra' : r a = false := by
      cases h : r a
      · rfl
      · exact absurd ⟨h, hra⟩ (nosink a ha)
    have I : ∀ x, ReflTransGen (rarc hn r) a x ∧ r x = false := by
      refine spread_left hn (P := fun x => ReflTransGen (rarc hn r) a x ∧ r x = false) ⟨.refl, hra'⟩ ?_
      rintro y ⟨hy, hry⟩
      have hreach_y : ReflTransGen (rarc hn r) a y := hy.tail (Or.inr ⟨rfl, hry⟩)
      refine ⟨hreach_y, ?_⟩
      cases h : r y
      · rfl
      · exact absurd ⟨h, hry⟩ (nosink y (hreach y hreach_y))
    exact ⟨fun i => hreach i (I i).1, fun i => by rw [(I i).2, hra']⟩
  · -- the rung right of `a` is `U`: arrows run rightwards
    have J : ∀ x, ReflTransGen (rarc hn r) a x ∧ r (nxt hn x) = true := by
      refine spread_right hn (P := fun x => ReflTransGen (rarc hn r) a x ∧ r (nxt hn x) = true) ⟨.refl, hra⟩ ?_
      rintro x ⟨hx, hrx⟩
      have hreach_x : ReflTransGen (rarc hn r) a (nxt hn x) := hx.tail (Or.inl ⟨rfl, hrx⟩)
      refine ⟨hreach_x, ?_⟩
      cases h : r (nxt hn (nxt hn x))
      · exact absurd ⟨hrx, h⟩ (nosink _ (hreach _ hreach_x))
      · rfl
    have hr : ∀ i, r i = true := fun i => by
      -- every column is `nxt` of some gap
      obtain ⟨j, hj⟩ : ∃ j, nxt hn j = i := by
        obtain ⟨k', hk'⟩ := exists_iter hn i (nxt hn i)
        exact ⟨(nxt hn)^[k'] i, by rw [← Function.iterate_succ_apply' (nxt hn), Function.iterate_succ_apply, hk']⟩
      rw [← hj]; exact (J j).2
    exact ⟨fun i => hreach i (J i).1, fun i => by rw [hr i, hr a]⟩

/-- The four orientations with both cycles: all rungs equal, all gaps `FB` or all `BF`. -/
def bothSet : Finset ((Fin n → Bool) × (Fin n → Bool × Bool)) :=
  (univ : Finset (Bool × Bool)).image fun bc => (fun _ => bc.1, fun _ => if bc.2 then (true, false) else (false, true))

open Classical in
/-- **Lemma 3: `W_{FB} = 4`.** -/
theorem card_Wfb (hn : 0 < n) :
    ((squareFree hn).filter fun p => fwd hn p.1 p.2 ∧ bwd hn p.1 p.2).card = 4 := by
  have hcard : (bothSet : Finset ((Fin n → Bool) × (Fin n → Bool × Bool))).card = 4 := by
    rw [bothSet, Finset.card_image_of_injective]
    · rfl
    · rintro ⟨b, c⟩ ⟨b', c'⟩ h
      simp only [Prod.mk.injEq] at h
      have h1 := congrFun h.1 ⟨0, hn⟩
      have h2 := congrFun h.2 ⟨0, hn⟩
      cases c <;> cases c' <;> simp_all
  rw [← hcard]
  congr 1
  ext ⟨r, g⟩
  simp only [squareFree, Finset.mem_filter, Finset.mem_univ, true_and, bothSet, Finset.mem_image, Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hsf, hf, hb⟩
    have hBB := fwd_noBB hf
    have hFF : ∀ i, g i ≠ (true, true) := fun i h => by
      have := fwd_noBB hb i; unfold revG at this; rw [h] at this; exact this rfl
    have hg : ∀ i, g i = (true, false) ∨ g i = (false, true) := fun i => by
      have := hBB i; have := hFF i
      rcases h : g i with ⟨_ | _, _ | _⟩ <;> simp_all
    by_cases hH : ∃ a, g a = (true, false)
    · obtain ⟨a, ha⟩ := hH
      obtain ⟨h1, h2⟩ := all_FB hn hsf hf hg ha
      exact ⟨r a, true, funext fun i => (h2 i).symm, funext fun i => by simp [h1 i]⟩
    · push Not at hH
      have hL : ∀ i, g i = (false, true) := fun i => (hg i).resolve_left (hH i)
      have hsf' : ∀ i, ¬ dirSquare hn (revR r) (revG g) i := fun i => by rw [dirSquare_rev]; exact hsf i
      have hg' : ∀ i, revG g i = (true, false) ∨ revG g i = (false, true) := fun i => by
        simp [revG, hL i]
      obtain ⟨-, h2⟩ := all_FB hn hsf' hb hg' (a := ⟨0, hn⟩) (by simp [revG, hL])
      refine ⟨r ⟨0, hn⟩, false, funext fun i => ?_, funext fun i => by simp [hL i]⟩
      have := h2 i; simp only [revR, Bool.not_inj_iff] at this; exact this.symm
  · rintro ⟨b, c, rfl, rfl⟩
    refine ⟨fun i h => ?_, ?_, ?_⟩
    · rw [dirSquare_iff] at h; cases b <;> simp at h
    · refine ⟨fun _ => !c, fun i => ?_⟩; cases c <;> simp
    · refine ⟨fun _ => c, fun i => ?_⟩; cases c <;> simp [revR, revG]

end Prism

import LeanProofs.Prism.RingArcs

/-!
# Stanley EC1 supplement 4.7(b): the good rings with a given colouring, arc by arc

Give each vertex `j` its right edge and its label, `y j = (r (nxt j), lab j)`; this is a bijection from rings
`(r, lab)` to assignments `Fin n → Bool × Lab`. For a non-constant colouring `κ` the local rules `LocalR κ` hold iff
every arc satisfies its own rule `ArcK` (`localR_iff_arcs`), where the edge entering an arc and the edge leaving it
are fixed by the colours on either side (`inEdge`, `outEdge`: edges between colour classes run downhill). So the
number of rings satisfying `LocalR κ` is the product over the arcs of the per-arc counts (`card_localR`).
-/

namespace Prism

open Finset

variable {n : ℕ}

/-- The vertex rules of `LocalR`: everything except the edge rule at arc starts. -/
def VRules (hn : 0 < n) (r : Fin n → Bool) (lab : Fin n → Lab) (κ : Fin n → Col) (j : Fin n) : Prop :=
  (κ j = .red → lab j ≠ .L ∧ (¬ inRed hn r κ j → lab j = .H) ∧ (lab j = .H → r j = false ∨ r (nxt hn j) = true)) ∧
  (κ j = .blue → lab j ≠ .H ∧ (¬ outBlue hn r κ j → lab j = .L) ∧
    (lab j = .L → r j = true ∨ r (nxt hn j) = false)) ∧
  (κ j = .grey → lab j = .N)

lemma localR_iff_split (hn : 0 < n) (r : Fin n → Bool) (lab : Fin n → Lab) (κ : Fin n → Col) :
    LocalR hn r lab κ ↔
      (∀ j, κ (prv hn j) ≠ κ j → r j = forced (κ (prv hn j)) (κ j)) ∧ ∀ j, VRules hn r lab κ j := by
  unfold LocalR VRules; exact forall_and

/-- The vertex rules depend only on the colours of the vertex and its two neighbours. -/
lemma vRule_table : ∀ (c cp cn : Col) (e f : Bool) (l : Lab),
    ((c = .red → l ≠ .L ∧ (¬ ((e = true ∧ cp = .red) ∨ (f = false ∧ cn = .red)) → l = .H) ∧
        (l = .H → e = false ∨ f = true)) ∧
      (c = .blue → l ≠ .H ∧ (¬ ((e = false ∧ cp = .blue) ∨ (f = true ∧ cn = .blue)) → l = .L) ∧
        (l = .L → e = true ∨ f = false)) ∧
      (c = .grey → l = .N)) ↔ vRule c (decide (cp ≠ c)) (decide (cn ≠ c)) e f l := by
  intro c cp cn e f l
  cases c <;> cases cp <;> cases cn <;> cases e <;> cases f <;> cases l <;> decide

lemma vRules_iff (hn : 0 < n) (r : Fin n → Bool) (lab : Fin n → Lab) (κ : Fin n → Col) (j : Fin n) :
    VRules hn r lab κ j ↔ vRule (κ j) (decide (κ (prv hn j) ≠ κ j)) (decide (κ (nxt hn j) ≠ κ j))
      (r j) (r (nxt hn j)) (lab j) := by
  rw [← vRule_table]; exact Iff.rfl

variable {hn : 0 < n} {κ : Fin n → Col}

/-- The edge entering the arc at `a`: fixed by the colours on either side. -/
noncomputable def inEdge (a : {a // IsStart hn κ a}) : Bool := forced (κ (prv hn a.val)) (κ a.val)

/-- The edge leaving the arc at `a`. -/
noncomputable def outEdge (a : {a // IsStart hn κ a}) : Bool := forced (κ a.val) (κ ((nxt hn)^[len a] a.val))

lemma iter_succ' (a : Fin n) (k : ℕ) : nxt hn ((nxt hn)^[k] a) = (nxt hn)^[k + 1] a :=
  (Function.iterate_succ_apply' _ _ _).symm

/-- Inside an arc, the left neighbour has another colour exactly at the first vertex. -/
lemma pos_prv (a : {a // IsStart hn κ a}) {k : ℕ} (hk : k < len a) :
    κ (prv hn ((nxt hn)^[k] a.val)) ≠ κ a.val ↔ k = 0 := by
  rcases k with _ | k
  · simpa [IsStart] using a.2
  · rw [← iter_succ', prv_nxt, col_arc a k (by omega)]; simp

/-- Inside an arc, the right neighbour has another colour exactly at the last vertex. -/
lemma pos_nxt (a : {a // IsStart hn κ a}) {k : ℕ} (hk : k < len a) :
    κ (nxt hn ((nxt hn)^[k] a.val)) ≠ κ a.val ↔ k + 1 = len a := by
  rw [iter_succ']
  rcases Nat.lt_or_ge (k + 1) (len a) with h | h
  · rw [col_arc a _ h]; simp; omega
  · have e : k + 1 = len a := by omega
    rw [e]; exact ⟨fun _ => rfl, fun _ => col_end a⟩

lemma vRules_arc (r : Fin n → Bool) (lab : Fin n → Lab) (a : {a // IsStart hn κ a}) {k : ℕ} (hk : k < len a) :
    VRules hn r lab κ ((nxt hn)^[k] a.val) ↔
      vRule (κ a.val) (decide (k = 0)) (decide (k + 1 = len a)) (r ((nxt hn)^[k] a.val))
        (r (nxt hn ((nxt hn)^[k] a.val))) (lab ((nxt hn)^[k] a.val)) := by
  rw [vRules_iff, col_arc a k hk, decide_eq_decide.mpr (pos_prv a hk), decide_eq_decide.mpr (pos_nxt a hk)]

/-- With the entering edge in place, the left edge of vertex `k` of the arc is the ring's edge. -/
lemma leftOf_arc (r : Fin n → Bool) (lab : Fin n → Lab) (a : {a // IsStart hn κ a}) (e : Bool)
    (he : r a.val = e) (k : Fin (len a)) :
    leftOf e (fun k : Fin (len a) => (r (nxt hn ((nxt hn)^[k.val] a.val)), lab ((nxt hn)^[k.val] a.val))) k =
      r ((nxt hn)^[k.val] a.val) := by
  unfold leftOf
  split_ifs with h
  · rw [h, Function.iterate_zero_apply, he]
  · show r (nxt hn ((nxt hn)^[k.val - 1] a.val)) = _
    rw [iter_succ', Nat.sub_add_cancel (by omega)]

variable (hκ : ∃ i j, κ i ≠ κ j)

include hκ in
/-- The vertex before a start `b` ends an arc, and that arc's next start is `b`. -/
lemma arc_before (b : Fin n) (hb : IsStart hn κ b) :
    (nxt hn)^[len ⟨st hκ hn (prv hn b), st_start hκ _⟩] (st hκ hn (prv hn b)) = b ∧
      κ (st hκ hn (prv hn b)) = κ (prv hn b) := by
  set a : {a // IsStart hn κ a} := ⟨st hκ hn (prv hn b), st_start hκ _⟩
  have hk := back_lt hκ (hn := hn) (prv hn b)
  have hj : (nxt hn)^[back hκ hn (prv hn b)] a.val = prv hn b := nxt_back_st hκ _
  have hc : κ (prv hn b) = κ a.val := by rw [← hj]; exact col_arc a _ hk
  have hl : back hκ hn (prv hn b) + 1 = len a := by
    rw [← pos_nxt a hk, hj, nxt_prv, ← hc]; exact fun h => hb h.symm
  refine ⟨?_, hc.symm⟩
  rw [← hl, ← iter_succ', hj, nxt_prv]

include hκ in
/-- The rule for edges entering arcs is the rule for edges leaving arcs. -/
lemma starts_iff (r : Fin n → Bool) :
    (∀ j, κ (prv hn j) ≠ κ j → r j = forced (κ (prv hn j)) (κ j)) ↔
      ∀ a : {a // IsStart hn κ a}, r ((nxt hn)^[len a] a.val) = outEdge a := by
  constructor
  · intro hS a
    have hb := len_start a
    rw [hS _ hb]
    unfold outEdge
    congr 1
    have e : (nxt hn)^[len a] a.val = nxt hn ((nxt hn)^[len a - 1] a.val) := by
      rw [iter_succ', Nat.sub_add_cancel (len_pos a)]
    rw [e, prv_nxt, col_arc a _ (by have := len_pos a; omega)]
  · intro hT j hj
    obtain ⟨h1, h2⟩ := arc_before hκ j hj
    have := hT ⟨st hκ hn (prv hn j), st_start hκ _⟩
    unfold outEdge at this
    simp only at this
    rw [h1, h2] at this
    exact this

include hκ in
/-- **The local rules, arc by arc.** -/
theorem localR_iff_arcs (r : Fin n → Bool) (lab : Fin n → Lab) :
    LocalR hn r lab κ ↔ ∀ a : {a // IsStart hn κ a}, ArcK (κ a.val) true (inEdge a) (outEdge a) (len a)
      (fun k => (r (nxt hn ((nxt hn)^[k.val] a.val)), lab ((nxt hn)^[k.val] a.val))) := by
  rw [localR_iff_split, starts_iff hκ]
  constructor
  · rintro ⟨hT, hV⟩ a k
    have hS := (starts_iff hκ r).2 hT
    refine ⟨?_, fun hl => ?_⟩
    · rw [leftOf_arc r lab a (inEdge a) (hS a.val a.2) k, Bool.true_and]
      exact (vRules_arc r lab a k.isLt).1 (hV _)
    · show r (nxt hn ((nxt hn)^[k.val] a.val)) = outEdge a
      rw [iter_succ', hl]; exact hT a
  · intro h
    have hT : ∀ a : {a // IsStart hn κ a}, r ((nxt hn)^[len a] a.val) = outEdge a := by
      intro a
      have hp := len_pos a
      have := (h a ⟨len a - 1, by omega⟩).2 (by simp only; omega)
      simp only at this
      rwa [iter_succ', Nat.sub_add_cancel hp] at this
    have hS := (starts_iff hκ r).2 hT
    refine ⟨hT, fun j => ?_⟩
    have hk := back_lt hκ (hn := hn) j
    have h1 := (h ⟨st hκ hn j, st_start hκ j⟩ ⟨back hκ hn j, hk⟩).1
    rw [leftOf_arc r lab ⟨st hκ hn j, st_start hκ j⟩ (inEdge ⟨st hκ hn j, st_start hκ j⟩) (hS (st hκ hn j) (st_start hκ j)),
      Bool.true_and] at h1
    have h2 : VRules hn r lab κ ((nxt hn)^[back hκ hn j] (st hκ hn j)) :=
      (vRules_arc r lab ⟨st hκ hn j, st_start hκ j⟩ hk).2 h1
    rwa [nxt_back_st hκ j] at h2

open Classical in
include hκ in
/-- **The good rings with colouring `κ`, counted arc by arc.** -/
theorem card_localR :
    (univ.filter fun p : (Fin n → Bool) × (Fin n → Lab) => LocalR hn p.1 p.2 κ).card =
      ∏ a : {a // IsStart hn κ a}, (univ.filter (ArcK (κ a.val) true (inEdge a) (outEdge a) (len a))).card := by
  have hA := card_arcs hκ (hn := hn) (Y := Bool × Lab) (fun a => ArcK (κ a.val) true (inEdge a) (outEdge a) (len a))
  refine Eq.trans ?_ (hA.trans ?_)
  swap
  · refine Finset.prod_congr rfl fun a _ => ?_
    congr 1; ext z; simp only [Finset.mem_filter]
  refine Finset.card_nbij' (fun p j => (p.1 (nxt hn j), p.2 j))
    (fun y => (fun c => (y (prv hn c)).1, fun j => (y j).2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    exact (localR_iff_arcs hκ p.1 p.2).1 hp
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    rw [localR_iff_arcs hκ]
    simpa only [prv_nxt] using hy
  · intro p _
    ext c
    · simp only [nxt_prv]
    · rfl
  · intro y _
    funext j
    simp only [prv_nxt]

/-- The number of configurations of one arc of colour `c` and `m` vertices (paper: `2·3^(m-2)` for red and blue,
none for a single red or blue vertex, `2^(m-1)` for grey). -/
def arcRing : Col → ℕ → ℕ
  | .grey, m => 2 ^ (m - 1)
  | _, m => if 2 ≤ m then 2 * 3 ^ (m - 2) else 0

lemma card_arc (a : {a // IsStart hn κ a}) :
    (univ.filter (ArcK (κ a.val) true (inEdge a) (outEdge a) (len a))).card = arcRing (κ a.val) (len a) := by
  have hp := len_pos a
  have h1 : κ (prv hn a.val) ≠ κ a.val := a.2
  have h2 : κ ((nxt hn)^[len a] a.val) ≠ κ a.val := col_end a
  unfold inEdge outEdge
  generalize κ (prv hn a.val) = cp at h1 ⊢
  generalize κ ((nxt hn)^[len a] a.val) = cn at h2 ⊢
  generalize κ a.val = c at h1 h2 ⊢
  obtain ⟨m, hm⟩ : ∃ m, len a = m + 1 := ⟨len a - 1, by omega⟩
  rw [hm]
  cases c
  · have e1 : forced cp .red = true := by cases cp <;> simp_all [forced, rank]
    have e2 : forced .red cn = false := by cases cn <;> simp_all [forced, rank]
    rw [e1, e2]
    rcases m with _ | m
    · rw [card_red_one]; rfl
    · rw [card_red]; simp [arcRing]
  · rw [card_grey]; simp [arcRing]
  · have e1 : forced cp .blue = false := by cases cp <;> simp_all [forced, rank]
    have e2 : forced .blue cn = true := by cases cn <;> simp_all [forced, rank]
    rw [e1, e2]
    rcases m with _ | m
    · rw [card_blue_one]; rfl
    · rw [card_blue]; simp [arcRing]

open Classical in
include hκ in
/-- **The rings satisfying the local rules of a non-constant colouring.** -/
theorem card_localR_closed :
    (univ.filter fun p : (Fin n → Bool) × (Fin n → Lab) => LocalR hn p.1 p.2 κ).card =
      ∏ a : {a // IsStart hn κ a}, arcRing (κ a.val) (len a) := by
  rw [card_localR hκ]; exact Finset.prod_congr rfl fun a _ => card_arc a

end Prism

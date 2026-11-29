import LeanProofs.Prism.Good

/-!
# Stanley EC1 supplement 4.7(b): cutting a cycle into colour arcs

For a non-constant colouring `κ` of the cycle `Fin n`, an *arc start* is a position whose left neighbour has a
different colour. Every position lies in exactly one arc: it is `nxt^[k] a` for a unique start `a` and a unique
`k < len a`, where `len a` is the distance from `a` to the next start (`arcEquiv`). So assignments on the cycle are
tuples of assignments on the arcs, and a condition that holds arc by arc is counted arc by arc (`card_arcs`).
This is the note's "everything about a good ring can be read arc by arc".
-/

namespace Prism

variable {n : ℕ} (hn : 0 < n) {α : Type*} [DecidableEq α] (κ : Fin n → α)

/-- A position whose left neighbour has a different colour. -/
def IsStart (j : Fin n) : Prop := κ (prv hn j) ≠ κ j

lemma iterate_nxt_prv (j : Fin n) : ∀ d, (nxt hn)^[d] ((prv hn)^[d] j) = j
  | 0 => rfl
  | d + 1 => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      rw [nxt_prv]; exact iterate_nxt_prv j d
termination_by d => d

lemma iterate_prv_nxt (j : Fin n) : ∀ d, (prv hn)^[d] ((nxt hn)^[d] j) = j
  | 0 => rfl
  | d + 1 => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', prv_nxt]; exact iterate_prv_nxt j d

lemma iterate_nxt_n (a : Fin n) : (nxt hn)^[n] a = a := by
  rw [iter_nxt]; ext; simp [Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

variable {hn κ}

lemma exists_start (hκ : ∃ i j, κ i ≠ κ j) : ∃ a, IsStart hn κ a := by
  by_contra h
  push Not at h
  obtain ⟨i, j, hij⟩ := hκ
  have : ∀ x, κ x = κ i := spread_right hn (P := fun x => κ x = κ i) rfl fun x hx => by
    have := h (nxt hn x); unfold IsStart at this; rw [prv_nxt] at this; push Not at this; rw [← this, hx]
  exact hij ((this i).trans (this j).symm)

lemma exists_back (hκ : ∃ i j, κ i ≠ κ j) (j : Fin n) : ∃ d, IsStart hn κ ((prv hn)^[d] j) := by
  obtain ⟨a, ha⟩ := exists_start hκ
  obtain ⟨k, hk⟩ := exists_iter hn j a
  exact ⟨k, by rw [← hk, iterate_prv_nxt]; exact ha⟩

lemma exists_len {a : Fin n} (ha : IsStart hn κ a) : ∃ d, 0 < d ∧ IsStart hn κ ((nxt hn)^[d] a) :=
  ⟨n, hn, by rw [iterate_nxt_n]; exact ha⟩

open Classical

variable (hκ : ∃ i j, κ i ≠ κ j)

/-- Distance back to the start of the arc. -/
noncomputable def back (hn : 0 < n) (j : Fin n) : ℕ := Nat.find (exists_back (hn := hn) hκ j)

/-- The start of the arc containing `j`. -/
noncomputable def st (hn : 0 < n) (j : Fin n) : Fin n := (prv hn)^[back hκ hn j] j

/-- The length of the arc starting at `a`. -/
noncomputable def len (a : {a // IsStart hn κ a}) : ℕ := Nat.find (exists_len a.2)

lemma st_start (j : Fin n) : IsStart hn κ (st hκ hn j) := Nat.find_spec (exists_back (hn := hn) hκ j)

lemma nxt_back_st (j : Fin n) : (nxt hn)^[back hκ hn j] (st hκ hn j) = j := iterate_nxt_prv hn j _

lemma len_pos (a : {a // IsStart hn κ a}) : 0 < len a := (Nat.find_spec (exists_len a.2)).1

lemma len_start (a : {a // IsStart hn κ a}) : IsStart hn κ ((nxt hn)^[len a] a.val) :=
  (Nat.find_spec (exists_len a.2)).2

lemma not_start_lt (a : {a // IsStart hn κ a}) {i : ℕ} (h0 : 0 < i) (h : i < len a) :
    ¬ IsStart hn κ ((nxt hn)^[i] a.val) := fun hs => Nat.find_min (exists_len a.2) h ⟨h0, hs⟩

lemma back_arc (a : {a // IsStart hn κ a}) {k : ℕ} (hk : k < len a) : back hκ hn ((nxt hn)^[k] a.val) = k := by
  apply le_antisymm
  · exact Nat.find_min' _ (by rw [iterate_prv_nxt]; exact a.2)
  · by_contra hlt; push Not at hlt
    have hs := Nat.find_spec (exists_back (hn := hn) hκ ((nxt hn)^[k] a.val))
    set d := back hκ hn ((nxt hn)^[k] a.val) with hd
    change IsStart hn κ ((prv hn)^[d] ((nxt hn)^[k] a.val)) at hs
    rw [show k = d + (k - d) by omega, Function.iterate_add_apply, iterate_prv_nxt] at hs
    exact not_start_lt a (by omega) (by omega) hs

lemma st_arc (a : {a // IsStart hn κ a}) {k : ℕ} (hk : k < len a) : st hκ hn ((nxt hn)^[k] a.val) = a.val := by
  unfold st; rw [back_arc hκ a hk, iterate_prv_nxt]

lemma back_lt (j : Fin n) : back hκ hn j < len ⟨st hκ hn j, st_start hκ j⟩ := by
  by_contra hle; push Not at hle
  set L := len ⟨st hκ hn j, st_start hκ j⟩
  have hL := len_start ⟨st hκ hn j, st_start hκ j⟩
  have hL0 := len_pos ⟨st hκ hn j, st_start hκ j⟩
  change IsStart hn κ ((nxt hn)^[L] ((prv hn)^[back hκ hn j] j)) at hL
  rw [show back hκ hn j = L + (back hκ hn j - L) by omega, Function.iterate_add_apply, iterate_nxt_prv] at hL
  exact Nat.find_min (exists_back (hn := hn) hκ j) (show back hκ hn j - L < back hκ hn j by omega) hL

/-- **Every position lies in exactly one arc.** -/
noncomputable def arcEquiv : (Σ a : {a // IsStart hn κ a}, Fin (len a)) ≃ Fin n :=
  Equiv.ofBijective (fun x => (nxt hn)^[x.2.val] x.1.val) (by
    constructor
    · rintro ⟨a, k⟩ ⟨a', k'⟩ h
      simp only at h
      have e1 : a = a' := Subtype.ext (by rw [← st_arc hκ a k.isLt, h, st_arc hκ a' k'.isLt])
      subst e1
      have e2 : k.val = k'.val := by rw [← back_arc hκ a k.isLt, h, back_arc hκ a k'.isLt]
      rw [Fin.ext e2]
    · intro j
      exact ⟨⟨⟨st hκ hn j, st_start hκ j⟩, ⟨back hκ hn j, back_lt hκ j⟩⟩, nxt_back_st hκ j⟩)

lemma arcEquiv_apply (a : {a // IsStart hn κ a}) (k : Fin (len a)) :
    arcEquiv hκ ⟨a, k⟩ = (nxt hn)^[k.val] a.val := rfl

include hκ in
/-- **Counting arc by arc.** -/
theorem card_arcs {Y : Type*} [Fintype Y] [DecidableEq Y]
    (P : ∀ a : {a // IsStart hn κ a}, (Fin (len a) → Y) → Prop) :
    (Finset.univ.filter fun y : Fin n → Y => ∀ a, P a (fun k => y ((nxt hn)^[k.val] a.val))).card =
      ∏ a, (Finset.univ.filter (P a)).card := by
  let E : (Fin n → Y) ≃ (∀ a : {a // IsStart hn κ a}, Fin (len a) → Y) :=
    (Equiv.arrowCongr (arcEquiv hκ).symm (Equiv.refl Y)).trans (Equiv.piCurry fun _ _ => Y)
  have hE : ∀ y a k, E y a k = y ((nxt hn)^[k.val] a.val) := by
    intro y a k
    simp only [E, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.refl_apply,
      Function.comp_apply, Equiv.piCurry_apply]
    rfl
  rw [← Fintype.card_subtype]
  simp_rw [← Fintype.card_subtype]
  rw [← Fintype.card_pi]
  refine Fintype.card_congr ((E.subtypeEquiv (p := fun y => ∀ a, P a (fun k => y ((nxt hn)^[k.val] a.val)))
    (q := fun f => ∀ a, P a (f a)) fun y => ?_).trans (Equiv.subtypePiEquivPi))
  have : ∀ a, E y a = fun k => y ((nxt hn)^[k.val] a.val) := fun a => funext (hE y a)
  simp only [this]

/-! ### Colours along an arc -/

variable {hκ}

lemma col_arc (a : {a // IsStart hn κ a}) : ∀ k, k < len a → κ ((nxt hn)^[k] a.val) = κ a.val
  | 0, _ => rfl
  | k + 1, hk => by
      have h := not_start_lt a (by omega) hk
      unfold IsStart at h; push Not at h
      rw [Function.iterate_succ_apply', prv_nxt] at h
      rw [Function.iterate_succ_apply', ← h, col_arc a k (by omega)]

lemma col_end (a : {a // IsStart hn κ a}) : κ ((nxt hn)^[len a] a.val) ≠ κ a.val := by
  have h := len_start a
  unfold IsStart at h
  have e : (nxt hn)^[len a] a.val = nxt hn ((nxt hn)^[len a - 1] a.val) := by
    rw [← Function.iterate_succ_apply' (nxt hn), show (len a - 1).succ = len a by have := len_pos a; omega]
  rw [e, prv_nxt, col_arc a _ (by have := len_pos a; omega)] at h
  rw [e]; exact fun h' => h h'.symm

end Prism

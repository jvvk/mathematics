import LeanProofs.Slit236.DiagLoops

/-!
# Stanley's Problems 236–237: decorated bridges (for 237(d))

A *decorated primitive bridge* is a primitive bridge `p` of length `2j` (its core), a forest of `2j` ordered full
binary trees (its preorder code `x`, `KC`), one tree for each step of the core, and one of four colours for each
internal vertex (`c`). A word of decorated primitive bridges is the same as a bridge with an ordered forest attached
to its steps (`deco_split`): cut the core into primitive bridges, and give each its trees.

* `kc_split`, `kc_prefix`: a forest code of `a + b` trees is a code of `a` trees followed by one of `b` trees, uniquely
  (cut at the first passage to `-a`).
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

/-- A forest code of `a` trees. -/
def IsKC (a : ℕ) (x : List Bool) : Prop :=
  inc pm x = -(a : ℤ) ∧ ∀ t < x.length, -(a : ℤ) < inc pm (x.take t)

lemma mem_KC_iff {n a : ℕ} {x : List Bool} : x ∈ KC n a ↔ x.length = n ∧ IsKC a x := by
  rw [mem_KC, IsKC]; constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h1]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [← h1]; exact h3⟩

/-- **The code of the first `a` trees is determined.** -/
lemma kc_prefix {a : ℕ} {y y' z z' : List Bool} (hy : IsKC a y) (hy' : IsKC a y') (e : y ++ z = y' ++ z') :
    y = y' := by
  have key : ∀ {y y' z z' : List Bool}, IsKC a y → IsKC a y' → y ++ z = y' ++ z' → ¬ y.length < y'.length := by
    intro y y' z z' hy hy' e hlt
    have h1 : (y ++ z).take y.length = y := by simp
    have h2 : (y' ++ z').take y.length = y'.take y.length := List.take_append_of_le_length hlt.le
    rw [e, h2] at h1
    have := hy'.2 y.length hlt
    rw [h1, hy.1] at this; exact lt_irrefl _ this
  have hl : y.length = y'.length := by
    have := key hy hy' e; have := key hy' hy e.symm; omega
  exact (List.append_inj e hl).1

lemma isKC_append {a b : ℕ} {y z : List Bool} (hy : IsKC a y) (hz : IsKC b z) : IsKC (a + b) (y ++ z) := by
  refine ⟨by rw [inc_append, hy.1, hz.1]; push_cast; ring, fun t ht => ?_⟩
  by_cases hty : t < y.length
  · rw [List.take_append, show t - y.length = 0 by omega, List.take_zero, List.append_nil]
    have := hy.2 t hty; push_cast; omega
  · obtain ⟨s, rfl⟩ : ∃ s, t = y.length + s := ⟨t - y.length, by omega⟩
    rw [take_append_add, inc_append, hy.1]
    simp only [List.length_append] at ht
    have := hz.2 s (by omega); push_cast; omega

/-- **Splitting a forest code.** -/
lemma kc_split {a b : ℕ} {x : List Bool} (hx : IsKC (a + b) x) : ∃ y z, IsKC a y ∧ IsKC b z ∧ x = y ++ z := by
  classical
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨[], x, ⟨by simp [inc], fun t ht => by simp at ht⟩, by simpa using hx, rfl⟩
  have hex : ∃ t, inc pm (x.take t) ≤ -(a : ℤ) := ⟨x.length, by rw [List.take_length, hx.1]; push_cast; omega⟩
  set t := Nat.find hex
  have hspec : inc pm (x.take t) ≤ -(a : ℤ) := Nat.find_spec hex
  have hmin : ∀ s < t, -(a : ℤ) < inc pm (x.take s) := fun s hs => by
    have := Nat.find_min hex hs; omega
  have ht0 : t ≠ 0 := by intro h0; rw [h0] at hspec; simp [inc] at hspec; omega
  have htl : t ≤ x.length := Nat.find_min' hex (by rw [List.take_length, hx.1]; push_cast; omega)
  have hval : inc pm (x.take t) = -(a : ℤ) := by
    have hprev := hmin (t - 1) (by omega)
    have hst := inc_take_succ (show t - 1 < x.length by omega)
    rw [show t - 1 + 1 = t by omega] at hst
    rcases pm_eq x[t - 1] with h | h <;> rw [h] at hst <;> omega
  refine ⟨x.take t, x.drop t, ⟨hval, fun s hs => ?_⟩, ⟨?_, fun s hs => ?_⟩, (List.take_append_drop t x).symm⟩
  · rw [List.length_take] at hs
    rw [List.take_take, min_eq_left (by omega)]; exact hmin s (by omega)
  · have := hx.1; rw [← List.take_append_drop t x, inc_append, hval] at this; push_cast at this; linarith
  · rw [List.length_drop] at hs
    have h1 := hx.2 (t + s) (by omega)
    rw [List.take_add, inc_append, hval] at h1; push_cast at h1; linarith

/-! ### Decorated primitive bridges -/

/-- Raw data `(core, forest code, colours)`. -/
abbrev DAtom := List Bool × List Bool × List (Fin 4)

/-- A decorated primitive bridge. -/
def ValidD (a : DAtom) : Prop := ZP pm a.1 ∧ IsKC a.1.length a.2.1 ∧ a.2.2.length = a.2.1.count true

/-- Its size, graded by length: `2 (core semilength + internal vertices)`. -/
def sizeD (a : DAtom) : ℕ := a.1.length + 2 * a.2.2.length

lemma length_code {a : DAtom} (h : ValidD a) : a.2.1.length = a.1.length + 2 * a.2.2.length := by
  have := h.2.1.1; rw [inc_pm_eq, ← h.2.2] at this; omega

open Classical in
/-- Decorated primitive bridges of size `≤ 2N`. -/
noncomputable def DAset (N : ℕ) : Finset DAtom :=
  ((listsOver (univ : Finset Bool) (2 * N)) ×ˢ (listsOver (univ : Finset Bool) (2 * N)) ×ˢ
    (listsOver (univ : Finset (Fin 4)) N)).filter fun a => ValidD a ∧ sizeD a ≤ 2 * N

lemma mem_DAset {N : ℕ} {a : DAtom} : a ∈ DAset N ↔ ValidD a ∧ sizeD a ≤ 2 * N := by
  classical
  simp only [DAset, Finset.mem_filter, Finset.mem_product, mem_listsOver, Finset.mem_univ, implies_true, and_true]
  constructor
  · exact fun h => h.2
  · rintro ⟨hv, hs⟩
    have := length_code hv
    unfold sizeD at hs
    exact ⟨⟨by omega, by omega, by omega⟩, hv, hs⟩

/-- The decorated primitive bridges of size `≤ 2N`, as a finite type. -/
abbrev DA (N : ℕ) := {a : DAtom // a ∈ DAset N}

lemma valid_of {N : ℕ} (a : DA N) : ValidD a.1 := (mem_DAset.1 a.2).1

/-- The core, forest and colours of a word. -/
def Bw {N : ℕ} (u : List (DA N)) : List Bool := (u.map fun a => a.1.1).flatten
def Xw {N : ℕ} (u : List (DA N)) : List Bool := (u.map fun a => a.1.2.1).flatten
def Cw {N : ℕ} (u : List (DA N)) : List (Fin 4) := (u.map fun a => a.1.2.2).flatten

/-- Size and core semilength of a word. -/
def sizeW {N : ℕ} (u : List (DA N)) : ℕ := (u.map fun a => sizeD a.1).sum

lemma Bw_zp {N : ℕ} (u : List (DA N)) : ∀ p ∈ u.map (fun a => a.1.1), ZP pm p := by
  intro p hp; obtain ⟨a, _, rfl⟩ := List.mem_map.1 hp; exact (valid_of a).1

lemma Bw_closed {N : ℕ} (u : List (DA N)) : inc pm (Bw u) = 0 := inc_flatten_zp _ (Bw_zp u)

lemma zeros_Bw {N : ℕ} (u : List (DA N)) : zeros pm (Bw u) = u.length := by
  rw [Bw, zeros_flatten _ (Bw_zp u), List.length_map]

lemma Xw_kc {N : ℕ} : ∀ u : List (DA N), IsKC (Bw u).length (Xw u)
  | [] => ⟨by simp [Xw, Bw, inc], fun t ht => by simp [Xw] at ht⟩
  | a :: u => by
    have h := isKC_append (valid_of a).2.1 (Xw_kc u)
    simp only [Bw, Xw, List.map_cons, List.flatten_cons, List.length_append] at h ⊢
    exact h

lemma Cw_length {N : ℕ} : ∀ u : List (DA N), (Cw u).length = (Xw u).count true
  | [] => by simp [Cw, Xw]
  | a :: u => by
    have := Cw_length u; have h := (valid_of a).2.2
    simp only [Cw, Xw, List.map_cons, List.flatten_cons, List.length_append, List.count_append] at this ⊢
    omega

lemma sizeW_eq {N : ℕ} : ∀ u : List (DA N), sizeW u = (Bw u).length + 2 * (Cw u).length
  | [] => by simp [sizeW, Bw, Cw]
  | a :: u => by
    have := sizeW_eq u
    simp only [sizeW, Bw, Cw, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, sizeD] at this ⊢
    omega

/-- **A word of decorated primitive bridges is determined by its core, forest and colours.** -/
lemma deco_injective {N : ℕ} : ∀ u v : List (DA N), Bw u = Bw v → Xw u = Xw v → Cw u = Cw v → u = v
  | [], [], _, _, _ => rfl
  | [], b :: v, h, _, _ => by
    exfalso; have := (valid_of b).1.1; simp only [Bw, List.map_cons, List.flatten_cons, List.map_nil,
      List.flatten_nil] at h; exact this (List.append_eq_nil_iff.1 h.symm).1
  | a :: u, [], h, _, _ => by
    exfalso; have := (valid_of a).1.1; simp only [Bw, List.map_cons, List.flatten_cons, List.map_nil,
      List.flatten_nil] at h; exact this (List.append_eq_nil_iff.1 h).1
  | a :: u, b :: v, h1, h2, h3 => by
    simp only [Bw, Xw, Cw, List.map_cons, List.flatten_cons] at h1 h2 h3
    have hp := zp_prefix (valid_of a).1 (valid_of b).1 h1
    have hx := kc_prefix (valid_of a).2.1 (by rw [hp]; exact (valid_of b).2.1) h2
    have hc : a.1.2.2 = b.1.2.2 := (List.append_inj h3 (by rw [(valid_of a).2.2, (valid_of b).2.2, hx])).1
    have hab : a = b := Subtype.ext (Prod.ext hp (Prod.ext hx hc))
    subst hab
    rw [deco_injective u v (List.append_cancel_left h1) (List.append_cancel_left h2) (List.append_cancel_left h3)]

/-- **Every bridge with an attached coloured forest is a word of decorated primitive bridges.** -/
lemma exists_deco : ∀ (ps : List (List Bool)), (∀ p ∈ ps, ZP pm p) → ∀ (X : List Bool) (Cl : List (Fin 4)),
    IsKC (ps.map List.length).sum X → Cl.length = X.count true →
    ∃ L : List DAtom, (∀ a ∈ L, ValidD a) ∧ L.map (fun a => a.1) = ps ∧ (L.map fun a => a.2.1).flatten = X ∧
      (L.map fun a => a.2.2).flatten = Cl
  | [], _, X, Cl, hX, hC => by
    refine ⟨[], by simp, rfl, ?_, ?_⟩
    · simp only [List.map_nil, List.sum_nil] at hX
      simp only [List.map_nil, List.flatten_nil]
      by_contra hne
      have := hX.2 0 (List.length_pos_of_ne_nil (Ne.symm hne)); simp [inc] at this
    · have hX0 : X = [] := by
        simp only [List.map_nil, List.sum_nil] at hX
        by_contra hne
        have := hX.2 0 (List.length_pos_of_ne_nil hne); simp [inc] at this
      subst hX0; simp at hC; simp [hC]
  | p :: ps, hps, X, Cl, hX, hC => by
    simp only [List.map_cons, List.sum_cons] at hX
    obtain ⟨y, z, hy, hz, rfl⟩ := kc_split hX
    obtain ⟨L, hL1, hL2, hL3, hL4⟩ := exists_deco ps (fun q hq => hps q (by simp [hq])) z
      (Cl.drop (y.count true)) hz (by rw [List.length_drop, hC, List.count_append]; omega)
    refine ⟨(p, y, Cl.take (y.count true)) :: L, fun a ha => ?_, by simp [hL2], by simp [hL3], by simp [hL4]⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · refine ⟨hps p (by simp), hy, ?_⟩
      simp only [List.length_take]; rw [hC, List.count_append]; omega
    · exact hL1 a ha

lemma sizeD_le (L : List DAtom) (a : DAtom) (ha : a ∈ L) : sizeD a ≤ (L.map sizeD).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem ha)

lemma sizeD_sum : ∀ L : List DAtom, (L.map sizeD).sum = ((L.map fun a => a.1).map List.length).sum +
    2 * ((L.map fun a => a.2.2).flatten).length
  | [] => by simp
  | a :: L => by
    have := sizeD_sum L
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, sizeD] at this ⊢
    omega

/-- **Counting words by atoms**: `#{words of k decorated primitive bridges, size 2n, core semilength i}`
`= #{bridges of length 2i with k returns} · #{forests of 2i trees, n - i internal vertices} · 4^(n-i)`. -/
theorem card_deco (N n i k : ℕ) (hn : n ≤ N) (hi : i ≤ n) :
    ((AW (DA N) k).filter fun u => sizeW u = 2 * n ∧ (Bw u).length = 2 * i).card =
      (BR (2 * i) k).card * (KC (2 * n) (2 * i)).card * 4 ^ (n - i) := by
  classical
  have h4 : (4 : ℕ) ^ (n - i) = (AW (Fin 4) (n - i)).card := by rw [card_AW_nat, Fintype.card_fin]
  rw [h4, ← Finset.card_product, ← Finset.card_product]
  refine Finset.card_bij (fun u _ => ((Bw u, Xw u), Cw u)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, mem_AW] at hu
    obtain ⟨hl, hs, hb⟩ := hu
    have hsz := sizeW_eq u
    have hkc := Xw_kc u
    have hcl := Cw_length u
    have hxl : (Xw u).length = 2 * n := by
      have := hkc.1; rw [inc_pm_eq, ← hcl, hb] at this; omega
    simp only [Finset.mem_product, mem_BR, mem_KC_iff, mem_AW]
    refine ⟨⟨⟨hb, Bw_closed u, by rw [zeros_Bw, hl]⟩, ⟨hxl, by rw [← hb]; exact hkc⟩⟩, by omega⟩
  · intro u hu v hv h
    simp only [Prod.mk.injEq] at h
    exact deco_injective u v h.1.1 h.1.2 h.2
  · rintro ⟨⟨B, X⟩, Cl⟩ hp
    simp only [Finset.mem_product, mem_BR, mem_KC_iff, mem_AW] at hp
    obtain ⟨⟨⟨hBl, hBc, hBz⟩, ⟨hXl, hX⟩⟩, hCl⟩ := hp
    obtain ⟨ps, hps, rfl⟩ := exists_zpieces _ B rfl hBc
    have hsum : (ps.map List.length).sum = 2 * i := by rw [← List.length_flatten, hBl]
    have hcount : Cl.length = X.count true := by
      have := hX.1; rw [inc_pm_eq, hXl] at this; omega
    obtain ⟨L, hL1, hL2, hL3, hL4⟩ := exists_deco ps hps X Cl (by rw [hsum]; exact hX) hcount
    have hsize : (L.map sizeD).sum = 2 * n := by
      rw [sizeD_sum, hL2, hL4, hsum, hCl]; omega
    have hmem : ∀ a ∈ L, a ∈ DAset N := fun a ha =>
      mem_DAset.2 ⟨hL1 a ha, by have := sizeD_le L a ha; omega⟩
    set u : List (DA N) := L.attach.map fun a => ⟨a.1, hmem a.1 a.2⟩
    have hval : u.map Subtype.val = L := by
      simp only [u, List.map_map, Function.comp_def]; exact List.attach_map_subtype_val L
    have hB : Bw u = ps.flatten := by
      rw [Bw, show (fun a : DA N => a.1.1) = (fun a : DAtom => a.1) ∘ Subtype.val from rfl, ← List.map_map, hval,
        hL2]
    have hXu : Xw u = X := by
      rw [Xw, show (fun a : DA N => a.1.2.1) = (fun a : DAtom => a.2.1) ∘ Subtype.val from rfl, ← List.map_map,
        hval, hL3]
    have hCu : Cw u = Cl := by
      rw [Cw, show (fun a : DA N => a.1.2.2) = (fun a : DAtom => a.2.2) ∘ Subtype.val from rfl, ← List.map_map,
        hval, hL4]
    have hSu : sizeW u = 2 * n := by
      rw [sizeW, show (fun a : DA N => sizeD a.1) = sizeD ∘ Subtype.val from rfl, ← List.map_map, hval, hsize]
    refine ⟨u, ?_, by rw [hB, hXu, hCu]⟩
    rw [Finset.mem_filter, mem_AW]
    have hlen : u.length = ps.length := by
      have h1 := congrArg List.length hval; rw [List.length_map] at h1
      rw [h1, ← hL2, List.length_map]
    refine ⟨by rw [hlen, ← zeros_flatten ps hps, hBz], hSu, by rw [hB, hBl]⟩

end Slit236

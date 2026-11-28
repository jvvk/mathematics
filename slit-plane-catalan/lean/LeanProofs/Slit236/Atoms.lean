import LeanProofs.Slit236.Lemma6
import LeanProofs.Slit236.Lemma4iiCoeff

/-!
# Stanley's Problems 236–237: bilateral atoms

A walk returning to height `0` is cut at its visits to height `0` into *zero-free pieces*: nonempty, height `0` at the
end and nonzero in between (`ZP`), uniquely (`zpieces_unique`, `exists_zpieces`), and the number of pieces is the
number of visits (`zeros_flatten`). For square walks the zero-free pieces are the note's bilateral atoms: a single
`E` or `W`, or an arch above or below the axis. `BA N` is the finite class of bilateral atoms of size `≤ N`, with
size the length, increment the horizontal displacement and sign `+1`.

**`sum_atoms`**: for words of size `m ≤ N`, summing over words of `k` atoms with weight `1/k` is summing over walks
with weight `1/zeros`. In particular the cyclic weights of `BA N` are the `c_s(m, i)` of Lemma 6 (`cyc_BA`).
-/

set_option linter.unusedSectionVars false

namespace Slit236

open Finset

section ZeroSplit

variable {γ : Type*} {f : γ → ℤ}

variable (f) in
/-- A zero-free piece. -/
def ZP (p : List γ) : Prop := p ≠ [] ∧ inc f p = 0 ∧ ∀ k, 0 < k → k < p.length → inc f (p.take k) ≠ 0

lemma zp_prefix {p p' r r' : List γ} (hp : ZP f p) (hp' : ZP f p') (e : p ++ r = p' ++ r') : p = p' := by
  have key : ∀ {a b c d : List γ}, ZP f a → ZP f b → a ++ c = b ++ d → ¬ a.length < b.length := by
    intro a b c d ha hb e hlt
    have h1 : (a ++ c).take a.length = a := by simp
    have h2 : (b ++ d).take a.length = b.take a.length := List.take_append_of_le_length hlt.le
    rw [e, h2] at h1
    have hne := hb.2.2 a.length (List.length_pos_of_ne_nil ha.1) hlt
    rw [h1, ha.2.1] at hne
    exact hne rfl
  have hl : p.length = p'.length := by
    have := key hp hp' e; have := key hp' hp e.symm; omega
  exact (List.append_inj e hl).1

lemma zpieces_unique : ∀ ps ps' : List (List γ), (∀ p ∈ ps, ZP f p) → (∀ p ∈ ps', ZP f p) →
    ps.flatten = ps'.flatten → ps = ps'
  | [], [], _, _, _ => rfl
  | [], p' :: _, _, h', e => by
    exfalso; have := (h' p' (by simp)).1; simp at e; exact this e.1
  | p :: _, [], h, _, e => by
    exfalso; have := (h p (by simp)).1; simp at e; exact this e.1
  | p :: ps, p' :: ps', h, h', e => by
    simp only [List.flatten_cons] at e
    have hpp := zp_prefix (h p (by simp)) (h' p' (by simp)) e
    subst hpp
    rw [zpieces_unique ps ps' (fun q hq => h q (by simp [hq])) (fun q hq => h' q (by simp [hq]))
      (List.append_cancel_left e)]

lemma exists_zpieces : ∀ n (w : List γ), w.length = n → inc f w = 0 →
    ∃ ps : List (List γ), (∀ p ∈ ps, ZP f p) ∧ ps.flatten = w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn hw
  by_cases hne : w = []
  · subst hne; exact ⟨[], by simp, rfl⟩
  have hex : ∃ k, 0 < k ∧ inc f (w.take k) = 0 := ⟨w.length, List.length_pos_of_ne_nil hne, by simpa using hw⟩
  classical
  set k := Nat.find hex with hk
  have hkspec := Nat.find_spec hex
  have hkle : k ≤ w.length := Nat.find_min' hex ⟨List.length_pos_of_ne_nil hne, by simpa using hw⟩
  have hzp : ZP f (w.take k) := by
    refine ⟨?_, hkspec.2, fun j hj hjk => ?_⟩
    · intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h <;> [omega; exact hne h]
    · rw [List.length_take] at hjk
      rw [List.take_take, min_eq_left (by omega)]
      exact fun h => Nat.find_min hex (show j < k by omega) ⟨hj, h⟩
  have hrest : inc f (w.drop k) = 0 := by
    have e := List.take_append_drop k w
    have := hw
    rw [← e, inc_append, hkspec.2, zero_add] at this
    exact this
  obtain ⟨ps, hps, hflat⟩ := ih (w.drop k).length (by rw [List.length_drop]; omega) _ rfl hrest
  exact ⟨w.take k :: ps, fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hzp
    · exact hps p hp, by rw [List.flatten_cons, hflat, List.take_append_drop]⟩

lemma zc_zero_zp {p : List γ} (h : ZP f p) : zc f 0 p = 1 := by
  unfold zc
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext t
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, h0⟩
    by_contra hne
    exact h.2.2 t (by omega) ht h0
  · rintro rfl
    exact ⟨List.length_pos_of_ne_nil h.1, by simp [inc]⟩

lemma inc_flatten_zp : ∀ ps : List (List γ), (∀ p ∈ ps, ZP f p) → inc f ps.flatten = 0
  | [], _ => by simp [inc]
  | p :: ps, h => by
    rw [List.flatten_cons, inc_append, (h p (by simp)).2.1, inc_flatten_zp ps fun q hq => h q (by simp [hq])]
    simp

/-- **The number of pieces is the number of visits to height `0`.** -/
lemma zeros_flatten : ∀ ps : List (List γ), (∀ p ∈ ps, ZP f p) → zeros f ps.flatten = ps.length
  | [], _ => by simp [zeros]
  | p :: ps, h => by
    have hp := h p (by simp)
    rw [List.flatten_cons, zeros_eq_zc, zc_append, zc_zero_zp hp, hp.2.1, sub_zero, ← zeros_eq_zc,
      zeros_flatten ps fun q hq => h q (by simp [hq]), List.length_cons, add_comm]

end ZeroSplit

/-! ### The class of bilateral atoms of size at most `N` -/

open Classical in
/-- Bilateral atoms of size `≤ N`. -/
noncomputable def BAset (N : ℕ) : Finset (List Step) :=
  ((range (N + 1)).biUnion fun n => AW Step n).filter (ZP hv)

lemma mem_BAset {N : ℕ} {w : List Step} : w ∈ BAset N ↔ w.length ≤ N ∧ ZP hv w := by
  classical
  simp only [BAset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_AW]
  constructor
  · rintro ⟨⟨n, hn, rfl⟩, h⟩; exact ⟨by omega, h⟩
  · rintro ⟨hl, h⟩; exact ⟨⟨w.length, by omega, rfl⟩, h⟩

/-- The bilateral atoms of size `≤ N`, as a finite type. -/
abbrev BA (N : ℕ) := {w : List Step // w ∈ BAset N}

/-- Size of an atom: its length. -/
def szB {N : ℕ} (a : BA N) : ℕ := a.1.length

/-- Increment of an atom: its horizontal displacement. -/
def incB {N : ℕ} (a : BA N) : ℤ := inc hd a.1

/-- The walk of a word of atoms. -/
def flat {N : ℕ} (u : List (BA N)) : List Step := (u.map Subtype.val).flatten

lemma zp_of_mem {N : ℕ} (a : BA N) : ZP hv a.1 := (mem_BAset.1 a.2).2

lemma szB_pos {N : ℕ} (a : BA N) : 1 ≤ szB a :=
  List.length_pos_of_ne_nil (zp_of_mem a).1

lemma sz_flat {N : ℕ} (u : List (BA N)) : sz szB u = (flat u).length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [sz, flat, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append] at ih ⊢
                   rw [ih]; rfl

lemma inc_flat {N : ℕ} (u : List (BA N)) : inc incB u = inc hd (flat u) := by
  induction u with
  | nil => simp [inc, flat]
  | cons a u ih =>
    simp only [flat, List.map_cons, List.flatten_cons, inc_append] at ih ⊢
    rw [inc_cons, ih]; rfl

lemma flat_zp {N : ℕ} (u : List (BA N)) : ∀ p ∈ u.map Subtype.val, ZP hv p := by
  intro p hp
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hp
  exact zp_of_mem a

lemma flat_closed {N : ℕ} (u : List (BA N)) : inc hv (flat u) = 0 := inc_flatten_zp _ (flat_zp u)

lemma zeros_flat {N : ℕ} (u : List (BA N)) : zeros hv (flat u) = u.length := by
  rw [flat, zeros_flatten _ (flat_zp u), List.length_map]

lemma flat_injective {N : ℕ} : Function.Injective (flat (N := N)) := by
  intro u u' h
  have := zpieces_unique _ _ (flat_zp u) (flat_zp u') h
  exact List.map_injective_iff.2 Subtype.val_injective this

/-- Every walk of length `m ≤ N` returning to the axis is a word of atoms of size `≤ N`. -/
lemma exists_flat {N : ℕ} {w : List Step} (hl : w.length ≤ N) (hw : inc hv w = 0) :
    ∃ u : List (BA N), flat u = w := by
  obtain ⟨ps, hps, rfl⟩ := exists_zpieces _ w rfl hw
  have hmem : ∀ p ∈ ps, p ∈ BAset N := by
    intro p hp
    refine mem_BAset.2 ⟨le_trans ?_ hl, hps p hp⟩
    rw [List.length_flatten]
    exact List.le_sum_of_mem (List.mem_map_of_mem hp)
  refine ⟨ps.attach.map fun p => ⟨p.1, hmem p.1 p.2⟩, ?_⟩
  simp only [flat, List.map_map]
  congr 1
  conv_rhs => rw [← List.attach_map_subtype_val ps]
  rfl

/-- **Words of atoms and walks**: `∑_k (1/k) ∑_{u, k atoms, size m} g(walk u) = ∑_{walks w} g(w)/zeros(w)`. -/
theorem sum_atoms (N m : ℕ) (hm : m ≤ N) (g : List Step → ℚ) :
    ∑ k ∈ range (m + 1), (k : ℚ)⁻¹ * ∑ u ∈ AW (BA N) k, (if sz szB u = m then g (flat u) else 0) =
      ∑ w ∈ CW hv m, g w / zeros hv w := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := zeros hv) (t := range (m + 1))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun u _ => flat u) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter, mem_AW] at hu
      rw [Finset.mem_filter, mem_CW, ← sz_flat, hu.2, zeros_flat, hu.1]
      exact ⟨⟨rfl, flat_closed u⟩, rfl⟩
    · intro u _ u' _ h; exact flat_injective h
    · intro w hw
      rw [Finset.mem_filter, mem_CW] at hw
      obtain ⟨u, rfl⟩ := exists_flat (N := N) (by rw [hw.1.1]; exact hm) hw.1.2
      refine ⟨u, ?_, rfl⟩
      rw [Finset.mem_filter, mem_AW, sz_flat, hw.1.1, ← zeros_flat, hw.2]
      exact ⟨rfl, rfl⟩
    · intro u hu
      rw [Finset.mem_filter, mem_AW] at hu
      rw [zeros_flat, hu.1]; ring
  · intro w hw
    rw [Finset.mem_range, Nat.lt_succ_iff, ← (mem_CW.1 hw).1, zeros_eq_zc]
    exact zc_le_length 0 w

/-- **The cyclic weights of bilateral atoms are the `c_s(m, i)` of Lemma 6.** -/
theorem cyc_BA (N m : ℕ) (hm : m ≤ N) (i : ℤ) : cyc incB szB (fun _ : BA N => (1 : ℚ)) m i = cs m i := by
  rw [cyc, cs]
  have h := sum_atoms N m hm (fun w => if inc hd w = i then 1 else 0)
  rw [Finset.sum_filter]
  rw [show (∑ w ∈ CW hv m, if inc hd w = i then ((zeros hv w : ℕ) : ℚ)⁻¹ else 0) =
      ∑ w ∈ CW hv m, (if inc hd w = i then (1 : ℚ) else 0) / zeros hv w from
    Finset.sum_congr rfl fun w _ => by split_ifs <;> simp, ← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sgw, List.map_const', List.prod_replicate, one_pow, inc_flat]
  by_cases h1 : sz szB u = m <;> by_cases h2 : inc hd (flat u) = i <;> simp [h1, h2]

end Slit236

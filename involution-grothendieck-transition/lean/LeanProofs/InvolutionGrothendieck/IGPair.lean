import Mathlib
import LeanProofs.InvolutionGrothendieck.IGValid

set_option maxHeartbeats 5000000

open IGF

namespace IG

def pairUp (y : Inv) (p r : ℕ) : Inv := upd y [(p, r), (r, p)]

theorem ev_upd {z : Inv} {ps : List (ℕ × ℕ)} {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ z.length) :
    ev (upd z ps) a = (match lk a ps with | some v => v | none => ev z a) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hk : k < z.length := by omega
  rcases h : lk (k + 1) ps with _ | v <;>
    simp [ev, upd, List.getD_eq_getElem?_getD, hk, h]

theorem pair_ev_ext {N : ℕ} {z z' : Inv} (h1 : z.length = N) (h2 : z'.length = N)
    (h : ∀ a, 1 ≤ a → a ≤ N → ev z a = ev z' a) : z = z' := by
  apply List.ext_getElem (by omega)
  intro i hi hi'
  have e1 : ev z (i + 1) = z[i] := by
    simp [ev, List.getD_eq_getElem?_getD, hi]
  have e2 : ev z' (i + 1) = z'[i] := by
    simp [ev, List.getD_eq_getElem?_getD, hi']
  rw [← e1, ← e2]
  exact h (i + 1) (by omega) (by omega)

theorem ev_pairUp {y : Inv} {N p r a : ℕ} (hy : y ∈ allInvs N) (hpr : p ≠ r)
    (h1 : 1 ≤ a) (h2 : a ≤ N) :
    ev (pairUp y p r) a = if a = p then r else if a = r then p else ev y a := by
  rw [pairUp, ev_upd h1 (by rw [mem_allInvs_length hy]; exact h2)]
  by_cases hap : a = p
  · subst hap; simp [lk]
  · by_cases har : a = r
    · subst har; simp [lk, hap, hpr, hpr.symm]
    · simp [lk, hap, har, Ne.symm hap, Ne.symm har]

theorem pairUp_length {y : Inv} {N : ℕ} (hy : y ∈ allInvs N) (p r : ℕ) :
    (pairUp y p r).length = N := by
  simp [pairUp, upd, mem_allInvs_length hy]

theorem pairUp_mem {y : Inv} {N p r : ℕ} (hy : y ∈ allInvs N) (hp1 : 1 ≤ p) (hpr : p < r)
    (hrN : r ≤ N) (hyp : ev y p = p) (hyr : ev y r = r) : pairUp y p r ∈ allInvs N := by
  have hne : p ≠ r := by omega
  have hv : ∀ a, 1 ≤ a → a ≤ N → ev (pairUp y p r) a
      = if a = p then r else if a = r then p else ev y a :=
    fun a h1 h2 => ev_pairUp hy hne h1 h2
  have e_p : ev (pairUp y p r) p = r := by
    rw [hv p hp1 (by omega)]; simp
  have e_r : ev (pairUp y p r) r = p := by
    rw [hv r (by omega) hrN]; simp [hne.symm]
  apply mem_allInvs_of (pairUp_length hy p r)
  · intro i h1 h2
    rw [hv i h1 h2]
    split_ifs with h3 h4
    · omega
    · omega
    · exact ev_range hy h1 h2
  · intro i h1 h2
    by_cases hip : i = p
    · have : ev (pairUp y p r) i = r := by rw [hip]; exact e_p
      rw [this, e_r, hip]
    · by_cases hir : i = r
      · have : ev (pairUp y p r) i = p := by rw [hir]; exact e_r
        rw [this, hir, e_p]
      · have e : ev (pairUp y p r) i = ev y i := by
          rw [hv i h1 h2, if_neg hip, if_neg hir]
        have hinv := ev_invol hy h1 h2
        have hr := ev_range hy h1 h2
        have n1 : ev y i ≠ p := by
          intro h; rw [h, hyp] at hinv; exact hip hinv.symm
        have n2 : ev y i ≠ r := by
          intro h; rw [h, hyr] at hinv; exact hir hinv.symm
        rw [e, hv _ hr.1 hr.2, if_neg n1, if_neg n2, hinv]

theorem tau_eq_pairUp {y : Inv} {p r : ℕ} (hpr : p < r)
    (hyp : ev y p = p) (hyr : ev y r = r) : tau y p r = pairUp y p r := by
  have hne : p ≠ r := by omega
  have hle : p ≤ r := by omega
  have hd : [p, r, p, r].dedup = [p, r] := by
    first
    | simp [List.dedup_cons_of_mem, List.dedup_cons_of_notMem, hne]
    | simp [List.dedup, List.pwFilter, hne, hne.symm]
  have hs : ([p, r] : List ℕ).insertionSort (· ≤ ·) = [p, r] := by
    simp [List.insertionSort, List.orderedInsert, hle]
  simp [tau, hyp, hyr, hd, hs, pairUp]

theorem pair_ev_susL {N d : ℕ} {u : Inv} {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ N) :
    ev (susL N d u) a = sv d (ev u (sv d a)) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hk : k < N := by omega
  simp [ev, susL, List.getD_eq_getElem?_getD, hk]

theorem theta_pairUp {y : Inv} {N d r : ℕ} (hy : y ∈ allInvs N) (hd : 1 ≤ d)
    (hdr : d + 1 < r) (hrN : r ≤ N) (hyd : ev y d = d) (hyd1 : ev y (d + 1) = d + 1)
    (hyr : ev y r = r) : theta N d (pairUp y d r) = pairUp y (d + 1) r := by
  have hne : d ≠ r := by omega
  have hne' : d + 1 ≠ r := by omega
  have hu0 : ev (pairUp y d r) d = r := by
    rw [ev_pairUp hy hne (by omega) (by omega)]; simp
  have hu1 : ev (pairUp y d r) (d + 1) = d + 1 := by
    rw [ev_pairUp hy hne (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
    exact hyd1
  have hur : ev (pairUp y d r) r = d := by
    rw [ev_pairUp hy hne (by omega) (by omega), if_neg (by omega), if_pos rfl]
  have hsd : sv d d = d + 1 := by simp [sv]
  have hsd1 : sv d (d + 1) = d := by simp [sv]
  have hsr : sv d r = r := by
    unfold sv
    rw [if_neg (by omega), if_neg (by omega)]
  have hne2 : susL N d (pairUp y d r) ≠ pairUp y d r := by
    intro h
    have e1 : ev (susL N d (pairUp y d r)) d = d := by
      rw [pair_ev_susL (by omega) (by omega), hsd, hu1, hsd1]
    rw [h] at e1
    omega
  unfold theta
  rw [if_neg hne2]
  apply pair_ev_ext (N := N)
  · simp [susL]
  · exact pairUp_length hy _ _
  · intro a h1 h2
    rw [pair_ev_susL h1 h2, ev_pairUp hy hne' h1 h2]
    by_cases ha : a = d
    · rw [ha, hsd, hu1, hsd1, if_neg (by omega), if_neg (by omega), hyd]
    · by_cases ha1 : a = d + 1
      · rw [ha1, hsd1, hu0, hsr, if_pos rfl]
      · by_cases ha2 : a = r
        · rw [ha2, hsr, hur, hsd, if_neg (by omega), if_pos rfl]
        · have hs : sv d a = a := by simp [sv, ha, ha1]
          rw [hs, ev_pairUp hy hne h1 h2, if_neg ha, if_neg ha2,
            if_neg ha1, if_neg ha2]
          have hinv := ev_invol hy h1 h2
          have n1 : ev y a ≠ d := by
            intro h; rw [h, hyd] at hinv; omega
          have n2 : ev y a ≠ d + 1 := by
            intro h; rw [h, hyd1] at hinv; omega
          simp [sv, n1, n2]

#print axioms pairUp_mem
#print axioms tau_eq_pairUp
#print axioms theta_pairUp

end IG

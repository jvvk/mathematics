import Mathlib

/-!
# Stanley's Problems 236–237: cutting a sequence at its record minima (the engine of Lemma 3, cycle sorting)

Items carry distinct keys. A *cycle* here is a nonempty list whose first item has the least key. Cutting a sequence in
front of every item whose key is smaller than all keys before it (a record minimum) gives cycles whose first keys
decrease; conversely, concatenating cycles with decreasing first keys and cutting again recovers them. This is the
inverse pair of the note's Lemma 3(i), applied to the pieces of a word between its visits to height `0`.
-/

namespace Slit236

variable {β : Type*} (key : β → ℕ)

/-- A cycle: a nonempty list whose head has the least key. -/
def IsCyc (c : List β) : Prop := ∃ h t, c = h :: t ∧ ∀ y ∈ t, key h < key y

/-- The head key of a nonempty list (`0` for the empty list). -/
def hkey (c : List β) : ℕ := match c with
  | [] => 0
  | h :: _ => key h

/-- Cut in front of every record minimum. -/
def cut : List β → List (List β)
  | [] => []
  | x :: xs => (x :: xs.takeWhile (fun y => decide (key x < key y))) ::
      cut (xs.dropWhile (fun y => decide (key x < key y)))
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := List.length_dropWhile_le (fun y => decide (key x < key y)) xs
  omega

lemma flatten_cut : ∀ l : List β, (cut key l).flatten = l
  | [] => by simp [cut]
  | x :: xs => by
    rw [cut, List.flatten_cons, flatten_cut, List.cons_append, List.takeWhile_append_dropWhile]
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := List.length_dropWhile_le (fun y => decide (key x < key y)) xs
  omega

lemma isCyc_cut : ∀ l : List β, ∀ c ∈ cut key l, IsCyc key c
  | [] => by simp [cut]
  | x :: xs => by
    intro c hc
    rw [cut, List.mem_cons] at hc
    rcases hc with rfl | hc
    · refine ⟨x, _, rfl, fun y hy => ?_⟩
      have := List.mem_takeWhile_imp hy
      simpa using this
    · exact isCyc_cut _ c hc
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := List.length_dropWhile_le (fun y => decide (key x < key y)) xs
  omega

/-- With distinct keys, the head keys of the cycles decrease. -/
lemma chain_cut : ∀ l : List β, (l.map key).Nodup →
    List.IsChain (fun c d => hkey key d < hkey key c) (cut key l)
  | [] => by simp [cut]
  | x :: xs => by
    intro hnd
    rw [cut]
    set rest := xs.dropWhile (fun y => decide (key x < key y)) with hrest
    have hsub : rest.Sublist xs := List.dropWhile_sublist _
    have hnd' : (rest.map key).Nodup := ((hsub.map key).nodup) (List.nodup_cons.1 hnd).2
    have ih := chain_cut rest hnd'
    cases hr : rest with
    | nil => rw [cut]; exact List.isChain_singleton _
    | cons y ys =>
      rw [hr] at ih
      rw [cut] at ih ⊢
      refine List.IsChain.cons_cons ?_ ih
      simp only [hkey]
      -- `y` is the first item failing `key x < key y`, and keys are distinct
      have hy : ¬ key x < key y := by
        have := List.head_dropWhile_not (fun y => decide (key x < key y)) (l := xs) (by rw [← hrest, hr]; simp)
        simp only [← hrest, hr, List.head_cons] at this
        simpa using this
      have hne : key y ≠ key x := by
        intro e
        have hyx : y ∈ xs := hsub.subset (by rw [hr]; simp)
        exact (List.nodup_cons.1 hnd).1 (by rw [List.mem_map]; exact ⟨y, hyx, e⟩)
      omega
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := List.length_dropWhile_le (fun y => decide (key x < key y)) xs
  omega

/-- **Cutting recovers the cycles.** -/
lemma cut_flatten : ∀ cs : List (List β), (∀ c ∈ cs, IsCyc key c) →
    List.IsChain (fun c d => hkey key d < hkey key c) cs → cut key cs.flatten = cs
  | [], _, _ => by simp [cut]
  | c :: cs, hc, hch => by
    obtain ⟨h, t, rfl, ht⟩ := hc c (by simp)
    have ih := cut_flatten cs (fun d hd => hc d (by simp [hd])) hch.tail
    -- every later item has key below `key h` at the head of the next cycle, so `takeWhile` stops there
    have htake : (t ++ cs.flatten).takeWhile (fun y => decide (key h < key y)) = t ∧
        (t ++ cs.flatten).dropWhile (fun y => decide (key h < key y)) = cs.flatten := by
      cases cs with
      | nil => simp only [List.flatten_nil, List.append_nil]
               exact ⟨List.takeWhile_eq_self_iff.2 (fun y hy => by simpa using ht y hy),
                 List.dropWhile_eq_nil_iff.2 (fun y hy => by simpa using ht y hy)⟩
      | cons d ds =>
        obtain ⟨h', t', rfl, _⟩ := hc d (by simp)
        have hlt : key h' < key h := by
          have := List.IsChain.rel hch; simpa [hkey] using this
        have hfail : ¬ key h < key h' := by omega
        simp only [List.flatten_cons, List.cons_append]
        constructor
        · rw [List.takeWhile_append_of_pos (fun y hy => by simpa using ht y hy)]
          simp [hfail]
        · rw [List.dropWhile_append_of_pos (fun y hy => by simpa using ht y hy)]
          simp [hfail]
    rw [List.flatten_cons, List.cons_append, cut, htake.1, htake.2, ih]

end Slit236

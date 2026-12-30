import LeanProofs.SortTime.Compare

/-! Opposite pairs witness a change in the sorted column prefix. -/
namespace SortTime
noncomputable section
open Finset
open scoped Classical
variable {n m q p : ℕ}

def Few (B : Mat n m) (q : ℕ) :=
  #{j | ZeroOn (tr B j) q} ≤ width m

def Pairs (B : Mat n m) (q p : ℕ) :=
  ∀ i y : Fin n, q ≤ i.val → i.val < p → i < y →
  ∃ a b, ZeroOn (tr B a) q ∧ ZeroOn (tr B b) q ∧ (∀ t < i, B t a = B t b) ∧
    B i a = false ∧ B i b = true ∧ B y a = true ∧ B y b = false

theorem pair_change (B : Mat n m) (π : Equiv.Perm (Fin n)) (hc : colSort B = B)
    (hf : Few B q) (hw : Pairs B q p) (hq : ∀ i : Fin n, i.val < q → π i = i)
    (hp : ¬ ∀ i : Fin n, i.val < p → π i = i) : ¬ Holds (tr (B ∘ π)) (width m) := by
  let s := univ.filter fun i : Fin n => i.val < p ∧ π i ≠ i
  push Not at hp
  obtain ⟨j, hj, hj'⟩ := hp
  have hs : s.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj, hj'⟩⟩
  let i := s.min' hs
  have hi : i.val < p ∧ π i ≠ i := (mem_filter.mp (min'_mem s hs)).2
  have fix : ∀ l < i, π l = l := by
    intro l hl
    by_contra he
    exact hl.not_ge (s.min'_le l (mem_filter.mpr ⟨mem_univ _, by omega, he⟩))
  have hiy : i < π i := by
    rcases lt_trichotomy (π i) i with h|h|h
    · exact False.elim (hi.2 (π.injective (fix _ h)))
    · exact False.elim (hi.2 h)
    · exact h
  obtain ⟨a, b, ha, hb, he, h0, h1, h2, h3⟩ := hw i (π i)
    (le_of_not_gt fun hl => hi.2 (hq _ hl)) hi.1 hiy
  have mono : Monotone (fun j => toLex (tr B j)) := by
    have e : rowSort (tr B) = tr B := congrArg tr hc
    have h := sorted (tr B)
    rwa [e] at h
  have lt : toLex (tr B a) < toLex (tr B b) := by
    refine ⟨i, he,?_⟩
    change B i a < B i b
    rw [h0, h1]; exact Bool.false_lt_true
  have hab : a < b := lt_of_not_ge fun h => lt.not_ge (mono h)
  have front (j) (hz : ZeroOn (tr B j) q) : j.val < width m := by
    apply lt_of_lt_of_le _ hf
    exact (Fin.lt_card_filter_univ_iff_apply_of_imp (fun t => ZeroOn (tr B t) q)
      (fun _ _ h => zero_down (mono h))).mpr hz
  intro hn
  have hm := sorted (tr (B ∘ π)) hab.le
  change toLex (tr (B ∘ π) (perm (tr (B ∘ π)) a)) ≤
    toLex (tr (B ∘ π) (perm (tr (B ∘ π)) b)) at hm
  rw [hn a (front a ha), hn b (front b hb)] at hm
  apply (not_lt_of_ge hm)
  refine ⟨i,?_,?_⟩
  · intro l hl
    change B (π l) b = B (π l) a
    rw [fix _ hl, he _ hl]
  · change B (π i) b < B (π i) a
    rw [h3, h2]; exact Bool.false_lt_true

theorem detect_of_pairs {M : Mat n m} (h0 : ¬ Holds (tr (R M 0)) (width m))
    (h : ∀ (ρ : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)),
      Few (slice M ρ σ) q ∧ Pairs (slice M ρ σ) q p) : Detect M q p :=
  ⟨h0, fun ρ σ π hc => pair_change _ π hc (h ρ σ).1 (h ρ σ).2⟩

end
end SortTime

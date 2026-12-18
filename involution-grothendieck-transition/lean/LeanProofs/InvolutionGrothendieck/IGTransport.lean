import Mathlib

open Finset

namespace IG

variable {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]

/-- weighted sum `S_m[T] = ∑_{u∈T} β^(r u - m) G u` -/
def wsum (r : α → ℕ) (β : R) (G : α → R) (m : ℕ) (T : Finset α) : R :=
  ∑ u ∈ T, β ^ (r u - m) * G u

/-- (TD) -/
def TD (θ : α → α) (desc : α → Prop) [DecidablePred desc] (T U : Finset α) : Prop :=
  (∀ u ∈ T, ¬ desc u → θ u ∈ T) ∧
    (T.filter (fun u => desc u ∧ θ u ∉ T)).image θ = U

/-- (TDb) -/
def TDb (θ : α → α) (desc : α → Prop) [DecidablePred desc] (T U : Finset α) : Prop :=
  T.filter desc ∪ (T.filter desc).image θ = U

lemma D_pow_mul (β : R) (D : R →+ R) (hD : ∀ x, D (β * x) = β * D x) (k : ℕ) (x : R) :
    D (β ^ k * x) = β ^ k * D x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, ih, hD, ← mul_assoc, ← pow_succ]

theorem transport_TD (r : α → ℕ) (θ : α → α)
    (desc : α → Prop) [DecidablePred desc]
    (m : ℕ) (T U : Finset α)
    (hθ : ∀ u ∈ T, θ (θ u) = u)
    (hflip : ∀ u ∈ T, desc (θ u) ↔ ¬ desc u)
    (hr : ∀ u ∈ T, desc u → r u = r (θ u) + 1)
    (β : R) (G : α → R) (D : R →+ R) (hD : ∀ x, D (β * x) = β * D x)
    (hdesc : ∀ u ∈ T, desc u → D (G u) = G (θ u))
    (hasc : ∀ u ∈ T, ¬ desc u → D (G u) = -β * G u)
    (hlow : ∀ u ∈ T, m + 1 ≤ r u)
    (h : TD θ desc T U) :
    D (wsum r β G (m + 1) T) = wsum r β G m U := by
  obtain ⟨hcl, himg⟩ := h
  have hinjT : Set.InjOn θ (T : Set α) := fun a ha b hb h => by
    have ha' := Finset.mem_coe.1 ha
    have hb' := Finset.mem_coe.1 hb
    calc a = θ (θ a) := (hθ a ha').symm
      _ = θ (θ b) := by rw [h]
      _ = b := hθ b hb'
  have hinjA : Set.InjOn θ ((T.filter (fun u => ¬ desc u) : Finset α) : Set α) :=
    hinjT.mono (fun x hx => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1)
  have hinjF : Set.InjOn θ ((T.filter (fun u => desc u ∧ θ u ∉ T) : Finset α) : Set α) :=
    hinjT.mono (fun x hx => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1)
  have h1 : D (wsum r β G (m + 1) T) = ∑ u ∈ T, β ^ (r u - (m + 1)) * D (G u) := by
    unfold wsum; rw [map_sum]
    exact Finset.sum_congr rfl fun u _ => D_pow_mul β D hD _ _
  have hT : ∑ u ∈ T, β ^ (r u - (m + 1)) * D (G u)
      = ∑ u ∈ T.filter desc, β ^ (r u - (m + 1)) * D (G u)
        + ∑ u ∈ T.filter (fun u => ¬ desc u), β ^ (r u - (m + 1)) * D (G u) :=
    (Finset.sum_filter_add_sum_filter_not T desc _).symm
  have hTd : ∑ u ∈ T.filter desc, β ^ (r u - (m + 1)) * D (G u)
      = ∑ u ∈ T.filter desc, β ^ (r u - (m + 1)) * G (θ u) :=
    Finset.sum_congr rfl fun u hu => by
      obtain ⟨huT, hd⟩ := Finset.mem_filter.1 hu
      rw [hdesc u huT hd]
  have hTa : ∑ u ∈ T.filter (fun u => ¬ desc u), β ^ (r u - (m + 1)) * D (G u)
      = ∑ u ∈ T.filter (fun u => ¬ desc u), β ^ (r u - (m + 1)) * (-β * G u) :=
    Finset.sum_congr rfl fun u hu => by
      obtain ⟨huT, hd⟩ := Finset.mem_filter.1 hu
      rw [hasc u huT hd]
  have hsplit := Finset.sum_filter_add_sum_filter_not (T.filter desc) (fun u => θ u ∈ T)
    (fun u => β ^ (r u - (m + 1)) * G (θ u))
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hA : T.filter (fun u => desc u ∧ θ u ∈ T) = (T.filter (fun u => ¬ desc u)).image θ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hxT, hx, hθx⟩
      exact ⟨θ x, ⟨hθx, fun h' => (hflip x hxT).1 h' hx⟩, hθ x hxT⟩
    · rintro ⟨a, ⟨ha, hna⟩, rfl⟩
      exact ⟨hcl a ha hna, (hflip a ha).2 hna, by rw [hθ a ha]; exact ha⟩
  have hImg : ∑ x ∈ (T.filter (fun u => ¬ desc u)).image θ,
        β ^ (r x - (m + 1)) * G (θ x)
      = ∑ a ∈ T.filter (fun u => ¬ desc u), β ^ (r (θ a) - (m + 1)) * G (θ (θ a)) :=
    Finset.sum_image hinjA
  have hcancel : ∑ a ∈ T.filter (fun u => ¬ desc u),
      (β ^ (r (θ a) - (m + 1)) * G (θ (θ a)) + β ^ (r a - (m + 1)) * (-β * G a)) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨haT, hna⟩ := Finset.mem_filter.1 ha
    have h2 := hr (θ a) (hcl a haT hna) ((hflip a haT).2 hna)
    rw [hθ a haT] at h2
    have h3 := hlow a haT
    have e : r (θ a) - (m + 1) = (r a - (m + 1)) + 1 := by omega
    rw [e, hθ a haT, pow_succ]; ring
  have hB : wsum r β G m U
      = ∑ u ∈ T.filter (fun u => desc u ∧ θ u ∉ T), β ^ (r u - (m + 1)) * G (θ u) := by
    rw [← himg]; unfold wsum
    rw [Finset.sum_image hinjF]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨huT, hd, _⟩ := Finset.mem_filter.1 hu
    have h2 := hr u huT hd
    have e : r (θ u) - m = r u - (m + 1) := by omega
    rw [e]
  rw [Finset.sum_add_distrib] at hcancel
  rw [h1, hT, hTd, hTa, ← hsplit, hA, hImg, hB]
  linear_combination hcancel

theorem transport_TDb (r : α → ℕ) (θ : α → α)
    (desc : α → Prop) [DecidablePred desc]
    (m : ℕ) (T U : Finset α)
    (hθ : ∀ u ∈ T, θ (θ u) = u)
    (hflip : ∀ u ∈ T, desc (θ u) ↔ ¬ desc u)
    (hr : ∀ u ∈ T, desc u → r u = r (θ u) + 1)
    (β : R) (G : α → R) (D : R →+ R) (hD : ∀ x, D (β * x) = β * D x)
    (hdesc : ∀ u ∈ T, desc u → D (G u) = G (θ u))
    (hasc : ∀ u ∈ T, ¬ desc u → D (G u) = -β * G u)
    (hlow : ∀ u ∈ T, m + 1 ≤ r u)
    (h : TDb θ desc T U) :
    D (wsum r β G (m + 1) T) + β * wsum r β G (m + 1) T = wsum r β G m U := by
  have hinjT : Set.InjOn θ (T : Set α) := fun a ha b hb h => by
    have ha' := Finset.mem_coe.1 ha
    have hb' := Finset.mem_coe.1 hb
    calc a = θ (θ a) := (hθ a ha').symm
      _ = θ (θ b) := by rw [h]
      _ = b := hθ b hb'
  have hinjD : Set.InjOn θ ((T.filter desc : Finset α) : Set α) :=
    hinjT.mono (fun x hx => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1)
  unfold TDb at h
  subst h
  have hdisj : Disjoint (T.filter desc) ((T.filter desc).image θ) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨haT, had⟩ := Finset.mem_filter.1 ha
    exact (hflip a haT).1 (Finset.mem_filter.1 hx).2 had
  unfold wsum
  rw [Finset.sum_union hdisj, Finset.sum_image hinjD]
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [← Finset.sum_filter_of_ne (p := desc)
    (fun u hu hne => by
      by_contra hn
      apply hne
      rw [D_pow_mul β D hD _ _, hasc u hu hn]; ring)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨huT, hd⟩ := Finset.mem_filter.1 hu
  have h2 := hr u huT hd
  have h3 := hlow u huT
  have e1 : r u - m = (r u - (m + 1)) + 1 := by omega
  have e2 : r (θ u) - m = r u - (m + 1) := by omega
  rw [D_pow_mul β D hD _ _, hdesc u huT hd, e1, e2, pow_succ]
  ring

end IG

#print axioms IG.transport_TD
#print axioms IG.transport_TDb

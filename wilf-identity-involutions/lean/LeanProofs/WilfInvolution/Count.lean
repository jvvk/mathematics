import LeanProofs.WilfInvolution.Bij

/-!
# Wilf's identity: counting the fixed points

`FixSet m L`: closed legal coloured histories of length `L` from the standard start that the involution fixes.
`UWalkSet m L`: closed walks of length `L` of the `2m` non-colliding particles on `ℤ` from `-m, …, m-1`.
`card_FixSet`: the two sets have the same size (Section 5 of the note).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution

open Classical

/-- Lists of length `n` over a finite alphabet. -/
noncomputable def listsOf {α : Type*} (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => (A ×ˢ listsOf A n).image fun p => p.1 :: p.2

lemma mem_listsOf {α : Type*} (A : Finset α) : ∀ (n : ℕ) (l : List α),
    l ∈ listsOf A n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ A
  | 0, l => by cases l <;> simp [listsOf]
  | n + 1, [] => by simp [listsOf]
  | n + 1, a :: l => by
    simp only [listsOf, Finset.mem_image, Finset.mem_product, Prod.exists, List.cons.injEq, List.length_cons,
      List.mem_cons, forall_eq_or_imp, add_left_inj]
    constructor
    · rintro ⟨b, l', ⟨hb, hl'⟩, rfl, rfl⟩
      exact ⟨((mem_listsOf A n l').1 hl').1, hb, ((mem_listsOf A n l').1 hl').2⟩
    · rintro ⟨hlen, ha, hl⟩
      exact ⟨a, l, ⟨ha, (mem_listsOf A n l).2 ⟨hlen, hl⟩⟩, rfl, rfl⟩

/-- Events with sites below `B`. -/
noncomputable def evSet (B : ℕ) : Finset Event :=
  ((Finset.univ : Finset Bool) ×ˢ (Finset.range B ×ˢ Finset.range B)).image fun p => ⟨p.1, p.2.1, p.2.2⟩

lemma mem_evSet (B : ℕ) (ev : Event) : ev ∈ evSet B ↔ ev.x < B ∧ ev.y < B := by
  simp only [evSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and, Prod.exists]
  constructor
  · rintro ⟨b, x, y, ⟨hx, hy⟩, rfl⟩; exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩; exact ⟨ev.blue, ev.x, ev.y, ⟨hx, hy⟩, rfl⟩

/-- Moves between points of `[-B, B]`. -/
noncomputable def uevSet (B : ℤ) : Finset UEv :=
  (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).image fun p => ⟨p.1, p.2⟩

lemma mem_uevSet (B : ℤ) (e : UEv) : e ∈ uevSet B ↔ (-B ≤ e.p ∧ e.p ≤ B) ∧ (-B ≤ e.q ∧ e.q ≤ B) := by
  simp only [uevSet, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨hp, hq⟩, rfl⟩; exact ⟨hp, hq⟩
  · rintro ⟨hp, hq⟩; exact ⟨e.p, e.q, ⟨hp, hq⟩, rfl⟩

/-- Fixed points. -/
noncomputable def FixSet (m L : ℕ) : Finset (List Event) :=
  (listsOf (evSet (m + L + 1)) L).filter fun h =>
    Legal (stdStart m) h ∧ states (stdStart m) h L = stdStart m ∧ invol (stdStart m) h = h

/-- Closed walks of the `2m` particles. -/
noncomputable def UWalkSet (m L : ℕ) : Finset (List UEv) :=
  (listsOf (uevSet ((m + L + 1 : ℕ) : ℤ)) L).filter fun u => ULegal (Qm m) u ∧ ustates (Qm m) u L = Qm m

/-! ## Bounds -/

lemma hist_bound {m : ℕ} {h : List Event} (hl : Legal (stdStart m) h) (t : ℕ) (ht : t < h.length) :
    h[t].x < m + h.length + 1 ∧ h[t].y < m + h.length + 1 := by
  have hb := occ_bound hl (m := m) (fun z hz => by simp [stdStart]; omega) t (by omega)
  obtain ⟨hmx, hloop | ⟨hadj, -⟩⟩ := hl t ht
  · omega
  · have hx : h[t].x < m + t := by
      by_contra hge
      have := hb h[t].x (by omega)
      unfold mover at hmx; split_ifs at hmx <;> simp_all
    rcases hadj with h1 | h1 <;> omega

lemma ulegal_bound {m : ℕ} {u : List UEv} (hu : ULegal (Qm m) u) :
    ∀ t ≤ u.length, ∀ p : ℤ, (p ≥ m + t ∨ p < -(m : ℤ) - t) → ustates (Qm m) u t p = false := by
  intro t
  induction t with
  | zero => intro _ p hp; simp only [ustates, List.take_zero, List.foldl_nil, Qm]; simp; omega
  | succ t ih =>
    intro ht p hp
    have ht' : t < u.length := by omega
    rw [ustates_succ _ _ t ht']
    obtain ⟨hQp, hadj, -⟩ := hu t ht'
    have hpb : -(m : ℤ) - t ≤ u[t].p ∧ u[t].p < m + t := by
      by_contra hc
      rw [ih (by omega) _ (by omega)] at hQp; simp at hQp
    simp only [UEv.next]
    rw [if_neg (by omega), if_neg (by omega)]
    exact ih (by omega) p (by omega)

lemma ulegal_ev_bound {m : ℕ} {u : List UEv} (hu : ULegal (Qm m) u) (t : ℕ) (ht : t < u.length) :
    u[t] ∈ uevSet ((m + u.length + 1 : ℕ) : ℤ) := by
  rw [mem_uevSet]
  obtain ⟨hQp, hadj, -⟩ := hu t ht
  have hpb : -(m : ℤ) - t ≤ u[t].p ∧ u[t].p < m + t := by
    by_contra hc
    rw [ulegal_bound hu t (by omega) _ (by omega)] at hQp; simp at hQp
  push_cast; omega

/-! ## The bijection on finite sets -/

/-- The unfolding, extended by `[]` off fixed points. -/
noncomputable def U' (m : ℕ) (h : List Event) : List UEv :=
  if hG : Good (stdStart m) h m ∧ invol (stdStart m) h = h ∧ states (stdStart m) h h.length = stdStart m then
    Uh hG.1 else []

lemma good_of_mem {m L : ℕ} {h : List Event} (hh : h ∈ FixSet m L) :
    Good (stdStart m) h m ∧ invol (stdStart m) h = h ∧ states (stdStart m) h h.length = stdStart m := by
  simp only [FixSet, Finset.mem_filter, mem_listsOf] at hh
  obtain ⟨⟨hlen, -⟩, hl, hret, hfix⟩ := hh
  rw [hlen]
  exact ⟨⟨hl, stdStart_nosingle m, by rw [hlen, hret]; exact stdStart_nosingle m,
    fun z hz => by simp [stdStart]; omega⟩, hfix, hret⟩

/-- **Fixed points and closed particle walks are equinumerous** (Section 5). -/
theorem card_FixSet (m L : ℕ) : (FixSet m L).card = (UWalkSet m L).card := by
  refine Finset.card_nbij' (U' m) (Fu m) ?_ ?_ ?_ ?_
  · intro h hh
    obtain hG := good_of_mem (Finset.mem_coe.1 hh)
    have hlen : h.length = L := by
      simp only [FixSet, Finset.mem_coe, Finset.mem_filter, mem_listsOf] at hh; exact hh.1.1
    subst hlen
    have hU : U' m h = Uh hG.1 := by simp only [U', dif_pos hG]
    rw [hU]
    have hu := Uh_good hG.1 hG.2.1 hG.2.2
    simp only [UWalkSet, Finset.mem_coe, Finset.mem_filter, mem_listsOf, Uh_length]
    refine ⟨⟨trivial, fun e he => ?_⟩, hu.legal, by have := hu.ret; rwa [Uh_length] at this⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
    have := ulegal_ev_bound hu.legal t ht
    rwa [Uh_length] at this
  · intro u hu'
    simp only [UWalkSet, Finset.mem_coe, Finset.mem_filter, mem_listsOf] at hu'
    obtain ⟨⟨hlen, -⟩, hleg, hret⟩ := hu'
    have hu : UGood m u := ⟨hleg, by rw [hlen]; exact hret⟩
    simp only [FixSet, Finset.mem_coe, Finset.mem_filter, mem_listsOf, Fu_length]
    refine ⟨⟨hlen, fun ev hev => ?_⟩, Fu_legal hu, by have := Fu_ret hu; rwa [Fu_length, hlen] at this,
      Fu_fixed hu⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hev
    rw [mem_evSet]
    have := hist_bound (Fu_legal hu) t ht
    rwa [Fu_length, hlen] at this
  · intro h hh
    obtain hG := good_of_mem (Finset.mem_coe.1 hh)
    simp only [U', dif_pos hG]
    exact Fu_Uh hG.1 hG.2.1 hG.2.2
  · intro u hu'
    simp only [UWalkSet, Finset.mem_coe, Finset.mem_filter, mem_listsOf] at hu'
    obtain ⟨⟨hlen, -⟩, hleg, hret⟩ := hu'
    have hu : UGood m u := ⟨hleg, by rw [hlen]; exact hret⟩
    have hG : Good (stdStart m) (Fu m u) m ∧ invol (stdStart m) (Fu m u) = Fu m u ∧
        states (stdStart m) (Fu m u) (Fu m u).length = stdStart m := ⟨Fu_good hu, Fu_fixed hu, Fu_ret hu⟩
    simp only [U', dif_pos hG]
    exact U_Fu hu

end WilfInvolution

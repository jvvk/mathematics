import LeanProofs.TwoValued.Cube
import LeanProofs.TwoValued.Five
import LeanProofs.TwoValued.SignVec

/-!
# Size eight with values `± 1/2`

Four coordinates describe the columns, up to sign, by sign vectors of length four. If more than eight of the
sixteen sign vectors occur, some edge of the four-cube survives in every direction, so every row of the group has
coefficients in `{0, ±1}` in the four basic rows. Hence it is a signed basic row or a signed sum of three.
-/

open Matrix

namespace TwoValued

open IsTwoValued (cols rows)

variable {G : Type*} [Group G] {φ : G → Matrix (Fin 8) (Fin 8) ℝ}

/-- The contragredient presentation. -/
def tr (φ : G → Matrix (Fin 8) (Fin 8) ℝ) : G → Matrix (Fin 8) (Fin 8) ℝ := fun g ↦ (φ g⁻¹)ᵀ

theorem tr_tr (φ : G → Matrix (Fin 8) (Fin 8) ℝ) : tr (tr φ) = φ := by funext g; simp [tr]

/-- What the analysis of the rows gives. -/
structure Rep (φ : G → Matrix (Fin 8) (Fin 8) ℝ) (S : Finset (Fin 4 → Bool)) (x : Fin 4 → Fin 8 → ℝ) : Prop where
  card : (symCols φ).ncard ≤ S.card
  rep : ∀ y ∈ symCols (tr φ), ∃ d : Fin 4 → SignType, y = ∑ k, (d k : ℝ) • x k ∧
    ∀ v ∈ S, val d v = 1 ∨ val d v = -1
  basic : ∀ k, x k ∈ symCols (tr φ)
  indep : ∀ e : Fin 4 → ℝ, ∑ k, e k • x k = 0 → e = 0

theorem exists_rep (h : IsTwoValued φ (-1 / 2) (1 / 2)) (hr : (φ 1).rank = 4) (h8 : 8 < (symCols φ).ncard) :
    ∃ S x, Rep φ S x := by
  classical
  obtain ⟨s, c, hc⟩ := exists_coords (φ 1) hr
  have hval : ∀ y ∈ symCols φ, ∀ i, y i = -1 / 2 ∨ y i = 1 / 2 := by
    rintro y (hy | hy) i
    · exact h.val_col hy i
    · have := h.val_col hy i
      simp only [Pi.neg_apply] at this
      rcases this with e | e
      · right; linarith
      · left; linarith
  let P : (Fin 4 → Bool) → (Fin 8 → ℝ) → Prop := fun v y ↦ ∀ k, y (s k) = (sg (v k) : ℝ) / 2
  let S : Finset (Fin 4 → Bool) := Finset.univ.filter fun v ↦ ∃ y ∈ symCols φ, P v y
  have memS : ∀ v, v ∈ S ↔ ∃ y ∈ symCols φ, P v y := fun v ↦ by simp [S]
  let f : (Fin 8 → ℝ) → (Fin 4 → Bool) := fun y k ↦ decide (y (s k) = 1 / 2)
  have hfP : ∀ y ∈ symCols φ, P (f y) y := by
    intro y hy k
    rcases hval y hy (s k) with e | e
    · have : ¬ ((-1 : ℝ) / 2 = 1 / 2) := by norm_num
      simp only [f, sg, e, this, decide_false]; norm_num
    · simp only [f, sg, e, decide_true]; norm_num
  have hcard : (symCols φ).ncard ≤ S.card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn f (fun y hy ↦ (memS _).2 ⟨y, hy, hfP y hy⟩) ?_ (Finset.finite_toSet _)
    intro y hy z hz e
    funext i
    rw [hc y (fix_symCols h hy) i, hc z (fix_symCols h hz) i]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hfP y hy k, hfP z hz k, e]
  -- an edge of the cube survives in every direction
  have edge : ∀ k, ∃ y ∈ symCols φ, ∃ z ∈ symCols φ, y (s k) = 1 / 2 ∧ z (s k) = -1 / 2 ∧
      ∀ i, i ≠ k → y (s i) = z (s i) := by
    intro k
    let fl : (Fin 4 → Bool) → (Fin 4 → Bool) := fun v ↦ Function.update v k (!(v k))
    have hinv : ∀ v, fl (fl v) = v := by
      intro v; funext i
      by_cases hi : i = k
      · subst hi; simp [fl]
      · simp [fl, hi]
    have hinj : Function.Injective fl := fun u v e ↦ by rw [← hinv u, e, hinv]
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ S, fl v ∈ S := by
      by_contra hno
      push Not at hno
      have hd : Disjoint S (S.image fl) := by
        rw [Finset.disjoint_left]
        intro u hu hu'
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu'
        exact hno v hv hu
      have h1 := Finset.card_le_univ (S ∪ S.image fl)
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hinj] at h1
      simp at h1; omega
    obtain ⟨y, hy, hyP⟩ := (memS _).1 hv
    obtain ⟨z, hz, hzP⟩ := (memS _).1 hv'
    have hyk := hyP k
    have hzk := hzP k
    have hoth : ∀ i, i ≠ k → y (s i) = z (s i) := by
      intro i hi; rw [hyP i, hzP i]; simp [fl, hi]
    simp only [fl, Function.update_self] at hzk
    rcases hb : v k with _ | _
    · rw [hb] at hyk hzk
      exact ⟨z, hz, y, hy, by rw [hzk]; simp [sg], by rw [hyk]; simp [sg], fun i hi ↦ (hoth i hi).symm⟩
    · rw [hb] at hyk hzk
      exact ⟨y, hy, z, hz, by rw [hyk]; simp [sg], by rw [hzk]; simp [sg], hoth⟩
  let x : Fin 4 → Fin 8 → ℝ := fun k ↦ (φ 1).row (s k)
  have hx : ∀ k, ∀ y ∈ symCols φ, x k ⬝ᵥ y = y (s k) := fun k y hy ↦ congrFun (fix_symCols h hy) (s k)
  have hrows : ∀ g i, (φ g).row i ∈ cols (tr φ) := fun g i ↦ ⟨g⁻¹, i, by simp [tr]⟩
  have key : ∀ g i, ∃ d : Fin 4 → SignType, (φ g).row i = ∑ k, (d k : ℝ) • x k ∧
      ∀ v ∈ S, val d v = 1 ∨ val d v = -1 := by
    intro g i
    let d : Fin 4 → ℝ := fun k ↦ ∑ j, φ g i j * c j k
    have hd : ∀ y ∈ symCols φ, (φ g *ᵥ y) i = ∑ k, d k * y (s k) := by
      intro y hy
      simp only [Matrix.mulVec, dotProduct, d]
      calc ∑ j, φ g i j * y j = ∑ j, ∑ k, φ g i j * c j k * y (s k) :=
            Finset.sum_congr rfl fun j _ ↦ by
              conv_lhs => rw [hc y (fix_symCols h hy) j]
              rw [Finset.mul_sum]; simp [mul_assoc]
        _ = _ := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
    have h01 : ∀ k, ∃ e : SignType, (e : ℝ) = d k := by
      intro k
      obtain ⟨y, hy, z, hz, yk, zk, hyz⟩ := edge k
      have e1 := hval _ (act_symCols h g hy) i
      have e2 := hval _ (act_symCols h g hz) i
      rw [hd y hy] at e1
      rw [hd z hz] at e2
      have hdiff : ∑ k, d k * y (s k) - ∑ k, d k * z (s k) = d k := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · rw [yk, zk]; ring
        · intro j _ hj; rw [hyz j hj]; ring
        · simp
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
      · exact ⟨0, by simp; linarith⟩
      · exact ⟨-1, by simp; linarith⟩
      · exact ⟨1, by simp; linarith⟩
      · exact ⟨0, by simp; linarith⟩
    choose e he using h01
    refine ⟨e, ?_, ?_⟩
    · funext j
      have h1 := hd _ (Or.inl ⟨1, j, rfl⟩)
      rw [h.mulVec_col, mul_one] at h1
      change φ g i j = _
      rw [Finset.sum_apply]
      refine Eq.trans h1 (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [← he k]; rfl
    · intro v hv
      obtain ⟨y, hy, hyP⟩ := (memS _).1 hv
      have e1 := hval _ (act_symCols h g hy) i
      rw [hd y hy, Fin.sum_univ_four, ← he 0, ← he 1, ← he 2, ← he 3, hyP 0, hyP 1, hyP 2, hyP 3] at e1
      have e2 : ((val e v : ℤ) : ℝ) = 2 * ((e 0 : ℝ) * ((sg (v 0) : ℝ) / 2) + (e 1 : ℝ) * ((sg (v 1) : ℝ) / 2)
          + (e 2 : ℝ) * ((sg (v 2) : ℝ) / 2) + (e 3 : ℝ) * ((sg (v 3) : ℝ) / 2)) := by
        simp only [val]; push_cast; ring
      rcases e1 with e1 | e1
      · right
        have : ((val e v : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by rw [e2, e1]; norm_num
        exact_mod_cast this
      · left
        have : ((val e v : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by rw [e2, e1]; norm_num
        exact_mod_cast this
  refine ⟨S, x, hcard, ?_, fun k ↦ Or.inl (hrows 1 (s k)), ?_⟩
  · rintro y (⟨g, i, hy⟩ | ⟨g, i, hy⟩)
    · obtain ⟨d, h1, h2⟩ := key g⁻¹ i
      exact ⟨d, by rw [hy, ← h1]; rfl, h2⟩
    · obtain ⟨d, h1, h2⟩ := key g⁻¹ i
      refine ⟨-d, ?_, fun v hv ↦ ?_⟩
      · have h3 : -y = ∑ k, (d k : ℝ) • x k := by rw [hy, ← h1]; rfl
        rw [← neg_neg y, h3, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      · have : val (-d) v = -val d v := by simp only [val, Pi.neg_apply, SignType.coe_neg]; ring
        rw [this]
        rcases h2 v hv with e | e <;> rw [e] <;> norm_num
  · intro e he
    funext k
    obtain ⟨y, hy, z, hz, yk, zk, hyz⟩ := edge k
    have hp : ∀ y ∈ symCols φ, ∑ k, e k * y (s k) = 0 := by
      intro y hy
      have := congrArg (· ⬝ᵥ y) he
      simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at this
      rw [← this]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hx k y hy]
    have hdiff : ∑ k, e k * y (s k) - ∑ k, e k * z (s k) = e k := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · rw [yk, zk]; ring
      · intro j _ hj; rw [hyz j hj]; ring
      · simp
    rw [hp y hy, hp z hz] at hdiff
    simpa using hdiff.symm

namespace Rep

variable {S : Finset (Fin 4 → Bool)} {x : Fin 4 → Fin 8 → ℝ}

theorem inj (r : Rep φ S x) {d e : Fin 4 → SignType}
    (h : ∑ k, (d k : ℝ) • x k = ∑ k, (e k : ℝ) • x k) : d = e := by
  have h1 : ∑ k, ((d k : ℝ) - (e k : ℝ)) • x k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  funext k
  have h2 := congrFun (r.indep _ h1) k
  simp only [Pi.zero_apply] at h2
  have h3 : ∀ u v : SignType, (u : ℝ) = (v : ℝ) → u = v := by
    intro u v; cases u <;> cases v <;> simp <;> norm_num
  exact h3 _ _ (by linarith)

open Classical in
/-- Coefficient vectors that occur. -/
noncomputable def Ds (φ : G → Matrix (Fin 8) (Fin 8) ℝ) (x : Fin 4 → Fin 8 → ℝ) : Finset (Fin 4 → SignType) :=
  Finset.univ.filter fun d ↦ ∑ k, (d k : ℝ) • x k ∈ symCols (tr φ)

theorem mem_Ds {d : Fin 4 → SignType} : d ∈ Ds φ x ↔ ∑ k, (d k : ℝ) • x k ∈ symCols (tr φ) := by
  classical
  simp [Ds]

theorem card_Ds (r : Rep φ S x) : (Ds φ x).card = (symCols (tr φ)).ncard := by
  classical
  have himg : (fun d : Fin 4 → SignType ↦ ∑ k, (d k : ℝ) • x k) '' (Ds φ x : Set _) = symCols (tr φ) := by
    ext y
    constructor
    · rintro ⟨d, hd, rfl⟩; exact mem_Ds.1 hd
    · intro hy
      obtain ⟨d, hd, -⟩ := r.rep y hy
      exact ⟨d, mem_Ds.2 (hd ▸ hy), hd.symm⟩
  rw [← himg, Set.ncard_image_of_injective _ (fun d e h ↦ r.inj h), Set.ncard_coe_finset]

theorem adm (r : Rep φ S x) {d : Fin 4 → SignType} (hd : d ∈ Ds φ x) : ∀ v ∈ S, val d v = 1 ∨ val d v = -1 := by
  obtain ⟨e, he, h2⟩ := r.rep _ (mem_Ds.1 hd)
  rwa [r.inj he]

theorem neg_mem {d : Fin 4 → SignType} (hd : d ∈ Ds φ x) : -d ∈ Ds φ x := by
  rw [mem_Ds] at hd ⊢
  have := neg_mem_symCols hd
  rw [← Finset.sum_neg_distrib] at this
  convert this using 2 with k
  simp

theorem type (r : Rep φ S x) (h8 : 8 < (symCols φ).ncard) {d : Fin 4 → SignType} (hd : d ∈ Ds φ x) :
    One d ∨ Three d := by
  obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by have := r.card; omega)
  exact one_or_three d v (r.adm hd v hv)

theorem exists_three (r : Rep φ S x) (h8 : 8 < (symCols φ).ncard) (T : Finset (Fin 4 → SignType))
    (hT : 8 + T.card < (symCols (tr φ)).ncard) : ∃ d ∈ Ds φ x, Three d ∧ d ∉ T := by
  classical
  by_contra hno
  push Not at hno
  have hsub : Ds φ x ⊆ (Finset.univ.filter fun d ↦ One d) ∪ T := by
    intro d hd
    rcases r.type h8 hd with h | h
    · exact Finset.mem_union_left _ (by simpa using h)
    · exact Finset.mem_union_right _ (hno d hd h)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [r.card_Ds, card_one] at h1
  omega

/-- If the rows have more than five directions, the columns have at most five. -/
theorem few_cols (r : Rep φ S x) (h8 : 8 < (symCols φ).ncard) (h10 : 10 < (symCols (tr φ)).ncard) :
    (symCols φ).ncard ≤ 10 := by
  classical
  obtain ⟨d, hd, d3, -⟩ := r.exists_three h8 ∅ (by simp; omega)
  obtain ⟨e, he, e3, hne⟩ := r.exists_three h8 {d, -d} (by
    have := Finset.card_insert_le d ({-d} : Finset (Fin 4 → SignType)); rw [Finset.card_singleton] at this; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  refine r.card.trans ((Finset.card_le_card ?_).trans (card_two_three d e d3 e3 hne.1 hne.2))
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨r.adm hd v hv, r.adm he v hv⟩

theorem one_vec {d : Fin 4 → SignType} (hd : One d) :
    ∃ k, ∑ i, (d i : ℝ) • x i = x k ∨ ∑ i, (d i : ℝ) • x i = -x k := by
  obtain ⟨k, hk, hz⟩ := hd
  refine ⟨k, ?_⟩
  rw [Finset.sum_eq_single k (fun i _ hi ↦ by rw [hz i hi]; simp) (by simp)]
  rcases hdk : d k with _ | _ | _
  · exact absurd hdk hk
  · right; simp
  · left; simp

/-- Exactly five directions of rows. -/
theorem embeds (r : Rep φ S x) (h : IsTwoValued φ (-1 / 2) (1 / 2)) (h8 : 8 < (symCols φ).ncard)
    (h8' : 8 < (symCols (tr φ)).ncard) (h10 : (symCols (tr φ)).ncard ≤ 10) : EmbedsInSym G 8 := by
  classical
  obtain ⟨d, hd, d3, -⟩ := r.exists_three h8 ∅ (by simpa using h8')
  have honly : ∀ e ∈ Ds φ x, One e ∨ e = d ∨ e = -d := by
    intro e he
    rcases r.type h8 he with e1 | e3
    · exact Or.inl e1
    right
    by_contra hno
    push Not at hno
    have notOne : ∀ f : Fin 4 → SignType, Three f → ¬ One f := by decide +kernel
    have neg3 : ∀ f : Fin 4 → SignType, Three f → Three (-f) := by decide +kernel
    have neq : ∀ f : Fin 4 → SignType, Three f → f ≠ -f := by decide +kernel
    have hsub : (Finset.univ.filter fun d ↦ One d) ∪ {d, -d, e, -e} ⊆ Ds φ x := by
      intro f hf
      rcases Finset.mem_union.1 hf with hf | hf
      · obtain ⟨k, hk | hk⟩ := one_vec (x := x) (by simpa using hf : One f)
        · rw [mem_Ds, hk]; exact r.basic k
        · rw [mem_Ds, hk]; exact neg_mem_symCols (r.basic k)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact hd
        · exact neg_mem hd
        · exact he
        · exact neg_mem he
    have hdisj : Disjoint (Finset.univ.filter fun d ↦ One d) ({d, -d, e, -e} : Finset (Fin 4 → SignType)) := by
      rw [Finset.disjoint_left]
      intro f hf hf'
      have hf : One f := by simpa using hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf'
      rcases hf' with rfl | rfl | rfl | rfl
      · exact notOne _ d3 hf
      · exact notOne _ (neg3 _ d3) hf
      · exact notOne _ e3 hf
      · exact notOne _ (neg3 _ e3) hf
    have hc4 : ({d, -d, e, -e} : Finset (Fin 4 → SignType)).card = 4 := by
      have n1 : d ≠ -e := fun h ↦ hno.2 (by rw [h, neg_neg])
      rw [Finset.card_insert_of_notMem (by simp [neq d d3, Ne.symm hno.1, n1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hno.2, Ne.symm hno.1]),
        Finset.card_insert_of_notMem (by simpa using neq e e3), Finset.card_singleton]
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, card_one, hc4, r.card_Ds] at this
    omega
  obtain ⟨l, hl, hnz⟩ := d3
  let t : Fin 4 → Fin 8 → ℝ := fun k ↦ if k = l then -∑ i, (d i : ℝ) • x i else (d k : ℝ) • x k
  have hsgn : ∀ k, k ≠ l → (d k : ℝ) = 1 ∨ (d k : ℝ) = -1 := by
    intro k hk
    have := hnz k hk
    rcases hdk : d k with _ | _ | _
    · exact absurd hdk this
    · right; simp
    · left; simp
  have h' : IsTwoValued (tr φ) (-1 / 2) (1 / 2) := h.transpose
  refine embeds_of_five h' t (x l) (fun k ↦ ?_) (r.basic l) (fun y hy ↦ ?_) ?_ fun α β hαβ ↦ ?_
  · by_cases hk : k = l
    · simp only [t, hk, ite_true]; exact neg_mem_symCols (mem_Ds.1 hd)
    · simp only [t, hk, ite_false]
      rcases hsgn k hk with e | e <;> rw [e]
      · rw [one_smul]; exact r.basic k
      · rw [neg_smul, one_smul]; exact neg_mem_symCols (r.basic k)
  · obtain ⟨e, he, -⟩ := r.rep y hy
    rcases honly e (mem_Ds.2 (he ▸ hy)) with e1 | rfl | rfl
    · obtain ⟨k, hk⟩ := one_vec (x := x) e1
      rw [← he] at hk
      by_cases hkl : k = l
      · right; rw [← hkl]; exact hk
      · left
        refine ⟨k, ?_⟩
        simp only [t, hkl, ite_false]
        rcases hsgn k hkl with e' | e' <;> rw [e']
        · rw [one_smul]; exact hk
        · rw [neg_smul, one_smul, neg_neg]; exact hk.symm
    · left; exact ⟨l, Or.inr (by simp only [t, ite_true, neg_neg]; exact he)⟩
    · left; refine ⟨l, Or.inl ?_⟩
      simp only [t, ite_true]
      rw [he, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
  · have h1 : ∀ k, t k = (if k = l then -∑ i, (d i : ℝ) • x i else 0) + (d k : ℝ) • x k := by
      intro k
      by_cases hk : k = l
      · simp [t, hk, hl]
      · simp [t, hk]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_add_cancel]
  · have h1 : ∀ k, α k • t k = (if k = l then -α l • ∑ i, (d i : ℝ) • x i else 0)
        + (α k * (d k : ℝ)) • x k := by
      intro k
      by_cases hk : k = l
      · simp [t, hk, hl]
      · simp [t, hk, smul_smul]
    have h2 : ∑ k, ((α k - α l) * (d k : ℝ) + if k = l then β else 0) • x k = 0 := by
      rw [← hαβ, Finset.sum_congr rfl fun k _ ↦ h1 k]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_smul, sub_mul,
        sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.smul_sum, smul_smul, neg_mul, neg_smul,
        Finset.sum_neg_distrib]
      abel
    have h3 := fun k ↦ congrFun (r.indep _ h2) k
    have hβ : β = 0 := by have := h3 l; simpa [hl] using this
    have hα : ∀ k, α k = α l := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      · have := h3 k
        simp only [hk, ite_false, add_zero, Pi.zero_apply] at this
        rcases mul_eq_zero.1 this with h0 | h0
        · linarith
        · rcases hsgn k hk with e | e <;> rw [e] at h0 <;> norm_num at h0
    exact ⟨hβ, fun i j ↦ by rw [hα i, hα j]⟩

end Rep

/-- Size eight, values `± 1/2`, rank four. -/
theorem eight_sym (h : IsTwoValued φ (-1 / 2) (1 / 2)) (hr : (φ 1).rank = 4) : EmbedsInSym G 8 := by
  have h' : IsTwoValued (tr φ) (-1 / 2) (1 / 2) := h.transpose
  have hr' : (tr φ 1).rank = 4 := by simp only [tr, inv_one, rank_transpose]; exact hr
  by_cases h1 : (symCols φ).ncard ≤ 8
  · exact embeds_of_symCols h h1
  by_cases h2 : (symCols (tr φ)).ncard ≤ 8
  · exact embeds_of_symCols h' h2
  push Not at h1 h2
  obtain ⟨S, x, r⟩ := exists_rep h hr h1
  by_cases h3 : (symCols (tr φ)).ncard ≤ 10
  · exact r.embeds h h1 h2 h3
  · push Not at h3
    obtain ⟨S', x', r'⟩ := exists_rep h' hr' h2
    exact r'.embeds h' h2 (by rw [tr_tr]; exact h1) (by rw [tr_tr]; exact r.few_cols h1 h3)

end TwoValued

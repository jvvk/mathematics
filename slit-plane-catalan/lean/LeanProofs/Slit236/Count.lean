import LeanProofs.Slit236.Cycles

/-!
# Stanley's Problems 236–237: labelled words (towards Lemma 4)

`LW T`: words of atoms carrying the labels of a finite set `T`, each label once. Forgetting the labels is `|T|!`-to-one
(`sum_LW`): a labelled word is an unlabelled word together with an ordering of `T`.
-/

namespace Slit236

open Finset

section Lists

variable {α : Type*} [DecidableEq α]

/-- Lists of length at most `k` with entries in `B`. -/
def listsOver (B : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | k + 1 => insert [] ((B ×ˢ listsOver B k).image fun p => p.1 :: p.2)

lemma mem_listsOver (B : Finset α) : ∀ (k : ℕ) (l : List α), l ∈ listsOver B k ↔ l.length ≤ k ∧ ∀ x ∈ l, x ∈ B
  | 0, l => by cases l <;> simp [listsOver]
  | k + 1, [] => by simp [listsOver]
  | k + 1, x :: l => by
    rw [listsOver, Finset.mem_insert, Finset.mem_image]
    simp only [reduceCtorEq, false_or, Finset.mem_product, Prod.exists, List.cons.injEq]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩
      rw [mem_listsOver B k] at hb
      exact ⟨by simp; omega, fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ha
        · exact hb.2 y hy⟩
    · rintro ⟨h1, h2⟩
      exact ⟨x, l, ⟨h2 x (by simp), (mem_listsOver B k l).2 ⟨by simp at h1; omega,
        fun y hy => h2 y (by simp [hy])⟩⟩, rfl, rfl⟩

end Lists

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Unlabelled words of exactly `k` atoms. -/
def AW (A : Type*) [Fintype A] [DecidableEq A] (k : ℕ) : Finset (List A) :=
  (listsOver (univ : Finset A) k).filter fun u => u.length = k

lemma mem_AW {k : ℕ} {u : List A} : u ∈ AW A k ↔ u.length = k := by
  simp [AW, mem_listsOver]; omega

/-- Labelled words with label set `T`. -/
def LW (A : Type*) [Fintype A] [DecidableEq A] (T : Finset ℕ) : Finset (List (A × ℕ)) :=
  (listsOver ((univ : Finset A) ×ˢ T) T.card).filter fun v => v.length = T.card ∧ (v.map Prod.snd).Nodup

lemma mem_LW {T : Finset ℕ} {v : List (A × ℕ)} :
    v ∈ LW A T ↔ v.length = T.card ∧ (v.map Prod.snd).Nodup ∧ ∀ x ∈ v, x.2 ∈ T := by
  simp only [LW, Finset.mem_filter, mem_listsOver, Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨_, h⟩, h1, h2⟩; exact ⟨h1, h2, h⟩
  · rintro ⟨h1, h2, h⟩; exact ⟨⟨h1.le, h⟩, h1, h2⟩

/-- The orderings of `T`. -/
noncomputable def Ords (T : Finset ℕ) : Finset (List ℕ) := T.toList.permutations.toFinset

lemma card_Ords (T : Finset ℕ) : (Ords T).card = T.card.factorial := by
  rw [Ords, List.toFinset_card_of_nodup (List.nodup_permutations _ (Finset.nodup_toList T)),
    List.length_permutations, Finset.length_toList]

lemma mem_Ords {T : Finset ℕ} {σ : List ℕ} : σ ∈ Ords T ↔ σ.Perm T.toList := by
  simp [Ords, List.mem_permutations]

/-- **Forgetting labels is `|T|!`-to-one.** -/
theorem sum_LW {M : Type*} [AddCommMonoid M] (T : Finset ℕ) (φ : List A → M) :
    ∑ v ∈ LW A T, φ (v.map Prod.fst) = T.card.factorial • ∑ u ∈ AW A T.card, φ u := by
  have hperm : ∀ σ : List ℕ, σ.Perm T.toList ↔ σ.length = T.card ∧ σ.Nodup ∧ ∀ a ∈ σ, a ∈ T := by
    intro σ
    constructor
    · intro h
      exact ⟨by rw [h.length_eq, Finset.length_toList], h.nodup_iff.2 (Finset.nodup_toList T),
        fun a ha => by rw [← Finset.mem_toList]; exact h.subset ha⟩
    · rintro ⟨hl, hnd, hsub⟩
      refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList T)).2 fun a => ?_
      rw [Finset.mem_toList]
      refine ⟨hsub a, fun ha => ?_⟩
      have hs : σ.toFinset ⊆ T := fun x hx => hsub x (List.mem_toFinset.1 hx)
      have heq : σ.toFinset = T := Finset.eq_of_subset_of_card_le hs (by
        rw [List.toFinset_card_of_nodup hnd, hl])
      rw [← heq] at ha; exact List.mem_toFinset.1 ha
  have e : ∑ v ∈ LW A T, φ (v.map Prod.fst) = ∑ p ∈ AW A T.card ×ˢ Ords T, φ p.1 := by
    refine Finset.sum_nbij' (fun v => (v.map Prod.fst, v.map Prod.snd)) (fun p => p.1.zip p.2) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, mem_LW] at hv
      simp only [Finset.mem_coe, Finset.mem_product, mem_AW, mem_Ords, hperm, List.length_map]
      exact ⟨hv.1, hv.1, hv.2.1, fun a ha => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha; exact hv.2.2 x hx⟩
    · rintro ⟨u, σ⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, mem_AW, mem_Ords, hperm] at hp
      simp only [Finset.mem_coe, mem_LW]
      refine ⟨by simp [hp.1, hp.2.1], ?_, fun x hx => hp.2.2.2 _ (List.of_mem_zip hx).2⟩
      rw [List.map_snd_zip (by omega)]; exact hp.2.2.1
    · intro v _; simp only; rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
    · rintro ⟨u, σ⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, mem_AW, mem_Ords, hperm] at hp
      simp only [Prod.mk.injEq]
      exact ⟨List.map_fst_zip (by omega), List.map_snd_zip (by omega)⟩
    · intro v _; rfl
  rw [e, Finset.sum_product, ← card_Ords T, Finset.smul_sum]
  exact Finset.sum_congr rfl fun u _ => by simp [Finset.sum_const]

/-! ### Canonical readings on a label set (L2) -/

section Canonical

variable {R : Type*} [CommRing R] (w : List A → R) (hw : ∀ (u : List A) (r : ℕ), w (u.rotate r) = w u)
  (Q : List A → Prop) [DecidablePred Q] (hQ : ∀ (u : List A) (r : ℕ), Q (u.rotate r) ↔ Q u)
  (Can : List (A × ℕ) → Prop) [DecidablePred Can]
  (hCan : ∀ c, Can c → Q (c.map Prod.fst))
  (hU : ∀ v : List (A × ℕ), Q (v.map Prod.fst) → v ≠ [] → (v.map Prod.snd).Nodup →
    ∃! r, r < v.length ∧ Can (v.rotate r))

lemma rotate_mem_LW {T : Finset ℕ} {v : List (A × ℕ)} (hv : v ∈ LW A T) (r : ℕ) : v.rotate r ∈ LW A T := by
  rw [mem_LW] at hv ⊢
  refine ⟨by rw [List.length_rotate]; exact hv.1, ?_, fun x hx => hv.2.2 x ((List.rotate_perm v r).subset hx)⟩
  rw [List.map_rotate]; exact (List.rotate_perm _ r).nodup_iff.2 hv.2.1

include hw hQ hCan hU in
/-- **Each labelled cycle is counted `k` times by its rotations**: `k · G(T) = ∑_{v} w(v)` over labelled words with
the cycle condition. -/
theorem card_mul_canon (T : Finset ℕ) (hT : T.Nonempty) :
    (T.card : R) * ∑ c ∈ (LW A T).filter Can, w (c.map Prod.fst) =
      ∑ v ∈ (LW A T).filter (fun v => Q (v.map Prod.fst)), w (v.map Prod.fst) := by
  have hk : 0 < T.card := hT.card_pos
  -- each word with the cycle condition has exactly one canonical rotation
  have h1 : ∀ v ∈ (LW A T).filter (fun v => Q (v.map Prod.fst)),
      w (v.map Prod.fst) = ∑ r ∈ Finset.range T.card, if Can (v.rotate r) then w (v.map Prod.fst) else 0 := by
    intro v hv
    rw [Finset.mem_filter, mem_LW] at hv
    have hne : v ≠ [] := by intro h; rw [h] at hv; simp at hv; omega
    obtain ⟨r, ⟨hr, hc⟩, huniq⟩ := hU v hv.2 hne hv.1.2.1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have : (Finset.range T.card).filter (fun r => Can (v.rotate r)) = {r} := by
      ext r'
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact huniq r' ⟨by omega, h2⟩
      · rintro rfl; exact ⟨by omega, hc⟩
    rw [this, Finset.card_singleton, one_smul]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
  -- reindex the pairs by the canonical rotation
  have h2 : ∑ p ∈ (LW A T).filter (fun v => Q (v.map Prod.fst)) ×ˢ Finset.range T.card,
      (if Can (p.1.rotate p.2) then w (p.1.map Prod.fst) else 0) =
      ∑ p ∈ (LW A T).filter Can ×ˢ Finset.range T.card, w (p.1.map Prod.fst) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun p => (p.1.rotate p.2, p.2)) (fun p => (p.1.rotate (T.card - p.2), p.2))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨v, r⟩ hp
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_filter, Set.mem_ofPred_eq] at hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨rotate_mem_LW hp.1.1.1 r, hp.2⟩, Finset.mem_range.1 hp.1.2⟩
    · rintro ⟨c, r⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
      have hlen : c.length = T.card := (mem_LW.1 hp.1.1).1
      have hback : (c.rotate (T.card - r)).rotate r = c := by
        rw [List.rotate_rotate, show T.card - r + r = c.length by omega, List.rotate_length]
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨⟨⟨rotate_mem_LW hp.1.1 _, ?_⟩, hp.2⟩, by rw [hback]; exact hp.1.2⟩
      rw [List.map_rotate, hQ]; exact hCan c hp.1.2
    · rintro ⟨v, r⟩ hp
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq] at hp
      have hlen : v.length = T.card := (mem_LW.1 hp.1.1.1).1
      simp only [Prod.mk.injEq, and_true]
      rw [List.rotate_rotate, show r + (T.card - r) = v.length by omega, List.rotate_length]
    · rintro ⟨c, r⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
      have hlen : c.length = T.card := (mem_LW.1 hp.1.1).1
      simp only [Prod.mk.injEq, and_true]
      rw [List.rotate_rotate, show T.card - r + r = c.length by omega, List.rotate_length]
    · rintro ⟨v, r⟩ _
      simp only [List.map_rotate, hw]
  rw [h2, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Canonical

/-! ### Sets of cycles on a label set (L3) -/

section Structures

variable {R : Type*} [CommRing R] (w : List A → R) (Can : List (A × ℕ) → Prop) [DecidablePred Can]

/-- The labels of a word. -/
def lset (c : List (A × ℕ)) : Finset ℕ := (c.map Prod.snd).toFinset

/-- Sets of canonical readings whose label sets partition `S`. -/
noncomputable def Str (S : Finset ℕ) : Finset (Finset (List (A × ℕ))) := by
  classical
  exact ((listsOver ((univ : Finset A) ×ˢ S) S.card).powerset).filter fun X =>
    (∀ c ∈ X, Can c ∧ c ≠ [] ∧ (c.map Prod.snd).Nodup) ∧ (∀ c ∈ X, ∀ d ∈ X, c ≠ d → Disjoint (lset c) (lset d)) ∧
      X.biUnion lset = S

lemma mem_Str {S : Finset ℕ} {X : Finset (List (A × ℕ))} : X ∈ Str Can S ↔
    (∀ c ∈ X, Can c ∧ c ≠ [] ∧ (c.map Prod.snd).Nodup) ∧ (∀ c ∈ X, ∀ d ∈ X, c ≠ d → Disjoint (lset c) (lset d)) ∧
      X.biUnion lset = S := by
  classical
  unfold Str
  simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨h1, -, h3⟩ c hc
  rw [mem_listsOver]
  have hsub : lset c ⊆ S := h3 ▸ Finset.subset_biUnion_of_mem lset hc
  refine ⟨?_, fun x hx => Finset.mem_product.2 ⟨Finset.mem_univ _, hsub ?_⟩⟩
  · have := Finset.card_le_card hsub
    rw [lset, List.toFinset_card_of_nodup (h1 c hc).2.2, List.length_map] at this; exact this
  · simp only [lset, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩

/-- The weight of a set of cycles. -/
def swt (X : Finset (List (A × ℕ))) : R := ∏ c ∈ X, w (c.map Prod.fst)

/-- The weighted number of sets of cycles on `S`. -/
noncomputable def Fs (S : Finset ℕ) : R := ∑ X ∈ Str Can S, swt w X

/-- The weighted number of canonical readings with label set `T`. -/
noncomputable def Gs (T : Finset ℕ) : R := ∑ c ∈ (LW A T).filter Can, w (c.map Prod.fst)

lemma lset_card {c : List (A × ℕ)} (h : (c.map Prod.snd).Nodup) : (lset c).card = c.length := by
  rw [lset, List.toFinset_card_of_nodup h, List.length_map]

lemma mem_LW_lset {c : List (A × ℕ)} (h : (c.map Prod.snd).Nodup) : c ∈ LW A (lset c) := by
  rw [mem_LW]
  exact ⟨(lset_card h).symm, h, fun x hx => by simp only [lset, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩⟩

lemma lset_of_mem_LW {T : Finset ℕ} {c : List (A × ℕ)} (h : c ∈ LW A T) : lset c = T := by
  rw [mem_LW] at h
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; simp only [lset, List.mem_toFinset, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact h.2.2 y hy
  · rw [lset_card h.2.1, h.1]

/-- The canonical readings that could hold the label `M`, inside `S`. -/
noncomputable def candidates (S : Finset ℕ) (M : ℕ) : Finset (List (A × ℕ)) :=
  (S.powerset.filter (M ∈ ·)).biUnion fun T => (LW A T).filter Can

lemma mem_candidates {S : Finset ℕ} {M : ℕ} {c : List (A × ℕ)} :
    c ∈ candidates Can S M ↔ Can c ∧ (c.map Prod.snd).Nodup ∧ lset c ⊆ S ∧ M ∈ lset c := by
  simp only [candidates, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨T, ⟨hTS, hM⟩, hc, hcan⟩
    have := lset_of_mem_LW hc
    exact ⟨hcan, (mem_LW.1 hc).2.1, this ▸ hTS, this ▸ hM⟩
  · rintro ⟨hcan, hnd, hsub, hM⟩
    exact ⟨lset c, ⟨hsub, hM⟩, mem_LW_lset hnd, hcan⟩

/-- Regroup by the label set of the cycle holding `M`. -/
lemma sum_candidates (S : Finset ℕ) (M : ℕ) (g : List (A × ℕ) → R) :
    ∑ T ∈ S.powerset.filter (M ∈ ·), ∑ c ∈ (LW A T).filter Can, g c = ∑ c ∈ candidates Can S M, g c := by
  rw [candidates, Finset.sum_biUnion]
  intro T _ T' _ hTT'
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro c hc hc'
  exact hTT' ((lset_of_mem_LW (Finset.mem_filter.1 hc).1).symm.trans (lset_of_mem_LW (Finset.mem_filter.1 hc').1))

open Classical in
/-- The cycle of `X` holding the label `M`. -/
noncomputable def pick (X : Finset (List (A × ℕ))) (M : ℕ) : List (A × ℕ) :=
  if h : ∃ c ∈ X, M ∈ lset c then Classical.choose h else []

lemma pick_spec {S : Finset ℕ} {X : Finset (List (A × ℕ))} (hX : X ∈ Str Can S) {M : ℕ} (hM : M ∈ S) :
    pick X M ∈ X ∧ M ∈ lset (pick X M) := by
  have h : ∃ c ∈ X, M ∈ lset c := by
    rw [mem_Str] at hX; rw [← hX.2.2, Finset.mem_biUnion] at hM; exact hM
  unfold pick; rw [dif_pos h]; exact Classical.choose_spec h

lemma eq_pick {S : Finset ℕ} {X : Finset (List (A × ℕ))} (hX : X ∈ Str Can S) {M : ℕ} (hM : M ∈ S)
    {c : List (A × ℕ)} (hc : c ∈ X) (hMc : M ∈ lset c) : c = pick X M := by
  by_contra hne
  have hp := pick_spec Can hX hM
  have := (mem_Str Can).1 hX |>.2.1 c hc _ hp.1 hne
  exact Finset.disjoint_left.1 this hMc hp.2

lemma insert_mem_Str {S : Finset ℕ} {M : ℕ} {c : List (A × ℕ)} {Y : Finset (List (A × ℕ))}
    (hc : c ∈ candidates Can S M) (hY : Y ∈ Str Can (S \ lset c)) : insert c Y ∈ Str Can S ∧ c ∉ Y := by
  rw [mem_candidates] at hc
  obtain ⟨hcan, hnd, hsub, hMc⟩ := hc
  have hY' := (mem_Str Can).1 hY
  have hdis : ∀ d ∈ Y, Disjoint (lset c) (lset d) := by
    intro d hd
    have : lset d ⊆ S \ lset c := hY'.2.2 ▸ Finset.subset_biUnion_of_mem lset hd
    exact Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 (this hx')).2 hx
  have hcY : c ∉ Y := fun h => Finset.disjoint_left.1 (hdis c h) hMc hMc
  have hcne : c ≠ [] := by intro h; rw [h] at hMc; simp [lset] at hMc
  refine ⟨?_, hcY⟩
  rw [mem_Str]
  refine ⟨fun d hd => ?_, fun d hd e he hde => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hd with rfl | hd
    · exact ⟨hcan, hcne, hnd⟩
    · exact hY'.1 d hd
  · rcases Finset.mem_insert.1 hd with hdc | hd' <;> rcases Finset.mem_insert.1 he with hec | he'
    · exact absurd (hdc.trans hec.symm) hde
    · rw [hdc]; exact hdis e he'
    · rw [hec]; exact (hdis d hd').symm
    · exact hY'.2.1 d hd' e he' hde
  · rw [Finset.biUnion_insert, hY'.2.2, Finset.union_sdiff_of_subset hsub]

/-- **Removing the cycle that holds `M`.** -/
theorem Fs_split (S : Finset ℕ) {M : ℕ} (hM : M ∈ S) :
    Fs w Can S = ∑ c ∈ candidates Can S M, w (c.map Prod.fst) * Fs w Can (S \ lset c) := by
  classical
  set D := (candidates Can S M).biUnion fun c => (Str Can (S \ lset c)).image (Prod.mk c)
  have hD : ∀ p, p ∈ D ↔ p.1 ∈ candidates Can S M ∧ p.2 ∈ Str Can (S \ lset p.1) := by
    rintro ⟨c, Y⟩
    simp only [D, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨c', hc', Y', hY', rfl, rfl⟩; exact ⟨hc', hY'⟩
    · rintro ⟨hc, hY⟩; exact ⟨c, hc, Y, hY, rfl, rfl⟩
  have hrhs : ∑ c ∈ candidates Can S M, w (c.map Prod.fst) * Fs w Can (S \ lset c) =
      ∑ p ∈ D, w (p.1.map Prod.fst) * swt w p.2 := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fs, Finset.mul_sum, Finset.sum_image (fun Y _ Y' _ h => (Prod.mk.inj h).2)]
    · intro c _ c' _ hcc'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨Y, _, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨Y', _, h⟩ := Finset.mem_image.1 hp'
      exact hcc' (Prod.mk.inj h).1.symm
  rw [hrhs, Fs]
  refine Finset.sum_nbij' (fun X => (pick X M, X.erase (pick X M))) (fun p => insert p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    have hp := pick_spec Can hX hM
    have hX' := (mem_Str Can).1 hX
    rw [hD, mem_candidates]
    refine ⟨⟨(hX'.1 _ hp.1).1, (hX'.1 _ hp.1).2.2, hX'.2.2 ▸ Finset.subset_biUnion_of_mem lset hp.1, hp.2⟩, ?_⟩
    rw [mem_Str]
    refine ⟨fun c hc => hX'.1 c (Finset.mem_of_mem_erase hc),
      fun c hc d hd hcd => hX'.2.1 c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd) hcd, ?_⟩
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro ⟨d, ⟨hdp, hd⟩, hx⟩
      refine ⟨hX'.2.2 ▸ Finset.mem_biUnion.2 ⟨d, hd, hx⟩, fun hxp => ?_⟩
      exact Finset.disjoint_left.1 (hX'.2.1 d hd _ hp.1 hdp) hx hxp
    · rintro ⟨hxS, hxp⟩
      rw [← hX'.2.2, Finset.mem_biUnion] at hxS
      obtain ⟨d, hd, hx⟩ := hxS
      exact ⟨d, ⟨fun e => hxp (e ▸ hx), hd⟩, hx⟩
  · rintro ⟨c, Y⟩ hp
    rw [hD] at hp
    exact (insert_mem_Str Can hp.1 hp.2).1
  · intro X hX
    exact Finset.insert_erase (pick_spec Can hX hM).1
  · rintro ⟨c, Y⟩ hp
    rw [hD] at hp
    obtain ⟨hins, hcY⟩ := insert_mem_Str Can hp.1 hp.2
    have hMc := ((mem_candidates Can).1 hp.1).2.2.2
    have hpk : pick (insert c Y) M = c := (eq_pick Can hins hM (Finset.mem_insert_self c Y) hMc).symm
    simp only [hpk, Finset.erase_insert hcY]
  · intro X hX
    simp only [swt]
    exact (Finset.mul_prod_erase X (fun c => w (c.map Prod.fst)) (pick_spec Can hX hM).1).symm

end Structures

/-! ### The count depends only on the number of labels -/

section Phi

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (w : List A → R)
  (Q : List A → Prop) [DecidablePred Q] (Can : List (A × ℕ) → Prop) [DecidablePred Can]

/-- Words of `k` atoms satisfying the cycle condition, weighted. -/
noncomputable def Ek (k : ℕ) : R := ∑ u ∈ (AW A k).filter Q, w u

/-- The weighted number of sets of cycles on `K` labels. -/
noncomputable def Phi : ℕ → R
  | 0 => 1
  | K + 1 => ∑ k ∈ Finset.range (K + 1), (K.choose k : R) * (k.factorial : R) * Ek w Q (k + 1) * Phi (K - k)
decreasing_by omega

variable {w Q Can}

/-- `G(T) = (|T| - 1)! E_|T|`. -/
lemma Gs_eq (hw : ∀ (u : List A) (r : ℕ), w (u.rotate r) = w u) (hQ : ∀ (u : List A) (r : ℕ), Q (u.rotate r) ↔ Q u)
    (hCan : ∀ c, Can c → Q (c.map Prod.fst))
    (hU : ∀ v : List (A × ℕ), Q (v.map Prod.fst) → v ≠ [] → (v.map Prod.snd).Nodup →
      ∃! r, r < v.length ∧ Can (v.rotate r))
    {T : Finset ℕ} (hT : T.Nonempty) : Gs w Can T = ((T.card - 1).factorial : R) * Ek w Q T.card := by
  have h1 := card_mul_canon w hw Q hQ Can hCan hU T hT
  have h2 := sum_LW T (fun u => if Q u then w u else 0)
  rw [← Finset.sum_filter, ← Finset.sum_filter] at h2
  have hk : 0 < T.card := hT.card_pos
  apply mul_left_cancel₀ (show (T.card : R) ≠ 0 by exact_mod_cast hk.ne')
  rw [Gs, h1, h2, nsmul_eq_mul, Ek, ← mul_assoc, ← Nat.cast_mul, Nat.mul_factorial_pred hk.ne']

lemma Str_empty : Str (A := A) Can ∅ = {∅} := by
  ext X
  rw [mem_Str, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, -, h3⟩
    by_contra hne
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 hne
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (h1 c hc).2.1
    have : x.2 ∈ X.biUnion lset := Finset.mem_biUnion.2 ⟨_, hc, by simp [lset]⟩
    rw [h3] at this; simp at this
  · rintro rfl; simp

/-- **The weighted number of sets of cycles on `S` depends only on `|S|`.** -/
theorem Fs_eq_Phi (hw : ∀ (u : List A) (r : ℕ), w (u.rotate r) = w u)
    (hQ : ∀ (u : List A) (r : ℕ), Q (u.rotate r) ↔ Q u) (hCan : ∀ c, Can c → Q (c.map Prod.fst))
    (hU : ∀ v : List (A × ℕ), Q (v.map Prod.fst) → v ≠ [] → (v.map Prod.snd).Nodup →
      ∃! r, r < v.length ∧ Can (v.rotate r)) :
    ∀ (K : ℕ) (S : Finset ℕ), S.card = K → Fs w Can S = Phi w Q K := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  intro S hS
  rcases K with _ | K
  · rw [Finset.card_eq_zero] at hS; subst hS
    rw [Fs, Str_empty, Finset.sum_singleton, swt, Finset.prod_empty, Phi]
  · have hne : S.Nonempty := by rw [← Finset.card_pos]; omega
    set M := S.max' hne
    have hM : M ∈ S := S.max'_mem hne
    rw [Fs_split w Can S hM]
    rw [← sum_candidates Can S M (fun c => w (c.map Prod.fst) * Fs w Can (S \ lset c))]
    have hstep : ∀ T ∈ S.powerset.filter (M ∈ ·), ∑ c ∈ (LW A T).filter Can, w (c.map Prod.fst) * Fs w Can (S \ lset c) =
        ((T.card - 1).factorial : R) * Ek w Q T.card * Phi w Q (K + 1 - T.card) := by
      intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have hTne : T.Nonempty := ⟨M, hT.2⟩
      have hFs : Fs w Can (S \ T) = Phi w Q (K + 1 - T.card) := by
        refine ih _ ?_ _ ?_
        · have := hTne.card_pos; have := Finset.card_le_card hT.1; omega
        · rw [Finset.card_sdiff_of_subset hT.1, hS]
      rw [Finset.sum_congr rfl fun c hc => by rw [lset_of_mem_LW (Finset.mem_filter.1 hc).1],
        ← Finset.sum_mul, ← Gs, Gs_eq hw hQ hCan hU hTne, hFs]
    rw [Finset.sum_congr rfl hstep]
    -- reindex by `T.erase M`
    have hre : ∑ T ∈ S.powerset.filter (M ∈ ·), ((T.card - 1).factorial : R) * Ek w Q T.card * Phi w Q (K + 1 - T.card) =
        ∑ U ∈ (S.erase M).powerset, ((U.card).factorial : R) * Ek w Q (U.card + 1) * Phi w Q (K - U.card) := by
      refine Finset.sum_nbij' (fun T => T.erase M) (fun U => insert M U) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        rw [Finset.mem_powerset]
        exact Finset.erase_subset_erase M hT.1
      · intro U hU
        rw [Finset.mem_powerset] at hU
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset hM (hU.trans (Finset.erase_subset M S)), Finset.mem_insert_self M U⟩
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        exact Finset.insert_erase hT.2
      · intro U hU
        rw [Finset.mem_powerset] at hU
        exact Finset.erase_insert (fun h => by have := hU h; simp at this)
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        have hc := Finset.card_erase_of_mem hT.2
        have hpos : 0 < T.card := Finset.card_pos.2 ⟨M, hT.2⟩
        rw [hc, show T.card - 1 + 1 = T.card by omega, show K - (T.card - 1) = K + 1 - T.card by omega]
    rw [hre, Finset.sum_powerset_apply_card (fun m => ((m.factorial : ℕ) : R) * Ek w Q (m + 1) * Phi w Q (K - m)),
      Finset.card_erase_of_mem hM, hS, Nat.add_sub_cancel, Phi]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [nsmul_eq_mul]; ring

end Phi

end Slit236

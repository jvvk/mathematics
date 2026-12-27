import LeanProofs.CubeTiling.Joint

/-!
# Flagged clusters are small (Section 11.3)
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace CubeTiling

open Finset RandomTree.Colour Real
open scoped Classical Nat

variable {V : Type} [Fintype V]

/-- `U` is a subtree with top `u`. -/
def Conn (p : V → Option V) (U : Finset V) (u : V) : Prop :=
  u ∈ U ∧ ∀ x ∈ U, x ≠ u → ∃ w ∈ U, p x = some w

theorem Conn.le {p : V → Option V} (hp : Acyc p) {U : Finset V} {u : V} (h : Conn p U u) :
    ∀ x ∈ U, Le p u x := by
  intro x
  induction x using hp.induction with
  | _ x ih =>
    intro hx
    by_cases e : x = u
    · rw [e]; exact Le.refl _
    · obtain ⟨w, hw, hxw⟩ := h.2 x hx e
      exact (ih w hxw hw).trans (Le.parent hxw)

theorem exists_conn {p : V → Option V} {o : V} (H : RT p o) (Fl : V → Prop) (u : V) (k : ℕ) :
    k + 1 ≤ #(cl p Fl u) → ∃ U ⊆ cl p Fl u, #U = k + 1 ∧ Conn p U u := by
  induction k with
  | zero =>
    intro _
    refine ⟨{u}, ?_, by simp, by simp, by simp⟩
    rw [Finset.singleton_subset_iff]
    exact mem_filter.2 ⟨mem_univ _, Le.refl _, fun z h1 h2 h3 => absurd (H.antisymm h2 h1) h3⟩
  | succ k ih =>
    intro hk
    obtain ⟨U, h1, h2, h3, h4⟩ := ih (by omega)
    have : (cl p Fl u \ U).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset h1]; omega
    obtain ⟨w, hw, hmin⟩ := (cl p Fl u \ U).exists_min_image (dep p) this
    obtain ⟨w1, w2⟩ := mem_sdiff.1 hw
    obtain ⟨-, w3, w4⟩ := mem_filter.1 w1
    have hwu : w ≠ u := fun e => w2 (e ▸ h3)
    have hwo : w ≠ o := by rintro rfl; exact hwu (le_of_none H.root w3).symm
    obtain ⟨z, hz⟩ := H.exists_parent hwo
    have hzw := Le.parent hz
    have huz : Le p u z := ((le_iff hz).1 w3).resolve_left fun e => hwu e.symm
    have hzc : z ∈ cl p Fl u := mem_filter.2 ⟨mem_univ _, huz, fun t a b c => w4 t a (b.trans hzw) c⟩
    have hzU : z ∈ U := by
      by_contra hn
      have := hmin z (mem_sdiff.2 ⟨hzc, hn⟩)
      exact absurd (dep_lt H hzw (H.ne_parent hz)) (not_lt.2 this)
    refine ⟨insert w U, Finset.insert_subset w1 h1, by rw [Finset.card_insert_of_notMem w2, h2],
      mem_insert_of_mem h3, fun x hx hne => ?_⟩
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨z, mem_insert_of_mem hzU, hz⟩
    · obtain ⟨t, a, b⟩ := h4 x hx hne
      exact ⟨t, mem_insert_of_mem a, b⟩

/-- The edges of a subtree. -/
def cut (q : V → Option V) (U : Finset V) (u : V) (x : V) : Option V :=
  if x ∈ U ∧ x ≠ u then q x else none

theorem cut_ext (q : V → Option V) (U : Finset V) (u : V) : Ext (cut q U u) q := fun x w h => by
  unfold cut at h; split_ifs at h; exact h

theorem cut_edges {q : V → Option V} {U : Finset V} {u : V} (h : Conn q U u) :
    edges (cut q U u) = U.erase u := by
  ext x
  unfold edges
  rw [mem_filter, mem_erase]
  unfold cut
  constructor
  · rintro ⟨-, h1⟩
    by_contra hn
    rw [if_neg fun h => hn ⟨h.2, h.1⟩] at h1; exact h1 rfl
  · rintro ⟨h1, h2⟩
    refine ⟨mem_univ _, ?_⟩
    rw [if_pos ⟨h2, h1⟩]
    obtain ⟨w, -, e⟩ := h.2 x h2 h1
    rw [e]; simp

/-- The partial maps that are subtrees with vertex set `U`. -/
def isCut (U : Finset V) (r : V → Option V) : Prop :=
  Acyc r ∧ (∀ x ∉ U, r x = none) ∧ ∃ u, Conn r U u ∧ r u = none

theorem cut_isCut {q : V → Option V} (hq : Acyc q) {U : Finset V} {u : V} (h : Conn q U u) :
    isCut U (cut q U u) := by
  refine ⟨hq.anti (cut_ext _ _ _), fun x hx => by unfold cut; rw [if_neg fun h => hx h.1], u,
    ⟨h.1, fun x hx hne => ?_⟩, by unfold cut; rw [if_neg fun h => h.2 rfl]⟩
  obtain ⟨w, hw, e⟩ := h.2 x hx hne
  exact ⟨w, hw, by unfold cut; rw [if_pos ⟨hx, hne⟩, e]⟩

theorem card_isCut (U : Finset V) (hU : 1 ≤ #U) :
    #((univ : Finset (V → Option V)).filter (isCut U)) ≤ #U ^ (#U - 1) := by
  obtain ⟨d, hd⟩ := Finset.card_pos.1 hU
  haveI : Nonempty U := ⟨⟨d, hd⟩⟩
  have hc : #(rootedTrees U) = #U ^ (#U - 1) := by rw [card_rooted', Fintype.card_coe]
  rw [← hc]
  refine Finset.card_le_card_of_injOn (fun r => rs r U) ?_ ?_
  · intro r hr
    obtain ⟨-, h1, h2, u, h3, h4⟩ := mem_filter.1 (mem_coe.1 hr)
    have m1 : rs r U ∈ rootedTrees U ↔ _ := mem_rooted'
    rw [Finset.mem_coe, m1]
    exact ⟨_, rs_rooted h1 h3.1 h3.2 fun w hw => by rw [h4] at hw; cases hw⟩
  · intro r hr r' hr' e
    obtain ⟨-, h1, h2, u, h3, h4⟩ := mem_filter.1 (mem_coe.1 hr)
    obtain ⟨-, h1', h2', u', h3', h4'⟩ := mem_filter.1 (mem_coe.1 hr')
    have aux : ∀ {r r' : V → Option V} {u : V}, Conn r U u → r u = none → rs r U = rs r' U →
        ∀ x ∈ U, ∀ w, r x = some w → r' x = some w := by
      intro r r' u h3 h4 e x hx w hw
      have hne : x ≠ u := by rintro rfl; rw [h4] at hw; cases hw
      obtain ⟨t, ht, ht'⟩ := h3.2 x hx hne
      have t1 : rs r' U ⟨x, hx⟩ = some ⟨t, ht⟩ := by rw [← e]; exact rs_some.2 ht'
      rw [← hw, ht']; exact rs_some.1 t1
    funext x
    by_cases hx : x ∈ U
    · cases a : r x with
      | some w => exact (aux h3 h4 e x hx w a).symm
      | none =>
        cases b : r' x with
        | none => rfl
        | some w => rw [aux h3' h4' e.symm x hx w b] at a; cases a
    · rw [h2 x hx, h2' x hx]

/-- The mean number of subtrees with `k + 1` vertices is at most `N e ^ (k + 1)`. -/
theorem conn_moment [Nonempty V] (k : ℕ) :
    ∑ q ∈ rootedTrees V,
      (#((univ : Finset (Finset V × V)).filter fun z => #z.1 = k + 1 ∧ Conn q z.1 z.2) : ℝ) ≤
      (Fintype.card V : ℝ) ^ (Fintype.card V - 1) * (Fintype.card V * exp 1 ^ (k + 1)) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  let js : Finset (Finset V × (V → Option V)) := univ.filter fun j => #j.1 = k + 1 ∧ isCut j.1 j.2 ∧
    #(edges j.2) = k
  refine (first_moment js Prod.snd _ (fun q z => (z.1, cut q z.1 z.2)) ?_ ?_).trans ?_
  · intro q hq z hz
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hz
    obtain ⟨o, H⟩ := mem_rooted.1 hq
    refine ⟨mem_filter.2 ⟨mem_univ _, h1, cut_isCut H.acyc h2, ?_⟩, cut_ext _ _ _⟩
    dsimp only
    rw [cut_edges h2, Finset.card_erase_of_mem h2.1, h1]; rfl
  · intro q hq z hz z' hz' e
    obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨-, h1', h2'⟩ := mem_filter.1 (mem_coe.1 hz')
    dsimp only at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine Prod.ext e1 ?_
    by_contra hne
    have t := cut_edges h2
    rw [e2, cut_edges h2', ← e1] at t
    have : z.2 ∈ z.1.erase z'.2 := mem_erase.2 ⟨hne, h2.1⟩
    rw [t] at this
    exact (mem_erase.1 this).1 rfl
  · gcongr
    rw [Finset.sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2.2.2], Finset.sum_const, nsmul_eq_mul]
    have h1 : #js ≤ (Fintype.card V).choose (k + 1) * (k + 1) ^ k := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := powersetCard (k + 1) (univ : Finset V))
        (fun z hz => mem_coe.2 (mem_powersetCard.2 ⟨Finset.subset_univ _, (mem_filter.1 (mem_coe.1 hz)).2.1⟩))]
      refine (Finset.sum_le_card_nsmul _ _ ((k + 1) ^ k) fun U hU => ?_).trans (le_of_eq ?_)
      · have hU' := (mem_powersetCard.1 hU).2
        have := card_isCut U (by omega)
        rw [hU'] at this
        refine le_trans (Finset.card_le_card_of_injOn Prod.snd ?_ ?_) this
        · intro z hz
          obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hz)
          exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, b ▸ (mem_filter.1 a).2.2.1⟩)
        · intro z hz z' hz' e
          exact Prod.ext ((mem_filter.1 (mem_coe.1 hz)).2.trans (mem_filter.1 (mem_coe.1 hz')).2.symm) e
      · rw [Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
    have h2 : ((Fintype.card V).choose (k + 1) : ℝ) ≤ (Fintype.card V : ℝ) ^ (k + 1) / (k + 1) ! :=
      Nat.choose_le_pow_div _ _
    have h3 : ((k + 1 : ℕ) : ℝ) ^ (k + 1) / (k + 1) ! ≤ exp ((k + 1 : ℕ) : ℝ) :=
      Real.pow_div_factorial_le_exp _ (by positivity) _
    calc (#js : ℝ) * (Fintype.card V : ℝ)⁻¹ ^ k ≤
          ((Fintype.card V : ℝ) ^ (k + 1) / (k + 1) ! * ((k + 1 : ℕ) : ℝ) ^ k) * (Fintype.card V : ℝ)⁻¹ ^ k := by
          gcongr
          refine (Nat.cast_le.2 h1).trans ?_
          rw [Nat.cast_mul, Nat.cast_pow]
          gcongr
      _ = Fintype.card V * (((k + 1 : ℕ) : ℝ) ^ k / (k + 1) !) := by
          have : (Fintype.card V : ℝ) ^ k * (Fintype.card V : ℝ)⁻¹ ^ k = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hN.ne', one_pow]
          rw [pow_succ]
          linear_combination (Fintype.card V * (((k + 1 : ℕ) : ℝ) ^ k / (k + 1) !)) * this
      _ ≤ Fintype.card V * (((k + 1 : ℕ) : ℝ) ^ (k + 1) / (k + 1) !) := by
          gcongr
          · push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
          · omega
      _ ≤ _ := by
          rw [← Real.exp_nat_mul, mul_one]; gcongr

/-! ### Flags -/

/-- The flagged vertices. -/
def fl (p : V → Option V) (S : Finset V) (μ : V → V) (v : V) : Prop := μ v ∈ S ∨ Le p (μ v) v

/-- Half of a set has its partners outside. -/
theorem exists_outer {μ : V → V} (hμ : IsPairing μ) (A : Finset V) :
    ∃ T ⊆ A, #A ≤ 2 * #T ∧ ∀ x ∈ T, μ x ∉ T := by
  obtain ⟨T, hT, hmax⟩ := (A.powerset.filter fun T => ∀ x ∈ T, μ x ∉ T).exists_max_image (fun T => #T)
    ⟨∅, by simp⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hT
  rw [mem_powerset] at h1
  refine ⟨T, h1, ?_, h2⟩
  have : A ⊆ T ∪ T.image μ := by
    intro x hx
    by_cases hxT : x ∈ T
    · exact mem_union_left _ hxT
    by_contra hn
    have hxi : ∀ y ∈ T, μ y ≠ x := fun y hy e => hn (mem_union_right _ (mem_image.2 ⟨y, hy, e⟩))
    have := hmax (insert x T) (mem_filter.2 ⟨mem_powerset.2 (Finset.insert_subset hx h1), ?_⟩)
    · rw [Finset.card_insert_of_notMem hxT] at this; omega
    · intro y hy hy'
      rcases mem_insert.1 hy with rfl | hy <;> rcases mem_insert.1 hy' with h | h
      · exact hμ.ne _ h
      · exact hxi _ h (hμ.invol _)
      · exact hxi y hy h
      · exact h2 y hy h
  have h3 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have h4 : #(T.image μ) ≤ #T := Finset.card_image_le
  omega

theorem flags_prob {opp : V → V} (hopp : IsPairing opp) {p : V → Option V} {S : Finset V} {d : ℕ}
    (hd : ∀ v, #S + dep p v ≤ d) (A : Finset V) (hA : 4 * #A < Fintype.card V) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hs : 2 * (d : ℝ) ≤ s ^ 2 * Fintype.card V) :
    mprob opp (fun μ => ∀ x ∈ A, fl p S μ x) ≤ (2 * s) ^ #A := by
  let D : V → Finset V := fun x => S ∪ univ.filter fun z => Le p z x
  have hD : ∀ x, #(D x) ≤ d := fun x => (Finset.card_union_le _ _).trans (hd x)
  have hN : (0 : ℝ) < Fintype.card V := by
    have : 0 < Fintype.card V := by omega
    exact_mod_cast this
  have h1 : mprob opp (fun μ => ∀ x ∈ A, fl p S μ x) ≤
      ∑ T ∈ A.powerset.filter (fun T => #A ≤ 2 * #T), mprob opp (fun μ => ∀ x ∈ T, μ x ∈ D x ∧ μ x ∉ T) := by
    unfold mprob prob mean
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ((unif _).pos σ)
    dsimp only
    split_ifs with h
    · obtain ⟨T, t1, t2, t3⟩ := exists_outer (cj_pairing hopp σ) A
      have t4 : ∀ x ∈ T, cj opp σ x ∈ D x ∧ cj opp σ x ∉ T := fun x hx => by
        refine ⟨?_, t3 x hx⟩
        rcases h x (t1 hx) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (by simpa using h)
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => by split_ifs <;> norm_num)
        (mem_filter.2 ⟨mem_powerset.2 t1, t2⟩))
      rw [if_pos t4]
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  refine h1.trans ((Finset.sum_le_card_nsmul _ _ (s ^ #A) fun T hT => ?_).trans ?_)
  · obtain ⟨t1, t2⟩ := mem_filter.1 hT
    have t3 := Finset.card_le_card (mem_powerset.1 t1)
    refine (match_sets hopp T D (fun x _ => hD x) t3 (by omega)).trans ?_
    have h4 : (4 * #A : ℝ) ≤ Fintype.card V := by exact_mod_cast hA.le
    have h5 : (0 : ℝ) < (Fintype.card V : ℝ) - 2 * #A := by linarith
    have h6 : (d : ℝ) * ((Fintype.card V : ℝ) - 2 * #A)⁻¹ ≤ s ^ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h5]
      nlinarith [sq_nonneg s]
    calc _ ≤ (s ^ 2) ^ #T := by gcongr
      _ = s ^ (2 * #T) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_of_le_one hs0 hs1 t2
  · rw [nsmul_eq_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Finset.card_filter_le A.powerset (fun T => #A ≤ 2 * #T)
    rw [Finset.card_powerset] at this
    exact_mod_cast this

/-- All vertices of a subtree other than the top are flagged. -/
def Flg (p : V → Option V) (S : Finset V) (z : Finset V × V) (μ : V → V) : Prop :=
  ∀ x ∈ z.1.erase z.2, fl p S μ x

/-- The mean number of large clusters over the pairing. -/
theorem cluster_mean {opp : V → V} (hopp : IsPairing opp) {p : V → Option V} {o : V} (H : RT p o)
    {S : Finset V} {d : ℕ} (hd : ∀ v, #S + dep p v ≤ d) {k : ℕ} (hk : 4 * k < Fintype.card V) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs : 2 * (d : ℝ) ≤ s ^ 2 * Fintype.card V) :
    mean (unif (Equiv.Perm V)) (fun σ => (#(univ.filter fun u => k + 1 ≤ #(cl p (fl p S (cj opp σ)) u)) : ℝ)) ≤
      #((univ : Finset (Finset V × V)).filter fun z => #z.1 = k + 1 ∧ Conn p z.1 z.2) * (2 * s) ^ k := by
  let Z : Finset (Finset V × V) := univ.filter fun z => #z.1 = k + 1 ∧ Conn p z.1 z.2
  refine le_trans (mean_mono' _ fun σ => ?_) ((mean_card (opp := opp) Z (Flg p S)).trans_le ?_)
  · set μ := cj opp σ
    have hex : ∀ u, ∃ U, k + 1 ≤ #(cl p (fl p S μ) u) → U ⊆ cl p (fl p S μ) u ∧ #U = k + 1 ∧ Conn p U u := by
      intro u
      by_cases h : k + 1 ≤ #(cl p (fl p S μ) u)
      · obtain ⟨U, h⟩ := exists_conn H (fl p S μ) u k h; exact ⟨U, fun _ => h⟩
      · exact ⟨∅, fun h' => absurd h' h⟩
    choose f hf using hex
    refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun u => (f u, u)) ?_ fun a _ b _ e =>
      congrArg Prod.snd e)
    intro u hu
    obtain ⟨h1, h2, h3⟩ := hf u (mem_filter.1 (mem_coe.1 hu)).2
    rw [Finset.mem_coe, mem_filter, mem_filter]
    refine ⟨⟨mem_univ _, h2, h3⟩, fun x hx => ?_⟩
    obtain ⟨a, b⟩ := mem_erase.1 hx
    obtain ⟨-, c1, c2⟩ := mem_filter.1 (h1 b)
    exact c2 x c1 (Le.refl _) a
  · rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hz
    have h3 : #(z.1.erase z.2) = k := by rw [Finset.card_erase_of_mem h2.1, h1]; rfl
    have := flags_prob hopp hd (z.1.erase z.2) (by omega) hs0 hs1 hs
    rwa [h3] at this

end CubeTiling

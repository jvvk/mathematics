import SawBound.Columns
noncomputable section
namespace SawBound

variable {l r : Side} {d i s : ℕ} {p : Port}
abbrev Joined (l r : Side) (d i : ℕ) (p : Port) :=
  {w : Block l r d // ordered w.val (pad l+i) p}

theorem bare (hd : i < d) (w : Block l r d) :
    Plain ((pad l+i)+(d-i+pad r)) w.val :=
  ⟨w.property.1,by rw [w.property.2.1];omega⟩

theorem whole_iff (hi : 1 ≤ i) (hd : i < d) (w : Whole (pad l+i) (d-i+pad r) p)
    (a : LeftHalf (pad l+i) p) (b : RightHalf (d-i+pad r) p)
    (h : Preserves (pad l+i) (d-i+pad r) w.val a.val b.val) :
    Valid l r d w.val ↔ Valid l (some p) i a.val ∧ Valid (some p) r (d-i) b.val := by
  have hw := w.property.1
  have ha := a.property.1
  have hb := b.property.1
  have ew : endX w.val = ((pad l + d + pad r : ℕ) : ℤ) := by rw [hw.2]; omega
  have ea : endX a.val = ((pad l+i+pad (some p) : ℕ) : ℤ) := ha.2
  have eb : endX b.val = ((pad (some p)+(d-i)+pad r : ℕ) : ℤ) := by
    rw [hb.2, show pad (some p) = 1 from rfl, add_assoc]
  have L (q : Port) (e : l = some q) : cap w.val 1 1 q q.2.2 ↔ cap a.val 1 1 q q.2.2 := by
    have hk : 1 < pad l+i := by simp [e,pad];omega
    change (ordered _ _ _ ∧ occupancy _ _ = _) ↔ (ordered _ _ _ ∧ occupancy _ _ = _)
    rw [(h.left 1 le_rfl hk).order,h.occL 1 le_rfl hk.le]
  have R' (q : Port) (e : r = some q) :
      cap w.val (pad l+d) (pad l+d+1) q q.2.1 ↔
      cap b.val (pad (some p)+(d-i)) (pad (some p)+(d-i)+1) q q.2.1 := by
    have ht : d-i < d-i+pad r := by simp [e,pad]
    have hc := h.right (d-i) (by omega) ht
    have ho := h.occR (d-i+1) (by omega) ht
    rw [← add_assoc (pad l+i) (d-i) 1,← add_assoc 1 (d-i) 1] at ho
    rw [show pad l+i+(d-i)=pad l+d by omega] at hc ho
    change (ordered _ _ _ ∧ occupancy _ _ = _) ↔ (ordered _ _ _ ∧ occupancy _ _ = _)
    rw [hc.order,ho]
    rfl
  constructor
  · intro h'
    refine ⟨⟨ha.1,ea,fun q e => (L q e).mp (h'.2.2.1 q e),?_⟩,
      ⟨hb.1,eb,?_,fun q e => (R' q e).mp (h'.2.2.2 q e)⟩⟩
    · rintro q e; cases e; exact a.property.2
    · rintro q e; cases e; exact b.property.2
  · rintro ⟨a',b'⟩
    exact ⟨hw.1,ew,fun q e => (L q e).mpr (a'.2.2.1 q e),
      fun q e => (R' q e).mpr (b'.2.2.2 q e)⟩

abbrev Marked (l r : Side) (d s i : ℕ) (p : Port) :=
  {w : Block l r d // (clean w ∧ avoid s i w) ∧ ordered w.val (pad l+i) p}
abbrev Halves (l r : Side) (d s i : ℕ) (p : Port) :=
  {b : Block l (some p) i // clean b ∧ avoid s i b} ×
  {b : Block (some p) r (d-i) // clean b}

theorem marked_equiv (g : PlainSplice) (l r : Side) (p : Port) (hs : 1 ≤ s) (hi : s ≤ i)
    (hd : i < d) :
    ∃ e : Marked l r d s i p ≃ Halves l r d s i p,
      ∀ w, cost w.val = cost (e w).1.val + cost (e w).2.val := by
  obtain ⟨e,he⟩ := g (pad l+i) (d-i+pad r) (by omega) (by omega) p
  have hp (w) : Preserves (pad l+i) (d-i+pad r) w.val (e w).1.val (e w).2.val :=
    ⟨(he w).1,(he w).2.1,(he w).2.2.1,(he w).2.2.2⟩
  let src := fun w : Marked l r d s i p =>
    (⟨w.val.val,bare hd w.val,w.property.2⟩ : Whole (pad l+i) (d-i+pad r) p)
  let dst := fun z : Halves l r d s i p =>
    ((⟨z.1.val.val,⟨z.1.val.property.1,z.1.val.property.2.1⟩,z.1.val.property.2.2.2 p rfl⟩ :
      LeftHalf (pad l+i) p),
     (⟨z.2.val.val,⟨z.2.val.property.1,by rw [z.2.val.property.2.1,add_assoc];rfl⟩,
        z.2.val.property.2.2.1 p rfl⟩ : RightHalf (d-i+pad r) p))
  have ex (w : Marked l r d s i p) : ∃ z, dst z = e (src w) := by
    have hc := hp (src w)
    have hh := (whole_iff (l := l) (r := r) (by omega) hd (src w) _ _ hc).mp w.val.property
    let a : Block l (some p) i := ⟨_,hh.1⟩
    let b : Block (some p) r (d-i) := ⟨_,hh.2⟩
    have hcl := (splits_clean w.val a b hc hd w.property.2).mp w.property.1.1
    exact ⟨(⟨a,hcl.1,(splits_avoid w.val a b hc hs).mp w.property.1.2⟩,⟨b,hcl.2⟩),rfl⟩
  choose f hf using ex
  have hfbij : Function.Bijective f := by
    constructor
    · intro a b h
      have he' := e.injective ((hf a).symm.trans ((congrArg dst h).trans (hf b)))
      exact Subtype.ext (Subtype.ext (congrArg (fun x : Whole (pad l+i) (d-i+pad r) p => x.val) he'))
    · intro z
      obtain ⟨w,hw⟩ := e.surjective (dst z)
      have hc := hp w
      rw [hw] at hc
      have hv := (whole_iff (l := l) (r := r) (by omega) hd w _ _ hc).mpr
        ⟨z.1.val.property,z.2.val.property⟩
      let b : Block l r d := ⟨_,hv⟩
      let m : Marked l r d s i p := ⟨b,⟨(splits_clean b z.1.val z.2.val hc hd w.property.2).mpr
        ⟨z.1.property.1,z.2.property⟩,(splits_avoid b z.1.val z.2.val hc hs).mpr z.1.property.2⟩,
        w.property.2⟩
      have hm : dst (f m) = dst z := (hf m).trans hw
      refine ⟨m,Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext (Subtype.ext ?_))⟩
      · exact congrArg (fun t => t.1.val) hm
      · exact congrArg (fun t => t.2.val) hm
  refine ⟨Equiv.ofBijective f hfbij,fun w => ?_⟩
  have hc := hp (src w)
  rw [← hf w] at hc
  exact split_cost w.val (f w).1.val (f w).2.val hc hd

theorem tripleCuts (g : PlainSplice) : TripleCuts := by
  intro l r d s i hs hi hd
  let forget : (Σ p, Marked l r d s i p) → {w : Block l r d // hit s i clean triple w} :=
    fun a => ⟨a.2.val,a.2.property.1,a.1,a.2.property.2⟩
  have hb : Function.Bijective forget := by
    constructor
    · rintro ⟨p,⟨w,h,hp⟩⟩ ⟨q,⟨v,h',hq⟩⟩ e
      have he : w = v := congrArg Subtype.val e
      subst v
      have := ordered_unique hp hq
      subst q
      rfl
    · rintro ⟨w,h,p,hp⟩
      exact ⟨⟨p,w,h,hp⟩,rfl⟩
  choose f hf using fun p => marked_equiv g l r p hs hi hd
  let e := Equiv.ofBijective forget hb
  refine ⟨e.symm.trans (Equiv.sigmaCongrRight f),?_⟩
  intro w
  obtain ⟨z,rfl⟩ := e.surjective w
  rw [Equiv.trans_apply,e.symm_apply_apply]
  exact hf z.1 z.2
end SawBound

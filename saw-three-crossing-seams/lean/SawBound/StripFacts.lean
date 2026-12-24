import SawBound.BoxBounds
import SawBound.Mirror
open scoped ENNReal
open Finset
noncomputable section
namespace SawBound
open Pack

theorem half_scale {x : E} {a b l r : ℕ} (ha : 2*l ≤ a) (hb : b ≤ 2*r)
    (h : unit a ≤ 2*x ∧ 2*x ≤ unit b) : unit l ≤ x ∧ x ≤ unit r := by
  have e (n : ℕ) : unit (2*n) = 2*unit n := by rw [two_mul,unit_add,two_mul]
  have hl := (monoU ha).trans h.1
  have hr := h.2.trans (monoU hb)
  rw [e] at hl hr
  exact ⟨(ENNReal.mul_le_mul_iff_right (by norm_num : (2:E) ≠ 0) (by simp)).mp hl,
    (ENNReal.mul_le_mul_iff_right (by norm_num : (2:E) ≠ 0) (by simp)).mp hr⟩

theorem ComputedFacts.bridges (h : ComputedFacts) : BCounts := by
  intro i hi
  have t := widths_ok i hi
  exact half_scale t.1 t.2.1 (h.bridge i hi)

theorem ComputedFacts.halves (h : ComputedFacts) {i : ℕ} (hi : i ∈ Ico 1 18) :
    Bounds (halfC i) (C X i) := by
  intro p
  have e : C X i p = C X i (false,p.2) := by
    rcases p with ⟨_|_,g⟩
    · rfl
    · exact C_mirror X i (true,g)
  rw [e]
  obtain ⟨_,_,hr,hc,_,_,a,b,_⟩ := widths_ok i hi
  obtain ⟨rl,rh⟩ := ok_small hr
  obtain ⟨cl,ch⟩ := ok_small hc
  exact half_scale
    ((cl.rep.times (by decide : 2 < cap64) (by decide)).le rl.rep (by decide) a _ (idx_lt p.2))
    (rh.rep.le (ch.rep.times (by decide : 2 < cap64) (by decide)) (by decide) b _ (idx_lt p.2))
    (h.half i hi p.2)

theorem image_mirror (w : Gap → ℕ) (d : ℕ) (p : Port) :
    act (A X d) (trial w) p = act (A X d) (trial w) (false,p.2) := by
  rcases p with ⟨_|_,g⟩
  · rfl
  let e : Port ≃ Port := ⟨reflectPort,reflectPort,by intro p; simp [reflectPort],
    by intro p; simp [reflectPort]⟩
  refine Fintype.sum_equiv e _ _ fun q => ?_
  rw [A_mirror X d q (true,g)]
  rfl

theorem ComputedFacts.images (h : ComputedFacts) {j d : ℕ} {w : Vec Port}
    (hj : j ∈ range 22) (hd : d ∈ Ico 1 (stop j+1)) (hw : Bounds (vec j) w) :
    Bounds (imageA j d) (act (A X d) w) := by
  intro p
  have hl : trial (entry (vec j).lo) ≤ w := fun q => (hw q).1
  have hh : w ≤ trial (entry (vec j).hi) := fun q => (hw q).2
  obtain ⟨e,f⟩ := h.image j hj d hd p.2
  rw [← image_mirror _ _ p] at e f
  exact ⟨e.trans (act_mono _ hl p),(act_mono _ hh p).trans f⟩

theorem trial_bounds : Bounds (vec 0) (trial u) := fun _ => ⟨le_rfl,le_rfl⟩

theorem ComputedFacts.finite (h : ComputedFacts) : FiniteRaw X := by
  intro l r d hd
  have hd' : d ∈ Ico 1 18 := mem_Ico.mpr ⟨hd.1,Nat.lt_succ_of_le hd.2.1⟩
  have ch (p : Port) : C X d p ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.halves hd' p).2
  cases l with
  | none =>
    cases r with
    | none => exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.bridges d hd').2
    | some q => exact ch q
  | some p =>
    cases r with
    | none => rw [C_reflection X hd.1]; exact ch _
    | some q =>
      have hh : d ∈ Ico 1 (stop 0+1) :=
        mem_Ico.mpr ⟨hd.1,Nat.lt_succ_of_le (hd.2.2 (by simp) (by simp))⟩
      exact finite_entries (A X d) (trial u)
        (fun p => unit_pos (component_digits p.2).1)
        (fun q => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (h.images (by decide) hh trial_bounds q).2) p q

theorem ComputedFacts.freeF (h : ComputedFacts) {d : ℕ} (hd : d ∈ Ico 1 18) :
    Bounds (Pack.freeF d) (F X d) := by
  have mem (i) (hi : i ∈ Ico 1 d) : i ∈ Ico 1 18 ∧ d-i ∈ Ico 1 18 := by
    simp only [mem_Ico] at hi hd ⊢
    omega
  obtain ⟨_,_,_,hc,hf,_,_,_,_,_,ht⟩ := widths_ok d hd
  refine cut_bounds (s := Ico 1 d) (c := widthI) (b := fun i => halfC (d-i))
    (B := fun i => C X (d-i)) (C := I X) ?_ hc hf ?_ ?_ ht (h.halves hd)
    (fun i hi => width_interval singleCuts h.bridges i (mem i hi).1)
    (fun i hi => h.halves (mem i hi).2) (eq1C singleCuts X d)
  · simp only [Nat.card_Ico,mem_Ico] at hd ⊢; omega
  · intro i hi
    obtain ⟨_,_,_,_,_,_,_,_,a,b,_⟩ := widths_ok _ (mem i hi).1
    exact ⟨a,b⟩
  · exact fun i hi => (widths_ok _ (mem i hi).2).2.2.2.1
end SawBound

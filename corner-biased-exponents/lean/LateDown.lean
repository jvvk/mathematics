import LateUp
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {M k j h : ℕ} {d x : ℤ} {b : Bool} {w : Pattern}
def delayed (b : Bool) (d H x : ℤ) (k : ℕ) :=
  fall b d (H+1) x H \ advance b (-d) (H+1) k x 1
lemma adv_desc {H : ℤ} (hh : 0<H) :
    w ∈ advance b (-d) (H+1) k x 1 ↔
      ∃ j, x ≤ j ∧ j ≤ x+(k:ℤ) ∧ walk w d b j ≤ walk w d b x-H ∧
        ∀ i, x ≤ i → i < j → walk w d b i < walk w d b x-H+(H+1) := by
  have e := advance_iff (w:=w) (b:=b) (d:= -d) (by omega : 0 < H+1) k x (walk w (-d) b x-1)
  rw [sub_sub_cancel] at e
  rw [e]
  simp only [walk,neg_mul]
  exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr (by omega) (forall_congr' fun i =>
      imp_congr_right fun _ => imp_congr_right fun _ => by omega)))
lemma delayed_dep {H : ℤ} (hh : 0<H) (b : Bool) (d x : ℤ) (k : ℕ) :
    depends (delayed b d H x k) (futureLines b x) := by
  intro w v e
  have r (i : ℤ) (l : x ≤ i) :=
    walk_on (w:=w) (v:=v) (b:=b) l d (fun y g _ => e (show (b,y) ∈ futureLines b x
      from ⟨rfl,g⟩))
  rw [delayed,Set.mem_sdiff,Set.mem_sdiff,fall_dep b d (H+1) x H w v e,adv_desc hh,adv_desc hh]
  refine and_congr_right fun _ => not_congr (exists_congr fun i => and_congr_right fun l =>
    and_congr Iff.rfl (and_congr ?_ (forall_congr' fun z =>
      imp_congr_right fun a => imp_congr_right fun _ => ?_)))
  · have := r i l; omega
  · have := r z a; omega
lemma late_down (v : WideEnough p q M) (b : Bool) (x : ℤ) (hd : d=1 ∨ d= -1)
    (u : 0<h) (r : M*h^2*j ≤ k) :
    (law p q).real (delayed b d h x k) ≤ (1/2:ℝ)^j * (law p q).real (fall b d (h+1) x h) := by
  have l : (0:ℤ)<h+1 := by omega
  have y := fall_union hd l (by omega : (0:ℤ)≤h) x b
  rw [add_sub_cancel_left] at y
  have hd' : -d=1 ∨ -d= -1 := by omega
  have z := v.estimate b (-d) (x-1) u r l le_rfl
  have e : (law p q).real (advance b (-d) (h+1) k x 1) =
      success (effective p q b (-d) (x-1)) (h+1) k 1 := by
    simpa [Pins.area,Pins.blank] using advance_mass p q hd' (h+1) k
      (s:=Pins.blank) (a:=x) (b:=b) (by simp [ahead,Pins.blank]) 1
  rw [delayed,y,measureReal_sdiff (subset_iUnion _ k) (advance_meas ..),e,
    advance_limit p q _ _ _ _ _ hd' l (by omega) (by omega)]
  have g := resistance_pos (effective_ok p q b (-d) (x-1)) l
  unfold miss at z
  field_simp
  linarith only [z]
end Corner.Duration

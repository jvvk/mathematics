import Lengths
namespace Corner
open Finset
variable {w : Pattern} {d h : ℤ} {a c : Bool → ℤ}
def start (w : Pattern) (b : Bool) (z : Site) :=
  partner (w (b,(view b z).1)) (view b z).2 = (view b z).2 + 1
instance (w : Pattern) (b : Bool) (z : Site) : Decidable (start w b z) := by
  unfold start; infer_instance
lemma flip_start (w : Pattern) (b : Bool) (z : Site) :
    start w b (across w b z) ↔ ¬start w b z := by
  simp only [start,view_across,partner_sq]
  unfold partner
  split_ifs <;> omega
lemma Pair.closed_contour (p : Pair w d a c h) :
    closed w (contour w d a c h) := by
  intro z hz y e
  exact (contour_mem _ _ _ _ _ _).mpr
    (p.trapped ((contour_mem _ _ _ _ _ _).mp hz) ⟨1,Or.inr ⟨z,rfl,e⟩⟩)
lemma starts_half {s : Finset Site} (hc : closed w s) (b : Bool) :
    s.card = 2 * (s.filter (start w b)).card := by
  have k : (s.filter (start w b)).card = (s.filter fun z => ¬start w b z).card := by
    apply card_bij' (fun z _ => across w b z) (fun z _ => across w b z)
    · intro z hz
      obtain ⟨g,u⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hc _ g _ (across_edge _ _ _),by simp [flip_start,u]⟩
    · intro z hz
      obtain ⟨g,u⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hc _ g _ (across_edge _ _ _),(flip_start w b z).mpr u⟩
    · exact fun z _ => across_sq _ _ _
    · exact fun z _ => across_sq _ _ _
  rw [two_mul]
  conv => rhs; rhs; rw [k]
  exact (card_filter_add_card_filter_not _).symm

def bars (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) (b : Bool) :=
  (Ioc (a b) (c b) ×ˢ Ioo (a (!b)) (c (!b))).filter
    (fun z => low w d b z.1 + walk w d (!b) z.2 = threshold w d a h)
lemma Pair.bars_card (p : Pair w d a c h) (b : Bool) :
    (bars w d a c h b).card = ((contour w d a c h).filter (start w b)).card := by
  apply card_bij' (fun z _ => view b z) (fun z _ => view b z)
  · rintro ⟨x,y⟩ hz
    simp only [bars,mem_filter,mem_product,mem_Ioc,mem_Ioo] at hz
    have u := (p.bar b x y).mp hz.2
    rw [mem_filter,contour_mem]
    refine ⟨⟨(box_view _ _ _ _ _).mpr ⟨hz.1.1,hz.1.2.1,hz.1.2.2.le⟩,u.2⟩,?_⟩
    rw [start,view_view]; exact u.1
  · intro z hz
    let x := (view b z).1
    let y := (view b z).2
    have r : view b (x,y) = z := view_view _ _
    obtain ⟨m,t⟩ := mem_filter.mp hz
    have k := (contour_mem _ _ _ _ _ _).mp m
    change partner (w (b,x)) y = y+1 at t
    rw [←r] at k
    have j := (box_view _ _ _ _ _).mp k.1
    have u := ((box_view _ _ _ _ _).mp (p.stay b x y k)).2.2
    rw [t] at u
    have e := (p.bar b x y).mpr ⟨t,k.2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr j.1,mem_Ioo.mpr ⟨j.2.1,
      by change y < c (!b); omega⟩⟩,e⟩
  · exact fun _ _ => view_view _ _
  · exact fun _ _ => view_view _ _
theorem Pair.count_bars (p : Pair w d a c h) :
    (contour w d a c h).card = (bars w d a c h true).card + (bars w d a c h false).card := by
  rw [p.bars_card true,p.bars_card false]
  have := starts_half p.closed_contour true
  have := starts_half p.closed_contour false
  omega
#print axioms Pair.count_bars
end Corner

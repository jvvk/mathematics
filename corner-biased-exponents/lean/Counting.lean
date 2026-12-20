import Edges
open Finset
namespace Corner
variable {w : Pattern} {d h : ℤ} {a c : Bool → ℤ} {s : Finset Site}
def visits (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (b : Bool) (i : ℤ) :=
  ((Ioo (a b) (c b)).filter (fun y => walk w d b y - walk w d b (a b) = i)).card
def steps (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (b : Bool) (i : ℤ) :=
  ((Ioc (a b) (c b)).filter (fun x => low w d b x - walk w d b (a b) = i)).card
lemma Pair.fiber (p : Pair w d a c h) (b : Bool) :
    (bars w d a c h b).card = ∑ i ∈ Icc 1 h, visits w d a c (!b) i * steps w d a c b (h-i) := by
  let F (z : Site) := walk w d (!b) z.2 - walk w d (!b) (a (!b))
  have u : (↑(bars w d a c h b) : Set Site).MapsTo F (↑(Icc 1 h) : Set ℤ) := by
    intro z hz
    obtain ⟨yl,yr⟩ := mem_Ioo.mp (mem_product.mp (mem_filter.mp hz).1).2
    have k := (p.2.2.2 (!b)).2.2.1 _ yl yr
    unfold F
    exact mem_Icc.mpr (by omega)
  rw [card_eq_sum_card_fiberwise u]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,steps,visits,←card_product]
  congr 1
  ext z
  simp only [bars,F,mem_product,mem_filter,threshold_flip w d a h b]
  grind
def total (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) :=
  ∑ i ∈ Icc 1 h, (visits w d a c true i * steps w d a c false (h-i) +
    visits w d a c false i * steps w d a c true (h-i))
theorem Pair.accounting (p : Pair w d a c h) (u : Spans w a c s) :
    total w d a c h = s.card + ∑ t ∈ inners w d a c h, t.card := by
  rw [←p.lengths u,p.count_bars,p.fiber,p.fiber,total,sum_add_distrib,add_comm]
  rfl
#print axioms Pair.accounting
end Corner

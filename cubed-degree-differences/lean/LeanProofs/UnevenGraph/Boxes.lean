import Mathlib

/-! # The two-variable inequality for the middle range

`pp x y` is the leading term of the bound `U` when `b = x N` and `h = y b`. It is at most `163/2000` for
`1/4 ≤ x ≤ 7/10`. The rectangle is cut into six boxes. On each box the difference is a polynomial with
positive coefficients in the distances to the four sides. -/

namespace UnevenGraph

/-- Leading term of the bound. -/
noncomputable def pp (x y : ℝ) : ℝ :=
  (1-x)^3*x*(1-y)*(1-x+4*x*y) + (1-x)*x^2*y^2*(4*(1-x)*x*(1-y)+x^2)

private lemma box0 {x y : ℝ} (h1 : (1/4) ≤ x) (h2 : x ≤ (2/5)) (h3 : (0) ≤ y) (h4 : y ≤ (1/6)) :
    pp x y ≤ 163/2000 := by
  have key : ∀ P Q R S : ℝ, 0 ≤ P → 0 ≤ Q → 0 ≤ R → 0 ≤ S →
      0 ≤ 635136*P^5*Q^0*R^3*S^0 + 2343680*P^5*Q^0*R^2*S^1 + 2863872*P^5*Q^0*R^1*S^2 + 1138944*P^5*Q^0*R^0*S^3 + 2210560*P^4*Q^1*R^3*S^0 + 8482560*P^4*Q^1*R^2*S^1 + 10794240*P^4*Q^1*R^1*S^2 + 4450560*P^4*Q^1*R^0*S^3 + 2662400*P^3*Q^2*R^3*S^0 + 10873600*P^3*Q^2*R^2*S^1 + 14745600*P^3*Q^2*R^1*S^2 + 6412800*P^3*Q^2*R^0*S^3 + 1212000*P^2*Q^3*R^3*S^0 + 5600000*P^2*Q^3*R^2*S^1 + 8568000*P^2*Q^3*R^1*S^2 + 4080000*P^2*Q^3*R^0*S^3 + 125500*P^1*Q^4*R^3*S^0 + 871500*P^1*Q^4*R^2*S^1 + 1854000*P^1*Q^4*R^1*S^2 + 1068000*P^1*Q^4*R^0*S^3 + 1475*P^0*Q^5*R^3*S^0 + 10675*P^0*Q^5*R^2*S^1 + 107550*P^0*Q^5*R^1*S^2 + 92100*P^0*Q^5*R^0*S^3 := by
    intro P Q R S hP hQ hR hS
    positivity
  have h := key (x - (1/4)) ((2/5) - x) (y - (0)) ((1/6) - y)
    (by linarith) (by linarith) (by linarith) (by linarith)
  unfold pp
  linarith [h]

private lemma box1 {x y : ℝ} (h1 : (1/4) ≤ x) (h2 : x ≤ (2/5)) (h3 : (1/6) ≤ y) (h4 : y ≤ (1/4)) :
    pp x y ≤ 163/2000 := by
  have key : ∀ P Q R S : ℝ, 0 ≤ P → 0 ≤ Q → 0 ≤ R → 0 ≤ S →
      0 ≤ 1754112*P^5*Q^0*R^3*S^0 + 5950464*P^5*Q^0*R^2*S^1 + 6745088*P^5*Q^0*R^1*S^2 + 2540544*P^5*Q^0*R^0*S^3 + 5637120*P^4*Q^1*R^3*S^0 + 19584000*P^4*Q^1*R^2*S^1 + 22824960*P^4*Q^1*R^1*S^2 + 8842240*P^4*Q^1*R^0*S^3 + 5923200*P^3*Q^2*R^3*S^0 + 21388800*P^3*Q^2*R^2*S^1 + 26176000*P^3*Q^2*R^1*S^2 + 10649600*P^3*Q^2*R^0*S^3 + 1974000*P^2*Q^3*R^3*S^0 + 7692000*P^2*Q^3*R^2*S^1 + 10616000*P^2*Q^3*R^1*S^2 + 4848000*P^2*Q^3*R^0*S^3 + 19500*P^1*Q^4*R^3*S^0 + 13500*P^1*Q^4*R^2*S^1 + 516000*P^1*Q^4*R^1*S^2 + 502000*P^1*Q^4*R^0*S^3 + 87150*P^0*Q^5*R^3*S^0 + 83325*P^0*Q^5*R^2*S^1 + 5200*P^0*Q^5*R^1*S^2 + 5900*P^0*Q^5*R^0*S^3 := by
    intro P Q R S hP hQ hR hS
    positivity
  have h := key (x - (1/4)) ((2/5) - x) (y - (1/6)) ((1/4) - y)
    (by linarith) (by linarith) (by linarith) (by linarith)
  unfold pp
  linarith [h]

private lemma box2 {x y : ℝ} (h1 : (1/4) ≤ x) (h2 : x ≤ (2/5)) (h3 : (1/4) ≤ y) (h4 : y ≤ (1/2)) :
    pp x y ≤ 163/2000 := by
  have key : ∀ P Q R S : ℝ, 0 ≤ P → 0 ≤ Q → 0 ≤ R → 0 ≤ S →
      0 ≤ 289792*P^5*Q^0*R^3*S^0 + 697344*P^5*Q^0*R^2*S^1 + 1065984*P^5*Q^0*R^1*S^2 + 584704*P^5*Q^0*R^0*S^3 + 1233920*P^4*Q^1*R^3*S^0 + 1996800*P^4*Q^1*R^2*S^1 + 2964480*P^4*Q^1*R^1*S^2 + 1879040*P^4*Q^1*R^0*S^3 + 2406400*P^3*Q^2*R^3*S^0 + 2188800*P^3*Q^2*R^2*S^1 + 2304000*P^3*Q^2*R^1*S^2 + 1974400*P^3*Q^2*R^0*S^3 + 2800000*P^2*Q^3*R^3*S^0 + 1896000*P^2*Q^3*R^2*S^1 + 204000*P^2*Q^3*R^1*S^2 + 658000*P^2*Q^3*R^0*S^3 + 1874000*P^1*Q^4*R^3*S^0 + 1752000*P^1*Q^4*R^2*S^1 + 64500*P^1*Q^4*R^1*S^2 + 6500*P^1*Q^4*R^0*S^3 + 535300*P^0*Q^5*R^3*S^0 + 743400*P^0*Q^5*R^2*S^1 + 265275*P^0*Q^5*R^1*S^2 + 29050*P^0*Q^5*R^0*S^3 := by
    intro P Q R S hP hQ hR hS
    positivity
  have h := key (x - (1/4)) ((2/5) - x) (y - (1/4)) ((1/2) - y)
    (by linarith) (by linarith) (by linarith) (by linarith)
  unfold pp
  linarith [h]

private lemma box3 {x y : ℝ} (h1 : (1/4) ≤ x) (h2 : x ≤ (2/5)) (h3 : (1/2) ≤ y) (h4 : y ≤ (1)) :
    pp x y ≤ 163/2000 := by
  have key : ∀ P Q R S : ℝ, 0 ≤ P → 0 ≤ Q → 0 ≤ R → 0 ≤ S →
      0 ≤ 846592*P^5*Q^0*R^3*S^0 + 930048*P^5*Q^0*R^2*S^1 + 303360*P^5*Q^0*R^1*S^2 + 72448*P^5*Q^0*R^0*S^3 + 4478720*P^4*Q^1*R^3*S^0 + 5303040*P^4*Q^1*R^2*S^1 + 1777920*P^4*Q^1*R^1*S^2 + 308480*P^4*Q^1*R^0*S^3 + 9356800*P^3*Q^2*R^3*S^0 + 11980800*P^3*Q^2*R^2*S^1 + 4320000*P^3*Q^2*R^1*S^2 + 601600*P^3*Q^2*R^0*S^3 + 9664000*P^2*Q^3*R^3*S^0 + 13416000*P^2*Q^3*R^2*S^1 + 5352000*P^2*Q^3*R^1*S^2 + 700000*P^2*Q^3*R^0*S^3 + 4946000*P^1*Q^4*R^3*S^0 + 7458000*P^1*Q^4*R^2*S^1 + 3340500*P^1*Q^4*R^1*S^2 + 468500*P^1*Q^4*R^0*S^3 + 1005700*P^0*Q^5*R^3*S^0 + 1648350*P^0*Q^5*R^2*S^1 + 832725*P^0*Q^5*R^1*S^2 + 133825*P^0*Q^5*R^0*S^3 := by
    intro P Q R S hP hQ hR hS
    positivity
  have h := key (x - (1/4)) ((2/5) - x) (y - (1/2)) ((1) - y)
    (by linarith) (by linarith) (by linarith) (by linarith)
  unfold pp
  linarith [h]

private lemma box4 {x y : ℝ} (h1 : (2/5) ≤ x) (h2 : x ≤ (7/10)) (h3 : (0) ≤ y) (h4 : y ≤ (13/24)) :
    pp x y ≤ 163/2000 := by
  have key : ∀ P Q R S : ℝ, 0 ≤ P → 0 ≤ Q → 0 ≤ R → 0 ≤ S →
      0 ≤ 1076129*P^5*Q^0*R^3*S^0 + 5163502*P^5*Q^0*R^2*S^1 + 7752816*P^5*Q^0*R^1*S^2 + 2911872*P^5*Q^0*R^0*S^3 + 4067380*P^4*Q^1*R^3*S^0 + 20473260*P^4*Q^1*R^2*S^1 + 34493760*P^4*Q^1*R^1*S^2 + 13781760*P^4*Q^1*R^0*S^3 + 5919180*P^3*Q^2*R^3*S^0 + 29403200*P^3*Q^2*R^2*S^1 + 57479040*P^3*Q^2*R^1*S^2 + 25075200*P^3*Q^2*R^0*S^3 + 4015280*P^2*Q^3*R^3*S^0 + 17773120*P^2*Q^3*R^2*S^1 + 43361280*P^2*Q^3*R^1*S^2 + 21342720*P^2*Q^3*R^0*S^3 + 1364800*P^1*Q^4*R^3*S^0 + 3882240*P^1*Q^4*R^2*S^1 + 14215680*P^1*Q^4*R^1*S^2 + 8183040*P^1*Q^4*R^0*S^3 + 250368*P^0*Q^5*R^3*S^0 + 168704*P^0*Q^5*R^2*S^1 + 1619712*P^0*Q^5*R^1*S^2 + 1138944*P^0*Q^5*R^0*S^3 := by
    intro P Q R S hP hQ hR hS
    positivity
  have h := key (x - (2/5)) ((7/10) - x) (y - (0)) ((13/24) - y)
    (by linarith) (by linarith) (by linarith) (by linarith)
  unfold pp
  linarith [h]

private lemma box5 {x y : ℝ} (h1 : (2/5) ≤ x) (h2 : x ≤ (7/10)) (h3 : (13/24) ≤ y) (h4 : y ≤ (1)) :
    pp x y ≤ 163/2000 := by
  have key : ∀ P Q R S : ℝ, 0 ≤ P → 0 ≤ Q → 0 ≤ R → 0 ≤ S →
      0 ≤ 363648*P^5*Q^0*R^3*S^0 + 421968*P^5*Q^0*R^2*S^1 + 1590982*P^5*Q^0*R^1*S^2 + 1076129*P^5*Q^0*R^0*S^3 + 3793920*P^4*Q^1*R^3*S^0 + 2321280*P^4*Q^1*R^2*S^1 + 5203500*P^4*Q^1*R^1*S^2 + 4067380*P^4*Q^1*R^0*S^3 + 13232640*P^3*Q^2*R^3*S^0 + 9813120*P^3*Q^2*R^2*S^1 + 7903520*P^3*Q^2*R^1*S^2 + 5919180*P^3*Q^2*R^0*S^3 + 18393600*P^2*Q^3*R^3*S^0 + 16573440*P^2*Q^3*R^2*S^1 + 7199680*P^2*Q^3*R^1*S^2 + 4015280*P^2*Q^3*R^0*S^3 + 11224320*P^1*Q^4*R^3*S^0 + 12003840*P^1*Q^4*R^2*S^1 + 4273920*P^1*Q^4*R^1*S^2 + 1364800*P^1*Q^4*R^0*S^3 + 2539776*P^0*Q^5*R^3*S^0 + 3192576*P^0*Q^5*R^2*S^1 + 1243904*P^0*Q^5*R^1*S^2 + 250368*P^0*Q^5*R^0*S^3 := by
    intro P Q R S hP hQ hR hS
    positivity
  have h := key (x - (2/5)) ((7/10) - x) (y - (13/24)) ((1) - y)
    (by linarith) (by linarith) (by linarith) (by linarith)
  unfold pp
  linarith [h]

lemma pp_le {x y : ℝ} (h1 : 1/4 ≤ x) (h2 : x ≤ 7/10) (h3 : 0 ≤ y) (h4 : y ≤ 1) : pp x y ≤ 163/2000 := by
  rcases le_total x (2/5) with hx | hx
  · rcases le_total y (1/6) with a | a
    · exact box0 h1 hx h3 a
    rcases le_total y (1/4) with b | b
    · exact box1 h1 hx a b
    rcases le_total y (1/2) with c | c
    · exact box2 h1 hx b c
    · exact box3 h1 hx c h4
  · rcases le_total y (13/24) with a | a
    · exact box4 hx h2 h3 a
    · exact box5 hx h2 a h4

end UnevenGraph

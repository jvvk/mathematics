import Mathlib
-- Source module Model
section


/- Independent line labels. true denotes the even choice. The first index of
   the product is true for a column and false for a row. -/
noncomputable section
namespace Corner
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
abbrev Line := Bool × ℤ
abbrev Site := ℤ × ℤ
abbrev Pattern := Line → Bool
abbrev Bias := Set.Ioo (0:ℝ) 1
def chance (p : Bias) : unitInterval := ⟨p.val,p.property.1.le,p.property.2.le⟩
def biasAt (p q : Bias) (l : Line) := if l.1 then p else q
def coin (p q : Bias) (l : Line) := bernoulliMeasure true false (chance (biasAt p q l))
instance (p q : Bias) (l : Line) : IsProbabilityMeasure (coin p q l) := by
  unfold coin; infer_instance
def law (p q : Bias) : Measure Pattern := Measure.infinitePi (coin p q)
instance (p q : Bias) : IsProbabilityMeasure (law p q) := by unfold law; infer_instance

lemma cylinder (p q : Bias) (s : Finset Line) (a : Pattern) :
    law p q {w | ∀ i ∈ s, w i = a i} = ∏ i ∈ s, coin p q i {a i} := by
  exact Measure.infinitePi_pi (coin p q) (s:=s) (t:=fun i => {a i}) (by intros; measurability)

def partner (b : Bool) (k : ℤ) : ℤ :=
  if k % 2 = (if b then 0 else 1) then k+1 else k-1
lemma partner_sq (b : Bool) (k : ℤ) : partner b (partner b k) = k := by
  cases b <;> simp only [partner,Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> omega
lemma partner_ne (b : Bool) (k : ℤ) : partner b k ≠ k := by unfold partner; split <;> omega
def vertical (w : Pattern) (x : Site) : Site := (x.1,partner (w (true,x.1)) x.2)
def horizontal (w : Pattern) (x : Site) : Site := (partner (w (false,x.2)) x.1,x.2)
def edge (w : Pattern) (x y : Site) := y = vertical w x ∨ y = horizontal w x
lemma degree (w : Pattern) (x : Site) :
    vertical w x ≠ horizontal w x ∧ ¬edge w x x := by
  simp [edge,vertical,horizontal,Prod.ext_iff,(partner_ne _ _).symm,partner_ne]
lemma edge_symm (w : Pattern) {x y : Site} : edge w x y → edge w y x := by
  rintro (rfl|rfl)
  · left; simp [vertical,partner_sq]
  · right; simp [horizontal,partner_sq]

def reach (w : Pattern) (x : Site) : ℕ → Site → Prop
  | 0,y => y = x
  | n+1,y => reach w x n y ∨ ∃ z, reach w x n z ∧ edge w z y
def component (w : Pattern) (x : Site) := {y | ∃ n, reach w x n y}
lemma edge_meas (x y : Site) : MeasurableSet {w | edge w x y} := by
  have v : Measurable (fun w : Pattern => vertical w x) :=
    measurable_const.prodMk ((measurable_of_countable (fun b => partner b x.2)).comp
      (measurable_pi_apply (true,x.1)))
  have h : Measurable (fun w : Pattern => horizontal w x) :=
    ((measurable_of_countable (fun b => partner b x.1)).comp
      (measurable_pi_apply (false,x.2))).prodMk measurable_const
  exact (measurableSet_eq_fun measurable_const v).union (measurableSet_eq_fun measurable_const h)

lemma reach_meas (x y : Site) (n : ℕ) : MeasurableSet {w | reach w x n y} := by
  induction n generalizing y with
  | zero => simp only [reach]; exact MeasurableSet.const _
  | succ n ih =>
    simp only [reach,ofPred_or,ofPred_exists,ofPred_and]
    exact (ih y).union (MeasurableSet.iUnion fun z => (ih z).inter (edge_meas z y))
lemma member_meas (x y : Site) : MeasurableSet {w | y ∈ component w x} := by
  change MeasurableSet {w | ∃ n, reach w x n y}
  rw [ofPred_exists]
  exact MeasurableSet.iUnion (reach_meas x y)

def boxDist (x y : Site) := max (x.1-y.1).natAbs (x.2-y.2).natAbs
def long (x : Site) (n : ℕ) : Set Pattern :=
  {w | ∃ y z, y ∈ component w x ∧ z ∈ component w x ∧ n < boxDist y z}
def exactDiam (x : Site) (n : ℕ) : Set Pattern := long x (n-1) \ long x n
lemma long_meas (x : Site) (n : ℕ) : MeasurableSet (long x n) := by
  simp only [long,ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun z =>
    (member_meas x y).inter ((member_meas x z).inter (MeasurableSet.const _))
lemma diam_meas (x : Site) (n : ℕ) : MeasurableSet (exactDiam x n) :=
  (long_meas _ _).diff (long_meas _ _)
lemma self (w : Pattern) (x : Site) : x ∈ component w x := ⟨0,rfl⟩
lemma finite_iff (w : Pattern) (x : Site) :
    (component w x).Finite ↔ ∃ n, w ∉ long x n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := ((h.prod h).image (fun p => boxDist p.1 p.2)).bddAbove
    exact ⟨n,fun ⟨y,z,a,b,c⟩ => c.not_ge (hn ⟨(y,z),⟨a,b⟩,rfl⟩)⟩
  · rintro ⟨n,h⟩
    apply ((finite_Icc (x.1-n) (x.1+n)).prod (finite_Icc (x.2-n) (x.2+n))).subset
    intro y hy
    have a : boxDist x y ≤ n := le_of_not_gt fun k => h ⟨x,y,self w x,hy,k⟩
    simp only [mem_prod,mem_Icc]
    unfold boxDist at a; omega
lemma finite_meas (x : Site) : MeasurableSet {w | (component w x).Finite} := by
  simp only [finite_iff,ofPred_exists]
  exact MeasurableSet.iUnion fun n => (long_meas x n).compl
#print axioms cylinder
#print axioms finite_iff
end Corner


end
end
-- Source module Target
section

noncomputable section
namespace Corner
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

lemma comp_exact (x : Site) (s : Finset Site) : MeasurableSet {w | component w x = ↑s} := by
  have e : {w | component w x = ↑s} =
      ⋂ y : Site, (if y ∈ s then {w | y ∈ component w x} else {w | y ∈ component w x}ᶜ) := by
    ext w
    simp only [mem_ofPred_eq,mem_iInter,Set.ext_iff,Finset.mem_coe]
    exact forall_congr' fun y => by by_cases h : y ∈ s <;> simp [h]
  rw [e]
  apply MeasurableSet.iInter
  intro y
  split
  · exact member_meas x y
  · exact (member_meas x y).compl
def size (w : Pattern) (x : Site) := (component w x).ncard
lemma size_meas (x : Site) : Measurable (fun w => size w x) := by
  classical
  have e (k : ℕ) : {w | size w x = k} =
      (⋃ s : Finset Site, {w | component w x = ↑s} ∩ { _w : Pattern | s.card = k}) ∪
      ({w | (component w x).Finite}ᶜ ∩ { _w : Pattern | (0:ℕ) = k}) := by
    ext w
    simp only [mem_union,mem_iUnion,mem_inter_iff,mem_ofPred_eq,mem_compl_iff]
    constructor
    · intro h
      by_cases hs : (component w x).Finite
      · exact Or.inl ⟨hs.toFinset,hs.coe_toFinset.symm,(ncard_eq_toFinset_card _ hs).symm.trans h⟩
      · exact Or.inr ⟨hs,by simpa [size,Set.Infinite.ncard hs] using h⟩
    · rintro (⟨s,e,rfl⟩|⟨hs,rfl⟩)
      · simp [size,e]
      · exact Set.Infinite.ncard hs
  apply measurable_to_countable'
  intro k
  change MeasurableSet {w | size w x = k}
  rw [e]
  exact (MeasurableSet.iUnion fun s => (comp_exact x s).inter (MeasurableSet.const _)).union
    ((finite_meas x).compl.inter (MeasurableSet.const _))
def allFinite := {w : Pattern | ∀ x, (component w x).Finite}
lemma allFinite_meas : MeasurableSet allFinite := by
  simp only [allFinite,ofPred_forall]
  exact MeasurableSet.iInter finite_meas
def origin : Site := (0,0)
def tailProb (p q : Bias) (n : ℕ) := (law p q).real (long origin n)
def occupied (p q : Bias) (n : ℕ) := (law p q).real (exactDiam origin n)
-- Each loop contributes one unit, shared equally among its vertices.
def intensity (p q : Bias) (n : ℕ) :=
  ∫ w in exactDiam origin n, ((size w origin:ℝ)⁻¹) ∂law p q
def meanLength (p q : Bias) (n : ℕ) := occupied p q n / intensity p q n
def alpha := (5-Real.sqrt 17)/2
def gamma := alpha/2
def delta := (3-alpha)/2
def Scale (f : ℕ → ℝ) (b : ℝ) (s : ℕ → Prop) :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, s n →
    c*(n:ℝ)^b ≤ f n ∧ f n ≤ C*(n:ℝ)^b
def Result (p q : Bias) : Prop :=
  law p q allFinite = 1 ∧ Scale (tailProb p q) (-gamma) (fun _ => True) ∧
    Scale (meanLength p q) delta Odd
lemma alpha_bounds : 0 < alpha ∧ alpha < 1/2 := by
  have h : 4 < Real.sqrt 17 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have k : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  unfold alpha; constructor <;> linarith
lemma alpha_root : alpha^2 - 5*alpha + 2 = 0 := by
  unfold alpha; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)]
lemma delta_value : delta = (1+Real.sqrt 17)/4 := by unfold delta alpha; ring
lemma gamma_value : gamma = (5-Real.sqrt 17)/4 := by unfold gamma alpha; ring
#print axioms size_meas
end Corner


end
end
-- Source module Symmetry
section

open MeasureTheory Set Filter
noncomputable section
namespace Corner

-- Reflections with odd offset, translations with even offset.
def shift (u : ℤ) : ℤ ≃ ℤ where
  toFun x := if u % 2 = 0 then x+u else u-x
  invFun x := if u % 2 = 0 then x-u else u-x
  left_inv := by intro x; split_ifs <;> simp
  right_inv := by intro x; split_ifs <;> simp
lemma shift_partner (u : ℤ) (b : Bool) (x : ℤ) :
    shift u (partner b x) = partner b (shift u x) := by
  cases b <;> simp only [shift,Equiv.coe_fn_mk,partner,Bool.false_eq_true,ite_false,ite_true]
    <;> split_ifs <;> omega
lemma shift_dist (u x y : ℤ) :
    (shift u x - shift u y).natAbs = (x-y).natAbs := by
  simp only [shift,Equiv.coe_fn_mk]; split <;> omega
def move (u : Site) : Site ≃ Site := (shift u.1).prodCongr (shift u.2)
lemma move_zero (u : Site) : move u origin = u := by
  ext <;> simp [move,origin,shift]
lemma move_dist (u x y : Site) : boxDist (move u x) (move u y) = boxDist x y := by
  simp [boxDist,move,shift_dist]
def relabel (u : Site) : Line ≃ Line where
  toFun l := (l.1, shift (if l.1 then u.1 else u.2) l.2)
  invFun l := (l.1, (shift (if l.1 then u.1 else u.2)).symm l.2)
  left_inv := by intro l; simp
  right_inv := by intro l; simp
def pull (u : Site) (w : Pattern) : Pattern := w ∘ relabel u
lemma pull_meas (u : Site) : Measurable (pull u) :=
  Measurable.of_eval fun l => measurable_pi_apply (relabel u l)
lemma law_pull (u : Site) (p q : Bias) : (law p q).map (pull u) = law p q := by
  classical
  apply Measure.eq_infinitePi (coin p q)
  intro s t ht
  have e : pull u ⁻¹' (Set.pi (s : Set Line) t) =
      Set.pi (↑(s.map (relabel u).toEmbedding) : Set Line)
        (fun l => t ((relabel u).symm l)) := by
    ext w
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro h l ⟨i,hi,rfl⟩
      rw [Equiv.symm_apply_apply]
      exact h i hi
    · intro h i hi
      simpa only [pull,Function.comp_apply,Equiv.symm_apply_apply] using h _ ⟨i,hi,rfl⟩
  rw [Measure.map_apply (pull_meas u) (MeasurableSet.pi (Finset.countable_toSet _)
    (fun i _ => ht i)),e,law,Measure.infinitePi_pi _ (fun i _ => ht _),Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply]; rfl
lemma edge_pull (u : Site) (w : Pattern) (x y : Site) :
    edge (pull u w) x y ↔ edge w (move u x) (move u y) := by
  have v : vertical w (move u x) = move u (vertical (pull u w) x) := by
    simp [move,vertical,pull,relabel,shift_partner]
  have h : horizontal w (move u x) = move u (horizontal (pull u w) x) := by
    simp [move,horizontal,pull,relabel,shift_partner]
  simp [edge,v,h]
lemma reach_pull (u : Site) (w : Pattern) (x y : Site) (n : ℕ) :
    reach (pull u w) x n y ↔ reach w (move u x) n (move u y) := by
  induction n generalizing y with
  | zero => simp [reach]
  | succ n ih =>
    simp only [reach,ih,edge_pull]
    exact or_congr Iff.rfl ((move u).surjective.exists (p := fun z =>
      reach w (move u x) n z ∧ edge w z (move u y))).symm
lemma comp_pull (u : Site) (w : Pattern) (x y : Site) :
    y ∈ component (pull u w) x ↔ move u y ∈ component w (move u x) :=
  exists_congr fun i => reach_pull u w x y i
lemma long_pull (u : Site) (n : ℕ) : pull u ⁻¹' long origin n = long u n := by
  ext w
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    refine ⟨move u x,move u y,?_,?_,by rwa [move_dist]⟩
    · simpa only [move_zero] using (comp_pull u w origin x).mp hx
    · simpa only [move_zero] using (comp_pull u w origin y).mp hy
  · rintro ⟨x,y,hx,hy,h⟩
    obtain ⟨x,rfl⟩ := (move u).surjective x
    obtain ⟨y,rfl⟩ := (move u).surjective y
    refine ⟨x,y,(comp_pull _ _ _ _).mpr ?_,(comp_pull _ _ _ _).mpr ?_,by rwa [move_dist] at h⟩
    · rwa [move_zero]
    · rwa [move_zero]
lemma long_eq (p q : Bias) (u : Site) (n : ℕ) : (law p q).real (long u n) = tailProb p q n := by
  have e := Measure.map_apply (μ:=law p q) (pull_meas u) (long_meas origin n)
  rw [law_pull,long_pull] at e
  exact congrArg ENNReal.toReal e.symm
#print axioms long_eq
end Corner


end
end
-- Source module Conclusions
section

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Corner
variable {p q : Bias}

lemma all_finite_of_tail (h : Scale (tailProb p q) (-gamma) (fun _ => True)) :
    law p q allFinite = 1 := by
  obtain ⟨c,C,_,_,bound⟩ := h
  have lim : Tendsto (fun n : ℕ => C*(n:ℝ)^(-gamma)) atTop (𝓝 0) := by
    have pos : 0 < gamma := half_pos alpha_bounds.1
    simpa using ((tendsto_rpow_neg_atTop pos).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
  have z (x : Site) : ∀ᵐ w ∂law p q, (component w x).Finite := by
    rw [ae_iff,←measureReal_eq_zero_iff]
    apply le_antisymm _ measureReal_nonneg
    refine ge_of_tendsto lim ?_
    filter_upwards [bound] with n hn
    refine le_trans ?_ (hn trivial).2
    rw [←long_eq p q x n]
    exact measureReal_mono fun w hw => by
      by_contra b; exact hw ((finite_iff w x).mpr ⟨n,b⟩)
  have u : ∀ᵐ w ∂law p q, w ∈ allFinite := ae_all_iff.mpr z
  simpa using measure_congr (show allFinite =ᵐ[law p q] Set.univ from
    u.mono fun w hw => propext ⟨fun _ => trivial,fun _ => hw⟩)

lemma scale_quot {f g : ℕ → ℝ} {a b : ℝ} {s : ℕ → Prop}
    (hf : Scale f a s) (hg : Scale g b s) :
    Scale (fun n => f n / g n) (a-b) s := by
  obtain ⟨c,C,hc,hC,B⟩ := hf
  obtain ⟨d,D,hd,hD,E⟩ := hg
  refine ⟨c/D,C/d,by positivity,by positivity,?_⟩
  filter_upwards [B,E,eventually_gt_atTop 0] with n h k hn
  intro hs
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have gp := (show 0 < d*(n:ℝ)^b by positivity).trans_le (k hs).1
  rw [Real.rpow_sub pos,div_mul_div_comm,div_mul_div_comm]
  exact ⟨div_le_div₀ (le_trans (by positivity) (h hs).1) (h hs).1 gp (k hs).2,
    div_le_div₀ (by positivity) (h hs).2 (by positivity) (k hs).1⟩

theorem conclude (ht : Scale (tailProb p q) (-gamma) (fun _ => True))
    (ho : Scale (occupied p q) (delta-5/2) Odd)
    (hi : Scale (intensity p q) (-5/2) Odd) : Result p q := by
  refine ⟨all_finite_of_tail ht,ht,?_⟩
  have h := scale_quot ho hi
  rw [show delta-5/2- -5/2 = delta by ring] at h
  exact h
#print axioms conclude
end Corner


end
end
-- Source module Landscape
section

open Finset
namespace Corner
/-- A ray consists of a family of lines and a choice of sign. -/
abbrev Ray := Bool × Bool
def line (r : Ray) (n : ℕ) : Line := (r.1, if r.2 then (n:ℤ)+1 else -(n:ℤ))
lemma line_inj {r s : Ray} {i j : ℕ} (h : line r i = line s j) : r = s ∧ i = j := by
  rcases r with ⟨a,b⟩
  rcases s with ⟨c,d⟩
  cases b <;> cases d <;> simp [line] at h ⊢ <;> first | exact h | omega
def sign (b : Bool) : ℤ := if b then 1 else -1
def increment (w : Pattern) (r : Ray) (n : ℕ) : ℤ :=
  if n%2=0 then sign (w (line r n)) else -sign (w (line r n))
def trail (w : Pattern) (r : Ray) (n : ℕ) := ∑ i ∈ range n, increment w r i
def altitude (w : Pattern) (b : Bool) (j : ℤ) :=
  if 0 ≤ j then trail w (b,true) j.natAbs else trail w (b,false) j.natAbs
def dx (w : Pattern) (b : Bool) (j : ℤ) :=
  if j%2=1 then sign (w (b,j)) else -sign (w (b,j))

lemma step_size (w : Pattern) (r : Ray) (n : ℕ) :
    -1 ≤ increment w r n ∧ increment w r n ≤ 1 := by unfold increment sign; split_ifs <;> omega
@[simp] lemma trail_zero (w : Pattern) (r : Ray) : trail w r 0 = 0 := by simp [trail]
@[simp] lemma altitude_zero (w : Pattern) (b : Bool) : altitude w b 0 = 0 := by simp [altitude]
lemma trail_step (w : Pattern) (r : Ray) (n : ℕ) :
    trail w r (n+1) = trail w r n + increment w r n := sum_range_succ _ _
lemma trail_le (w : Pattern) (r : Ray) (n : ℕ) :
    -(n:ℤ) ≤ trail w r n ∧ trail w r n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [trail_step]; have := step_size w r n; omega
lemma pair_step (w : Pattern) (r : Ray) (n : ℕ) :
    trail w r (2*(n+1)) = trail w r (2*n)+sign (w (line r (2*n)))-sign (w (line r (2*n+1))) := by
  rw [show 2*(n+1)=2*n+1+1 by omega,trail_step,trail_step]
  simp [increment,Nat.add_mod,sub_eq_add_neg]
lemma alt_pos (w : Pattern) (b : Bool) (n : ℕ) : altitude w b n = trail w (b,true) n := by
  simp [altitude]
lemma alt_neg (w : Pattern) (b : Bool) (n : ℕ) : altitude w b (-n) = trail w (b,false) n := by
  by_cases hn : n=0
  · simp [hn]
  rw [altitude,ite_eq_right (by omega : ¬0 ≤ -(n:ℤ)),Int.natAbs_neg,Int.natAbs_natCast]
lemma alt_step (w : Pattern) (b : Bool) (j : ℤ) :
    altitude w b j - altitude w b (j-1) = dx w b j := by
  by_cases h : 0 < j
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = (n:ℤ)+1 := ⟨(j-1).toNat,by omega⟩
    rw [add_sub_cancel_right,←Nat.cast_succ,alt_pos,alt_pos,trail_step]
    simp only [increment,line,dx,Nat.cast_succ,ite_true]
    split_ifs <;> omega
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = -(n:ℤ) := ⟨(-j).toNat,by omega⟩
    rw [show -(n:ℤ)-1 = -((n+1:ℕ):ℤ) by omega,alt_neg,alt_neg,trail_step]
    simp only [increment,line,dx,Bool.false_eq_true,ite_false]
    split_ifs <;> omega
def foot (b : Bool) (j : ℤ) := min j (partner b j)
lemma foot_pair (b : Bool) (j : ℤ) : foot b (partner b j) = foot b j := by
  rw [foot,partner_sq,min_comm]; rfl
lemma foot_value (w : Pattern) (b : Bool) (a : Bool) (j : ℤ) :
    altitude w b (foot a j) = altitude w b j -
    (if j%2 = (if a then 0 else 1) then 0 else dx w b j) := by
  have t := alt_step w b j
  unfold foot partner
  by_cases e : j%2 = (if a then 0 else 1)
  · rw [ite_eq_left e,ite_eq_left e,min_eq_left (by omega : j ≤ j+1)]; omega
  · rw [ite_eq_right e,ite_eq_right e,min_eq_right (by omega : j-1 ≤ j)]; omega
def score (w : Pattern) (x : Site) := altitude w true x.1 + altitude w false x.2
def level (w : Pattern) (x : Site) :=
  altitude w true x.1 + altitude w false (foot (w (true,x.1)) x.2) - max 0 (dx w true x.1)
lemma level_h (w : Pattern) (x : Site) :
    level w x = altitude w true (foot (w (false,x.2)) x.1) + altitude w false x.2 -
      max 0 (dx w false x.2) := by
  rw [level,foot_value,foot_value]
  unfold dx sign
  cases h : w (true,x.1) <;> cases g : w (false,x.2) <;>
    simp only [Bool.false_eq_true,ite_true,ite_false] <;> split_ifs <;> omega
lemma level_edge (w : Pattern) (x y : Site) (h : edge w x y) :
    level w x = level w y := by
  rcases h with rfl|rfl
  · simp [level,vertical,foot_pair]
  · rw [level_h,level_h w (horizontal w x)]
    simp [horizontal,foot_pair]
lemma level_component {w : Pattern} {x y : Site} (h : y ∈ component w x) :
    level w y = level w x := by
  obtain ⟨n,h⟩ := h
  induction n generalizing y with
  | zero => change y=x at h; rw [h]
  | succ n ih =>
    rcases h with a|⟨z,hz,e⟩
    · exact ih a
    · exact (level_edge w _ _ e).symm.trans (ih hz)
lemma level_close (w : Pattern) (x : Site) :
    score w x - 2 ≤ level w x ∧ level w x ≤ score w x + 1 := by
  rw [level,foot_value]
  unfold score dx sign
  split_ifs <;> omega
#print axioms level_component
end Corner



end
-- Source module Walls
section

open Set
namespace Corner
def high (w : Pattern) (r : Ray) (K : ℤ) :=
  ∃ n : ℕ, 0 < n ∧ K+4 ≤ trail w r n ∧ ∀ i ≤ n, -K ≤ trail w r i
lemma high_axis {w : Pattern} {b : Bool} {K : ℤ}
    (p : high w (b,true) K) (m : high w (b,false) K) :
    ∃ l u : ℤ, l < 0 ∧ 0 < u ∧ K+4 ≤ altitude w b l ∧ K+4 ≤ altitude w b u ∧
      ∀ i, l ≤ i → i ≤ u → -K ≤ altitude w b i := by
  obtain ⟨p,hp,ep,bp⟩ := p
  obtain ⟨m,hm,em,bm⟩ := m
  refine ⟨-m,p,by omega,by omega,by rwa [alt_neg],by rwa [alt_pos],?_⟩
  intro i hi hj
  rw [altitude]; split
  · exact bp _ (by omega)
  · exact bm _ (by omega)

lemma nearby {w : Pattern} {x y : Site} (h : edge w x y) :
    x.1-1 ≤ y.1 ∧ y.1 ≤ x.1+1 ∧ x.2-1 ≤ y.2 ∧ y.2 ≤ x.2+1 := by
  rcases h with rfl|rfl <;> simp only [vertical,horizontal,partner] <;> split_ifs <;> omega

lemma closed_walls {w : Pattern} {K : ℤ} (hw : ∀ r, high w r K) :
    (component w origin).Finite := by
  obtain ⟨l,u,hl,hu,el,eu,bl⟩ := high_axis (hw (true,true)) (hw (true,false))
  obtain ⟨s,t,hs,ht,es,et,bs⟩ := high_axis (hw (false,true)) (hw (false,false))
  have base := (level_close w origin).2
  simp [score,origin] at base
  change level w origin ≤ 1 at base
  have bound (y : Site) (n : ℕ) (h : reach w origin n y) :
      l < y.1 ∧ y.1 < u ∧ s < y.2 ∧ y.2 < t := by
    induction n generalizing y with
    | zero => change y=origin at h; subst y; exact ⟨hl,hu,hs,ht⟩
    | succ n ih =>
      rcases h with a|⟨x,hx,e⟩
      · exact ih _ a
      have a := ih x hx
      have d := nearby e
      have low := bl y.1 (by omega) (by omega)
      have bot := bs y.2 (by omega) (by omega)
      have le := (level_close w y).1
      rw [←level_edge w x y e,level_component (x:=origin) (y:=x) ⟨n,hx⟩,score] at le
      have x1 : y.1 ≠ l := by intro h; rw [h] at le; omega
      have x2 : y.1 ≠ u := by intro h; rw [h] at le; omega
      have y1 : y.2 ≠ s := by intro h; rw [h] at le; omega
      have y2 : y.2 ≠ t := by intro h; rw [h] at le; omega
      omega
  refine ((finite_Ioo l u).prod (finite_Ioo s t)).subset ?_
  rintro y ⟨n,h⟩
  obtain ⟨a,b,c,d⟩ := bound y n h
  exact ⟨⟨a,b⟩,c,d⟩

def rise (w : Pattern) (r : Ray) (n : ℕ) : ℤ :=
  if w (line r (2*n)) then if w (line r (2*n+1)) then 0 else 1
  else if w (line r (2*n+1)) then -1 else 0
lemma split_step (w : Pattern) (r : Ray) (n : ℕ) :
    trail w r (2*(n+1)) = trail w r (2*n)+2*rise w r n := by
  rw [pair_step]; unfold rise sign; split_ifs <;> omega

-- A two-step walk tested for exit from the interval (0,H).
def hit (w : Pattern) (r : Ray) (H : ℤ) (n : ℕ) (i : ℤ) : ℕ → Prop
  | 0 => H ≤ i
  | t+1 => H ≤ i ∨ (0 < i ∧ hit w r H (n+1) (i+rise w r n) t)
lemma hit_bound {w : Pattern} {r : Ray} {H i : ℤ} {n t : ℕ}
    (h : hit w r H n i t) (hh : 0 < H) :
    ∃ m : ℕ, n ≤ m ∧ trail w r (2*n)+2*(H-i) ≤ trail w r (2*m) ∧
      ∀ j, 2*n ≤ j → j ≤ 2*m → trail w r (2*n)-2*i-1 ≤ trail w r j := by
  induction t generalizing n i with
  | zero =>
    rw [hit] at h
    have : H ≤ i := by simpa using h
    exact ⟨n,le_rfl,by omega,fun j hj hj' => by rw [show j=2*n by omega]; omega⟩
  | succ t ih =>
    rw [hit] at h
    rcases h with a|⟨a,g⟩
    · exact ⟨n,le_rfl,by omega,fun j hj hj' => by rw [show j=2*n by omega]; omega⟩
    have eq := split_step w r n
    obtain ⟨m,hm,he,k⟩ := ih (n:=n+1) (i:=i+rise w r n) g
    refine ⟨m,by omega,by omega,?_⟩
    intro j hj hj'
    by_cases b : 2*(n+1) ≤ j
    · have := k j b hj'; omega
    rcases (show j=2*n ∨ j=2*n+1 by omega) with e|e
    · rw [e]; omega
    · rw [e,trail_step]; have := step_size w r (2*n); omega

def goalHeight (n : ℕ) := 6*((n:ℤ)+1)
def startHeight (n : ℕ) := (n:ℤ)+1
def succeed (w : Pattern) (r : Ray) (n t : ℕ) :=
  hit w r (goalHeight n) n (startHeight n) t
lemma high_of_success {w : Pattern} {r : Ray} {n t : ℕ} (h : succeed w r n t) :
    high w r (4*(n:ℤ)+3) := by
  obtain ⟨m,hm,he,hb⟩ := hit_bound h (by unfold goalHeight; omega)
  unfold goalHeight startHeight at *
  have := trail_le w r (2*n)
  refine ⟨2*m,?_,by omega,?_⟩
  · by_contra! hh
    rw [show 2*m=0 by omega,trail_zero] at he; omega
  intro j hj
  by_cases a : 2*n ≤ j
  · have := hb j a hj; omega
  · have := trail_le w r j; omega
#print axioms closed_walls
end Corner



end
-- Source module Pins
section

noncomputable section
namespace Corner
open Set MeasureTheory ProbabilityTheory

structure Pins where
  seen : Finset Line
  bit : Pattern
def Pins.area (s : Pins) := {w : Pattern | ∀ i ∈ s.seen, w i = s.bit i}
def Pins.add (s : Pins) (i : Line) (b : Bool) : Pins :=
  ⟨insert i s.seen,Function.update s.bit i b⟩
def Pins.blank : Pins := ⟨∅,fun _ => false⟩
lemma Pins.meas (s : Pins) : MeasurableSet s.area := by
  change MeasurableSet (Set.pi (s.seen : Set Line) (fun i => {s.bit i}))
  exact MeasurableSet.pi (Finset.countable_toSet _) (by intros; measurability)
lemma Pins.split {s : Pins} {i : Line} (h : i ∉ s.seen) (b : Bool) (w : Pattern) :
    w ∈ (s.add i b).area ↔ w ∈ s.area ∧ w i = b := by
  constructor
  · intro a
    refine ⟨fun j hj => ?_,?_⟩
    · have ne : j ≠ i := by rintro rfl; contradiction
      simpa [add,ne] using a j (Finset.mem_insert_of_mem hj)
    · simpa [add] using a i (Finset.mem_insert_self ..)
  · rintro ⟨a,e⟩ j hj
    rcases Finset.mem_insert.mp hj with eq|t
    · subst j; simp [add,e]
    · have ne : j ≠ i := by rintro rfl; contradiction
      simp [add,ne,a j t]

variable {p q : Bias}
lemma Pins.measure (p q : Bias) (s : Pins) :
    (law p q).real s.area = ∏ i ∈ s.seen, (coin p q i).real {s.bit i} := by
  unfold area Measure.real
  rw [cylinder,ENNReal.toReal_prod]
lemma Pins.mass_add (p q : Bias) {s : Pins} {i : Line} (h : i ∉ s.seen) (b : Bool) :
    (law p q).real (s.add i b).area =
      (if b then (biasAt p q i).val else 1-(biasAt p q i).val)*(law p q).real s.area := by
  rw [measure,measure]
  simp only [add,Finset.prod_insert h,Function.update_self]
  congr 1
  · unfold coin
    rw [bernoulliMeasure_real_apply _ (MeasurableSet.singleton b)]
    cases b <;> simp [unitInterval.toNNReal,chance] <;> rfl
  · apply Finset.prod_congr rfl
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    rw [Function.update_of_ne ne]

def Cap (p q : Bias) (D : Set Pattern) (s : Pins) (b : ℝ) :=
  (law p q).real (D ∩ s.area) ≤ b*(law p q).real s.area
lemma cap_step {D : Set Pattern} (hd : MeasurableSet D) {s : Pins} {i : Line} (h : i ∉ s.seen)
    {a b : ℝ} (he : Cap p q D (s.add i true) a) (ho : Cap p q D (s.add i false) b) :
    Cap p q D s ((biasAt p q i).val*a+(1-(biasAt p q i).val)*b) := by
  have e : D ∩ s.area = (D ∩ (s.add i true).area) ∪ (D ∩ (s.add i false).area) := by
    ext w
    simp only [mem_inter_iff,mem_union,Pins.split h]
    cases w i <;> simp
  have k : Disjoint (D ∩ (s.add i true).area) (D ∩ (s.add i false).area) := by
    exact Set.disjoint_left.mpr fun w h₁ h₂ => by
      have a₁ := ((Pins.split h true w).mp h₁.2).2
      have a₂ := ((Pins.split h false w).mp h₂.2).2
      simp_all
  unfold Cap at *
  rw [e,measureReal_union k (hd.inter (Pins.meas _))]
  rw [Pins.mass_add p q h] at he ho
  simp only [ite_true,Bool.false_eq_true,ite_false] at he ho
  linarith
lemma cap_weaken {D : Set Pattern} {s : Pins} {a b : ℝ} (ha : Cap p q D s a) (h : a ≤ b) :
    Cap p q D s b := ha.trans (mul_le_mul_of_nonneg_right h measureReal_nonneg)
def θ (p q : Bias) (r : Ray) : ℝ := if r.1 then p.val else q.val
lemma θ_bounds (p q : Bias) (r : Ray) : 0 < θ p q r ∧ θ p q r < 1 := by
  unfold θ; split; exact p.property; exact q.property
def fork (s : Pins) (r : Ray) (n : ℕ) (u v : Bool) :=
  (s.add (line r (2*n)) u).add (line r (2*n+1)) v
def jump (u v : Bool) : ℤ := if u then if v then 0 else 1 else if v then -1 else 0
lemma cap_fork {D : Set Pattern} (hd : MeasurableSet D) {s : Pins} {r : Ray} {n : ℕ}
    (h : ∀ i, 2*n ≤ i → line r i ∉ s.seen) {f : ℤ → ℝ}
    (g : ∀ u v, Cap p q D (fork s r n u v) (f (jump u v))) :
    Cap p q D s (f 0+θ p q r*(1-θ p q r)*(f 1+f (-1)-2*f 0)) := by
  have t (u : Bool) : line r (2*n+1) ∉ (s.add (line r (2*n)) u).seen := by
    intro a
    rcases Finset.mem_insert.mp a with b|b
    · have := (line_inj b).2; omega
    · exact h _ (by omega) b
  have b (u : Bool) := cap_step hd (t u) (g u true) (g u false)
  apply cap_weaken (cap_step hd (h _ le_rfl) (b true) (b false))
  simp [jump,biasAt,line,θ]
  split <;> ring_nf <;> exact le_rfl
end Corner


end
end
-- Source module Exit
section

noncomputable section
namespace Corner
open Set MeasureTheory
set_option maxHeartbeats 1200000
variable {p q : Bias} {r : Ray} {n : ℕ} {s : Pins}
def fresh (s : Pins) (r : Ray) (n : ℕ) := ∀ i, 2*n ≤ i → line r i ∉ s.seen
def extendsAlong (s s' : Pins) (r : Ray) :=
  s'.area ⊆ s.area ∧ ∀ i ∈ s'.seen, i ∈ s.seen ∨ ∃ k, i = line r k
lemma fork_bits (h : fresh s r n) (u v : Bool) :
    extendsAlong s (fork s r n u v) r ∧ fresh (fork s r n u v) r (n+1) ∧
    ∀ w ∈ (fork s r n u v).area, rise w r n = jump u v := by
  have t : line r (2*n+1) ∉ (s.add (line r (2*n)) u).seen := by
    intro a
    rcases Finset.mem_insert.mp a with b|b
    · have := (line_inj b).2; omega
    · exact h _ (by omega) b
  have k (w : Pattern) (hw : w ∈ (fork s r n u v).area) :=
    (Pins.split t v w).mp hw
  refine ⟨⟨fun w hw => ((Pins.split (h _ le_rfl) u w).mp (k w hw).1).1,?_⟩,?_,?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with e|e
    · exact Or.inr ⟨_,e⟩
    rcases Finset.mem_insert.mp e with e|e
    · exact Or.inr ⟨_,e⟩
    · exact Or.inl e
  · intro i hi hm
    rcases Finset.mem_insert.mp hm with e|e
    · have := (line_inj e).2; omega
    rcases Finset.mem_insert.mp e with e|e
    · have := (line_inj e).2; omega
    · exact h _ (by omega) e
  · intro w hw
    rw [rise,(k w hw).2,((Pins.split (h _ le_rfl) u w).mp (k w hw).1).2]; rfl

def subsol (H i : ℤ) (T t : ℕ) (v : ℝ) :=
  (i:ℝ)/H - 1 + (t:ℝ)/T - i*((H:ℝ)-i)/(2*v*T)
def variance (p q : Bias) (r : Ray) := θ p q r*(1-θ p q r)
lemma var_pos (p q : Bias) (r : Ray) : 0 < variance p q r :=
  mul_pos (θ_bounds _ _ _).1 (sub_pos.mpr (θ_bounds _ _ _).2)

lemma subsol_step (H i : ℤ) {T : ℕ} (t : ℕ) (hT : 0 < T) {v : ℝ} (hv : 0 < v) :
    subsol H i T (t+1) v = subsol H i T t v +
      v*(subsol H (i+1) T t v + subsol H (i+ -1) T t v - 2*subsol H i T t v) := by
  unfold subsol
  push_cast
  field_simp
  ring
lemma subsol_top {H : ℤ} (hh : 0 < H) {t T : ℕ} (hT : 0 < T) (ht : t ≤ T) (v : ℝ) :
    subsol H H T t v ≤ 1 := by
  have u : (0:ℝ) < H := by exact_mod_cast hh
  simp only [subsol,div_self u.ne',sub_self,mul_zero,zero_div,zero_add,sub_zero]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast ht)
lemma subsol_zero (H : ℤ) {t T : ℕ} (hT : 0 < T) (ht : t ≤ T) (v : ℝ) :
    subsol H 0 T t v ≤ 0 := by
  simp [subsol]
  have : (t:ℝ)/T ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ht)
  linarith
lemma subsol_initial {H i : ℤ} (hh : 0 < H) (hi : 0 ≤ i) (hi' : i ≤ H)
    (T : ℕ) {v : ℝ} (hv : 0 < v) : subsol H i T 0 v ≤ 0 := by
  have a : (0:ℝ) < H := by exact_mod_cast hh
  have b : (i:ℝ) ≤ H := by exact_mod_cast hi'
  have c : (0:ℝ) ≤ i := by exact_mod_cast hi
  have z := sub_nonneg.mpr b
  simp only [subsol,Nat.cast_zero,zero_div,add_zero]
  exact sub_nonpos.mpr ((sub_nonpos.mpr ((div_le_one a).mpr b)).trans (by positivity))

lemma cap_hit {D : Set Pattern} (hd : MeasurableSet D) {B d : ℝ} (bd : d ≤ B)
    (g : ∀ s, Cap p q D s B) {H : ℤ} (hH : 0 < H) {T : ℕ} (hT : 0 < T)
    {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ H) {t : ℕ} (ht : t ≤ T) (hs : fresh s r n)
    (finish : ∀ z, extendsAlong s z r → (∀ w ∈ z.area, hit w r H n i t) → Cap p q D z d) :
    Cap p q D s (B-(B-d)*subsol H i T t (variance p q r)) := by
  have hv := var_pos p q r
  have hbd := sub_nonneg.mpr bd
  induction t generalizing i n s with
  | zero =>
    exact cap_weaken (g _) (by linarith [mul_nonpos_of_nonneg_of_nonpos hbd (subsol_initial hH hi hi' T hv)])
  | succ t ih =>
    rcases hi.eq_or_lt with e|l
    · subst i
      exact cap_weaken (g _) (by linarith [mul_nonpos_of_nonneg_of_nonpos hbd (subsol_zero H hT ht (variance p q r))])
    rcases hi'.eq_or_lt with e|u
    · subst i
      have a := finish s ⟨Subset.rfl,fun _ h => Or.inl h⟩ (by intros; rw [hit]; exact Or.inl le_rfl)
      apply cap_weaken a
      linarith [mul_le_of_le_one_right hbd (subsol_top hH hT ht (variance p q r))]
    let f (k : ℤ) := B-(B-d)*subsol H (i+k) T t (variance p q r)
    have eq : B-(B-d)*subsol H i T (t+1) (variance p q r) =
        f 0+θ p q r*(1-θ p q r)*(f 1+f (-1)-2*f 0) := by
      rw [subsol_step H i t hT hv]
      simp only [f,add_zero,variance]; ring
    rw [eq]
    apply cap_fork hd hs
    intro a b
    obtain ⟨z,k,e⟩ := fork_bits hs a b
    have j : -1 ≤ jump a b ∧ jump a b ≤ 1 := by unfold jump; split_ifs <;> omega
    refine ih (i:=i+jump a b) (by omega) (by omega) (by omega) k ?_
    intro y ey hy
    apply finish y
    · refine ⟨ey.1.trans z.1,fun m hm => ?_⟩
      rcases ey.2 m hm with h|h
      · exact z.2 m h
      · exact Or.inr h
    · intro w hw
      rw [hit,e w (ey.1 hw)]
      exact Or.inr ⟨l,hy w hw⟩
end Corner


end
end
-- Source module FiniteLoops
section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Corner
set_option maxHeartbeats 1500000
variable {p q : Bias} {D : Set Pattern}

lemma choice_time (n : ℕ) {v : ℝ} (hv : 0 < v) :
    ∃ T : ℕ, 0 < T ∧ 1/12 ≤ subsol (goalHeight n) (startHeight n) T T v := by
  obtain ⟨T,hT⟩ := exists_nat_gt (30*((n:ℝ)+1)^2/v)
  have k : (0:ℝ) < T := lt_trans (by positivity) hT
  have m : 0 < T := by exact_mod_cast k
  refine ⟨T,m,?_⟩
  unfold subsol goalHeight startHeight
  push_cast
  rw [div_self k.ne',sub_add_cancel]
  rw [div_lt_iff₀ hv] at hT
  field_simp
  nlinarith

lemma cap_rays (hd : MeasurableSet D) {B : ℝ} (hb : 0 ≤ B)
    (g : ∀ s, Cap p q D s B) (n : ℕ) (S : Finset Ray) (s : Pins)
    (hs : ∀ r ∈ S, fresh s r n)
    (he : ∀ w ∈ s.area, (∀ r ∈ S, high w r (4*(n:ℤ)+3)) → w ∉ D) :
    Cap p q D s (B*(1-(1/12:ℝ)^S.card)) := by
  induction S using Finset.induction_on generalizing s with
  | empty =>
    have z : D ∩ s.area = ∅ := by
      ext w
      exact ⟨fun h => (he w h.2 (by simp) h.1).elim,fun h => h.elim⟩
    simp [Cap,z]
  | @insert r S hr ih =>
    obtain ⟨T,hT,v⟩ := choice_time n (var_pos p q r)
    let d := B*(1-(1/12:ℝ)^S.card)
    have bd : d ≤ B := mul_le_of_le_one_right hb (sub_le_self _ (by positivity))
    have aux : Cap p q D s (B-(B-d)*subsol (goalHeight n) (startHeight n) T T (variance p q r)) := by
      refine cap_hit hd bd g (by unfold goalHeight; omega) hT (by unfold startHeight; omega)
        (by unfold goalHeight startHeight; omega) le_rfl (hs r (Finset.mem_insert_self ..)) ?_
      intro z hz suc
      apply ih
      · intro t ht i hi hm
        rcases hz.2 _ hm with a|⟨j,e⟩
        · exact hs t (Finset.mem_insert_of_mem ht) i hi a
        · exact hr ((line_inj e).1 ▸ ht)
      · intro w hw h
        refine he w (hz.1 hw) ?_
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact high_of_success (suc w hw)
        · exact h t ht
    apply cap_weaken aux
    rw [Finset.card_insert_of_notMem hr,pow_succ]
    have a := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr bd)
    unfold d at *
    linarith

lemma fresh_outside (s : Pins) : ∃ n, ∀ r : Ray, fresh s r n := by
  let N := s.seen.sup fun l => l.2.natAbs
  refine ⟨N+1,?_⟩
  intro r i hi hm
  have t : (line r i).2.natAbs ≤ N := Finset.le_sup (f:=fun l : Line => l.2.natAbs) hm
  unfold line at t
  dsimp only at t
  split at t <;> omega

theorem bad_null (hd : MeasurableSet D)
    (hD : ∀ w ∈ D, ¬ (component w origin).Finite) :
    law p q D = 0 := by
  let ρ := 1-(1/12:ℝ)^(Finset.univ : Finset Ray).card
  have pos : 0 ≤ ρ := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have lt : ρ < 1 := sub_lt_self _ (by positivity)
  have b (k : ℕ) : ∀ s, Cap p q D s (ρ^k) := by
    induction k with
    | zero =>
      intro s
      rw [pow_zero]
      unfold Cap
      rw [one_mul]
      exact measureReal_mono inter_subset_right
    | succ k ih =>
      intro s
      obtain ⟨n,f⟩ := fresh_outside s
      rw [pow_succ]
      apply cap_rays hd (pow_nonneg pos k) ih n Finset.univ s (fun r _ => f r)
      intro w _ h hw
      exact hD w hw (closed_walls fun r => h r (Finset.mem_univ _))
  have t : ∀ k : ℕ, (law p q).real D ≤ ρ^k := by
    intro k
    simpa [Cap,Pins.blank,Pins.area] using b k Pins.blank
  rw [←measureReal_eq_zero_iff]
  exact le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one pos lt)
    (Eventually.of_forall t)) measureReal_nonneg

theorem finite_loops (p q : Bias) : law p q allFinite = 1 := by
  have a (x : Site) : ∀ᵐ w ∂law p q, (component w x).Finite := by
    rw [ae_iff]
    have e : {w | ¬(component w x).Finite} = pull x ⁻¹' {w | ¬(component w origin).Finite} := by
      ext w
      simp only [mem_preimage,mem_ofPred_eq,finite_iff]
      simp_rw [←mem_preimage (f:=pull x) (s:=long origin _) (a:=w),long_pull]
    have h : MeasurableSet {w | ¬(component w origin).Finite} := (finite_meas origin).compl
    rw [e,←Measure.map_apply (pull_meas x) h,law_pull]
    exact bad_null (finite_meas origin).compl (fun _ h => h)
  have u : ∀ᵐ w ∂law p q, w ∈ allFinite := ae_all_iff.mpr a
  simpa using measure_congr (show allFinite =ᵐ[law p q] Set.univ from
    u.mono fun w hw => propext ⟨fun _ => trivial,fun _ => hw⟩)
#print axioms finite_loops
end Corner


end
end
-- Source module Decay
section

noncomputable section
namespace Corner
open Filter
set_option maxHeartbeats 1200000
def decay (x : ℕ → ℝ) (r : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |x n| ≤ C / (n:ℝ)^r
def linearDecay (x : ℕ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |x n| ≤ C / (n:ℝ)
def modeError (x : ℕ → ℝ) (r : ℝ) (n : ℕ) :=
  x (n+1) - (1-r/(n:ℝ))*x n
def Approx (x : ℕ → ℝ) (r : ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, |modeError x r n| ≤ K/(n:ℝ)^2

lemma lowerRatio {n r : ℝ} (hn : 2 ≤ n) (hr : 0 ≤ r) (hu : r ≤ 1) :
    (n-1)^r ≤ n^r*(1-r/n) := by
  have n0 : 0 < n := by linarith
  have t : -1 ≤ -1/n := by rw [le_div_iff₀ n0]; linarith
  have a := rpow_one_add_le_one_add_mul_self t hr hu
  rw [show n-1=n*(1+ -1/n) by field_simp; ring,
    Real.mul_rpow n0.le (by linarith)]
  exact mul_le_mul_of_nonneg_left (by convert a using 1; ring) (by positivity)

lemma upperRatio {n r : ℝ} (hn : 2 ≤ n) (hr : 0 ≤ r) (hu : r ≤ 1) :
    (n+1)^r * (1-r/n) ≤ n^r := by
  have n0 : 0 < n := by linarith
  have t : -1 ≤ 1/n := by linarith [show 0 < 1/n by positivity]
  have a := rpow_one_add_le_one_add_mul_self t hr hu
  have p : 0 ≤ 1-r/n := sub_nonneg.mpr ((div_le_one n0).mpr (by linarith))
  rw [show n+1=n*(1+1/n) by field_simp,Real.mul_rpow n0.le (by positivity),mul_assoc]
  refine mul_le_of_le_one_right (by positivity) ((mul_le_mul_of_nonneg_right a p).trans ?_)
  rw [←mul_div_assoc,mul_one]
  nlinarith [sq_nonneg (r/n)]

lemma barrier {n r K : ℝ} (hn : 4 ≤ n) (hr : r ≤ 1/2) (hp : 0 < K) :
    4*K/(n+1)+K/n^2 ≤ (1-r/n)*(4*K/n) := by
  have n0 : 0 < n := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ n+1 by linarith)]

lemma abs_step {x : ℕ → ℝ} {r K : ℝ} {n : ℕ} (hn : 5 ≤ (n:ℝ)) (hr : r ≤ 5)
    (h : |modeError x r n| ≤ K/(n:ℝ)^2) :
    |x (n+1)| ≤ (1-r/n)*|x n|+K/(n:ℝ)^2 := by
  have t : 0 ≤ 1-r/n := sub_nonneg.mpr ((div_le_one (by linarith : 0 < (n:ℝ))).mpr (by linarith))
  have b := abs_add_le ((1-r/n)*x n) (modeError x r n)
  rw [show (1-r/n)*x n + modeError x r n = x (n+1) by unfold modeError; ring,
    abs_mul,abs_of_nonneg t] at b
  exact b.trans (by gcongr)

lemma slow_bound {x : ℕ → ℝ} {r : ℝ} (h : Approx x r) (hr : alpha ≤ r) (hu : r ≤ 5) :
    decay x alpha := by
  obtain ⟨K,hp,B⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (B.and (eventually_ge_atTop 5))
  have lo := alpha_bounds.1
  have up := alpha_bounds.2.le
  let C := ((N:ℝ)^alpha)*(|x N|+4*K/N)+1
  refine ⟨C,by unfold C; positivity,eventually_atTop.2 ⟨N,?_⟩⟩
  intro n hn
  have st (i : ℕ) (hi : N ≤ i) : 5 ≤ (i:ℝ) := by exact_mod_cast (hN i hi).2
  have aux : (n:ℝ)^alpha * (|x n|+4*K/n) ≤ C := by
    induction n,hn using Nat.le_induction with
    | base => unfold C; linarith
    | succ n hn ih =>
      have h4 := st n hn
      have h0 : 0 < (n:ℝ) := by linarith
      have step : |x (n+1)| ≤ (1-alpha/n)*|x n|+K/(n:ℝ)^2 := by
        refine (abs_step h4 hu (hN n hn).1).trans ?_
        gcongr
      rw [Nat.cast_succ]
      refine le_trans ?_ ih
      have b : |x (n+1)|+4*K/(n+1:ℝ) ≤ (1-alpha/n)*(|x n|+4*K/n) := by
        linarith [barrier (by linarith : 4 ≤ (n:ℝ)) up hp]
      refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ ((n:ℝ)+1)^alpha)).trans ?_
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (upperRatio (by linarith) lo.le (by linarith)) (by positivity)
  have h0 : 0 < (n:ℝ) := by linarith [st n hn]
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)) aux
end Corner


end
end
-- Source module Alternatives
section

noncomputable section
namespace Corner
open Filter
set_option maxHeartbeats 1500000

def FasterError (x : ℕ → ℝ) (r : ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, |modeError x r n| ≤ K / (n:ℝ)^alpha / (n:ℝ)^2

def slowLower (x : ℕ → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c / (n:ℝ)^alpha ≤ |x n|

lemma slow_alternative {x : ℕ → ℝ} (h : Approx x alpha) :
    linearDecay x ∨ slowLower x := by
  obtain ⟨K,hp,B⟩ := h
  by_cases e : ∀ᶠ n : ℕ in atTop, |x n| ≤ 4*K/n
  · exact Or.inl ⟨4*K,by positivity,e⟩
  right
  obtain ⟨N,hN⟩ := eventually_atTop.1 (B.and (eventually_ge_atTop 5))
  obtain ⟨m,hm,hx⟩ : ∃ m : ℕ, N ≤ m ∧ 4*K/m < |x m| := by
    by_contra! t
    exact e (eventually_atTop.2 ⟨N,t⟩)
  have lo := alpha_bounds.1
  have up := alpha_bounds.2.le
  let c := ((m:ℝ)-1)^alpha*(|x m|-4*K/m)
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (by
    have t : 5 ≤ (m:ℝ) := by exact_mod_cast (hN m hm).2
    linarith) _) (sub_pos.mpr hx)
  refine ⟨c,hc,eventually_atTop.2 ⟨m,?_⟩⟩
  intro n hn
  have big (j : ℕ) (hj : m ≤ j) : 5 ≤ (j:ℝ) := by exact_mod_cast (hN j (hm.trans hj)).2
  have aux : c ≤ ((n:ℝ)-1)^alpha*(|x n|-4*K/n) := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hn5 := big n hn
      have hn0 : 0 < (n:ℝ) := by linarith
      have t : 0 ≤ 1-alpha/n :=
        sub_nonneg.mpr ((div_le_one hn0).mpr (by linarith))
      have z := abs_sub_abs_le_abs_sub ((1-alpha/n)*x n) (x (n+1))
      rw [abs_sub_comm,abs_mul,abs_of_nonneg t] at z
      have err := z.trans (hN n (hm.trans hn)).1
      have k : (1-alpha/n)*(|x n|-4*K/n) ≤ |x (n+1)|-4*K/((n:ℝ)+1) := by
        linarith [barrier (by linarith : 4 ≤ (n:ℝ)) up hp]
      have a : 0 ≤ |x n|-4*K/n := by
        by_contra! l
        exact (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by linarith : 0 < (n:ℝ)-1) alpha) l).not_ge
          (hc.le.trans ih)
      rw [Nat.cast_succ,add_sub_cancel_right]
      refine ih.trans ((mul_le_mul_of_nonneg_right (lowerRatio (by linarith : 2 ≤ (n:ℝ))
        lo.le (by linarith)) a).trans ?_)
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left k (by positivity)
  have hn5 := big n hn
  have hn0 : 0 < (n:ℝ) := by linarith
  rw [div_le_iff₀ (by positivity),mul_comm]
  refine aux.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
    (Real.rpow_nonneg (by linarith : 0 ≤ (n:ℝ)-1) _)).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by linarith) (by linarith) lo.le) (abs_nonneg _)

lemma fast_bound {x : ℕ → ℝ} {r : ℝ} (h : FasterError x r) (hl : 1 ≤ r) (hu : r ≤ 5) :
    linearDecay x := by
  obtain ⟨K,hp,B⟩ := h
  obtain ⟨m,hm⟩ := eventually_atTop.1 (B.and (eventually_ge_atTop 5))
  have lo := alpha_bounds.1
  have up := alpha_bounds.2.le
  have big (j : ℕ) (hj : m ≤ j) : 5 ≤ (j:ℝ) := by exact_mod_cast (hm j hj).2
  let D := 2*K/alpha
  have Dp : 0 < D := by unfold D; positivity
  let C := ((m:ℝ)-1)*|x m|+D/(m:ℝ)^alpha
  have cp : 0 < C := by
    have := big m le_rfl
    have t : (1:ℝ) < m := by linarith
    have t' : (0:ℝ) < m := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.le) (abs_nonneg _)) (by positivity)
  refine ⟨2*C,by positivity,eventually_atTop.2 ⟨m,?_⟩⟩
  intro n hn
  have aux : ((n:ℝ)-1)*|x n|+D/(n:ℝ)^alpha ≤ C := by
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have h5 := big n hn
      have h0 : 0 < (n:ℝ) := by linarith
      have t := abs_step h5 hu (hm n hn).1
      have k : (n:ℝ)*|x (n+1)| ≤ ((n:ℝ)-1)*|x n|+K/(n:ℝ)^alpha/n := by
        have z := mul_le_mul_of_nonneg_left t h0.le
        rw [mul_add,←mul_assoc,show (n:ℝ)*(1-r/n) = n-r by field_simp,
          show (n:ℝ)*(K/(n:ℝ)^alpha/(n:ℝ)^2) = K/(n:ℝ)^alpha/n by field_simp] at z
        exact z.trans (by gcongr)
      have u : K/(n:ℝ)^alpha/n + D/((n:ℝ)+1)^alpha ≤ D/(n:ℝ)^alpha := by
        have w := lowerRatio (by linarith : 2 ≤ (n:ℝ)+1) lo.le (by linarith)
        rw [add_sub_cancel_right] at w
        have v : D/((n:ℝ)+1)^alpha ≤ D*(1-alpha/(n+1:ℝ))/(n:ℝ)^alpha := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          convert mul_le_mul_of_nonneg_left w Dp.le using 1
          ring
        refine le_trans (add_le_add le_rfl v) ?_
        unfold D
        field_simp
        nlinarith
      rw [Nat.cast_succ,add_sub_cancel_right]
      linarith
  have h5 := big n hn
  have h0 : 0 < (n:ℝ) := by linarith
  rw [le_div_iff₀ h0]
  nlinarith [abs_nonneg (x n),show 0 ≤ D/(n:ℝ)^alpha by positivity]
#print axioms slow_alternative
#print axioms fast_bound
end Corner


end
end
-- Source module Modes
section

noncomputable section
namespace Corner
open Filter
set_option maxHeartbeats 1400000
structure Four where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
def Four.dot (u x : Four) := u.a*x.a+u.b*x.b+u.c*x.c+u.d*x.d
def Four.K (x : Four) := x.a+5*x.b-5*x.c+x.d
def Four.ax (x : Four) : Four :=
  ⟨-4/15*x.K,4/15*x.K-2*x.b,4/15*x.K-3*x.c,4/15*x.K-5*x.d⟩
def quad (r : ℝ) : Four := ⟨(r-5)/2,5*(3-r)/4,5*(r-2)/4,r/2⟩
def oneMode : Four := ⟨-1,5,-5/2,1/4⟩
def fourMode : Four := ⟨-1/4,-5/2,5,1⟩
def Eigen (u : Four) (r : ℝ) := ∀ x : Four, u.dot x.ax = -r*u.dot x
lemma eigenQuad {r : ℝ} (h : r^2-5*r+2 = 0) : Eigen (quad r) r := by
  intro x
  unfold Four.ax quad Four.dot Four.K
  dsimp
  linear_combination (x.a/2-5*x.b/4+5*x.c/4+x.d/2)*h
lemma eigenOne : Eigen oneMode 1 := by
  intro x; unfold oneMode Four.dot Four.ax Four.K; dsimp; ring
lemma eigenFour : Eigen fourMode 4 := by
  intro x; unfold fourMode Four.dot Four.ax Four.K; dsimp; ring
lemma eigenSlow : Eigen (quad alpha) alpha := eigenQuad alpha_root
lemma eigenLast : Eigen (quad (5-alpha)) (5-alpha) := eigenQuad (by linarith [alpha_root])
lemma reconstruct (x : Four) :
    x.K = 4*Real.sqrt 17/17*((quad (5-alpha)).dot x-(quad alpha).dot x)+
      4/3*(oneMode.dot x-fourMode.dot x) := by
  unfold quad oneMode fourMode Four.dot Four.K alpha
  dsimp
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  linear_combination (-2*x.a/17+5*x.b/17-5*x.c/17-2*x.d/17)*h
def project (x : ℕ → Four) (u : Four) (n : ℕ) := u.dot (x n)
def smallVec (x : Four) (M : ℝ) :=
  |x.a| ≤ M ∧ |x.b| ≤ M ∧ |x.c| ≤ M ∧ |x.d| ≤ M
def weight (u : Four) := |u.a|+|u.b|+|u.c|+|u.d|+1
lemma weight_pos (u : Four) : 0 < weight u := by unfold weight; positivity
lemma dot_bound (u : Four) {x : Four} {M : ℝ} (h : smallVec x M) :
    |u.dot x| ≤ weight u*M := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have hM := (abs_nonneg _).trans ha
  unfold Four.dot weight
  calc
    _ ≤ |u.a*x.a|+|u.b*x.b|+|u.c*x.c|+|u.d*x.d| := by
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by
      simp only [abs_mul,add_mul,one_mul]
      exact le_trans (by gcongr) (le_add_of_nonneg_right hM)
def residual (x : ℕ → Four) (n : ℕ) : Four :=
  let v := x n
  let w := x (n+1)
  let t := v.ax
  ⟨w.a-v.a-t.a/n,w.b-v.b-t.b/n,w.c-v.c-t.c/n,w.d-v.d-t.d/n⟩
lemma residual_proj {u : Four} {r : ℝ} (he : Eigen u r) (x : ℕ → Four) (n : ℕ) :
    modeError (project x u) r n = u.dot (residual x n) := by
  unfold modeError project
  rw [show (1-r/n)*u.dot (x n) = u.dot (x n) + u.dot (x n).ax/n by rw [he]; ring]
  unfold residual Four.dot
  dsimp; ring
def Syst (x : ℕ → Four) (g : ℕ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, smallVec (residual x n) (C*g n/(n:ℝ)^2)
lemma syst_proj {x : ℕ → Four} {u : Four} {r : ℝ}
    (h : Syst x (fun _ => 1)) (he : Eigen u r) : Approx (project x u) r := by
  obtain ⟨C,hc,B⟩ := h
  refine ⟨weight u*C,mul_pos (weight_pos _) hc,?_⟩
  filter_upwards [B] with n hn
  rw [residual_proj he]
  exact (dot_bound u hn).trans (by simp [mul_div_assoc])
lemma syst_fast {x : ℕ → Four} {u : Four} {r : ℝ}
    (h : Syst x (fun n => 1/(n:ℝ)^alpha)) (he : Eigen u r) : FasterError (project x u) r := by
  obtain ⟨C,hc,B⟩ := h
  refine ⟨weight u*C,mul_pos (weight_pos _) hc,?_⟩
  filter_upwards [B] with n hn
  rw [residual_proj he]
  exact (dot_bound u hn).trans (by apply le_of_eq; ring)
end Corner


end
end
-- Source module Mixture
section

noncomputable section
namespace Corner
open Filter

lemma combine {x : ℕ → Four} (f : ℕ → ℝ)
    (ha : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, |project x (quad alpha) n| ≤ A/f n)
    (hb : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, |project x (quad (5-alpha)) n| ≤ B/f n)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |project x oneMode n| ≤ C/f n)
    (hd : ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, |project x fourMode n| ≤ D/f n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, |(x n).K| ≤ K/f n := by
  obtain ⟨A,pa,a⟩ := ha
  obtain ⟨B,pb,b⟩ := hb
  obtain ⟨C,pc,c⟩ := hc
  obtain ⟨D,pd,d⟩ := hd
  refine ⟨4*Real.sqrt 17/17*(B+A)+4/3*(C+D),by positivity,?_⟩
  filter_upwards [a,b,c,d] with n an bn cn dn
  rw [reconstruct]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 4*Real.sqrt 17/17),
    abs_of_pos (by norm_num : (0:ℝ) < 4/3),add_div,mul_div_assoc _ (B+A),mul_div_assoc _ (C+D),add_div,add_div]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add bn an)) (by positivity))
    (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add cn dn)) (by positivity))

lemma coarse {x : ℕ → Four} (h : Syst x (fun _ => 1)) :
    decay (fun n => (x n).K) alpha := by
  have := alpha_bounds
  exact combine (x:=x) (fun n => (n:ℝ)^alpha)
    (slow_bound (syst_proj h eigenSlow) le_rfl (by linarith))
    (slow_bound (syst_proj h eigenLast) (by linarith) (by linarith))
    (slow_bound (syst_proj h eigenOne) (by linarith) (by norm_num))
    (slow_bound (syst_proj h eigenFour) (by linarith) (by norm_num))

theorem dichotomy {x : ℕ → Four} (h : Syst x (fun _ => 1))
    (h' : Syst x (fun n => 1/(n:ℝ)^alpha))
    (hx : ∀ᶠ n : ℕ in atTop, smallVec (x n) (x n).K) :
    linearDecay (fun n => (x n).K) ∨ slowLower (fun n => (x n).K) := by
  have := alpha_bounds
  rcases slow_alternative (syst_proj h eigenSlow) with z|z
  · exact Or.inl (combine (x:=x) (fun n => n) z
      (fast_bound (syst_fast h' eigenLast) (by linarith) (by linarith))
      (fast_bound (syst_fast h' eigenOne) le_rfl (by norm_num))
      (fast_bound (syst_fast h' eigenFour) (by norm_num) (by norm_num)))
  obtain ⟨c,hc,z⟩ := z
  refine Or.inr ⟨c/weight (quad alpha),div_pos hc (weight_pos _),?_⟩
  filter_upwards [hx,z] with n hn zn
  have aux : c/(n:ℝ)^alpha ≤ weight (quad alpha)*(x n).K :=
    zn.trans (dot_bound _ hn)
  rw [div_right_comm,div_le_iff₀ (weight_pos _),mul_comm]
  exact aux.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (weight_pos _).le)
#print axioms dichotomy
end Corner


end
end
-- Source module Sums
section

noncomputable section
namespace Corner
open Finset Filter
set_option maxHeartbeats 1000000
def moment (w : ℕ → ℝ) (j n : ℕ) := ∑ i ∈ range n, ((i:ℝ)/n)^j*w i
def running (w : ℕ → ℝ) (n : ℕ) : Four :=
  ⟨4 - ∑ i ∈ range n, w i, moment w 2 n,moment w 3 n,moment w 5 n⟩
def massSum (w : ℕ → ℝ) (n : ℕ) := (running w n).K
def budget (w : ℕ → ℝ) (n : ℕ) := 1 + ∑ i ∈ range n,(i:ℝ)*w i
def defect (w : ℕ → ℝ) (n : ℕ) :=
  (n:ℝ)^2*w n-4/15*n*massSum w n
structure Rec (w : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  bound : ∀ n, ∑ i ∈ range n, w i ≤ 4
  estimate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |defect w n| ≤ C*(massSum w n + budget w n/n)

variable {w : ℕ → ℝ}
lemma ratio01 {n i : ℕ} (hi : i ∈ range n) : (i:ℝ)/n ∈ Set.Icc (0:ℝ) 1 := by
  have a := mem_range.mp hi
  have : (i:ℝ) < n := by exact_mod_cast a
  exact ⟨by positivity,(div_le_one (by linarith : 0 < (n:ℝ))).mpr this.le⟩
lemma mom_bds (h : Rec w) (j n : ℕ) : 0 ≤ moment w j n ∧ moment w j n ≤ 4 := by
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (by positivity) (h.pos i)
  · exact le_trans (sum_le_sum fun i hi => mul_le_of_le_one_left (h.pos i)
      (pow_le_one₀ (ratio01 hi).1 (ratio01 hi).2)) (h.bound n)
lemma running_bound (h : Rec w) (n : ℕ) :
    smallVec (running w n) (massSum w n) ∧ 0 ≤ massSum w n ∧ massSum w n ≤ 28 := by
  obtain ⟨p2,b2⟩ := mom_bds h 2 n
  obtain ⟨p3,b3⟩ := mom_bds h 3 n
  obtain ⟨p5,b5⟩ := mom_bds h 5 n
  have m (j k : ℕ) (e : j ≤ k) : moment w k n ≤ moment w j n :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (ratio01 hi).1 (ratio01 hi).2 e) (h.pos i)
  have t : 0 ≤ 4*moment w 2 n -5*moment w 3 n + moment w 5 n := by
    unfold moment
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    refine sum_nonneg fun i hi => ?_
    let x := (i:ℝ)/n
    have a : 0 ≤ (1-x)*(4-x-x^2) := by
      have p : 0 ≤ x := (ratio01 hi).1
      have q : x ≤ 1 := (ratio01 hi).2
      exact mul_nonneg (by linarith) (by nlinarith)
    convert mul_nonneg (mul_nonneg (sq_nonneg x) a) (h.pos i) using 1
    dsimp [x]; ring
  have l := m 2 3 (by decide)
  have r := m 3 5 (by decide)
  have b := h.bound n
  have p := sum_nonneg (s:=range n) (fun i _ => h.pos i)
  unfold smallVec massSum Four.K running
  simp only [abs_of_nonneg (sub_nonneg.mpr b),abs_of_nonneg p2,abs_of_nonneg p3,abs_of_nonneg p5]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> linarith
lemma moment_step (n j : ℕ) (hn : 0 < n) (w : ℕ → ℝ) :
    moment w j (n+1) = ((n:ℝ)/(n+1:ℝ))^j*(moment w j n+w n) := by
  unfold moment
  rw [sum_range_succ,Nat.cast_succ,mul_add,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [←mul_assoc,←mul_pow]
  congr 2
  field_simp
lemma budget_bound (h : Rec w) (n : ℕ) (hn : 0 < n) : budget w n/n ≤ 5 := by
  rw [div_le_iff₀ (by positivity)]
  have a : ∑ i ∈ range n, (i:ℝ)*w i ≤ (n:ℝ)* ∑ i ∈ range n, w i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (h.pos _)
    exact_mod_cast (mem_range.mp hi).le
  unfold budget
  have t : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith [h.bound n]

def overlap (x : ℝ) := 1-5*x^2+5*x^3-x^5
lemma complement_sum (w : ℕ → ℝ) (n : ℕ) :
    massSum w n = 4-∑ i ∈ range n, overlap (i/n:ℝ)*w i := by
  unfold massSum running Four.K moment overlap
  dsimp
  simp only [sub_mul,add_mul,one_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,←mul_sum]
  ring
end Corner


end
end
-- Source module System
section

noncomputable section
namespace Corner
open Filter
set_option maxHeartbeats 1500000
lemma abs_mul_of_nonneg_right (a : ℝ) {b : ℝ} (hb : 0 ≤ b) : |a*b| = |a| * b := by rw [abs_mul,abs_of_nonneg hb]
lemma expansion {n : ℝ} (hn : 1 ≤ n) (j : ℕ) :
    let u := n/(n+1)
    0 ≤ n^2*(u^j-1)+n*j ∧ n^2*(u^j-1)+n*j ≤ (j:ℝ)^2 ∧
      0 ≤ n*(1-u^j) ∧ n*(1-u^j) ≤ j := by
  intro u
  have hn0 : 0 < n := by linarith
  have a : 0 ≤ u := by unfold u; positivity
  have b : u ≤ 1 := by unfold u; rw [div_le_one (by positivity)]; linarith
  have v : n*(1-u) = u := by unfold u; field_simp; ring
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ]
    have h : n*(1-u^(j+1)) = n*(1-u^j) + u^(j+1) := by
      rw [pow_succ]; linear_combination u^j*v
    have l : 0 ≤ n*(1-u^(j+1)) := mul_nonneg hn0.le (sub_nonneg.mpr (pow_le_one₀ a b))
    have t : n*(1-u^(j+1)) ≤ (j:ℝ)+1 := by rw [h]; gcongr; exact ih.2.2.2; exact pow_le_one₀ a b
    have e : n^2*(u^(j+1)-1)+n*(j+1:ℝ) = (n^2*(u^j-1)+n*j)+n*(1-u^(j+1)) := by
      linear_combination -n*h
    rw [e]
    exact ⟨add_nonneg ih.1 l,by nlinarith [ih.2.1],l,t⟩

lemma component_error {n x w k : ℝ} {j : ℕ} (hn : 1 ≤ n) (hj : j ≤ 5)
    (hx : 0 ≤ x) (hk : x ≤ k) :
    |(n/(n+1))^j*(x+w)-x-(4/15*k-j*x)/n| ≤
      (|n^2*w-4/15*n*k| + 30*k)/n^2 := by
  have h0 : 0 < n := by linarith
  have j5 : (j:ℝ) ≤ 5 := by exact_mod_cast hj
  have kp := hx.trans hk
  let u := n/(n+1)
  obtain ⟨a,b,c,d⟩ := expansion hn j
  have eq : ((n/(n+1))^j*(x+w)-x-(4/15*k-j*x)/n)*n^2 =
      u^j*(n^2*w-4/15*n*k)+(n^2*(u^j-1)+n*j)*x-(n*(1-u^j))*(4/15*k) := by
    change (u^j*(x+w)-x-(4/15*k-j*x)/n)*n^2 = _
    field_simp; ring
  have up : 0 ≤ u^j := pow_nonneg (by unfold u; positivity) _
  have ul : u^j ≤ 1 := pow_le_one₀ (by unfold u; positivity)
    (by unfold u; rw [div_le_one (by positivity)]; linarith)
  rw [le_div_iff₀ (by positivity),←abs_mul_of_nonneg_right _ (sq_nonneg n),eq]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_of_nonneg up,abs_of_nonneg (mul_nonneg a hx),
    abs_of_nonneg (mul_nonneg c (by positivity : 0 ≤ 4/15*k))]
  have j25 : (j:ℝ)^2 ≤ 25 := by nlinarith
  linarith [mul_le_of_le_one_left (abs_nonneg (n^2*w-4/15*n*k)) ul,
    mul_le_mul (b.trans j25) hk hx (by norm_num : (0:ℝ) ≤ 25),
    mul_le_mul_of_nonneg_right (d.trans j5) kp]

variable {w : ℕ → ℝ}
lemma res_bound (h : Rec w) {n : ℕ} (hn : 0 < n) :
    smallVec (residual (running w) n)
      ((|defect w n|+30*massSum w n)/(n:ℝ)^2) := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ⟨⟨_,b,c,d⟩,pos,_⟩ := running_bound h n
  have step (j : ℕ) (hj : j ≤ 5) (hb : |moment w j n| ≤ massSum w n) :
      |moment w j (n+1) - moment w j n - (4/15*massSum w n - j*moment w j n)/n| ≤
        (|defect w n|+30*massSum w n)/(n:ℝ)^2 := by
    rw [moment_step n j hn]
    exact component_error hn1 hj (mom_bds h j n).1 ((le_abs_self _).trans hb)
  refine ⟨?_,by simpa only [Nat.cast_ofNat,residual,Four.ax,running,massSum] using step 2 (by decide) b,
    by simpa only [Nat.cast_ofNat,residual,Four.ax,running,massSum] using step 3 (by decide) c,
    by simpa only [Nat.cast_ofNat,residual,Four.ax,running,massSum] using step 5 (by decide) d⟩
  change |(4 - ∑ i ∈ Finset.range (n+1), w i) - (4 - ∑ i ∈ Finset.range n, w i) -
    (-4/15*massSum w n)/n| ≤ _
  rw [Finset.sum_range_succ,le_div_iff₀ (by positivity),
    ←abs_mul_of_nonneg_right _ (sq_nonneg _)]
  refine le_trans (b:=|defect w n|) ?_ (le_add_of_nonneg_right (by positivity))
  apply le_of_eq
  conv => rhs; rw [←abs_neg]
  congr 1
  unfold defect
  field_simp; ring
lemma first_system (h : Rec w) : Syst (running w) (fun _ => 1) := by
  obtain ⟨C,hp,B⟩ := h.estimate
  refine ⟨C*33+30*28,by positivity,?_⟩
  filter_upwards [B,eventually_gt_atTop 0] with n hn hn0
  have b := (running_bound h n).2.2
  have t : (|defect w n|+30*massSum w n)/(n:ℝ)^2 ≤ (C*33+30*28)*1/(n:ℝ)^2 := by
    gcongr
    nlinarith [budget_bound h n hn0]
  obtain ⟨a,b,c,d⟩ := res_bound h hn0
  exact ⟨a.trans t,b.trans t,c.trans t,d.trans t⟩
end Corner


end
end
-- Source module Bootstrap
section

open Filter Finset
noncomputable section
namespace Corner
set_option maxHeartbeats 1250000
variable {w : ℕ → ℝ}

lemma first_w (h : Rec w) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)*w n ≤ K/(n:ℝ)^alpha := by
  obtain ⟨A,pa,a⟩ := coarse (first_system h)
  obtain ⟨C,pc,c⟩ := h.estimate
  refine ⟨C*33+4/15*A,by positivity,?_⟩
  filter_upwards [a,c,eventually_gt_atTop 0] with n an cn hn
  have p : (1:ℝ) ≤ n := by exact_mod_cast hn
  have q : (0:ℝ) < n := by linarith
  have t : massSum w n ≤ A/(n:ℝ)^alpha := (le_abs_self _).trans an
  have u : defect w n ≤ C*33 := by
    refine (le_abs_self _).trans (cn.trans (mul_le_mul_of_nonneg_left ?_ pc.le))
    linarith [budget_bound h n hn,(running_bound h n).2.2]
  have a1 := alpha_bounds.2
  have e : (n:ℝ)^alpha ≤ n := (Real.rpow_le_rpow_of_exponent_le p (by linarith : alpha ≤ 1)).trans_eq (Real.rpow_one _)
  have k := div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ C*33) (by positivity) e
  rw [add_div,mul_div_assoc (4/15)]
  apply le_trans (b := C*33/(n:ℝ) + 4/15*massSum w n)
  · rw [←sub_le_iff_le_add,le_div_iff₀ q]
    unfold defect at u; linarith
  · gcongr

lemma budget_decay (h : Rec w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, budget w n/n ≤ C/(n:ℝ)^alpha := by
  obtain ⟨K,hk,b⟩ := first_w h
  obtain ⟨m,hm⟩ := eventually_atTop.1 (b.and (eventually_ge_atTop 2))
  have lo := alpha_bounds.1
  have up := alpha_bounds.2
  let C := |budget w m|+2*K
  have c0 : 0 < C := by unfold C; positivity
  have c2 : 2*K ≤ C := le_add_of_nonneg_left (abs_nonneg _)
  have h2 (i : ℕ) (hi : m ≤ i) : 2 ≤ (i:ℝ) := by exact_mod_cast (hm _ hi).2
  refine ⟨C,c0,eventually_atTop.2 ⟨m,?_⟩⟩
  intro n hn
  have aux : budget w n ≤ C*((n:ℝ)-1)^(1-alpha) := by
    induction n,hn using Nat.le_induction with
    | base =>
      have t := h2 m le_rfl
      exact (le_abs_self _).trans ((le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2*K)).trans
        (le_mul_of_one_le_right c0.le (Real.one_le_rpow (by linarith) (by linarith))))
    | succ n hn ih =>
      have hN := h2 n hn
      have hp : 0 < (n:ℝ) := by linarith
      have q := lowerRatio hN (by linarith : 0 ≤ 1-alpha) (by linarith)
      have u : K/(n:ℝ)^alpha ≤ C*(n:ℝ)^(1-alpha)*((1-alpha)/n) := by
        rw [Real.rpow_sub hp,Real.rpow_one]
        field_simp; nlinarith
      rw [Nat.cast_succ,add_sub_cancel_right]
      have e : budget w (n+1) = budget w n + n*w n := by
        simp [budget,sum_range_succ,add_assoc]
      rw [e]
      have v := (hm n hn).1
      linarith [mul_le_mul_of_nonneg_left q c0.le]
  have hN := h2 n hn
  have hp : 0 < (n:ℝ) := by linarith
  rw [div_le_iff₀ hp]
  refine aux.trans ?_
  have le := Real.rpow_le_rpow (by linarith : 0 ≤ (n:ℝ)-1) (by linarith : (n:ℝ)-1 ≤ n)
    (by linarith : 0 ≤ 1-alpha)
  refine (mul_le_mul_of_nonneg_left le c0.le).trans ?_
  rw [Real.rpow_sub hp,Real.rpow_one]
  field_simp; norm_num
lemma second_system (h : Rec w) :
    Syst (running w) (fun n => 1/(n:ℝ)^alpha) := by
  obtain ⟨C,hp,B⟩ := h.estimate
  obtain ⟨A,pa,a⟩ := coarse (first_system h)
  obtain ⟨D,pd,d⟩ := budget_decay h
  refine ⟨C*(A+D)+30*A,by positivity,?_⟩
  filter_upwards [B,a,d,eventually_gt_atTop 0] with n hn an dn hn0
  have t : massSum w n ≤ A/(n:ℝ)^alpha := (le_abs_self _).trans an
  have u : (|defect w n|+30*massSum w n)/(n:ℝ)^2 ≤
      (C*(A+D)+30*A)*(1/(n:ℝ)^alpha)/(n:ℝ)^2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [show (C*(A+D)+30*A)*(1/(n:ℝ)^alpha) =
        C*(A/(n:ℝ)^alpha+D/(n:ℝ)^alpha)+30*(A/(n:ℝ)^alpha) by ring]
    exact add_le_add (hn.trans (mul_le_mul_of_nonneg_left (add_le_add t dn) hp.le))
      (by gcongr)
  obtain ⟨w₀,w₁,w₂,w₃⟩ := res_bound h hn0
  exact ⟨w₀.trans u,w₁.trans u,w₂.trans u,w₃.trans u⟩

theorem recurrence_alternative (h : Rec w) :
    linearDecay (massSum w) ∨ slowLower (massSum w) :=
  dichotomy (first_system h) (second_system h) (Eventually.of_forall fun n => (running_bound h n).1)
#print axioms recurrence_alternative
end Corner


end
end
-- Source module Exponent
section

open Filter
noncomputable section
namespace Corner
variable {w : ℕ → ℝ}

def surfaceOrder (w : ℕ → ℝ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)^2*w n ≤ B
lemma defect_bdd (h : Rec w) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, |defect w n| ≤ B := by
  obtain ⟨C,hc,e⟩ := h.estimate
  refine ⟨C*33,by positivity,?_⟩
  filter_upwards [e,eventually_gt_atTop 0] with n hn h0
  exact hn.trans (mul_le_mul_of_nonneg_left (by
    linarith [(running_bound h n).2.2,budget_bound h n h0]) hc.le)

lemma fast_implies_surface (h : Rec w) (h' : linearDecay (massSum w)) : surfaceOrder w := by
  obtain ⟨C,hc,e⟩ := h'
  obtain ⟨B,hb,b⟩ := defect_bdd h
  refine ⟨B+4/15*C,by positivity,?_⟩
  filter_upwards [e,b,eventually_gt_atTop 0] with n hn bn h0
  have eq := (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp ((le_abs_self _).trans hn)
  have t := (le_abs_self _).trans bn
  unfold defect at t; linarith
lemma slow_implies_scale (h : Rec w) (h' : slowLower (massSum w)) :
    Scale w (-(1+alpha)) (fun _ => True) := by
  obtain ⟨c,hc,lo⟩ := h'
  obtain ⟨K,hk,hi⟩ := first_w h
  obtain ⟨B,hb,b⟩ := defect_bdd h
  have p : 0 < 1-alpha := by linarith [alpha_bounds.2]
  have limit : Tendsto (fun n : ℕ => (n:ℝ)^(1-alpha)) atTop atTop :=
    (tendsto_rpow_atTop p).comp tendsto_natCast_atTop_atTop
  refine ⟨2/15*c,K,by positivity,hk,?_⟩
  filter_upwards [lo,hi,b,limit.eventually (eventually_ge_atTop (B/(2/15*c))),
    eventually_gt_atTop 0] with n l u t e h0
  intro _
  have hn : 0 < (n:ℝ) := by positivity
  have s := (running_bound h n).2.1
  rw [abs_of_nonneg s] at l
  rw [Real.rpow_sub hn,Real.rpow_one] at e
  have el := (div_le_iff₀ (by positivity : 0 < 2/15*c)).mp e
  have ll := mul_le_mul_of_nonneg_left l hn.le
  have bb := (abs_le.mp t).1
  unfold defect at bb
  rw [Real.rpow_neg hn.le, Real.rpow_add hn,Real.rpow_one]
  constructor
  · rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    field_simp at el ll
    nlinarith [mul_le_mul_of_nonneg_right bb (show 0 ≤ (n:ℝ)^alpha by positivity)]
  · rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at u
    linarith
theorem height_exponent (h : Rec w) (geometric : ¬ surfaceOrder w) :
    Scale w (-(1+alpha)) (fun _ => True) := by
  rcases recurrence_alternative h with a|a
  · exact (geometric (fast_implies_surface h a)).elim
  · exact slow_implies_scale h a
#print axioms height_exponent
end Corner


end
end
-- Source module Parity
section

open Finset
namespace Corner
set_option maxHeartbeats 1200000
def closed (w : Pattern) (s : Finset Site) :=
  ∀ x ∈ s, ∀ y, edge w x y → y ∈ s
def view (b : Bool) (x : Site) := if b then x else x.swap
def across (w : Pattern) (b : Bool) (x : Site) := if b then vertical w x else horizontal w x
lemma view_view (b : Bool) (x : Site) : view b (view b x) = x := by cases b <;> simp [view]
lemma across_edge (w : Pattern) (b : Bool) (x : Site) : edge w x (across w b x) := by
  cases b <;> simp [edge,across]
lemma across_sq (w : Pattern) (b : Bool) (x : Site) : across w b (across w b x) = x := by
  cases b <;> simp [across,vertical,horizontal,partner_sq]
lemma across_ne (w : Pattern) (b : Bool) (x : Site) : across w b x ≠ x := by
  intro e
  have a := across_edge w b x; rw [e] at a; exact (degree w x).2 a
lemma view_across (w : Pattern) (b : Bool) (x : Site) :
    view b (across w b x) =
      ((view b x).1,partner (w (b,(view b x).1)) (view b x).2) := by
  cases b <;> rfl

abbrev Bit := ZMod 2
def shade (s : Finset Site) (x y : ℤ) : Bit :=
  ∑ z ∈ s, if z.1 ≤ x ∧ z.2 ≤ y then 1 else 0
def shadeB (s : Finset Site) (b : Bool) (x y : ℤ) :=
  shade s (view b (x,y)).1 (view b (x,y)).2
lemma shadeB_eq (s : Finset Site) (b : Bool) (x y : ℤ) :
    shadeB s b x y = ∑ z ∈ s, if (view b z).1 ≤ x ∧ (view b z).2 ≤ y then 1 else 0 := by
  cases b
  · simp [shadeB,shade,view,and_comm]
  · rfl
lemma paired_sum {w : Pattern} {s : Finset Site} (hc : closed w s) (b : Bool)
    (f : Site → Bit) (h : ∀ z ∈ s, f (across w b z) = f z) : ∑ z ∈ s, f z = 0 := by
  apply sum_involution (fun z _ => across w b z)
  · intro z hz; rw [h z hz,←two_mul, show (2:Bit)=0 by decide,zero_mul]
  · intro z _ _; exact across_ne _ _ _
  · intro z hz; exact hc z hz _ (across_edge _ _ _)
  · intro z _; exact across_sq _ _ _
lemma cross_bound {w : Pattern} {s : Finset Site} (hc : closed w s) (b : Bool) (x y : ℤ) :
    shadeB s b x y - shadeB s b (x-1) y =
      if view b (x,y) ∈ s ∧ partner (w (b,x)) y = y+1 then 1 else 0 := by
  let f (z : Site) : Bit := if (view b z).1 = x ∧ (view b z).2 ≤ y ∧
      partner (w (b,x)) (view b z).2 ≤ y then 1 else 0
  have zf : ∑ z ∈ s, f z = 0 := by
    refine paired_sum hc b f ?_
    intro z _
    unfold f
    rw [view_across]
    by_cases a : (view b z).1 = x
    · simp [a,partner_sq,and_comm]
    · simp [a]
  let r := view b (x,y)
  let g (z : Site) : Bit := if z = r ∧ partner (w (b,x)) y = y+1 then 1 else 0
  have zg : ∑ z ∈ s, g z =
      if r ∈ s ∧ partner (w (b,x)) y = y+1 then 1 else 0 := by
    by_cases a : partner (w (b,x)) y = y+1 <;> simp [g,a]
  rw [shadeB_eq,shadeB_eq,←zg,←sum_sub_distrib]
  conv => rhs; rw [←zero_add (∑ z ∈ s, g z),←zf,←sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  have eq : z = r ↔ (view b z).1 = x ∧ (view b z).2 = y := by
    constructor
    · rintro rfl; simp [r,view_view]
    · intro t
      rw [←view_view b z,show view b z = (x,y) from Prod.ext t.1 t.2]
  unfold f g
  simp only [eq]
  by_cases i : (view b z).1 = x
  · by_cases j : (view b z).2 = y
    · simp [i,j,partner]; split_ifs <;> norm_num <;> omega
    · have h : (view b z).2 ≤ y → partner (w (b,x)) (view b z).2 ≤ y := by
        unfold partner; split <;> omega
      simp [i,j]; split_ifs <;> first | rfl | omega
  · have h : (view b z).1 ≤ x ↔ (view b z).1 ≤ x-1 := by omega
    simp [h,i]
lemma outside {w : Pattern} {s : Finset Site} (hc : closed w s) (b : Bool) (x y : ℤ)
    (e : (∀ z ∈ s, (view b z).1 ≤ x) ∨ (∀ z ∈ s, x < (view b z).1)) :
    shadeB s b x y = 0 := by
  rw [shadeB_eq]
  rcases e with h|h
  · apply paired_sum hc (!b)
    intro z hz
    have t : (view b (across w (!b) z)).2 = (view b z).2 := by cases b <;> rfl
    simp [h _ (hc _ hz _ (across_edge _ _ _)),h z hz,t]
  · exact sum_eq_zero fun z hz => ite_eq_right fun a => (h z hz).not_ge a.1
end Corner



end
-- Source module Orientation
section

open Finset
namespace Corner
set_option maxHeartbeats 1600000

def side (d x : ℤ) := if d=1 then x else x-1
def tint (w : Pattern) (s : Finset Site) (x : Site) :=
  shade s (side (dx w true x.1) x.1) (foot (w (true,x.1)) x.2)
lemma below_partner (b : Bool) (i : ℤ) : partner b (i-1) = i ↔ partner b i = i-1 := by
  constructor
  · intro h; rw [←h,partner_sq,h]
  · intro h; rw [←h,partner_sq]
lemma around {w : Pattern} {s : Finset Site} (hc : closed w s) {z : Site} (hz : z ∈ s)
    (b : Bool) :
    let x := (view b z).1
    let y := (view b z).2
    let a := partner (w (b,x)) y
    (shadeB s b x y - shadeB s b (x-1) y = if a = y+1 then 1 else 0) ∧
    (shadeB s b x (y-1) - shadeB s b (x-1) (y-1) = if a = y-1 then 1 else 0) := by
  intro x y a
  have ex : view b (x,y) = z := view_view b z
  rw [cross_bound hc,cross_bound hc,ex]
  simp only [hz,true_and,sub_add_cancel,below_partner]
  refine ⟨rfl,?_⟩
  by_cases t : a=y-1
  · have e : view b (x,y-1) = across w b z := by
      rw [←view_view b (across w b z),view_across]
      change view b (x,y-1) = view b (x,a)
      rw [t]
    rw [e]
    simp [hc z hz _ (across_edge w b z),a]
  · change partner (w (b,x)) y ≠ y-1 at t
    simp [t,a]
set_option linter.unusedSimpArgs false in
lemma tint_h {w : Pattern} {s : Finset Site} (hc : closed w s) {z : Site} (hz : z ∈ s) :
    tint w s z = shade s (foot (w (false,z.2)) z.1) (side (dx w false z.2) z.2) := by
  have ⟨a,b⟩ := around hc hz true
  have ⟨c,d⟩ := around hc hz false
  simp only [shadeB,view,ite_true,Bool.false_eq_true,ite_false,Prod.fst_swap,Prod.snd_swap] at a b c d
  unfold tint foot side dx sign
  unfold partner at a b c d ⊢
  cases hx : w (true,z.1) <;> cases hy : w (false,z.2) <;>
    by_cases u : z.1%2=1 <;> by_cases v : z.2%2=1 <;>
    have h1 : z.1%2=0 ↔ ¬z.1%2=1 := by omega
  all_goals
    have h2 : z.2%2=0 ↔ ¬z.2%2=1 := by omega
    simp [hx,hy,u,v,h1,h2,min_eq_left (by omega : z.1 ≤ z.1+1),
      min_eq_left (by omega : z.2 ≤ z.2+1),min_eq_right (by omega : z.1-1 ≤ z.1),
      min_eq_right (by omega : z.2-1 ≤ z.2)] at a b c d ⊢
  all_goals grind
lemma tint_equal {w : Pattern} {s : Finset Site} (hc : closed w s) {z : Site} (hz : z ∈ s)
    {t : Site} (he : edge w z t) : tint w s z = tint w s t := by
  have ht := hc _ hz _ he
  rcases he with rfl|rfl
  · simp [tint,vertical,foot_pair]
  · rw [tint_h hc hz,tint_h hc ht]
    simp [horizontal,foot_pair]
lemma tint_component {w : Pattern} {s : Finset Site} {x : Site} (hc : closed w s)
    (hx : ∀ z, z ∈ s ↔ z ∈ component w x) {z : Site} (hz : z ∈ s) :
    tint w s z = tint w s x := by
  obtain ⟨n,hn⟩ := (hx z).mp hz
  clear hz
  induction n generalizing z with
  | zero => change z=x at hn; rw [hn]
  | succ n ih =>
    rcases hn with a|⟨y,hy,h⟩
    · exact ih a
    · exact (tint_equal hc ((hx y).mpr ⟨n,hy⟩) h).symm.trans (ih hy)
#print axioms tint_component
end Corner



end
-- Source module Boundary
section

open Finset
namespace Corner
set_option maxHeartbeats 1200000
structure Loop (w : Pattern) (s : Finset Site) (o : Site) : Prop where
  hc : closed w s
  mem : ∀ z, z ∈ s ↔ z ∈ component w o
variable {w : Pattern} {s : Finset Site} {o : Site}
lemma loop_of_finite (h : (component w o).Finite) : Loop w h.toFinset o := by
  constructor
  · intro x hx y e
    obtain ⟨n,t⟩ := h.mem_toFinset.mp hx
    exact h.mem_toFinset.mpr ⟨n+1,Or.inr ⟨x,t,e⟩⟩
  · exact fun _ => h.mem_toFinset
def direction (w : Pattern) (s : Finset Site) (o : Site) : ℤ :=
  if tint w s o = 0 then -1 else 1
def offset (w : Pattern) (s : Finset Site) (o : Site) : ℤ :=
  if tint w s o = 0 then -level w o - 1 else level w o
def walk (w : Pattern) (d : ℤ) (b : Bool) (x : ℤ) := d * altitude w b x
lemma flip_shade (s : Finset Site) (b : Bool) (x y : ℤ) :
    shadeB s (!b) y x = shadeB s b x y := by cases b <;> rfl
lemma dx_cases (w : Pattern) (b : Bool) (x : ℤ) : dx w b x = 1 ∨ dx w b x = -1 := by
  unfold dx sign; split_ifs <;> omega
lemma bit_split (a b : Bit) (h : a ≠ b) :
    a = 0 ∧ b ≠ 0 ∨ a ≠ 0 ∧ b = 0 := by revert a b; decide
lemma Loop.boundary (l : Loop w s o) (b : Bool) (x y : ℤ)
    (e : shadeB s b x y ≠ shadeB s b (x-1) y) :
    let f := walk w (direction w s o)
    let H := offset w s o
    f b x + f (!b) y = H + (if shadeB s b x y = 0 then 0 else 1) ∧
    f b (x-1) + f (!b) y = H + (if shadeB s b (x-1) y = 0 then 0 else 1) := by
  have t := cross_bound l.hc b x y
  split at t
  case isFalse => exact (e (sub_eq_zero.mp t)).elim
  case isTrue a =>
    have m := level_component ((l.mem _).mp a.1)
    have n := tint_component l.hc l.mem a.1
    have u : foot (w (b,x)) y = y := by
      rw [foot,a.2,min_eq_left (by omega : y ≤ y+1)]
    have r : altitude w b x + altitude w (!b) y - max 0 (dx w b x) = level w o ∧
        shadeB s b (side (dx w b x) x) y = tint w s o := by
      cases b
      · rw [level_h] at m
        rw [tint_h l.hc a.1] at n
        simp [view,u,add_comm] at m n
        exact ⟨by simpa [add_comm] using m,n⟩
      · simp [level,tint,view,u] at m n
        exact ⟨m,n⟩
    obtain ⟨r1,r2⟩ := r
    have k := alt_step w b x
    simp only [walk,direction,offset,←r2,side]
    rcases dx_cases w b x with g|g <;>
      rcases bit_split _ _ e with ⟨p,q⟩|⟨p,q⟩ <;>
      simp [p,q,g] at k r1 ⊢ <;> omega
#print axioms Loop.boundary
end Corner


end
-- Source module Frame
section

namespace Corner
open Finset
structure Frame (s : Finset Site) where
  lo : Bool → ℤ
  hi : Bool → ℤ
  inside : ∀ z ∈ s, ∀ b, lo b < (view b z).1 ∧ (view b z).1 ≤ hi b
  left : ∀ b, ∃ z ∈ s, (view b z).1 = lo b + 1
  right : ∀ b, ∃ z ∈ s, (view b z).1 = hi b

variable {w : Pattern} {s : Finset Site} {o : Site}
lemma Loop.frame (l : Loop w s o) : Nonempty (Frame s) := by
  have hn : s.Nonempty := ⟨o,(l.mem o).mpr (self w o)⟩
  choose a ha ma using fun b : Bool => exists_min_image s (fun z => (view b z).1) hn
  choose c hc mc using fun b : Bool => exists_max_image s (fun z => (view b z).1) hn
  refine ⟨⟨fun b => (view b (a b)).1-1,fun b => (view b (c b)).1,?_,?_,?_⟩⟩
  · intro z hz b; exact ⟨by have := ma b z hz; omega,mc b z hz⟩
  · exact fun b => ⟨_,ha b,(sub_add_cancel _ _).symm⟩
  · exact fun b => ⟨_,hc b,rfl⟩

lemma Frame.width (f : Frame s) (hc : closed w s) (b : Bool) : f.lo b+1 < f.hi b := by
  obtain ⟨z,hz,e⟩ := f.left b
  have t := f.inside _ (hc _ hz _ (across_edge w (!b) z)) b
  have u : (view b (across w (!b) z)).1 ≠ (view b z).1 := by
    cases b <;> exact partner_ne _ _
  omega
lemma Frame.inside_shade (f : Frame s) (hc : closed w s) (b : Bool) (x y : ℤ)
    (e : shadeB s b x y ≠ 0) : f.lo b < x ∧ x < f.hi b := by
  constructor
  · by_contra! h
    exact e (outside hc b x y (.inr fun z hz => h.trans_lt (f.inside z hz b).1))
  · by_contra! h
    exact e (outside hc b x y (.inl fun z hz => (f.inside z hz b).2.trans h))
lemma transverse (b : Bool) (z : Site) (hz : z ∈ s) {v : Site} (e : edge w z v)
    (i : ℤ) (p : (view b z).1 ≤ i) (q : i < (view b v).1) :
    ∃ j, view (!b) (j,i) ∈ s ∧ partner (w (!b,j)) i = i+1 := by
  have g : v = across w b z ∨ v = across w (!b) z := by
    cases b
    · exact Or.symm e
    · exact e
  rcases g with rfl|rfl
  · rw [view_across] at q; exact (not_lt_of_ge p q).elim
  let j := (view (!b) z).1
  have m : (view b (across w (!b) z)).1 = partner (w (!b,j)) (view b z).1 := by
    cases b <;> rfl
  rw [m] at q
  have t : (view b z).1 = i ∧ partner (w (!b,j)) i = i+1 := by
    have d : partner (w (!b,j)) (view b z).1 = (view b z).1 + 1 ∨
        partner (w (!b,j)) (view b z).1 = (view b z).1 - 1 := by
      unfold partner; split_ifs <;> simp
    have r : (view b z).1 = i := by omega
    exact ⟨r,by rw [←r]; omega⟩
  refine ⟨j,?_,t.2⟩
  rw [←t.1,show (j,(view b z).1) = view (!b) z by cases b <;> rfl,view_view]
  exact hz
lemma Loop.shaded (l : Loop w s o) (f : Frame s) (b : Bool) (i : ℤ)
    (il : f.lo b < i) (ir : i < f.hi b) : ∃ j, shadeB s b i j ≠ 0 := by
  by_contra! h
  have keep (z : Site) (hz : z ∈ s) (v : Site) (e : edge w z v)
      (p : (view b z).1 ≤ i) : (view b v).1 ≤ i := by
    by_contra! q
    obtain ⟨j,hj,ej⟩ := transverse b z hz e i p q
    have t := cross_bound l.hc (!b) j i
    simp [flip_shade,h,hj,ej] at t
  have path (z : Site) (n : ℕ) (a : reach w o n z) : (view b z).1 ≤ i ↔ (view b o).1 ≤ i := by
    induction n generalizing z with
    | zero => change z=o at a; rw [a]
    | succ n ih =>
      rcases a with t|⟨v,hv,e⟩
      · exact ih z t
      · rw [←ih v hv]
        have hv' := (l.mem v).mpr ⟨n,hv⟩
        exact ⟨keep z (l.hc _ hv' _ e) v (edge_symm _ e),keep v hv' z e⟩
  obtain ⟨u,hu,eu⟩ := f.left b
  obtain ⟨v,hv,ev⟩ := f.right b
  obtain ⟨n,hn⟩ := (l.mem u).mp hu
  obtain ⟨m,hm⟩ := (l.mem v).mp hv
  have a := path u n hn
  have c := path v m hm
  omega
#print axioms Loop.shaded
end Corner


end
-- Source module Slices
section

namespace Corner
open Finset
set_option maxHeartbeats 700000
variable {w : Pattern} {s : Finset Site} {o : Site}
lemma Loop.margins (l : Loop w s o) (f : Frame s) (b : Bool) (y : ℤ)
    (yl : f.lo (!b) < y) (yr : y < f.hi (!b)) :
    ∃ i j, f.lo b < i ∧ i ≤ j ∧ j < f.hi b ∧
      shadeB s b i y ≠ shadeB s b (i-1) y ∧
      shadeB s b (j+1) y ≠ shadeB s b j y ∧
      shadeB s b i y ≠ 0 ∧ shadeB s b (i-1) y = 0 ∧ shadeB s b (j+1) y = 0 := by
  let t := (Ioo (f.lo b) (f.hi b)).filter (fun x => shadeB s b x y ≠ 0)
  have mem (x : ℤ) : x ∈ t ↔ shadeB s b x y ≠ 0 :=
    ⟨fun h => (mem_filter.mp h).2, fun h =>
      mem_filter.mpr ⟨mem_Ioo.mpr (f.inside_shade l.hc b x y h),h⟩⟩
  obtain ⟨x,hx⟩ := l.shaded f (!b) y yl yr
  rw [flip_shade] at hx
  have tn : t.Nonempty := ⟨x,(mem x).mpr hx⟩
  let i := t.min' tn
  let j := t.max' tn
  have hi := (mem i).mp (min'_mem t tn)
  have hj := (mem j).mp (max'_mem t tn)
  have ij : i ≤ j := min'_le _ _ (max'_mem t tn)
  have m : shadeB s b (i-1) y = 0 := by
    by_contra e
    have : i ≤ i-1 := min'_le _ _ ((mem _).mpr e)
    omega
  have n : shadeB s b (j+1) y = 0 := by
    by_contra e
    have : j+1 ≤ j := le_max' _ _ ((mem _).mpr e)
    omega
  exact ⟨i,j,(f.inside_shade l.hc b i y hi).1,ij,(f.inside_shade l.hc b j y hj).2,
    by rw [m]; exact hi,by rw [n]; exact hj.symm,hi,m,n⟩
lemma Loop.slice (l : Loop w s o) (f : Frame s) (b : Bool) (y : ℤ)
    (yl : f.lo (!b) < y) (yr : y < f.hi (!b)) :
    let X := walk w (direction w s o)
    let H := offset w s o
    ∃ a c, f.lo b ≤ a ∧ a+1 < c ∧ c ≤ f.hi b ∧
      X b a + X (!b) y = H ∧ X b c + X (!b) y = H ∧
      X b (a+1) + X (!b) y = H+1 := by
  obtain ⟨i,j,il,ij,jr,e,g,hi,m,n⟩ := l.margins f b y yl yr
  have u := l.boundary b i y e
  have v := l.boundary b (j+1) y (by rw [add_sub_cancel_right]; exact g)
  simp only [m,n,hi,ite_true,ite_false,add_zero] at u v
  refine ⟨i-1,j+1,by omega,by omega,by omega,u.2,v.1,?_⟩
  rw [sub_add_cancel]; exact u.1

lemma Loop.peak (l : Loop w s o) (f : Frame s) (b : Bool) :
    let X := walk w (direction w s o)
    let H := offset w s o
    ∃ y, f.lo (!b) < y ∧ y < f.hi (!b) ∧
      (∀ j, f.lo (!b) < j → j < f.hi (!b) → X (!b) j ≤ X (!b) y) ∧
      X b (f.lo b) + X (!b) y = H ∧ X b (f.hi b) + X (!b) y = H ∧
      ∀ i, f.lo b < i → i < f.hi b → H < X b i + X (!b) y := by
  intro X H
  have ne : (Ioo (f.lo (!b)) (f.hi (!b))).Nonempty :=
    ⟨_,mem_Ioo.mpr ⟨by omega,f.width l.hc (!b)⟩⟩
  obtain ⟨y,hy,my⟩ := exists_max_image _ (X (!b)) ne
  obtain ⟨yl,yr⟩ := mem_Ioo.mp hy
  have bound (j : ℤ) (a : f.lo (!b) < j) (c : j < f.hi (!b)) :
      X (!b) j ≤ X (!b) y := my _ (mem_Ioo.mpr ⟨a,c⟩)
  have high (i : ℤ) (p : f.lo b < i) (q : i < f.hi b) : H < X b i + X (!b) y := by
    have k := l.slice f (!b) i
    rw [Bool.not_not] at k
    obtain ⟨a,c,r,t,u,_,_,g⟩ := k p q
    have m := bound (a+1) (by omega) (by omega)
    change X (!b) (a+1) + X b i = H+1 at g
    omega
  obtain ⟨a,c,r,t,u,v,z,_⟩ := l.slice f b y yl yr
  change X b a + X (!b) y = H at v
  change X b c + X (!b) y = H at z
  have ea : a = f.lo b := by
    by_contra h
    have := high a (by omega) (by omega)
    omega
  have ec : c = f.hi b := by
    by_contra h
    have := high c (by omega) (by omega)
    omega
  subst a c
  exact ⟨y,yl,yr,bound,v,z,high⟩
#print axioms Loop.peak
end Corner


end
-- Source module Excursion
section

namespace Corner
open Finset
variable {w : Pattern} {s : Finset Site} {o : Site}
def Exc (X : ℤ → ℤ) (a c h : ℤ) : Prop :=
  a+1 < c ∧ X c = X a ∧
  (∀ j, a < j → j < c → X a < X j ∧ X j ≤ X a + h) ∧
  ∃ j, a < j ∧ j < c ∧ X j = X a + h

lemma alt_parity (w : Pattern) (b : Bool) (i : ℤ) : altitude w b i % 2 = i % 2 := by
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have u := alt_step w b (↑n+1)
    rw [add_sub_cancel_right] at u
    have t := dx_cases w b (↑n+1)
    omega
  | pred n ih =>
    have u := alt_step w b (-↑n)
    have t := dx_cases w b (-↑n)
    omega
lemma level_even (w : Pattern) (o : Site) : level w o % 2 = 0 := by
  rw [level,foot_value]
  have u := alt_parity w true o.1
  have v := alt_parity w false o.2
  have a := dx_cases w false o.2
  unfold dx sign
  cases h : w (true,o.1) <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;>
    split_ifs <;> omega
lemma walk_parity {d : ℤ} (hd : d = 1 ∨ d = -1) (w : Pattern) (b : Bool) (i : ℤ) :
    walk w d b i % 2 = i % 2 := by
  have h := alt_parity w b i
  rcases hd with rfl|rfl <;> unfold walk <;> omega
def compatible (d : ℤ) (a : Bool → ℤ) (h : ℤ) : Prop :=
  (a true + a false + h) % 2 = if d = 1 then 0 else 1
def Pair (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) : Prop :=
  (d = 1 ∨ d = -1) ∧ compatible d a h ∧ 0 < h ∧
    ∀ b, Exc (walk w d b) (a b) (c b) h
def height (w : Pattern) (s : Finset Site) (o : Site) (f : Frame s) :=
  offset w s o - walk w (direction w s o) true (f.lo true) -
    walk w (direction w s o) false (f.lo false)
lemma dir_cases (w : Pattern) (s : Finset Site) (o : Site) :
    direction w s o = 1 ∨ direction w s o = -1 := by unfold direction; split <;> omega
theorem Loop.pair (l : Loop w s o) (f : Frame s) :
    Pair w (direction w s o) f.lo f.hi (height w s o f) := by
  let X := walk w (direction w s o)
  let h := height w s o f
  have hdef (b : Bool) : h = offset w s o - X b (f.lo b) - X (!b) (f.lo (!b)) := by
    cases b <;> simp only [h,height,X,Bool.not_true,Bool.not_false]; ring
  have both (b : Bool) : Exc (X b) (f.lo b) (f.hi b) h := by
    obtain ⟨y,_,_,_,r,t,high⟩ := l.peak f b
    have p := l.peak f (!b)
    simp only [Bool.not_not] at p
    obtain ⟨x,xl,xr,mx,eq,_,_⟩ := p
    have u := hdef b
    unfold X at *
    refine ⟨f.width l.hc b,by omega,?_,x,xl,xr,by omega⟩
    intro j jl jr
    have := high j jl jr
    have := mx j jl jr
    omega
  have hd := dir_cases w s o
  refine ⟨hd,?_,?_,both⟩
  · have u := walk_parity hd w true (f.lo true)
    have v := walk_parity hd w false (f.lo false)
    have k := level_even w o
    unfold compatible height
    by_cases g : tint w s o = 0 <;>
      simp only [offset,direction,g,ite_false,ite_true] at u v ⊢ <;> norm_num <;> omega
  · obtain ⟨_,_,m,j,a,b,c⟩ := both true
    have := m j a b
    change 0 < h
    omega
#print axioms Loop.pair
end Corner


end
-- Source module Strata
section

namespace Corner
variable {w : Pattern} {d h : ℤ} {a c : Bool → ℤ}
def stratum (w : Pattern) (d : ℤ) (z : Site) := if d = 1 then level w z else -level w z - 1
def threshold (w : Pattern) (d : ℤ) (a : Bool → ℤ) (h : ℤ) :=
  walk w d true (a true) + walk w d false (a false) + h
def low (w : Pattern) (d : ℤ) (b : Bool) (x : ℤ) :=
  min (walk w d b x) (walk w d b (x-1))
lemma threshold_flip (w : Pattern) (d : ℤ) (a : Bool → ℤ) (h : ℤ) (b : Bool) :
    threshold w d a h = walk w d b (a b) + walk w d (!b) (a (!b)) + h := by
  cases b <;> simp [threshold,add_comm]
lemma Pair.par (p : Pair w d a c h) :
    threshold w d a h % 2 = if d = 1 then 0 else 1 := by
  have x := walk_parity p.1 w true (a true)
  have y := walk_parity p.1 w false (a false)
  have u := p.2.1
  unfold threshold
  unfold compatible at u
  split_ifs at * <;> omega
lemma stratum_eq (hd : d = 1 ∨ d = -1) (w : Pattern) (b : Bool) (x y : ℤ) :
    stratum w d (view b (x,y)) =
      low w d b x + walk w d (!b) (foot (w (b,x)) y) := by
  have t : level w (view b (x,y)) =
      altitude w b x + altitude w (!b) (foot (w (b,x)) y) - max 0 (dx w b x) := by
    cases b
    · rw [level_h]; simp [view,add_comm]
    · rfl
  unfold stratum low walk
  rw [t]
  have u := alt_step w b x
  have e := dx_cases w b x
  rcases hd with rfl|rfl <;> norm_num <;> omega
lemma cross_parity (hd : d = 1 ∨ d = -1) (w : Pattern) (b : Bool) (x y : ℤ) :
    partner (w (b,x)) y = y+1 ↔
    (low w d b x + walk w d (!b) y) % 2 = (if d = 1 then 0 else 1) := by
  have t := alt_step w b x
  have u := alt_parity w b x
  have v := alt_parity w (!b) y
  unfold low walk partner
  unfold dx sign at t
  rcases hd with rfl|rfl <;> cases e : w (b,x) <;>
    simp only [e,ite_true,ite_false,Bool.false_eq_true] at t ⊢ <;> split_ifs <;> first | assumption | contradiction | omega
lemma Pair.bar (p : Pair w d a c h) (b : Bool) (x y : ℤ) :
    low w d b x + walk w d (!b) y = threshold w d a h ↔
    partner (w (b,x)) y = y+1 ∧ stratum w d (view b (x,y)) = threshold w d a h := by
  rw [stratum_eq p.1]
  constructor
  · intro e
    have r := (cross_parity p.1 w b x y).mpr (by rw [e,p.par])
    exact ⟨r,by rw [foot,r,min_eq_left (by omega : y ≤ y+1)]; exact e⟩
  · rintro ⟨r,t⟩
    rw [foot,r,min_eq_left (by omega : y ≤ y+1)] at t; exact t
lemma walk_step (hd : d = 1 ∨ d = -1) (w : Pattern) (b : Bool) (x : ℤ) :
    walk w d b x = walk w d b (x-1) + 1 ∨ walk w d b x = walk w d b (x-1) - 1 := by
  have t := alt_step w b x
  have u := dx_cases w b x
  unfold walk
  rcases hd with rfl|rfl <;> omega
lemma Pair.low_range (p : Pair w d a c h) (b : Bool) (x : ℤ) (u : a b < x) (v : x ≤ c b) :
    low w d b x < walk w d b (a b) + h ∧
    (low w d b x = walk w d b (a b) ↔ x = a b+1 ∨ x = c b) := by
  have g := p.2.2.1
  obtain ⟨t,r,m,_⟩ := p.2.2.2 b
  have e := walk_step p.1 w b x
  unfold low
  by_cases k : x = a b+1
  · subst x; rw [add_sub_cancel_right]; have := m _ (by omega) t; omega
  by_cases l : x = c b
  · subst x; have := m (c b-1) (by omega) (by omega); omega
  have := m x u (by omega)
  have := m (x-1) (by omega) (by omega)
  omega
#print axioms Pair.bar
end Corner


end
-- Source module Trapped
section

namespace Corner
variable {w : Pattern} {d h : ℤ} {a c : Bool → ℤ}
def InBox (a c : Bool → ℤ) (z : Site) := ∀ b, a b < (view b z).1 ∧ (view b z).1 ≤ c b
def OnContour (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) (z : Site) :=
  InBox a c z ∧ stratum w d z = threshold w d a h
lemma box_view (a c : Bool → ℤ) (b : Bool) (x y : ℤ) :
    InBox a c (view b (x,y)) ↔
    (a b < x ∧ x ≤ c b) ∧ (a (!b) < y ∧ y ≤ c (!b)) := by
  cases b <;> simp [InBox,view,Bool.forall_bool,and_comm]
lemma Pair.stay (p : Pair w d a c h) (b : Bool) (x y : ℤ)
    (u : OnContour w d a c h (view b (x,y))) :
    InBox a c (view b (x,partner (w (b,x)) y)) := by
  obtain ⟨r,e⟩ := u
  obtain ⟨⟨u,v⟩,yl,yr⟩ := (box_view _ _ _ _ _).mp r
  rw [box_view]
  refine ⟨⟨u,v⟩,?_⟩
  rw [stratum_eq p.1,threshold_flip _ _ _ _ b] at e
  have t := (p.low_range b x u v).1
  have l : foot (w (b,x)) y ≠ a (!b) := by intro g; rw [g] at e; omega
  have r : foot (w (b,x)) y ≠ c (!b) := by
    intro g; rw [g,(p.2.2.2 (!b)).2.1] at e; omega
  unfold foot at l r
  unfold partner at l r ⊢
  split_ifs at * <;> omega
lemma Pair.trapped (p : Pair w d a c h) {o : Site}
    (u : OnContour w d a c h o) {z : Site} (v : z ∈ component w o) :
    OnContour w d a c h z := by
  obtain ⟨n,t⟩ := v
  induction n generalizing z with
  | zero => change z=o at t; subst z; exact u
  | succ n ih =>
    rcases t with g|⟨r,k,e⟩
    · exact ih g
    have m := ih k
    refine ⟨?_,by unfold stratum; rw [←level_edge _ _ _ e]; exact m.2⟩
    rcases e with rfl|rfl
    · exact p.stay true r.1 r.2 m
    · exact p.stay false r.2 r.1 m
lemma Pair.finite (p : Pair w d a c h) {o : Site} (u : OnContour w d a c h o) :
    (component w o).Finite := by
  refine ((Set.finite_Ioc (a true) (c true)).prod (Set.finite_Ioc (a false) (c false))).subset ?_
  intro z hz
  have t := (p.trapped u hz).1
  exact ⟨t true,t false⟩
#print axioms Pair.trapped
end Corner


end
-- Source module PeakCut
section

namespace Corner
variable {w : Pattern} {d h : ℤ} {a c : Bool → ℤ} {s : Finset Site} {o : Site}
def Peak (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) (b : Bool) (y : ℤ) :=
  a b < y ∧ y < c b ∧ walk w d b y = walk w d b (a b) + h
lemma Pair.peak (p : Pair w d a c h) (b : Bool) : ∃ y, Peak w d a c h b y :=
  (p.2.2.2 b).2.2.2

lemma Pair.crossing (p : Pair w d a c h) (b : Bool) {x y : ℤ}
    (g : Peak w d a c h (!b) y) (u : a b < x) (v : x ≤ c b) :
    partner (w (b,x)) y = y+1 ∧ stratum w d (view b (x,y)) = threshold w d a h ↔
    x = a b + 1 ∨ x = c b := by
  rw [←p.bar,threshold_flip _ _ _ _ b,←(p.low_range b x u v).2,g.2.2]
  omega

lemma active {b : Bool} {x y : ℤ} (hc : closed w s)
    (e : shadeB s b x y ≠ shadeB s b (x-1) y) :
    view b (x,y) ∈ s ∧ partner (w (b,x)) y = y+1 := by
  by_contra m
  have t := cross_bound hc b x y
  rw [ite_eq_right m] at t
  exact e (sub_eq_zero.mp t)

lemma Pair.flanks (p : Pair w d a c h) (l : Loop w s o) (f : Frame s)
    (u : OnContour w d a c h o) (b : Bool) {y : ℤ}
    (g : Peak w d a c h (!b) y) (yl : f.lo (!b) < y) (yr : y < f.hi (!b)) :
    f.lo b = a b ∧ f.hi b = c b ∧ view b (a b+1,y) ∈ s ∧ view b (c b,y) ∈ s := by
  have v (z : Site) (hz : z ∈ s) := p.trapped u ((l.mem _).mp hz)
  obtain ⟨r,hr,er⟩ := f.left b
  obtain ⟨t,ht,et⟩ := f.right b
  have al := ((v _ hr).1 b).1
  have cr := ((v _ ht).1 b).2
  obtain ⟨i,j,il,ij,jr,e,k,_⟩ := l.margins f b y yl yr
  have ai := active l.hc e
  have aj := active (x:=j+1) l.hc (by rw [add_sub_cancel_right]; exact k : 
    shadeB s b (j+1) y ≠ shadeB s b (j+1-1) y)
  have ti := (p.crossing b (x:=i) g (by omega) (by omega)).mp ⟨ai.2,(v _ ai.1).2⟩
  have tj := (p.crossing b (x:=j+1) g (by omega) (by omega)).mp ⟨aj.2,(v _ aj.1).2⟩
  exact ⟨by omega,by omega,by rw [show a b+1=i by omega]; exact ai.1,
    by rw [show c b=j+1 by omega]; exact aj.1⟩
#print axioms Pair.flanks
end Corner


end
-- Source module Spanning
section

namespace Corner
open Finset
variable {w : Pattern} {d h : ℤ} {a c : Bool → ℤ} {s t : Finset Site} {o : Site}
def Spans (w : Pattern) (a c : Bool → ℤ) (s : Finset Site) : Prop :=
  (∃ o, Loop w s o) ∧ ∃ f : Frame s, f.lo = a ∧ f.hi = c
lemma Loop.subset_of_closed (l : Loop w s o) (m : closed w t) (u : o ∈ t) : s ⊆ t := by
  intro z hz
  obtain ⟨n,hn⟩ := (l.mem _).mp hz
  clear hz
  induction n generalizing z with
  | zero => change z=o at hn; rwa [hn]
  | succ n ih =>
    rcases hn with k|⟨x,hx,e⟩
    · exact ih k
    · exact m _ (ih hx) _ e
lemma Loop.equal {r : Site} (l : Loop w s o) (m : Loop w t r)
    {z : Site} (u : z ∈ s) (v : z ∈ t) : s = t := by
  have back {x y : Site} {a b : Finset Site} (p : Loop w a x) (q : Loop w b y)
      (k : z ∈ a) (g : z ∈ b) : x ∈ b := by
    obtain ⟨n,hn⟩ := (p.mem _).mp k
    clear u v k
    induction n generalizing z with
    | zero => change z=x at hn; rwa [←hn]
    | succ n ih =>
      rcases hn with j|⟨r,hr,e⟩
      · exact ih g j
      · exact ih (q.hc _ g _ (edge_symm w e)) hr
  exact Subset.antisymm (l.subset_of_closed m.hc (back l m u v))
    (m.subset_of_closed l.hc (back m l v u))

lemma Pair.exists_spanning (p : Pair w d a c h) : ∃ s, Spans w a c s := by
  obtain ⟨y,hy⟩ := p.peak false
  have e := (p.crossing true (x:=a true+1) hy (by omega)
    (p.2.2.2 true).1.le).mpr (.inl rfl)
  let z : Site := (a true+1,y)
  have k : OnContour w d a c h z := by
    refine ⟨(box_view _ _ true _ _).mpr ⟨⟨by omega,(p.2.2.2 true).1.le⟩,hy.1,hy.2.1.le⟩,e.2⟩
  have fin := p.finite k
  have l := loop_of_finite fin
  obtain ⟨f⟩ := l.frame
  have hz := (l.mem _).mpr (self _ _)
  have u := (f.inside z hz false).1
  have v := (f.inside _ (l.hc _ hz _ (across_edge w true z)) false).2
  change f.lo false < y at u
  change partner (w (true,a true+1)) y ≤ f.hi false at v
  rw [e.1] at v
  have m := p.flanks l f k true hy u v
  obtain ⟨x,hx⟩ := p.peak true
  have n := p.flanks l f k false hx (by rw [Bool.not_false,m.1]; exact hx.1)
    (by rw [Bool.not_false,m.2.1]; exact hx.2.1)
  exact ⟨_,⟨_,l⟩,f,funext (Bool.rec n.1 m.1),funext (Bool.rec n.2.1 m.2.1)⟩

lemma Pair.unique {d' h' : ℤ} (p : Pair w d a c h) (r : Pair w d' a c h') :
    d = d' ∧ h = h' := by
  obtain ⟨u,_,m,x,xl,xr,mx⟩ := p.2.2.2 true
  obtain ⟨_,_,n,y,yl,yr,ny⟩ := r.2.2.2 true
  have de : d = d' := by
    have e := (m x xl xr).1
    have g := (n x xl xr).1
    unfold walk at e g
    rcases p.1 with k|k <;> rcases r.1 with j|j <;> rw [k] at e <;> rw [j] at g <;> omega
  subst d'
  exact ⟨rfl,by have := (m y yl yr).2; have := (n x xl xr).2; omega⟩

lemma Pair.mark (p : Pair w d a c h) (t : Spans w a c s) {y : ℤ}
    (hy : Peak w d a c h false y) : (a true+1,y) ∈ s := by
  obtain ⟨⟨o,l⟩,f,rfl,rfl⟩ := t
  have ⟨e,g⟩ := p.unique (l.pair f)
  have k : OnContour w d f.lo f.hi h o := by
    refine ⟨f.inside _ ((l.mem _).mpr (self _ _)),?_⟩
    rw [e,g,threshold,height]
    have r : stratum w (direction w s o) o = offset w s o := by
      unfold stratum direction offset
      split_ifs <;> first | contradiction | omega
    rw [r]; ring
  exact (p.flanks l f k true hy hy.1 hy.2.1).2.2.1
theorem Pair.spanning (p : Pair w d a c h) : ∃! s, Spans w a c s := by
  obtain ⟨s,hs⟩ := p.exists_spanning
  refine ⟨s,hs,?_⟩
  intro t ht
  obtain ⟨y,hy⟩ := p.peak false
  obtain ⟨_,l⟩ := hs.1
  obtain ⟨_,m⟩ := ht.1
  exact m.equal l (p.mark ht hy) (p.mark hs hy)
#print axioms Pair.spanning
end Corner


end
-- Source module Diameter
section

namespace Corner
variable {w : Pattern} {s : Finset Site} {o : Site}
def diam (a c : Bool → ℤ) :=
  max (c true - a true - 1).toNat (c false - a false - 1).toNat
lemma Loop.long_iff (l : Loop w s o) (f : Frame s) (n : ℕ) :
    w ∈ long o n ↔ n < diam f.lo f.hi := by
  unfold diam
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    have u := f.inside x ((l.mem _).mpr hx)
    have v := f.inside y ((l.mem _).mpr hy)
    have a := u true
    have b := u false
    have c := v true
    have d := v false
    simp only [view,ite_true,Bool.false_eq_true,ite_false,Prod.fst_swap] at a b c d
    unfold boxDist at e; omega
  · intro e
    rw [lt_max_iff] at e
    rcases e with g|g
    · obtain ⟨x,hx,r⟩ := f.left true
      obtain ⟨y,hy,t⟩ := f.right true
      change x.1 = _ at r
      change y.1 = _ at t
      exact ⟨x,y,(l.mem _).mp hx,(l.mem _).mp hy,by unfold boxDist; omega⟩
    · obtain ⟨x,hx,r⟩ := f.left false
      obtain ⟨y,hy,t⟩ := f.right false
      change x.2 = _ at r
      change y.2 = _ at t
      exact ⟨x,y,(l.mem _).mp hx,(l.mem _).mp hy,by unfold boxDist; omega⟩
lemma Loop.odd (l : Loop w s o) (f : Frame s) : Odd (diam f.lo f.hi) := by
  have p := l.pair f
  have par (b : Bool) : (f.hi b - f.lo b - 1).toNat % 2 = 1 := by
    have u := walk_parity p.1 w b (f.hi b)
    have v := walk_parity p.1 w b (f.lo b)
    have t := (p.2.2.2 b).2.1
    have g := f.width l.hc b
    omega
  rw [Nat.odd_iff]
  unfold diam
  have := par true
  have := par false
  omega
lemma Loop.exact_iff (l : Loop w s o) (f : Frame s) (n : ℕ) :
    w ∈ exactDiam o n ↔ diam f.lo f.hi = n := by
  have e := Nat.odd_iff.mp (l.odd f)
  rw [exactDiam,Set.mem_sdiff,l.long_iff f,l.long_iff f]
  omega
theorem exact_odd {n : ℕ} (h : w ∈ exactDiam o n) : Odd n := by
  have l := loop_of_finite ((finite_iff w o).mpr ⟨n,h.2⟩)
  obtain ⟨f⟩ := l.frame
  rw [←(l.exact_iff f _).mp h]
  exact l.odd f
theorem loop_correspondence (w : Pattern) (a c : Bool → ℤ) :
    (∃ d h, Pair w d a c h) ↔ ∃! s, Spans w a c s := by
  constructor
  · rintro ⟨_,_,p⟩; exact p.spanning
  · rintro ⟨s,⟨⟨o,l⟩,f,rfl,rfl⟩,_⟩; exact ⟨_,_,l.pair f⟩
#print axioms exact_odd
#print axioms loop_correspondence
end Corner


end
-- Source module Nested
section

namespace Corner
variable {w : Pattern} {d e h m : ℤ} {a c r t : Bool → ℤ}
def baseRise (w : Pattern) (d : ℤ) (a r : Bool → ℤ) (b : Bool) :=
  walk w d b (r b) - walk w d b (a b)
def proper (a c r t : Bool → ℤ) := ∀ b, a b < r b ∧ t b < c b
def Child (w : Pattern) (d : ℤ) (a : Bool → ℤ) (h e : ℤ) (r : Bool → ℤ) (m : ℤ) :=
  let i := baseRise w d a r
  m < h ∧ ((e = d ∧ (∀ b, 1 ≤ i b) ∧ i true+i false = h-m) ∨
    (e = -d ∧ (∀ b, m < i b ∧ i b ≤ h) ∧ i true+i false = h+1+m))
def matchLevel (w : Pattern) (d : ℤ) (a : Bool → ℤ) (h e : ℤ) (r : Bool → ℤ) (m : ℤ) :=
  threshold w d a h =
    if e = d then threshold w e r m else -threshold w e r m - 1
lemma Pair.nested_up (p : Pair w d a c h) (q : Pair w d r t m)
    (u : a ≤ r) (v : t ≤ c) (b : Bool) :
    0 ≤ baseRise w d a r b ∧ baseRise w d a r b + m ≤ h ∧
    (baseRise w d a r b = 0 → r b = a b ∧ t b = c b ∧ m = h) ∧
    (0 < baseRise w d a r b → a b < r b ∧ t b < c b) := by
  obtain ⟨_,pc,bp,j,jl,jr,je⟩ := p.2.2.2 b
  obtain ⟨_,qt,bq,k,kl,kr,ke⟩ := q.2.2.2 b
  have l : a b ≤ r b := u b
  have z : t b ≤ c b := v b
  have g := bp k (by omega) (by omega)
  unfold baseRise
  by_cases e : a b = r b
  · have f : t b = c b := by
      by_contra n
      have := bp (t b) (by omega) (by omega)
      rw [e] at this; omega
    have i := bq j (by omega) (by omega)
    rw [e] at je g ⊢; omega
  · have i := bp (r b) (by omega) (by omega)
    have f : t b ≠ c b := by intro f; rw [f] at qt; omega
    omega
lemma Pair.nested_down (p : Pair w d a c h) (q : Pair w (-d) r t m)
    (u : a ≤ r) (v : t ≤ c) (b : Bool) :
    (a b < r b ∧ t b < c b) ∧ (m < baseRise w d a r b ∧ baseRise w d a r b ≤ h) := by
  obtain ⟨_,pc,bp,_⟩ := p.2.2.2 b
  obtain ⟨_,qt,_,k,kl,kr,ke⟩ := q.2.2.2 b
  have l : a b ≤ r b := u b
  have z : t b ≤ c b := v b
  have g := bp k (by omega) (by omega)
  have M := q.2.2.1
  have flip (x : ℤ) : walk w (-d) b x = -walk w d b x := neg_mul _ _
  simp only [flip] at qt ke
  have i : a b < r b := by
    by_contra n
    rw [show r b = a b by omega] at ke
    omega
  have j := bp (r b) i (by omega)
  have k' : t b ≠ c b := by intro f; rw [f] at qt; omega
  unfold baseRise
  omega
lemma Pair.classify (p : Pair w d a c h) (q : Pair w e r t m)
    (u : a ≤ r) (v : t ≤ c) (L : matchLevel w d a h e r m) :
    (r = a ∧ t = c) ∨ (proper a c r t ∧ Child w d a h e r m) := by
  unfold matchLevel threshold at L
  have E : e = d ∨ e = -d := by have := p.1; have := q.1; omega
  rcases E with f|f <;> subst e
  · rw [ite_eq_left rfl] at L
    have n := p.nested_up q u v
    have sum : baseRise w d a r true + baseRise w d a r false = h-m := by unfold baseRise; omega
    have eq (g : h = m) : r = a ∧ t = c := by
      have z (b : Bool) := (n b).2.2.1 (by have := n b; omega)
      exact ⟨funext fun b => (z b).1,funext fun b => (z b).2.1⟩
    by_cases g : h = m
    · exact .inl (eq g)
    have i (b : Bool) : 0 < baseRise w d a r b := by
      have k := n b
      by_contra! z
      exact g (k.2.2.1 (by omega)).2.2.symm
    exact .inr ⟨fun b => (n b).2.2.2 (i b),by have := i true; have := i false; omega,
      .inl ⟨rfl,fun b => i b,sum⟩⟩
  · have n := p.nested_down q u v
    have hd := p.1
    rw [ite_eq_right (by omega : -d ≠ d)] at L
    refine .inr ⟨fun b => (n b).1,by have := n true; omega,.inr ⟨rfl,fun b => (n b).2,?_⟩⟩
    unfold baseRise walk
    simp only [walk,neg_mul] at L
    omega
#print axioms Pair.classify
end Corner


end
-- Source module Subloops
section

namespace Corner
variable {w : Pattern} {d e h m : ℤ} {a c r t : Bool → ℤ} {s : Finset Site} {o : Site}
lemma child_match (hd : d = 1 ∨ d = -1) (k : Child w d a h e r m) :
    matchLevel w d a h e r m := by
  unfold matchLevel threshold
  rcases k.2 with ⟨g,_,u⟩|⟨g,_,u⟩ <;> subst e <;> unfold baseRise at u
  · rw [ite_eq_left rfl]; omega
  · rw [ite_eq_right (by omega : -d ≠ d)]
    simp only [walk,neg_mul] at u ⊢
    omega
lemma match_iff (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1)
    (b : stratum w e o = threshold w e r m) (a : Bool → ℤ) (h : ℤ) :
    matchLevel w d a h e r m ↔ stratum w d o = threshold w d a h := by
  unfold matchLevel
  rw [←b]
  unfold stratum
  rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> norm_num <;> omega
lemma Loop.threshold_eq (_l : Loop w s o) (f : Frame s) :
    stratum w (direction w s o) o = threshold w (direction w s o) f.lo (height w s o f) := by
  rw [threshold,height]
  have r : stratum w (direction w s o) o = offset w s o := by
    unfold stratum direction offset
    split_ifs <;> first | contradiction | omega
  rw [r]; ring
lemma Pair.contains (p : Pair w d a c h) (l : Loop w s o) (f : Frame s)
    (k : OnContour w d a c h o) : a ≤ f.lo ∧ f.hi ≤ c := by
  have v (z : Site) (hz : z ∈ s) := (p.trapped k ((l.mem _).mp hz)).1
  constructor
  · intro b
    obtain ⟨x,hx,g⟩ := f.left b
    have u := (v x hx b).1
    rw [g] at u
    exact Int.lt_add_one_iff.mp u
  · intro b
    obtain ⟨x,hx,g⟩ := f.right b
    rw [←g]; exact (v x hx b).2
def Inner (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) (s : Finset Site) :=
  ∃ e r t m, Pair w e r t m ∧ proper a c r t ∧ Child w d a h e r m ∧ Spans w r t s
lemma Pair.decompose (p : Pair w d a c h) (l : Loop w s o) (f : Frame s)
    (k : OnContour w d a c h o) : Spans w a c s ∨ Inner w d a c h s := by
  have q := l.pair f
  have ⟨u,v⟩ := p.contains l f k
  have g := (match_iff p.1 q.1 (l.threshold_eq f) a h).mpr k.2
  rcases p.classify q u v g with ⟨i,j⟩|⟨i,j⟩
  · exact .inl ⟨⟨o,l⟩,f,i,j⟩
  · exact .inr ⟨_,_,_,_,q,i,j,⟨o,l⟩,f,rfl,rfl⟩
lemma Pair.member (p : Pair w d a c h) (k : Spans w a c s) (z : Site) (hz : z ∈ s) :
    OnContour w d a c h z := by
  obtain ⟨⟨o,l⟩,f,rfl,rfl⟩ := k
  have ⟨i,j⟩ := p.unique (l.pair f)
  apply p.trapped (o:=o) _ ((l.mem _).mp hz)
  exact ⟨f.inside _ ((l.mem _).mpr (self _ _)),by rw [i,j]; exact l.threshold_eq f⟩
lemma Pair.submember (p : Pair w d a c h) (k : Inner w d a c h s) (z : Site) (hz : z ∈ s) :
    OnContour w d a c h z := by
  obtain ⟨e,r,t,m,q,u,v,g⟩ := k
  have n := q.member g z hz
  refine ⟨?_,(match_iff p.1 q.1 n.2 a h).mp (child_match p.1 v)⟩
  intro b
  exact ⟨lt_trans (u b).1 (n.1 b).1,(n.1 b).2.trans (u b).2.le⟩
#print axioms Pair.decompose
#print axioms Pair.submember
end Corner


end
-- Source module Lengths
section

open Finset
noncomputable section
namespace Corner
open scoped Classical
variable {w : Pattern} {d h : ℤ} {a c : Bool → ℤ} {s : Finset Site}
def rectangle (a c : Bool → ℤ) := Ioc (a true) (c true) ×ˢ Ioc (a false) (c false)
def contour (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) :=
  (rectangle a c).filter (fun z => stratum w d z = threshold w d a h)
def inners (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) :=
  (rectangle a c).powerset.filter (Inner w d a c h)
lemma rect_mem (a c : Bool → ℤ) (z : Site) : z ∈ rectangle a c ↔ InBox a c z := by
  simp [rectangle,InBox,view,Bool.forall_bool,and_comm]
lemma contour_mem (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) (z : Site) :
    z ∈ contour w d a c h ↔ OnContour w d a c h z := by
  simp [contour,rect_mem,OnContour]
lemma Pair.inner_iff (p : Pair w d a c h) (t : Finset Site) :
    t ∈ inners w d a c h ↔ Inner w d a c h t := by
  refine ⟨fun e => (mem_filter.mp e).2,fun k => mem_filter.mpr ⟨mem_powerset.mpr ?_,k⟩⟩
  exact fun z hz => (rect_mem _ _ _).mpr (p.submember k z hz).1

lemma no_overlap (u : Spans w a c s) (v : Inner w d a c h s) : False := by
  obtain ⟨_,f,rfl,rfl⟩ := u
  obtain ⟨_,_,_,_,_,r,_,_,g,rfl,rfl⟩ := v
  obtain ⟨z,hz,e⟩ := f.left true
  have t := (g.inside _ hz true).1
  have k := (r true).1
  omega
lemma Pair.cover (p : Pair w d a c h) (u : Spans w a c s) :
    contour w d a c h = (insert s (inners w d a c h)).biUnion id := by
  ext z
  rw [contour_mem,mem_biUnion]
  constructor
  · intro v
    have l := loop_of_finite (p.finite v)
    obtain ⟨f⟩ := l.frame
    refine ⟨_,?_,(l.mem _).mpr (self w z)⟩
    rcases p.decompose l f v with r|r
    · exact mem_insert.mpr (.inl (p.spanning.unique r u))
    · exact mem_insert.mpr (.inr ((p.inner_iff _).mpr r))
  · rintro ⟨t,ht,hz⟩
    rcases mem_insert.mp ht with rfl|r
    · exact p.member u _ hz
    · exact p.submember ((p.inner_iff t).mp r) _ hz
theorem Pair.lengths (p : Pair w d a c h) (u : Spans w a c s) :
    (contour w d a c h).card = s.card + ∑ t ∈ inners w d a c h, t.card := by
  let A := insert s (inners w d a c h)
  have L (t : Finset Site) (ht : t ∈ A) : ∃ o, Loop w t o := by
    rcases mem_insert.mp ht with rfl|r
    · exact u.1
    · obtain ⟨_,_,_,_,_,_,_,g⟩ := (p.inner_iff _).mp r
      exact g.1
  have dis : (↑A : Set (Finset Site)).PairwiseDisjoint id := by
    intro x hx y hy e
    obtain ⟨_,l⟩ := L x hx
    obtain ⟨_,m⟩ := L y hy
    exact disjoint_left.mpr fun _ a b => e (l.equal m a b)
  have ne : s ∉ inners w d a c h := fun v => no_overlap u ((p.inner_iff s).mp v)
  rw [p.cover u,card_biUnion dis,sum_insert ne]
  rfl
#print axioms Pair.lengths
end Corner

end
end
-- Source module Edges
section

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


end
-- Source module Counting
section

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


end
-- Source module Tail
section


open MeasureTheory Filter Set
open scoped Topology
namespace Corner
variable {p q : Bias}
lemma diam_anti (x : Site) : Antitone (long x) := by
  rintro m n h w ⟨y,z,u,v,e⟩
  exact ⟨y,z,u,v,h.trans_lt e⟩
lemma tail_zero (p q : Bias) : Tendsto (tailProb p q) atTop (𝓝 0) := by
  have z : law p q (⋂ n, long origin n) = 0 := by
    apply bad_null (MeasurableSet.iInter (long_meas origin))
    intro w hw fin
    obtain ⟨n,hn⟩ := (finite_iff w origin).mp fin
    exact hn (mem_iInter.mp hw n)
  have l := tendsto_measure_iInter_atTop (μ:=law p q)
    (fun i => (long_meas origin i).nullMeasurableSet) (diam_anti origin)
    ⟨0,measure_ne_top _ _⟩
  rw [z] at l
  simpa only [ENNReal.toReal_zero] using! (ENNReal.tendsto_toReal (by simp)).comp l
lemma diff_occ (p q : Bias) (n : ℕ) :
    occupied p q (n+1) = tailProb p q n - tailProb p q (n+1) := by
  unfold occupied exactDiam tailProb
  rw [Nat.add_sub_cancel,measureReal_sdiff (diam_anti _ (Nat.le_succ _)) (long_meas _ _)]
lemma occ_even (p q : Bias) {n : ℕ} (h : ¬Odd n) : occupied p q n = 0 := by
  have e : exactDiam origin n = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ u => h (exact_odd u)
  simp [occupied,e]
lemma paired_occ (p q : Bias) (n : ℕ) :
    ∃ k, n < k ∧ k ≤ n+2 ∧ Odd k ∧
      tailProb p q n - tailProb p q (n+2) = occupied p q k := by
  have a := diff_occ p q n
  have b := diff_occ p q (n+1)
  by_cases e : Odd (n+1)
  · have f : ¬Odd (n+2) := by rw [Nat.odd_iff] at *; omega
    have := occ_even p q f
    exact ⟨n+1,by omega,by omega,e,by linarith⟩
  · have f : Odd (n+2) := by simp only [Nat.odd_iff] at *; omega
    have := occ_even p q e
    exact ⟨n+2,by omega,by omega,f,by linarith⟩
lemma interval_mass (s : Scale (occupied p q) (delta-5/2) Odd) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(-gamma) ≤ tailProb p q n - tailProb p q (3*n) ∧
      tailProb p q n - tailProb p q (3*n) ≤ C*(n:ℝ)^(-gamma) := by
  have e : delta-5/2 = -gamma-1 := by unfold delta gamma; ring
  rw [e] at s
  obtain ⟨c,C,hc,hC,r⟩ := s
  obtain ⟨N,hN⟩ := eventually_atTop.1 r
  let t := -gamma-1
  have tn : t ≤ 0 := by unfold t gamma; linarith [alpha_bounds.1]
  refine ⟨c*3^t,C,by positivity,hC,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  have hn' : 0 < (n:ℝ) := by positivity
  let f (i : ℕ) := tailProb p q (n+2*i)
  have bound (i : ℕ) (hi : i ∈ Finset.range n) :
      c * (3*(n:ℝ))^t ≤ f i - f (i+1) ∧ f i - f (i+1) ≤ C * (n:ℝ)^t := by
    have := Finset.mem_range.mp hi
    obtain ⟨k,g,u,hk,d⟩ := paired_occ p q (n+2*i)
    unfold f
    rw [show n+2*(i+1) = n+2*i+2 by omega,d]
    have l := hN k (by omega) hk
    have a : (n:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show n ≤ k by omega)
    have b : (k:ℝ) ≤ 3*n := by exact_mod_cast (show k ≤ 3*n by omega)
    exact ⟨(mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (hn'.trans_le a) b tn) hc.le).trans l.1,
      l.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn' a tn) hC.le)⟩
  have l := Finset.sum_le_sum (s:=Finset.range n) fun i hi => (bound i hi).1
  have u := Finset.sum_le_sum (s:=Finset.range n) fun i hi => (bound i hi).2
  have sum : ∑ i ∈ Finset.range n, (f i - f (i+1)) = tailProb p q n - tailProb p q (3*n) := by
    rw [Finset.sum_range_sub']
    simp [f,show n+2*n=3*n by omega]
  have eq : (n:ℝ)^t = (n:ℝ)^(-gamma)/n := by rw [show t = -gamma-1 from rfl,
    Real.rpow_sub hn',Real.rpow_one]
  simp only [sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hn'.le,eq] at l u
  constructor
  · refine le_trans (le_of_eq ?_) l; field_simp
  · refine le_trans u (le_of_eq ?_); field_simp
#print axioms interval_mass
end Corner


end
-- Source module Reduction
section

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Corner
variable {p q : Bias}
lemma tail_of_occupied (s : Scale (occupied p q) (delta-5/2) Odd) :
    Scale (tailProb p q) (-gamma) (fun _ => True) := by
  obtain ⟨c,C,hc,hC,b⟩ := interval_mass s
  obtain ⟨N,hN⟩ := eventually_atTop.1 b
  have hg : 0 < gamma := half_pos alpha_bounds.1
  have r : (3:ℝ)^(-gamma) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let K := C / (1-3^(-gamma))
  have k : 0 < K := div_pos hC (by linarith)
  have eq : K - K*3^(-gamma) = C := by
    rw [←mul_one K, mul_assoc K,one_mul,←mul_sub]
    exact div_mul_cancel₀ C (ne_of_gt (sub_pos.mpr r))
  refine ⟨c,K,hc,k,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  intro _
  constructor
  · exact (hN n hn).1.trans (sub_le_self _ measureReal_nonneg)
  have step (m : ℕ) (hm : n ≤ m) :
      tailProb p q m - K*(m:ℝ)^(-gamma) ≤ tailProb p q (3*m) - K*((3*m:ℕ):ℝ)^(-gamma) := by
    have h := (hN m (hn.trans hm)).2
    rw [←eq] at h
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)]
    linarith
  have many (j : ℕ) : ∃ m : ℕ, n ≤ m ∧ j ≤ m ∧
      tailProb p q n - K*(n:ℝ)^(-gamma) ≤ tailProb p q m - K*(m:ℝ)^(-gamma) := by
    induction j with
    | zero => exact ⟨n,le_rfl,Nat.zero_le _,le_rfl⟩
    | succ j ih =>
      obtain ⟨m,hm,u,v⟩ := ih
      exact ⟨3*m,by omega,by omega,v.trans (step _ hm)⟩
  by_contra! a
  obtain ⟨j,hj⟩ := eventually_atTop.1 ((tail_zero p q).eventually
    (gt_mem_nhds (sub_pos.mpr a)))
  obtain ⟨m,_,u,v⟩ := many j
  exact (hj m u).not_ge (v.trans (sub_le_self _ (by positivity)))
theorem reduce_to_local (ho : Scale (occupied p q) (delta-5/2) Odd)
    (hi : Scale (intensity p q) (-5/2) Odd) : Result p q :=
  conclude (tail_of_occupied ho) ho hi
#print axioms reduce_to_local
end Corner

end
end
-- Source module Anchor
section

open MeasureTheory Set
noncomputable section
namespace Corner
def anchored (x y : Site) := {w : Pattern |
  (∀ z ∈ component w x, y ≤ z) ∧ (∃ z ∈ component w x, z.1 = y.1) ∧
    (∃ z ∈ component w x, z.2 = y.2)}
def traffic (n : ℕ) (x y : Site) := exactDiam x n ∩ anchored x y
def offsets (n : ℕ) := Finset.Icc (0:Site) ((n:ℤ), (n:ℤ))
lemma anchor_meas (x y : Site) : MeasurableSet (anchored x y) := by
  have e : anchored x y =
      (⋂ z, ({w | z ∈ component w x}ᶜ ∪ { _w : Pattern | y ≤ z})) ∩
      ((⋃ z, {w | z ∈ component w x} ∩ { _w : Pattern | z.1 = y.1}) ∩
       (⋃ z, {w | z ∈ component w x} ∩ { _w : Pattern | z.2 = y.2})) := by
    ext w
    simp only [anchored,mem_ofPred_eq,mem_inter_iff,mem_union,mem_iInter,mem_iUnion,
      mem_compl_iff,or_iff_not_imp_left,not_not]
  rw [e]
  exact (MeasurableSet.iInter fun z => (member_meas x z).compl.union
    (MeasurableSet.const _)).inter ((MeasurableSet.iUnion fun z =>
    (member_meas x z).inter (MeasurableSet.const _)).inter
    (MeasurableSet.iUnion fun z => (member_meas x z).inter (MeasurableSet.const _)))
lemma traffic_meas (n : ℕ) (x y : Site) : MeasurableSet (traffic n x y) :=
  (diam_meas x n).inter (anchor_meas x y)

lemma anchor_le {w : Pattern} {x y z : Site} (u : w ∈ anchored x y) (v : w ∈ anchored x z) :
    y ≤ z := by
  obtain ⟨_,⟨a,ha,h⟩,⟨b,hb,k⟩⟩ := v
  exact ⟨h ▸ (u.1 _ ha).1,k ▸ (u.1 _ hb).2⟩
lemma anchor_unique {w : Pattern} {x y z : Site} (u : w ∈ anchored x y) (v : w ∈ anchored x z) :
    y = z := le_antisymm (anchor_le u v) (anchor_le v u)
def lower {s : Finset Site} (f : Frame s) : Site := (f.lo true+1,f.lo false+1)
lemma Loop.anchor {w : Pattern} {s : Finset Site} {x : Site} (l : Loop w s x)
    (f : Frame s) : w ∈ anchored x (lower f) := by
  obtain ⟨a,ha,h⟩ := f.left true
  obtain ⟨b,hb,k⟩ := f.left false
  refine ⟨?_,⟨a,(l.mem _).mp ha,h⟩,⟨b,(l.mem _).mp hb,k⟩⟩
  intro z hz
  have m := f.inside _ ((l.mem _).mpr hz)
  exact ⟨(m true).1,(m false).1⟩
lemma traffic_offset {w : Pattern} {x y : Site} {n : ℕ} (u : w ∈ traffic n x y) :
    x-y ∈ offsets n := by
  have l := u.2.1 x (self w x)
  obtain ⟨a,ha,h⟩ := u.2.2.1
  obtain ⟨b,hb,k⟩ := u.2.2.2
  have m (z : Site) (hz : z ∈ component w x) : boxDist x z ≤ n :=
    le_of_not_gt fun g => u.1.2 ⟨x,z,self w x,hz,g⟩
  have i := m a ha
  have j := m b hb
  unfold boxDist at i j
  rw [offsets,Finset.mem_Icc]
  exact ⟨sub_nonneg.mpr l,⟨by change x.1-y.1 ≤ ↑n; omega,by change x.2-y.2 ≤ ↑n; omega⟩⟩
lemma exact_traffic (x : Site) (n : ℕ) :
    exactDiam x n = ⋃ r ∈ offsets n, traffic n x (x-r) := by
  ext w
  simp only [mem_iUnion]
  constructor
  · intro hw
    have l := loop_of_finite ((finite_iff w x).mpr ⟨n,hw.2⟩)
    obtain ⟨f⟩ := l.frame
    have t : w ∈ traffic n x (lower f) := ⟨hw,l.anchor f⟩
    exact ⟨_,traffic_offset t,by rw [sub_sub_cancel]; exact t⟩
  · rintro ⟨_,_,t⟩; exact t.1
#print axioms exact_traffic
end Corner

end
end
-- Source module Transport
section

noncomputable section
namespace Corner
open MeasureTheory Set
lemma comp_image (u : Site) (w : Pattern) (x : Site) :
    move u '' component (pull u w) x = component w (move u x) := by
  ext z
  obtain ⟨t,rfl⟩ := (move u).surjective z
  simp [comp_pull]
lemma size_pull (u : Site) (w : Pattern) (x : Site) :
    size (pull u w) x = size w (move u x) := by
  rw [size,size,←comp_image,ncard_image_of_injective _ (move u).injective]
lemma exact_pull (u x : Site) (n : ℕ) :
    pull u ⁻¹' exactDiam x n = exactDiam (move u x) n := by
  have e (k : ℕ) : pull u ⁻¹' long x k = long (move u x) k := by
    ext w
    constructor
    · rintro ⟨a,b,i,j,h⟩
      exact ⟨move u a,move u b,(comp_pull _ _ _ _).mp i,(comp_pull _ _ _ _).mp j,
        by rwa [move_dist]⟩
    · rintro ⟨a,b,i,j,h⟩
      obtain ⟨a,rfl⟩ := (move u).surjective a
      obtain ⟨b,rfl⟩ := (move u).surjective b
      exact ⟨a,b,(comp_pull _ _ _ _).mpr i,(comp_pull _ _ _ _).mpr j,
        by rwa [move_dist] at h⟩
  rw [exactDiam,preimage_sdiff,e,e]; rfl
def evenShift (u : Site) := u.1%2=0 ∧ u.2%2=0
lemma move_eq {u : Site} (hu : evenShift u) (z : Site) : move u z = z+u := by
  ext <;> simp [move,shift,hu.1,hu.2]
lemma anchor_pull {u : Site} (hu : evenShift u) (x y : Site) :
    pull u ⁻¹' anchored x y = anchored (x+u) (y+u) := by
  ext w
  simp only [mem_preimage,anchored,mem_ofPred_eq,←move_eq hu x,←comp_image u w x]
  simp only [forall_mem_image,exists_mem_image,move_eq hu,Prod.fst_add,Prod.snd_add,
    add_le_add_iff_right,add_left_inj]
def weighted (p q : Bias) (f : ℕ → ℝ) (x : Site) (D : Set Pattern) :=
  ∫ w in D, f (size w x) ∂law p q
lemma weighted_pull (p q : Bias) (f : ℕ → ℝ) (u x : Site) {D : Set Pattern}
    (h : MeasurableSet D) :
    weighted p q f x D = weighted p q f (move u x) (pull u ⁻¹' D) := by
  have a : Measurable (fun w => f (size w x)) := (measurable_of_countable f).comp (size_meas x)
  have e := setIntegral_map (μ:=law p q) h a.aestronglyMeasurable (pull_meas u).aemeasurable
  rw [law_pull] at e
  simp only [size_pull] at e
  exact e
def send (p q : Bias) (f : ℕ → ℝ) (n : ℕ) (x y : Site) :=
  weighted p q f x (traffic n x y)
lemma send_shift (p q : Bias) (f : ℕ → ℝ) (n : ℕ) {u : Site} (hu : evenShift u) (x y : Site) :
    send p q f n x y = send p q f n (x+u) (y+u) := by
  rw [send,send,weighted_pull p q f u x (traffic_meas n x y),traffic,preimage_inter,
    exact_pull,anchor_pull hu,move_eq hu]; rfl
#print axioms send_shift
end Corner

end
end
-- Source module Average
section

open MeasureTheory Set Finset
noncomputable section
namespace Corner
variable {f : ℕ → ℝ}
lemma outgoing (p q : Bias) (n : ℕ) (x : Site) (hf : ∀ k, |f k| ≤ 1) :
    ∑ r ∈ offsets n, send p q f n x (x-r) = weighted p q f origin (exactDiam origin n) := by
  rw [weighted_pull p q f x _ (diam_meas _ _),exact_pull,move_zero,weighted,exact_traffic]
  symm
  apply integral_biUnion_finset
  · exact fun _ _ => traffic_meas _ _ _
  · intro i _ j _ e
    apply Set.disjoint_left.mpr
    intro w a b
    exact e (by simpa using congrArg (fun t => x - t) (anchor_unique a.2 b.2))
  · intro i _
    have m : Measurable (fun w => f (size w x)) :=
      (measurable_of_countable f).comp (size_meas x)
    apply Integrable.integrableOn
    exact (integrable_const (μ:=law p q) (1:ℝ)).mono' m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hf _)
def residue (x : Site) : Site := (x.1%2,x.2%2)
lemma residue_mem (x : Site) : residue x ∈ offsets 1 := by
  rw [offsets,Finset.mem_Icc]
  change (0 ≤ x.1%2 ∧ 0 ≤ x.2%2) ∧ x.1%2 ≤ (↑(1:ℕ):ℤ) ∧ x.2%2 ≤ (↑(1:ℕ):ℤ)
  omega
lemma residue_cancel {x : Site} (hx : x ∈ offsets 1) (r : Site) :
    residue (residue (x-r)+r) = x := by
  rw [offsets,Finset.mem_Icc] at hx
  change (0 ≤ x.1 ∧ 0 ≤ x.2) ∧ x.1 ≤ (↑(1:ℕ):ℤ) ∧ x.2 ≤ (↑(1:ℕ):ℤ) at hx
  ext <;> simp only [residue,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> omega
lemma phase_sum (p q : Bias) (n : ℕ) (r : Site) :
    ∑ x ∈ offsets 1, send p q f n x (x-r) =
    ∑ y ∈ offsets 1, send p q f n (y+r) y := by
  apply sum_bij' (fun x _ => residue (x-r)) (fun y _ => residue (y+r))
  · exact fun _ _ => residue_mem _
  · exact fun _ _ => residue_mem _
  · exact fun _ hx => residue_cancel hx r
  · intro y hy; simpa [sub_eq_add_neg] using residue_cancel hy (-r)
  · intro x _
    let u := residue (x-r) - (x-r)
    have h : evenShift u := by
      simp only [evenShift,u,residue,Prod.fst_sub,Prod.snd_sub]
      omega
    rw [send_shift p q f n h x (x-r),show x+u = residue (x-r)+r by unfold u; abel,
      show x-r+u = residue (x-r) by unfold u; abel]
def incoming (p q : Bias) (n : ℕ) (f : ℕ → ℝ) :=
  ∑ y ∈ offsets 1, ∑ r ∈ offsets n, send p q f n (y+r) y
theorem average (p q : Bias) (n : ℕ) (hf : ∀ k, |f k| ≤ 1) :
    incoming p q n f = 4 * weighted p q f origin (exactDiam origin n) := by
  unfold incoming
  rw [sum_comm]
  simp_rw [←phase_sum]
  rw [sum_comm]
  simp_rw [outgoing p q n _ hf]
  rw [sum_const,nsmul_eq_mul,show (offsets 1).card = 4 by decide]
  norm_num
theorem count_intensity (p q : Bias) (n : ℕ) :
    incoming p q n (fun k => (k:ℝ)⁻¹) = 4 * intensity p q n := by
  apply average
  intro k
  by_cases e : k=0
  · simp [e]
  rw [abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)⁻¹)]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k by omega))
theorem count_occupied (p q : Bias) (n : ℕ) :
    incoming p q n (fun _ => 1) = 4 * occupied p q n := by
  rw [average p q n (by simp),weighted,setIntegral_one_eq_measureReal]; rfl
#print axioms count_intensity
#print axioms count_occupied
end Corner

end
end
-- Source module HeightLaw
section



open MeasureTheory Set Filter
open scoped Topology Function
noncomputable section
namespace Corner
variable {w : Pattern} {s : Finset Site} {x : Site}
lemma frame_unique (f g : Frame s) : f.lo = g.lo ∧ f.hi = g.hi := by
  have lt (f g : Frame s) (b : Bool) : f.lo b ≤ g.lo b ∧ g.hi b ≤ f.hi b := by
    obtain ⟨z,hz,k⟩ := g.left b
    obtain ⟨r,hr,m⟩ := g.right b
    have l := (f.inside z hz b).1
    have u := (f.inside r hr b).2
    omega
  exact ⟨funext fun b => le_antisymm (lt f g b).1 (lt g f b).1,
    funext fun b => le_antisymm (lt g f b).2 (lt f g b).2⟩
lemma altitude_meas (b : Bool) (j : ℤ) : Measurable (fun w => altitude w b j) := by
  have t (r : Ray) (n : ℕ) : Measurable (fun w => trail w r n) := by
    apply Finset.measurable_fun_sum
    intro i _
    exact (measurable_of_countable (fun a => if i%2=0 then sign a else -sign a)).comp
      (measurable_pi_apply (line r i))
  unfold altitude; split <;> exact t _ _
lemma level_meas (x : Site) : Measurable (fun w => level w x) := by
  rw [show (fun w => level w x) = (fun w =>
    altitude w true x.1 + (altitude w false x.2 -
    (if x.2%2 = (if w (true,x.1) then 0 else 1) then 0 else dx w false x.2)) -
    max 0 (dx w true x.1)) by funext w; rw [level,foot_value]]
  have dxm (b : Bool) (j : ℤ) : Measurable (fun w => dx w b j) :=
    (measurable_of_countable (fun a => if j%2=1 then sign a else -sign a)).comp
      (measurable_pi_apply (b,j))
  have u := altitude_meas true x.1
  have v := altitude_meas false x.2
  have p := dxm true x.1
  have q := dxm false x.2
  have m : MeasurableSet {w : Pattern | x.2%2 = if w (true,x.1) then 0 else 1} :=
    measurableSet_eq_fun measurable_const ((measurable_of_countable (fun b : Bool => if b then (0:ℤ) else 1)).comp (measurable_pi_apply (true,x.1)))
  exact (u.add (v.sub (Measurable.ite m measurable_const q))).sub (measurable_const.max p)

def atHeight (x : Site) (k : ℕ) := {w : Pattern | ∃ s : Finset Site,
  component w x = ↑s ∧ ∃ f : Frame s, height w s x f = (k:ℤ)}
lemma Loop.atHeight_iff (l : Loop w s x) (f : Frame s) (k : ℕ) :
    w ∈ atHeight x k ↔ height w s x f = (k:ℤ) := by
  have u : component w x = ↑s := Set.ext fun z => (l.mem z).symm
  constructor
  · rintro ⟨t,e,g,j⟩
    have := Finset.coe_injective (u.symm.trans e)
    subst t
    unfold height at j ⊢
    rwa [(frame_unique f g).1]
  · exact fun e => ⟨s,u,f,e⟩
lemma height_meas (x : Site) (k : ℕ) : MeasurableSet (atHeight x k) := by
  classical
  let A (s : Finset Site) : Set Pattern := {w | ∃ f : Frame s, height w s x f = (k:ℤ)}
  have e : atHeight x k = ⋃ s : Finset Site, {w | component w x = ↑s} ∩ A s := by
    ext; simp [atHeight,A]
  rw [e]
  refine MeasurableSet.iUnion fun s => (comp_exact _ _).inter ?_
  by_cases h : Nonempty (Frame s)
  · obtain ⟨f⟩ := h
    have t : A s = {w | height w s x f = (k:ℤ)} := by
      ext w
      constructor
      · rintro ⟨g,j⟩
        simp only [mem_ofPred_eq,height,(frame_unique f g).1]; exact j
      · exact fun j => ⟨f,j⟩
    rw [t]
    have a : Measurable (fun w : Pattern => tint w s x) := by
      let F (b : Bool) := shade s (side (if x.1%2=1 then sign b else -sign b) x.1) (foot b x.2)
      exact (measurable_of_countable F).comp (measurable_pi_apply (true,x.1))
    have m := measurableSet_eq_fun a (measurable_const (a:=(0:Bit)))
    have dir : Measurable (fun w => direction w s x) :=
      Measurable.ite m measurable_const measurable_const
    have off : Measurable (fun w => offset w s x) :=
      Measurable.ite m ((level_meas x).neg.sub measurable_const) (level_meas x)
    exact measurableSet_eq_fun ((off.sub (dir.mul (altitude_meas true (f.lo true)))).sub
      (dir.mul (altitude_meas false (f.lo false)))) measurable_const
  · have t : A s = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨f,_⟩ => h ⟨f⟩
    rw [t]; exact MeasurableSet.empty
#print axioms height_meas
end Corner

end
end
-- Source module Population
section

open MeasureTheory Set Filter
open scoped Function ENNReal
noncomputable section
namespace Corner
variable {w : Pattern} {x : Site} {p q : Bias}
lemma height_partition {k : ℕ} (u : w ∈ atHeight x k) :
    (component w x).Finite ∧ 0 < k ∧ ∀ j, w ∈ atHeight x j → j = k := by
  have fin : (component w x).Finite := by
    obtain ⟨s,e,_⟩ := u
    rw [e]; exact s.finite_toSet
  have l := loop_of_finite fin
  obtain ⟨f⟩ := l.frame
  have t := (l.atHeight_iff f k).mp u
  have g := (l.pair f).2.2.1
  refine ⟨fin,by omega,?_⟩
  intro j hj
  have := (l.atHeight_iff f j).mp hj
  omega
lemma atHeight_cover (x : Site) : (⋃ k, atHeight x k) = {w | (component w x).Finite} := by
  ext w
  rw [mem_iUnion]
  constructor
  · rintro ⟨k,h⟩; exact (height_partition h).1
  · intro h
    have l := loop_of_finite (show (component w x).Finite from h)
    obtain ⟨f⟩ := l.frame
    have g := (l.pair f).2.2.1
    exact ⟨_,(l.atHeight_iff f (height w _ x f).toNat).mpr (by omega)⟩
def pop (p q : Bias) (k : ℕ) := 4 * (law p q).real (atHeight origin k)
lemma pop_nonneg (p q : Bias) (k : ℕ) : 0 ≤ pop p q k :=
  mul_nonneg (by norm_num) measureReal_nonneg
theorem pop_total (p q : Bias) : HasSum (pop p q) 4 := by
  have dis : Pairwise (Disjoint on atHeight origin) := by
    intro k j e
    exact Set.disjoint_left.mpr fun _ a b => e ((height_partition b).2.2 k a)
  have z : law p q (⋃ k, atHeight origin k) = 1 := by
    rw [atHeight_cover]
    exact le_antisymm prob_le_one (by
      rw [←finite_loops p q]; exact measure_mono fun w hw => hw origin)
  rw [measure_iUnion dis (height_meas origin)] at z
  have eq := ENNReal.hasSum_toReal (ne_of_eq_of_ne z ENNReal.one_ne_top)
  rw [←ENNReal.tsum_toReal_eq (fun i => measure_ne_top _ _),z,ENNReal.toReal_one] at eq
  simpa only [mul_one] using! eq.mul_left (4:ℝ)
lemma pop_bound (p q : Bias) (n : ℕ) : ∑ i ∈ Finset.range n, pop p q i ≤ 4 :=
  ((pop_total p q).summable.sum_le_tsum (Finset.range n) (fun i _ => pop_nonneg p q i)).trans_eq (pop_total p q).tsum_eq
theorem height_scale_of_estimate
    (est : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |defect (pop p q) n| ≤
      C*(massSum (pop p q) n + budget (pop p q) n/n))
    (geom : ¬surfaceOrder (pop p q)) :
    Scale (pop p q) (-(1+alpha)) (fun _ => True) :=
  height_exponent ⟨pop_nonneg p q,pop_bound p q,est⟩ geom
#print axioms pop_total
#print axioms height_scale_of_estimate
end Corner

end
end
-- Source module Conductance
section


noncomputable section
namespace Corner
def upProb (p : ℝ) (i : ℤ) := if i%2=0 then p else 1-p
def resistance (p : ℝ) (i : ℤ) : ℝ := i + (if i%2=0 then 0 else 1-2*p)
def flux (p : ℝ) := 2*p*(1-p)
def barrierMass (p : ℝ) (H i : ℤ) := resistance p i * (resistance p H - resistance p i)
lemma resistance_diff (p : ℝ) (i : ℤ) :
    resistance p (i+1) - resistance p i = 2*(1-upProb p i) ∧
    resistance p i - resistance p (i-1) = 2*upProb p i := by
  unfold resistance upProb; push_cast
  split_ifs <;> first | omega | constructor <;> ring
lemma resistance_inc {p : ℝ} (hp : 0 < p ∧ p < 1) : StrictMono (resistance p) := by
  apply strictMono_int_of_lt_succ
  intro i
  have e := (resistance_diff p i).1
  unfold upProb at e
  split at e <;> linarith
@[simp] lemma resistance_zero (p : ℝ) : resistance p 0 = 0 := by simp [resistance]
lemma resistance_pos {p : ℝ} (hp : 0 < p ∧ p < 1) {h : ℤ} (hh : 0 < h) :
    0 < resistance p h := by simpa using resistance_inc hp hh
lemma harmonic (p : ℝ) (i : ℤ) : upProb p i * resistance p (i+1) +
    (1-upProb p i) * resistance p (i-1) = resistance p i := by
  obtain ⟨a,b⟩ := resistance_diff p i
  linear_combination (upProb p i)*a + (upProb p i-1)*b
lemma flux_pos {p : ℝ} (hp : 0 < p ∧ p < 1) : 0 < flux p :=
  mul_pos (by linarith) (by linarith)
lemma barrier_shift (p : ℝ) (H i : ℤ) :
    upProb p i * barrierMass p H (i+1) + (1-upProb p i) * barrierMass p H (i-1) =
      barrierMass p H i - 2 * flux p := by
  obtain ⟨a,b⟩ := resistance_diff p i
  unfold barrierMass
  rw [show resistance p (i+1) = resistance p i + 2*(1-upProb p i) by linarith,
      show resistance p (i-1) = resistance p i - 2*upProb p i by linarith]
  unfold upProb flux
  split <;> ring
def success (p : ℝ) (H : ℤ) : ℕ → ℤ → ℝ
  | 0,i => if H ≤ i then 1 else 0
  | t+1,i => if H ≤ i then 1 else if i ≤ 0 then 0 else
      upProb p i * success p H t (i+1) + (1-upProb p i) * success p H t (i-1)
lemma success_bound {p : ℝ} (hp : 0 < p ∧ p < 1) (H i : ℤ) (t : ℕ) :
    0 ≤ success p H t i ∧ success p H t i ≤ 1 := by
  induction t generalizing i with
  | zero => rw [success]; split <;> norm_num
  | succ t ih =>
    have a : 0 ≤ upProb p i := by unfold upProb; split <;> linarith
    have b : 0 ≤ 1-upProb p i := by unfold upProb; split <;> linarith
    rw [success]
    split_ifs
    · norm_num
    · norm_num
    exact ⟨add_nonneg (mul_nonneg a (ih _).1) (mul_nonneg b (ih _).1),
      by linarith [mul_le_of_le_one_right a (ih (i+1)).2,mul_le_of_le_one_right b (ih (i-1)).2]⟩
#print axioms barrier_shift
end Corner

end
end
-- Source module Passage
section

open Filter
open scoped Topology
noncomputable section
namespace Corner
set_option maxHeartbeats 1500000
variable {p : ℝ} {H i : ℤ}
def miss (p : ℝ) (H : ℤ) (t : ℕ) (i : ℤ) :=
  resistance p i - resistance p H * success p H t i
lemma success_error (hp : 0 < p ∧ p < 1) (hh : 0 < H) (hi : 0 ≤ i) (u : i ≤ H) (t : ℕ) :
    0 ≤ miss p H t i ∧
    (t:ℝ) * (2*flux p) * miss p H t i ≤ resistance p H * barrierMass p H i := by
  have pos := resistance_pos hp hh
  have lower : 0 ≤ resistance p i := by simpa using (resistance_inc hp).monotone hi
  have upper := (resistance_inc hp).monotone u
  have B : 0 ≤ barrierMass p H i := mul_nonneg lower (sub_nonneg.mpr upper)
  induction t generalizing i with
  | zero =>
    simp only [miss,success,Nat.cast_zero,zero_mul]
    refine ⟨?_,mul_nonneg pos.le B⟩
    split <;> first | simp [show i = H by omega] | simpa using lower
  | succ t ih =>
    by_cases e : H ≤ i
    · rw [show i=H by omega]; simp [miss,success,barrierMass]
    by_cases z : i ≤ 0
    · rw [show i=0 by omega]; simp [miss,success,barrierMass,hh.not_ge]
    have useIH (j : ℤ) (a : 0 ≤ j) (b : j ≤ H) :
        0 ≤ miss p H t j ∧
        (t:ℝ) * (2*flux p) * miss p H t j ≤ resistance p H * barrierMass p H j := by
      have l : 0 ≤ resistance p j := by simpa using (resistance_inc hp).monotone a
      have k := (resistance_inc hp).monotone b
      apply ih a b <;> first | exact l | exact k | exact mul_nonneg l (sub_nonneg.mpr k)
    obtain ⟨r,r'⟩ := useIH (i+1) (by omega) (by omega)
    obtain ⟨s,s'⟩ := useIH (i-1) (by omega) (by omega)
    have a : 0 ≤ upProb p i := by unfold upProb; split <;> linarith
    have b : 0 ≤ 1-upProb p i := by unfold upProb; split <;> linarith
    have m : miss p H (t+1) i = upProb p i * miss p H t (i+1) +
        (1-upProb p i)*miss p H t (i-1) := by
      unfold miss
      rw [success,ite_eq_right e,ite_eq_right z]
      linear_combination -harmonic p i
    have k : miss p H (t+1) i ≤ resistance p H :=
      le_trans (sub_le_self _ (mul_nonneg pos.le (success_bound hp _ _ _).1)) upper
    refine ⟨by rw [m]; exact add_nonneg (mul_nonneg a r) (mul_nonneg b s),?_⟩
    rw [Nat.cast_succ,add_mul,add_mul]
    have g := mul_le_mul_of_nonneg_left k (show 0 ≤ 2 * flux p from
      mul_nonneg (by norm_num) (flux_pos hp).le)
    rw [one_mul]
    apply le_trans (add_le_add le_rfl g)
    rw [m]
    linear_combination (mul_le_mul_of_nonneg_left r' a) + (mul_le_mul_of_nonneg_left s' b) +
      resistance p H * barrier_shift p H i
lemma success_limit (hp : 0 < p ∧ p < 1) (hh : 0 < H) (hi : 0 ≤ i) (u : i ≤ H) :
    Tendsto (fun t => success p H t i) atTop (𝓝 (resistance p i / resistance p H)) := by
  have pos := resistance_pos hp hh
  have fp := flux_pos hp
  have L : Tendsto (fun t : ℕ => miss p H t i) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t => (success_error hp hh hi u t).1)
      ?_ (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const
        (show 0 < 2*flux p by positivity)) (a:=resistance p H * barrierMass p H i))
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (success_error hp hh hi u t).2)
  have r := ((tendsto_const_nhds (x:=resistance p i)).sub L).div_const (resistance p H)
  simpa [miss,mul_div_cancel_left₀ _ pos.ne'] using r
#print axioms success_limit
end Corner

end
end
-- Source module WalkLaw
section

open Set MeasureTheory
noncomputable section
namespace Corner
variable {p q : Bias} {s : Pins} {d i H a : ℤ} {b : Bool}
def marginal (p q : Bias) (b : Bool) := if b then p.val else q.val
def effective (p q : Bias) (b : Bool) (d a : ℤ) :=
  if (a%2=0 ↔ d=1) then marginal p q b else 1 - marginal p q b
lemma effective_ok (p q : Bias) (b : Bool) (d a : ℤ) :
    0 < effective p q b d a ∧ effective p q b d a < 1 := by
  have u : 0 < marginal p q b ∧ marginal p q b < 1 := by
    unfold marginal; split; exact p.property; exact q.property
  unfold effective; split <;> constructor <;> linarith
def gain (d a : ℤ) (v : Bool) := d * (if (a+1)%2=1 then sign v else -sign v)
lemma gain_cases (hd : d=1 ∨ d= -1) (a : ℤ) (v : Bool) :
    gain d a v = 1 ∨ gain d a v = -1 := by
  unfold gain sign; rcases hd with rfl|rfl <;> split_ifs <;> omega
lemma gain_step (w : Pattern) (b : Bool) (d a : ℤ) :
    walk w d b (a+1) = walk w d b a + gain d a (w (b,a+1)) := by
  have t := alt_step w b (a+1)
  rw [add_sub_cancel_right] at t
  unfold walk
  rw [show altitude w b (a+1) = altitude w b a + dx w b (a+1) by omega,mul_add]; rfl
lemma gain_update (hd : d=1 ∨ d= -1) (p q : Bias) (b : Bool) (a i : ℤ)
    (f : ℤ → ℝ) :
    marginal p q b * f (i+gain d a true) + (1-marginal p q b) * f (i+gain d a false) =
    upProb (effective p q b d (a-i)) i * f (i+1) +
    (1-upProb (effective p q b d (a-i)) i) * f (i-1) := by
  have e : (a+1)%2=1 ↔ a%2=0 := by omega
  rcases hd with rfl|rfl <;> by_cases u : a%2=0 <;> by_cases v : i%2=0
  all_goals
    have k : (a-i)%2=0 ↔ (a%2=0 ↔ i%2=0) := by omega
    simp only [effective,upProb,gain,sign,e,k,u,v]; norm_num [sub_eq_add_neg] <;> ring
def ahead (s : Pins) (b : Bool) (a : ℤ) := ∀ j, a < j → (b,j) ∉ s.seen
def advance (b : Bool) (d H : ℤ) : ℕ → ℤ → ℤ → Set Pattern
  | 0,_,i => { _w : Pattern | H ≤ i }
  | t+1,a,i => if H ≤ i then univ else if i ≤ 0 then ∅ else
    {w | w ∈ advance b d H t (a+1) (i+gain d a (w (b,a+1)))}
lemma advance_meas (b : Bool) (d H : ℤ) (t : ℕ) (a i : ℤ) :
    MeasurableSet (advance b d H t a i) := by
  induction t generalizing a i with
  | zero => rw [advance]; exact MeasurableSet.const _
  | succ t ih =>
    rw [advance]
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
    have e : {w : Pattern | w ∈ advance b d H t (a+1) (i+gain d a (w (b,a+1)))} =
        ⋃ v : Bool, {w : Pattern | w (b,a+1) = v} ∩ advance b d H t (a+1) (i+gain d a v) := by
      ext; simp
    rw [e]
    exact MeasurableSet.iUnion fun v =>
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter (ih _ _)
#print axioms gain_update
end Corner

end
end
-- Source module Trial
section

open Set MeasureTheory
noncomputable section
namespace Corner
variable {p q : Bias} {s : Pins} {d i H a : ℤ} {b : Bool}
def choice (b : Bool) (a : ℤ) (D : Bool → Set Pattern) :=
  {w : Pattern | w ∈ D (w (b,a+1))}
lemma branch_mass (p q : Bias) (hs : ahead s b a) (D : Bool → Set Pattern)
    (hm : ∀ v, MeasurableSet (D v)) (F : Bool → ℝ)
    (v : ∀ u, (law p q).real (D u ∩ (s.add (b,a+1) u).area) =
      F u * (law p q).real (s.add (b,a+1) u).area) :
    (law p q).real (choice b a D ∩ s.area) =
      (marginal p q b * F true + (1-marginal p q b)*F false) * (law p q).real s.area := by
  have h := hs (a+1) (by omega)
  let E (u : Bool) := D u ∩ (s.add (b,a+1) u).area
  have e : choice b a D ∩ s.area = E true ∪ E false := by
    ext w
    simp only [choice,E,mem_inter_iff,mem_union,mem_ofPred_eq,Pins.split h]
    cases w (b,a+1) <;> simp
  have k : Disjoint (E true) (E false) := by
    apply Set.disjoint_left.mpr
    intro w g m
    have j := ((Pins.split h true w).mp g.2).2
    have l := ((Pins.split h false w).mp m.2).2
    rw [j] at l
    contradiction
  rw [e,measureReal_union k ((hm false).inter (Pins.meas _)),v true,v false,
      Pins.mass_add p q h,Pins.mass_add p q h]
  simp only [ite_true,Bool.false_eq_true,ite_false,biasAt,marginal]; split <;> ring
lemma still_ahead (hs : ahead s b a) (v : Bool) : ahead (s.add (b,a+1) v) b (a+1) := by
  intro j hj t
  rcases Finset.mem_insert.mp t with e|e
  · have := congrArg Prod.snd e; simp only at this; omega
  · exact hs j (by omega) e
lemma advance_mass (p q : Bias) (hd : d = 1 ∨ d = -1) (H : ℤ)
    (t : ℕ) (hs : ahead s b a) (i : ℤ) :
    (law p q).real (advance b d H t a i ∩ s.area) =
      success (effective p q b d (a-i)) H t i * (law p q).real s.area := by
  induction t generalizing s a i with
  | zero =>
    rw [advance,success]
    by_cases e : H ≤ i <;> simp [e]
  | succ t ih =>
    rw [advance,success]
    split_ifs
    · simp
    · simp
    rw [←gain_update hd]
    apply branch_mass p q hs (fun v => advance b d H t (a+1) (i+gain d a v))
      (fun _ => advance_meas ..) (fun v => success (effective p q b d (a-i)) H t (i+gain d a v))
    intro v
    have eq : effective p q b d (a+1-(i+gain d a v)) = effective p q b d (a-i) := by
      have := gain_cases hd a v
      unfold effective
      rw [show (a+1-(i+gain d a v))%2 = (a-i)%2 by omega]
    rw [ih (still_ahead hs v),eq]
#print axioms advance_mass
end Corner

end
end
-- Source module Summit
section

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Corner
variable {p q : Bias} {s : Pins} {d i H a : ℤ} {b : Bool}
def crest (b : Bool) (d H a : ℤ) (t : ℕ) :=
  choice b a (fun v => advance b d H t (a+1) (gain d a v))
lemma crest_mass (p q : Bias) (hd : d = 1 ∨ d = -1) (hh : 0 < H)
    (t : ℕ) (hs : ahead s b a) :
    (law p q).real (crest b d H a t ∩ s.area) =
      effective p q b d a * success (effective p q b d a) H t 1 * (law p q).real s.area := by
  have k : success (effective p q b d a) H t (-1) = 0 := by
    cases t <;> rw [success] <;> split_ifs <;> first | rfl | omega
  have g := gain_update hd p q b a 0 (success (effective p q b d a) H t)
  simp only [zero_add,zero_sub,sub_zero,upProb,Int.zero_emod,ite_true,k,mul_zero,add_zero] at g
  rw [←g]
  apply branch_mass p q hs (fun v => advance b d H t (a+1) (gain d a v))
    (fun _ => advance_meas ..) (fun v => success (effective p q b d a) H t (gain d a v))
  intro v
  have eq : effective p q b d (a+1-gain d a v) = effective p q b d a := by
    have := gain_cases hd a v
    unfold effective
    rw [show (a+1-gain d a v)%2 = a%2 by omega]
  rw [advance_mass p q hd H t (still_ahead hs v),eq]
lemma advance_inc (b : Bool) (d H a i : ℤ) (t : ℕ) :
    advance b d H t a i ⊆ advance b d H (t+1) a i := by
  induction t generalizing a i with
  | zero =>
    rw [advance,advance]
    intro w h
    change H ≤ i at h
    rw [ite_eq_left h]; trivial
  | succ t ih =>
    rw [advance,advance]
    split_ifs
    · exact Subset.rfl
    · exact Subset.rfl
    exact fun w hw => ih _ _ hw
def summit (b : Bool) (d H a : ℤ) := ⋃ t, crest b d H a t
theorem summit_mass (p q : Bias) (hd : d = 1 ∨ d = -1) (hh : 0 < H) (hs : ahead s b a) :
    (law p q).real (summit b d H a ∩ s.area) =
      flux (effective p q b d a) / resistance (effective p q b d a) H * (law p q).real s.area := by
  let D (t : ℕ) := crest b d H a t ∩ s.area
  have m : Monotone D := monotone_nat_of_le_succ fun t w u =>
    ⟨advance_inc b d H _ _ t u.1,u.2⟩
  have L := tendsto_measure_iUnion_atTop (μ:=law p q) m
  have L' : Tendsto (fun t => (law p q).real (D t)) atTop
      (𝓝 ((law p q).real (⋃ t, D t))) := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp L
  simp only [D,crest_mass p q hd hh _ hs] at L'
  have G := ((success_limit (effective_ok p q b d a) hh (show (0:ℤ) ≤ 1 by omega)
    (by omega : (1:ℤ) ≤ H)).const_mul (effective p q b d a)).mul_const ((law p q).real s.area)
  rw [summit,iUnion_inter]
  apply (tendsto_nhds_unique L' G).trans
  congr 1
  norm_num [flux,resistance]
  ring
#print axioms summit_mass
end Corner

end
end
-- Source module Unbounded
section


noncomputable section
namespace Corner
open Set MeasureTheory Filter
theorem positive_unbounded (p q : Bias) (b : Bool) :
    ∀ᵐ w ∂law p q, ∀ M : ℤ, ∃ n : ℕ, M < altitude w b n := by
  apply ae_all_iff.mpr
  intro M
  let D := {w : Pattern | ∀ n : ℕ, altitude w b n ≤ M}
  have hd : MeasurableSet D := by
    unfold D
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_le (altitude_meas _ _) measurable_const
  let ρ := (1-(1/12:ℝ)^({(b,true)} : Finset Ray).card)
  have pos : 0 ≤ ρ := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have lt : ρ < 1 := sub_lt_self _ (by positivity)
  have B (k : ℕ) : ∀ s, Cap p q D s (ρ^k) := by
    induction k with
    | zero =>
      intro s
      rw [pow_zero]
      unfold Cap
      rw [one_mul]
      exact measureReal_mono inter_subset_right
    | succ k ih =>
      intro s
      obtain ⟨n,f⟩ := fresh_outside s
      rw [pow_succ]
      apply cap_rays hd (pow_nonneg pos k) ih (n+M.natAbs) {(b,true)} s
      · intro r _ i hi; exact f r i (by omega)
      intro w _ h g
      obtain ⟨j,_,e,_⟩ := h (b,true) (by simp)
      have u := g j
      rw [alt_pos] at u; omega
  have t : ∀ k : ℕ, (law p q).real D ≤ ρ^k := by
    intro k
    simpa [Cap,Pins.blank,Pins.area] using B k Pins.blank
  rw [ae_iff,←measureReal_eq_zero_iff]
  simp only [not_exists,not_lt]
  exact le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one pos lt)
    (Eventually.of_forall t)) measureReal_nonneg
lemma unbounded_after (p q : Bias) (b : Bool) (a : ℤ) :
    ∀ᵐ w ∂law p q, ∀ M : ℤ, ∃ j : ℤ, a < j ∧ M < altitude w b j := by
  filter_upwards [positive_unbounded p q b] with w hw
  intro M
  obtain ⟨n,g⟩ := hw (max M a)
  have v (j : ℕ) : altitude w b j ≤ j := by
    rw [alt_pos]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [trail_step]; have := step_size w (b,true) j; omega
  exact ⟨n,by have := v n; omega,by omega⟩
#print axioms unbounded_after
end Corner

end
end
-- Source module Climb
section

open Set MeasureTheory
namespace Corner
variable {w : Pattern} {b : Bool} {a H d : ℤ}
lemma advance_iff (_hh : 0 < H) (t : ℕ) (x u : ℤ) :
    w ∈ advance b d H t x (walk w d b x - u) ↔
      ∃ j, x ≤ j ∧ j ≤ x + (t:ℤ) ∧ u+H ≤ walk w d b j ∧
        ∀ k, x ≤ k → k < j → u < walk w d b k := by
  induction t generalizing x with
  | zero =>
    rw [advance,mem_ofPred_eq]
    constructor
    · exact fun e => ⟨x,le_rfl,by omega,by omega,by intros; omega⟩
    · rintro ⟨j,l,r,e,_⟩
      rw [show j=x by omega] at e; omega
  | succ t ih =>
    rw [advance]
    split
    · exact iff_of_true (mem_univ _) ⟨x,le_rfl,by omega,by omega,by intros; omega⟩
    split
    · refine iff_of_false (notMem_empty _) ?_
      rintro ⟨j,l,r,e,h⟩
      rcases l.eq_or_lt with rfl|g
      · omega
      · have := h _ le_rfl g; omega
    rw [mem_ofPred_eq,show walk w d b x - u + gain d x (w (b,x+1)) =
        walk w d b (x+1) - u by rw [gain_step]; ring,ih]
    constructor
    · rintro ⟨j,l,r,e,h⟩
      refine ⟨j,by omega,by omega,e,?_⟩
      intro k m n
      rcases m.eq_or_lt with rfl|g
      · omega
      · exact h k (by omega) n
    · rintro ⟨j,l,r,e,h⟩
      have u' : x ≠ j := by rintro rfl; omega
      exact ⟨j,by omega,by omega,e,fun k m n => h k (by omega) n⟩
lemma summit_iff (hh : 0 < H) :
    w ∈ summit b d H a ↔ ∃ j, a < j ∧ walk w d b a + H ≤ walk w d b j ∧
      ∀ k, a < k → k < j → walk w d b a < walk w d b k := by
  have k (t : ℕ) : w ∈ crest b d H a t ↔
      ∃ j, a+1 ≤ j ∧ j ≤ a+1 + (t:ℤ) ∧ walk w d b a+H ≤ walk w d b j ∧
        ∀ k, a+1 ≤ k → k < j → walk w d b a < walk w d b k := by
    rw [←advance_iff hh,gain_step,add_sub_cancel_left]; rfl
  rw [summit,mem_iUnion]
  simp only [k]
  constructor
  · rintro ⟨t,j,l,_,e,g⟩
    exact ⟨j,l,e,g⟩
  · rintro ⟨j,l,e,g⟩
    exact ⟨(j-a).toNat,j,l,by omega,e,g⟩
lemma summit_meas (b : Bool) (d H a : ℤ) : MeasurableSet (summit b d H a) := by
  apply MeasurableSet.iUnion
  intro t
  have e : crest b d H a t =
      ⋃ v : Bool, {w : Pattern | w (b,a+1) = v} ∩ advance b d H t (a+1) (gain d a v) := by
    ext; simp [crest,choice]
  rw [e]
  exact MeasurableSet.iUnion fun v =>
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter (advance_meas ..)
#print axioms summit_iff
end Corner


end
-- Source module Return
section


namespace Corner
open Set MeasureTheory
variable {w : Pattern} {b : Bool} {d H a : ℤ}
def excursionEvent (b : Bool) (d H a : ℤ) :=
  {w : Pattern | ∃ c, Exc (walk w d b) a c H}
lemma excursion_subset (hh : 0 < H) (h : w ∈ excursionEvent b d H a) :
    w ∈ summit b d H a \ summit b d (H+1) a := by
  obtain ⟨c,_,u,m,j,l,r,e⟩ := h
  constructor
  · exact (summit_iff hh).mpr ⟨j,l,e.ge,fun k kl kr => (m k kl (by omega)).1⟩
  · intro g
    obtain ⟨k,kl,z,f⟩ := (summit_iff (by omega : 0 < H+1)).mp g
    rcases lt_trichotomy k c with t|rfl|t
    · have := m k kl t; omega
    · omega
    · have := f c (by omega) t; omega
lemma returned (hd : d = 1 ∨ d = -1) (hh : 0 < H)
    (unb : ∀ M : ℤ, ∃ j : ℤ, a < j ∧ M < altitude w b j)
    (v : w ∈ summit b d H a \ summit b d (H+1) a) : w ∈ excursionEvent b d H a := by
  classical
  obtain ⟨j,jl,je,jh⟩ := (summit_iff hh).mp v.1
  have cap (x : ℤ) (xl : a < x)
      (e : ∀ k, a < k → k < x → walk w d b a < walk w d b k) :
      walk w d b x ≤ walk w d b a + H := by
    by_contra! t
    exact v.2 ((summit_iff (by omega : 0 < H+1)).mpr ⟨x,xl,by omega,e⟩)
  have ret : ∃ n : ℕ, walk w d b (a+↑n+1) ≤ walk w d b a := by
    by_contra! h
    have high (k : ℤ) (hk : a < k) : walk w d b a < walk w d b k := by
      simpa only [show a+↑(k-a-1).toNat+1=k by omega] using h (k-a-1).toNat
    obtain ⟨u,ul,e⟩ := unb (altitude w b a + H)
    have t := high u ul
    have g := cap u ul (fun k kl _ => high k kl)
    unfold walk at t g
    rcases hd with rfl|rfl <;> omega
  let c := a + ↑(Nat.find ret) + 1
  have l : a < c := by unfold c; omega
  have low : walk w d b c ≤ walk w d b a := Nat.find_spec ret
  have m (k : ℤ) (kl : a < k) (kr : k < c) : walk w d b a < walk w d b k := by
    have ne := Nat.find_min ret (m:=(k-a-1).toNat) (by unfold c at kr; omega)
    rw [show a+↑(k-a-1).toNat+1=k by omega] at ne
    exact lt_of_not_ge ne
  have jr : j < c := by
    by_contra! e
    rcases e.eq_or_lt with rfl|t
    · omega
    · have := jh c l t; omega
  have before := m (c-1) (by omega) (by omega)
  have unit := walk_step hd w b c
  refine ⟨c,by omega,by omega,?_,j,jl,jr,le_antisymm (cap _ jl jh) je⟩
  intro i il ir
  exact ⟨m i il ir,cap i il fun k kl kr => m k kl (by omega)⟩
#print axioms returned
end Corner


end
-- Source module ExcursionMass
section

open Set MeasureTheory
noncomputable section
namespace Corner
variable {s : Pins} {b : Bool} {d H a : ℤ}
def excursionMass (p : ℝ) (H : ℤ) := flux p * (1/resistance p H - 1/resistance p (H+1))
theorem excursion_on_pins (p q : Bias) (hd : d = 1 ∨ d = -1) (hh : 0 < H) (hs : ahead s b a) :
    (law p q).real (excursionEvent b d H a ∩ s.area) =
      excursionMass (effective p q b d a) H * (law p q).real s.area := by
  have hp : 0 < H+1 := by omega
  have r : summit b d (H+1) a ⊆ summit b d H a := by
    intro w hw
    obtain ⟨j,l,e,g⟩ := (summit_iff hp).mp hw
    exact (summit_iff hh).mpr ⟨j,l,by omega,g⟩
  have u : excursionEvent b d H a ∩ s.area =ᵐ[law p q]
      (summit b d H a ∩ s.area) \ (summit b d (H+1) a ∩ s.area) := by
    filter_upwards [unbounded_after p q b a] with w hw
    apply propext
    constructor
    · intro v
      have t := excursion_subset hh v.1
      exact ⟨⟨t.1,v.2⟩,fun k => t.2 k.1⟩
    · exact fun v => ⟨returned hd hh hw ⟨v.1.1,fun k => v.2 ⟨k,v.1.2⟩⟩,v.1.2⟩
  rw [measureReal_congr u,measureReal_sdiff (inter_subset_inter_left _ r)
    ((summit_meas _ _ _ _).inter (Pins.meas _)),summit_mass p q hd hh hs,
      summit_mass p q hd hp hs,excursionMass]
  ring
theorem excursion_probability (p q : Bias) (hd : d = 1 ∨ d = -1) (hh : 0 < H)
    (b : Bool) (a : ℤ) :
    (law p q).real (excursionEvent b d H a) = excursionMass (effective p q b d a) H := by
  simpa [Pins.blank,Pins.area] using excursion_on_pins p q hd hh
    (s:=Pins.blank) (b:=b) (a:=a) (by simp [ahead,Pins.blank])
#print axioms excursion_probability
end Corner

end
end
-- Source module Families
section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Corner
abbrev coords (s : Set Line) := ⨆ i ∈ s,
  MeasurableSpace.comap (fun w : Pattern => w i) (inferInstanceAs (MeasurableSpace Bool))
def depends (D : Set Pattern) (s : Set Line) := ∀ w v : Pattern, EqOn w v s → (w ∈ D ↔ v ∈ D)
lemma restricted_meas {D : Set Pattern} {s : Set Line} (m : MeasurableSet D)
    (r : depends D s) : MeasurableSet[coords s] D := by
  classical
  let g (w : Pattern) : Pattern := fun i => if i ∈ s then w i else false
  have e : g ⁻¹' D = D := by
    ext w; exact r (g w) w (fun i hi => by simp [g,hi])
  have h : Measurable[coords s, inferInstance] g := by
    let _ : MeasurableSpace Pattern := coords s
    apply Measurable.of_eval (X:=fun _ : Line => Bool)
    intro i
    by_cases u : i ∈ s
    · simp only [g,u,ite_true]
      rw [measurable_iff_comap_le]
      exact le_iSup_of_le i (le_iSup_of_le u le_rfl)
    · simp only [g,u,ite_false]; exact fun X _ => MeasurableSet.const (false ∈ X)
  rw [←e]; exact h m
lemma disjoint_factor (p q : Bias) {D E : Set Pattern} {s t : Set Line}
    (m : MeasurableSet D) (n : MeasurableSet E) (r : depends D s)
    (u : depends E t) (v : Disjoint s t) :
    (law p q).real (D ∩ E) = (law p q).real D * (law p q).real E := by
  let M (i : Line) := MeasurableSpace.comap (fun w : Pattern => w i)
    (inferInstanceAs (MeasurableSpace Bool))
  have L (i : Line) : M i ≤ (inferInstanceAs (MeasurableSpace Pattern)) :=
    (measurable_pi_apply i).comap_le
  have I : iIndep M (law p q) :=
    iIndepFun_infinitePi (P:=coin p q) (X:=fun _ x => x) (fun _ => measurable_id)
  have k : Indep (coords s) (coords t) (law p q) := indep_iSup_of_disjoint L I v
  have a := k.indepSet_of_measurableSet (restricted_meas m r) (restricted_meas n u)
  rw [Measure.real,a.measure_inter_eq_mul,ENNReal.toReal_mul]; rfl
def band (b : Bool) := {l : Line | l.1 = b}
lemma axis_dep (b : Bool) (d H a : ℤ) : depends (excursionEvent b d H a) (band b) := by
  intro w v e
  have h (x : ℤ) : walk w d b x = walk v d b x := by
    have t (r : Bool) (n : ℕ) : trail w (b,r) n = trail v (b,r) n := by
      apply Finset.sum_congr rfl
      intro i _
      unfold increment
      rw [e (show line (b,r) i ∈ band b from rfl)]
    simp only [walk,altitude,t]
  simp only [excursionEvent,mem_ofPred_eq,funext h]
lemma excursion_meas (b : Bool) (d H a : ℤ) : MeasurableSet (excursionEvent b d H a) := by
  have m (x : ℤ) : Measurable (fun w => walk w d b x) :=
    measurable_const.mul (altitude_meas b x)
  simp only [excursionEvent,Exc,ofPred_exists,ofPred_and,ofPred_forall,imp_iff_not_or,ofPred_or]
  apply MeasurableSet.iUnion
  intro c
  refine (MeasurableSet.const _).inter ((measurableSet_eq_fun (m c) (m a)).inter
    ((MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iUnion fun j => ?_)))
  · exact (MeasurableSet.iInter fun _ => MeasurableSet.const _).union ((MeasurableSet.iInter fun _ => MeasurableSet.const _).union
      ((measurableSet_lt (m a) (m j)).inter (measurableSet_le (m j) ((m a).add measurable_const))))
  · exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_eq_fun (m j) ((m a).add measurable_const)))
theorem pair_probability (p q : Bias) {d H : ℤ} (hd : d=1 ∨ d= -1) (hh : 0 < H) (a y : ℤ) :
    (law p q).real (excursionEvent true d H a ∩ excursionEvent false d H y) =
      excursionMass (effective p q true d a) H * excursionMass (effective p q false d y) H := by
  have dis : Disjoint (band true) (band false) := Set.disjoint_left.mpr
    fun l u v => (by decide : true ≠ false) ((show l.1 = true from u).symm.trans v)
  rw [disjoint_factor p q (excursion_meas ..) (excursion_meas ..) (axis_dep true d H a) (axis_dep false d H y) dis,
      excursion_probability p q hd hh,excursion_probability p q hd hh]
#print axioms pair_probability
end Corner

end
end
-- Source module LoopMass
section


open MeasureTheory Set
noncomputable section
namespace Corner
def loopAt (d H : ℤ) (a : Bool → ℤ) := {w : Pattern |
  ∃ (s : Finset Site) (x : Site) (f : Frame s), Loop w s x ∧ f.lo = a ∧
    direction w s x = d ∧ height w s x f = H}
lemma loopAt_iff (w : Pattern) (d H : ℤ) (a : Bool → ℤ) :
    w ∈ loopAt d H a ↔ ∃ c, Pair w d a c H := by
  constructor
  · rintro ⟨s,x,f,l,rfl,rfl,rfl⟩
    exact ⟨_,l.pair f⟩
  · rintro ⟨c,p⟩
    obtain ⟨s,⟨⟨x,l⟩,f,rfl,rfl⟩⟩ := p.exists_spanning
    have k := (l.pair f).unique p
    exact ⟨s,x,f,l,rfl,k.1,k.2⟩
lemma loopAt_eq {d H : ℤ} (hd : d = 1 ∨ d = -1) (hh : 0 < H)
    {a : Bool → ℤ} (u : compatible d a H) :
    loopAt d H a = excursionEvent true d H (a true) ∩ excursionEvent false d H (a false) := by
  ext w
  rw [loopAt_iff]
  constructor
  · rintro ⟨c,p⟩
    exact ⟨⟨_,p.2.2.2 true⟩,⟨_,p.2.2.2 false⟩⟩
  · rintro ⟨⟨x,b⟩,⟨y,k⟩⟩
    exact ⟨fun i => if i then x else y,hd,u,hh,fun i => by cases i; exact k; exact b⟩
theorem loop_probability (p q : Bias) {d H : ℤ} (hd : d = 1 ∨ d = -1) (hh : 0 < H)
    (a : Bool → ℤ) :
    (law p q).real (loopAt d H a) =
    if (a true+a false+H)%2 = (if d=1 then 0 else 1) then
      excursionMass (effective p q true d (a true)) H *
      excursionMass (effective p q false d (a false)) H else 0 := by
  by_cases e : (a true+a false+H)%2 = (if d=1 then 0 else 1)
  · rw [ite_eq_left e,loopAt_eq hd hh (a:=a) e,pair_probability p q hd hh]
  · rw [ite_eq_right e]
    have z : loopAt d H a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w h
      obtain ⟨c,k⟩ := (loopAt_iff _ _ _ _).mp h
      exact e k.2.1
    simp [z]
#print axioms loop_probability
end Corner

end
end
-- Source module Tangent
section

open Set MeasureTheory Filter
open scoped NNReal Topology
namespace Corner
variable {f g : ℝ → ℝ} {K : ℝ≥0}
lemma regular_pair (hf : LipschitzWith K f) (hg : LipschitzWith K g)
    (a b : ℝ) (h : f a ≠ f b) :
    ∃ x, HasDerivAt f (deriv f x) x ∧ HasDerivAt g (deriv g x) x ∧ deriv f x ≠ 0 := by
  by_contra e
  have z : ∀ᵐ x ∂volume, deriv f x = 0 := by
    filter_upwards [hf.ae_differentiableAt_real, hg.ae_differentiableAt_real] with x u v
    by_contra k
    exact e ⟨x,u.hasDerivAt,v.hasDerivAt,k⟩
  have ac : AbsolutelyContinuousOnInterval f a b :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval
  have i : (∫ x in a..b, deriv f x) = ∫ _ in a..b, (0:ℝ) :=
    intervalIntegral.integral_congr_ae (z.mono fun x hx _ => hx)
  rw [ac.integral_deriv_eq_sub,intervalIntegral.integral_zero] at i
  exact h (sub_eq_zero.mp i).symm
def Straight (f g : ℝ → ℝ) : Prop := ∃ x s v : ℝ, |v| ≤ 1 ∧
  HasDerivAt (fun r => f (x+s*r)) 1 0 ∧ HasDerivAt (fun r => g (x+s*r)) v 0
lemma straighten {x u v : ℝ} (hx : HasDerivAt f u x) (hy : HasDerivAt g v x)
    (hu : u ≠ 0) (hv : |v| ≤ |u|) : Straight f g := by
  have k : HasDerivAt (fun r : ℝ => x+u⁻¹*r) (u⁻¹) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (u⁻¹)).const_add x)
  have a : HasDerivAt f u (x+u⁻¹*0) := by simpa using hx
  have b : HasDerivAt g v (x+u⁻¹*0) := by simpa using hy
  refine ⟨x,u⁻¹,v*u⁻¹,?_,?_,?_⟩
  · rw [←div_eq_mul_inv,abs_div]; exact (div_le_one (abs_pos.mpr hu)).mpr hv
  · simpa [Function.comp_def,mul_inv_cancel₀ hu] using a.comp 0 k
  · exact b.comp 0 k
theorem tangent (hf : LipschitzWith K f) (hg : LipschitzWith K g)
    (a b : ℝ) (h : f a ≠ f b) : Straight f g ∨ Straight g f := by
  obtain ⟨x,u,v,k⟩ := regular_pair hf hg a b h
  rcases le_total |deriv g x| |deriv f x| with m|m
  · exact .inl (straighten u v k m)
  · exact .inr (straighten v u (abs_pos.mp ((abs_pos.mpr k).trans_le m)) m)
#print axioms tangent
end Corner


end
-- Source module Windows
section

open Set MeasureTheory Filter
open scoped NNReal Topology
noncomputable section
namespace Corner
def radius (j : ℕ) : ℝ := (1/4:ℝ)^j
lemma radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity
lemma radius_lim : Tendsto radius atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num),Eventually.of_forall radius_pos⟩
def localMatch (f g : ℝ → ℝ) (x y v ε r : ℝ) :=
  ∃ t, |f t - (x+r)| < ε*r ∧ |g t - (y+v*r)| < ε*r
def fits (f g : ℝ → ℝ) (ε : ℝ) (J : ℕ) :=
  ∃ x y v, |v| ≤ 1 ∧ ∀ j ∈ Finset.Icc J (2*J),
    localMatch f g x y v ε (radius j) ∧ localMatch f g x y v ε (radius j/2)
lemma derivative_tube {F : ℝ → ℝ} {u ε : ℝ} (h : HasDerivAt F u 0) (p : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), |F r - (F 0 + u*r)| < ε*r := by
  filter_upwards [h.tendsto_slope_zero_right.eventually (Metric.ball_mem_nhds _ p),
    self_mem_nhdsWithin] with r hr rp
  change 0 < r at rp
  simp only [Real.dist_eq,smul_eq_mul,zero_add] at hr
  rw [show F r - (F 0+u*r) = (r⁻¹*(F r-F 0)-u)*r by field_simp; ring, abs_mul,abs_of_pos rp]
  exact mul_lt_mul_of_pos_right hr rp
lemma straight_matches {f g : ℝ → ℝ} {ε : ℝ} (h : Straight f g) (p : 0 < ε) :
    ∀ᶠ J in atTop, fits f g ε J := by
  obtain ⟨x,s,v,hv,a,b⟩ := h
  have w : ∀ᶠ r in 𝓝[>] (0:ℝ), localMatch f g (f x) (g x) v ε r := by
    filter_upwards [derivative_tube a p,derivative_tube b p] with r u t
    exact ⟨x+s*r,by simpa using u,by simpa using t⟩
  have m : Tendsto (fun j => radius j/2) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j => half_pos (radius_pos j)⟩
    simpa using (tendsto_nhdsWithin_iff.mp radius_lim).1.div_const (2:ℝ)
  obtain ⟨N,B⟩ := eventually_atTop.1 ((radius_lim.eventually w).and (m.eventually w))
  filter_upwards [eventually_ge_atTop N] with J hJ
  exact ⟨f x,g x,v,hv,fun j hj => B j (hJ.trans (Finset.mem_Icc.mp hj).1)⟩
lemma match_stable {f g : ℝ → ℝ} {F G : ℕ → ℝ → ℝ} {x y v ε r : ℝ}
    (hf : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t)))
    (hg : ∀ t, Tendsto (fun n => G n t) atTop (𝓝 (g t)))
    (u : localMatch f g x y v ε r) :
    ∀ᶠ n in atTop, localMatch (F n) (G n) x y v ε r := by
  obtain ⟨t,a,b⟩ := u
  filter_upwards [((hf t).sub_const (x+r)).abs.eventually (gt_mem_nhds a),
    ((hg t).sub_const (y+v*r)).abs.eventually (gt_mem_nhds b)] with n i j
  exact ⟨t,i,j⟩
theorem windows {f g : ℝ → ℝ} {F G : ℕ → ℝ → ℝ} {ε : ℝ} (p : 0 < ε)
    (hf : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t)))
    (hg : ∀ t, Tendsto (fun n => G n t) atTop (𝓝 (g t))) (h : Straight f g) :
    ∀ᶠ J in atTop, ∀ᶠ n in atTop, fits (F n) (G n) ε J := by
  filter_upwards [straight_matches h p] with J z
  obtain ⟨x,y,v,t,a⟩ := z
  have e := (eventually_all_finset (Finset.Icc J (2*J))).mpr fun j hj =>
    (match_stable hf hg (a j hj).1).and (match_stable hf hg (a j hj).2)
  exact e.mono fun n u => ⟨x,y,v,t,u⟩
#print axioms windows
end Corner

end
end
-- Source module CompactPaths
section

open Set Filter
open scoped NNReal Topology
namespace Corner
abbrev Paths := (ℝ → ℝ) × (ℝ → ℝ)
def boxPaths (A : ℝ) (K : ℝ≥0) : Set (ℝ → ℝ) :=
  {f | ∀ x, f x ∈ Icc 0 A} ∩ {f | LipschitzWith K f}
def eligible (A c : ℝ) (K : ℝ≥0) : Set Paths :=
  (boxPaths A K ×ˢ boxPaths A K) ∩ {p | c ≤ |p.1 0 - p.1 1|}
lemma box_compact (A : ℝ) (K : ℝ≥0) : IsCompact (boxPaths A K) := by
  have t : IsCompact {f : ℝ → ℝ | ∀ x, f x ∈ Icc 0 A} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  apply t.inter_right
  simp only [lipschitzWith_iff_dist_le_mul,ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  exact isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const
lemma eligible_compact (A c : ℝ) (K : ℝ≥0) : IsCompact (eligible A c K) := by
  refine ((box_compact A K).prod (box_compact A K)).inter_right ?_
  apply isClosed_le continuous_const
  fun_prop
lemma match_open {x y v ε r : ℝ} {F G : Paths → ℝ → ℝ} (a : Continuous F) (b : Continuous G) :
    IsOpen {p | localMatch (F p) (G p) x y v ε r} := by
  simp only [localMatch,ofPred_exists,ofPred_and]
  refine isOpen_iUnion fun t => ?_
  apply IsOpen.inter
  · apply isOpen_lt _ continuous_const
    exact (((continuous_apply t).comp a).sub continuous_const).abs
  · apply isOpen_lt _ continuous_const
    exact (((continuous_apply t).comp b).sub continuous_const).abs
lemma fits_open (ε : ℝ) (J : ℕ) {F G : Paths → ℝ → ℝ} (a : Continuous F) (b : Continuous G) :
    IsOpen {p | fits (F p) (G p) ε J} := by
  unfold fits
  simp only [ofPred_exists,ofPred_and,ofPred_forall]
  refine isOpen_iUnion fun x => isOpen_iUnion fun y => isOpen_iUnion fun v => ?_
  apply IsOpen.inter
  · by_cases h : |v| ≤ 1 <;> simp [h]
  · exact isOpen_biInter_finset fun j _ => (match_open a b).inter (match_open a b)
#print axioms eligible_compact
end Corner


end
-- Source module FiniteWindow
section

open Set Filter
open scoped NNReal Topology
namespace Corner
def anyMatch (ε : ℝ) (J : ℕ) : Set Paths :=
  {p | fits p.1 p.2 ε J} ∪ {p | fits p.2 p.1 ε J}
theorem finite_window {A c ε : ℝ} {K : ℝ≥0} (hc : 0 < c) (he : 0 < ε) (J₀ : ℕ) :
    ∃ J₁ : ℕ, J₀ ≤ J₁ ∧ ∀ p ∈ eligible A c K,
      ∃ J ∈ Finset.Icc J₀ J₁, p ∈ anyMatch ε J := by
  let U (n : ℕ) := anyMatch ε (J₀+n)
  have o (n : ℕ) : IsOpen (U n) :=
    (fits_open _ _ continuous_fst continuous_snd).union
      (fits_open _ _ continuous_snd continuous_fst)
  have cov : eligible A c K ⊆ ⋃ n, U n := by
    intro p hp
    have ne : p.1 0 ≠ p.1 1 := sub_ne_zero.mp (abs_pos.mp (hc.trans_le hp.2))
    have e : ∀ᶠ J in atTop, p ∈ anyMatch ε J := by
      rcases tangent hp.1.1.2 hp.1.2.2 _ _ ne with h|h
      · exact (straight_matches h he).mono fun _ u => Or.inl u
      · exact (straight_matches h he).mono fun _ u => Or.inr u
    obtain ⟨N,hN⟩ := eventually_atTop.mp e
    exact mem_iUnion.mpr ⟨N,hN _ (Nat.le_add_left _ _)⟩
  obtain ⟨s,t⟩ := (eligible_compact A c K).elim_finite_subcover U o cov
  refine ⟨J₀+s.sup id,by omega,?_⟩
  intro p hp
  obtain ⟨n,g,l⟩ := mem_iUnion₂.mp (t hp)
  have u : n ≤ s.sup id := Finset.le_sup (f:=id) g
  exact ⟨J₀+n,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,l⟩
#print axioms finite_window
end Corner


end
-- Source module Quadrature
section

open Finset
noncomputable section
namespace Corner
namespace Mesh
set_option maxHeartbeats 3000000
def Q (b c d z t : ℝ) := t*(1-t)+z*(b*(1-t)+c*t)+z^2*d
def quartic (a b c d e t : ℝ) := a+b*t+c*t^2+d*t^3+e*t^4
def primitive (a b c d e z R : ℝ) :=
  a*(R/2+z)+b*(R^2/4+z*R/2)+c*(R^3/6+z*R^2/2+z^2*R/3)+
  d*(R^4/8+z*R^3/2+z^2*R^2/2)+e*(R^5/10+z*R^4/2+z^2*2*R^3/3-z^4*4*R/15)
lemma summation (a b c d e z : ℝ) (N : ℕ) :
    z * ∑ j ∈ range N, quartic a b c d e (2*z*j) =
    primitive a b c d e z (2*z*((N:ℝ)-1)) := by
  induction N with
  | zero => simp only [range_zero,sum_empty,Nat.cast_zero,primitive]; ring
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    unfold quartic primitive; ring

def conv (b c d B C D z R : ℝ) :=
  let a := z*b+z^2*d
  let l := 1+z*(c-b)
  let A := Q B C D z R
  let L := 2*R-1+z*(B-C)
  primitive (a*A) (a*L+l*A) (l*L-a-A) (-l-L) 1 z R
theorem convolution (b c d B C D z R : ℝ) (N : ℕ) (h : 2*z*((N:ℝ)-1) = R) :
    z * ∑ j ∈ range N, Q b c d z (2*z*j) * Q B C D z (R-2*z*j) =
    conv b c d B C D z R := by
  unfold conv
  dsimp only
  conv_rhs => arg 7; rw [←h]
  rw [←summation]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold quartic Q
  ring
#print axioms convolution
end Mesh
end Corner

end
end
-- Source module Truncation
section

noncomputable section
namespace Corner.Mesh
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
def edgeError (b c B C R : ℝ) : ℝ :=
  (B*R^3 - 5*B*R^2 + B*R + B - C*R^3 + C*R^2 + C*R + C + R^3*b - R^3*c - 5*R^2*b + R^2*c + R*b + R*c + b + c)/24
def innerError (b c d B C D z R : ℝ) : ℝ :=
  z^0*(R*(B*R^2*b - B*R^2*c - 6*B*R*b + 3*B*R*c - 6*B*R + 6*B*b + 6*B - C*R^2*b + C*R^2*c + 3*C*R*b - 2*D*R^2 + 3*D*R - 2*R^2*d - 6*R*b + 3*R*d + 4*R + 6*b - 4)/12) +
  z^1*(-(3*B*R^2*d + 2*B*R^2 + 12*B*R*b - 6*B*R*c - 6*B*R*d - 12*B*b - 3*C*R^2*d - 2*C*R^2 - 6*C*R*b + 4*C*R + 3*D*R^2*b - 3*D*R^2*c + 6*D*R^2 - 6*D*R*b - 6*D*R + 2*R^2*b - 2*R^2*c + 6*R^2*d + 4*R*c - 6*R*d)/12) +
  z^2*(-(10*B*R*b - 10*B*R*c + 15*B*R*d - 30*B*d - 10*C*R*b + 10*C*R*c - 15*C*R*d + 15*D*R*b - 15*D*R*c - 15*D*R*d + 10*D*R - 30*D*b + 10*R*d + 8*R)/30) +
  z^3*(D*d)
lemma expansion (b c d B C D z R : ℝ) :
    conv b c d B C D z R =
      overlap (1-R)/60 + z*(b+c+B+C)/24 +
      z*(R-1)*edgeError b c B C R + z^2*innerError b c d B C D z R := by
  unfold conv
  dsimp only
  unfold Q primitive edgeError innerError overlap
  ring
#print axioms expansion
end Corner.Mesh

end
end
-- Source module UniformMesh
section

noncomputable section
namespace Corner.Mesh
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
def loc (x z k : ℝ) := 1 - x - z*k
def lin (b c B C x z k : ℝ) :=
  k*(-10 + 15*x - 5*x^3)/60 - edgeError b c B C (loc x z k)
def rem (b c d B C D x z k : ℝ) :=
  k^2*(-5+15*x-10*x^3+z*k*(5-10*x^2)-5*x*z^2*k^2-z^3*k^3)/60 -
    k*edgeError b c B C (loc x z k) + innerError b c d B C D z (loc x z k)
def approx (x z u : ℝ) := overlap x / 60 + z*u / 24
lemma residual (b c d B C D x z k : ℝ) :
    conv b c d B C D z (loc x z k) - approx x z (b+c+(B+C)) =
    z*x*lin b c B C x z k + z^2*rem b c d B C D x z k := by
  rw [expansion]
  unfold approx lin rem overlap loc
  ring

def normErr (v : Fin 9 → ℝ) :=
  |lin (v 0) (v 1) (v 3) (v 4) (v 6) (v 7) (v 8)| +
  |rem (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)|
lemma norm_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ v : Fin 9 → ℝ, (∀ i, |v i| ≤ 100) → normErr v ≤ M := by
  have c : Continuous normErr := by
    unfold normErr lin rem loc edgeError innerError
    fun_prop
  let S := {v : Fin 9 → ℝ | ∀ i, v i ∈ Set.Icc (-100) 100}
  have comp : IsCompact S := isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨M,h⟩ := (comp.image c).bddAbove
  exact ⟨max M 1, le_max_right _ _,fun v hv =>
    (h ⟨v,fun i => abs_le.mp (hv i),rfl⟩).trans (le_max_left _ _)⟩

def Correct (M : ℝ) : Prop :=
  ∀ b c d B C D x z k : ℝ, |b| ≤ 100 → |c| ≤ 100 → |d| ≤ 100 →
    |B| ≤ 100 → |C| ≤ 100 → |D| ≤ 100 → 0 ≤ x → x ≤ 1 → 0 ≤ z → z ≤ 1 → |k| ≤ 3 →
    |conv b c d B C D z (loc x z k) - approx x z (b+c+(B+C))| ≤ M*z*(x+z)
theorem uniform : ∃ M : ℝ, 1 ≤ M ∧ Correct M := by
  obtain ⟨M,hM,h⟩ := norm_bound
  refine ⟨M,hM,?_⟩
  intro b c d B C D x z k hb hc hd hB hC hD x0 x1 z0 z1 hk
  let v : Fin 9 → ℝ := ![b,c,d,B,C,D,x,z,k]
  have h' : ∀ i, |v i| ≤ 100 := by
    intro i
    fin_cases i <;> simp [v,abs_of_nonneg x0,abs_of_nonneg z0] <;> linarith
  have e : |lin b c B C x z k| + |rem b c d B C D x z k| ≤ M := h v h'
  rw [residual]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul (z^2),abs_of_nonneg (mul_nonneg z0 x0),abs_of_nonneg (sq_nonneg z)]
  have l := le_trans (le_add_of_nonneg_right (abs_nonneg _)) e
  have r := le_trans (le_add_of_nonneg_left (abs_nonneg _)) e
  exact (add_le_add (mul_le_mul_of_nonneg_left l (mul_nonneg z0 x0))
    (mul_le_mul_of_nonneg_left r (sq_nonneg z))).trans_eq (by ring)
#print axioms uniform
end Corner.Mesh

end
end
-- Source module ParitySum
section

open Finset
noncomputable section
namespace Corner.Mesh
def gridSum (n r : ℕ) (X Y : ℕ → ℝ) :=
  ∑ i ∈ (range (n+1)).filter (fun i => i%2=r), X i * Y (n-i)
def mesh (h : ℕ) := 1/(h:ℝ)
lemma mesh_pos {h : ℕ} (hh : 0 < h) : 0 < mesh h := by unfold mesh; positivity
lemma mesh_le {h : ℕ} (hh : 0 < h) : mesh h ≤ 1 := by
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by exact_mod_cast hh : (1:ℝ) ≤ h) |>.trans (by norm_num)
lemma mesh_mul {h : ℕ} (hh : 0 < h) : mesh h * h = 1 := by unfold mesh; field_simp
def Profile (h r : ℕ) (u : ℝ) (X : ℕ → ℝ) :=
  ∃ b c d : ℝ, |b| ≤ 5 ∧ |c| ≤ 5 ∧ |d| ≤ 30 ∧ b+c=u ∧
    ∀ i : ℕ, i ≤ h → i%2 = r → X i = Q b c d (mesh h) (mesh h*i)
variable {h r n m l : ℕ} {u v M : ℝ} {X Y : ℕ → ℝ}
lemma Profile.reflect (p : Profile h ((h+r)%2) u X) (hh : 0 < h) :
    Profile h r u (fun j => X (h-j)) := by
  obtain ⟨b,c,d,hb,hc,hd,e,t⟩ := p
  refine ⟨c,b,d,hc,hb,hd,by linarith,?_⟩
  intro i hi hr
  dsimp only
  rw [t (h-i) (by omega) (by omega),Nat.cast_sub hi,mul_sub,mesh_mul hh]
  unfold Q; ring
lemma Profile.shift (p : Profile h r u X) (hr : r ≤ 1) :
    ∃ b c d : ℝ, |b| ≤ 100 ∧ |c| ≤ 100 ∧ |d| ≤ 100 ∧ b+c=u ∧
      ∀ i : ℕ, i ≤ h → i%2=r → X i = Q b c d (mesh h) (mesh h*i-mesh h*r) := by
  obtain ⟨b,c,d,hb,hc,hd,e,t⟩ := p
  refine ⟨b+r,c-r,d+(c-b)*r-(r:ℝ)^2,?_,?_,?_,by linarith,?_⟩
  · rw [abs_le] at *; have : (r:ℝ) ≤ 1 := by exact_mod_cast hr
    have : (0:ℝ) ≤ r := by positivity
    constructor <;> linarith
  · rw [abs_le] at *; have : (r:ℝ) ≤ 1 := by exact_mod_cast hr
    have : (0:ℝ) ≤ r := by positivity
    constructor <;> linarith
  · simp only [abs_le] at *
    interval_cases r <;> norm_num <;> constructor <;> linarith
  · intro i hi g; rw [t i hi g]; unfold Q; ring
lemma grid_summation (hr : r ≤ 1) (n : ℕ) (X Y : ℕ → ℝ) :
    gridSum n r X Y = ∑ j ∈ range ((n+2-r)/2), X (2*j+r) * Y (n-(2*j+r)) := by
  symm
  apply sum_bij' (fun j _ => 2*j+r) (fun i _ => i/2)
  all_goals simp only [mem_filter,mem_range]; intros; try omega
  all_goals trivial
lemma grid_exact (hr : r ≤ 1) (hh : 0 < h) (e : n+m+l=h) (hl : l ≤ 1)
    (p : Profile h r u X) (q : Profile h ((n+r)%2) v Y) :
    ∃ b c d B C D k : ℝ, |b| ≤ 100 ∧ |c| ≤ 100 ∧ |d| ≤ 100 ∧
      |B| ≤ 100 ∧ |C| ≤ 100 ∧ |D| ≤ 100 ∧ |k| ≤ 3 ∧ b+c=u ∧ B+C=v ∧
      mesh h * gridSum n r X Y =
        conv b c d B C D (mesh h) (loc (m/h:ℝ) (mesh h) k) := by
  let s := (n+r)%2
  have hs : s ≤ 1 := by unfold s; omega
  obtain ⟨b,c,d,hb,hc,hd,g,f⟩ := p.shift hr
  obtain ⟨B,C,D,hB,hC,hD,G,F⟩ := q.shift hs
  let k := (r:ℝ)+s+l
  have hk : |k| ≤ 3 := by
    unfold k; rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (by omega : r+s+l ≤ 3)
  refine ⟨b,c,d,B,C,D,k,hb,hc,hd,hB,hC,hD,hk,g,G,?_⟩
  have rel : ((n:ℝ)+m+l) = h := by exact_mod_cast e
  have h1 : loc (m/h:ℝ) (mesh h) k = mesh h*((n:ℝ)-r-s) := by
    unfold loc k mesh; field_simp; linarith
  have num : 2*((((n+2-r)/2:ℕ):ℝ))+(r:ℝ)+s = n+2 := by
    exact_mod_cast (show 2*((n+2-r)/2)+r+s = n+2 by unfold s; omega)
  have h2 : 2*mesh h*((((n+2-r)/2:ℕ):ℝ)-1) = loc (m/h:ℝ) (mesh h) k := by
    rw [h1]; linear_combination mesh h * num
  rw [grid_summation hr,←convolution _ _ _ _ _ _ _ _ _ h2]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [f _ (by omega) (by omega), F _ (by omega) (by omega),h1,
    Nat.cast_sub (by omega : 2*j+r ≤ n)]
  push_cast
  rw [show mesh h*(2*j+r:ℝ)-mesh h*r = 2*mesh h*j by ring]
  unfold s
  congr 2
  all_goals ring
#print axioms grid_exact
end Corner.Mesh

end
end
-- Source module GreenProfile
section


noncomputable section
namespace Corner.Mesh
set_option maxHeartbeats 1400000
variable {p : ℝ} {h r : ℕ}
def mid (p : ℝ) (h : ℕ) :=
  2*resistance p h*resistance p (h+1)/(resistance p h+resistance p (h+1))
def correction (p : ℝ) (h : ℕ) := mid p h - h
def weight (p : ℝ) (h : ℕ) := (h:ℝ)/mid p h

lemma res_err (hp : 0 < p ∧ p < 1) (j : ℤ) : |resistance p j-j| ≤ 1 := by
  unfold resistance; rw [abs_le]; split <;> constructor <;> linarith
lemma mid_range (hp : 0 < p ∧ p < 1) (hh : 0 < h) :
    0 < mid p h ∧ resistance p h ≤ mid p h ∧ mid p h ≤ resistance p (h+1) := by
  have a := resistance_pos hp (show 0 < (h:ℤ) by omega)
  have b := resistance_inc hp (show (h:ℤ) < h+1 by omega)
  have e := a.trans b
  unfold mid
  refine ⟨by positivity,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
lemma corr_bound (hp : 0 < p ∧ p < 1) (hh : 0 < h) :
    |correction p h| ≤ 2 := by
  have ⟨_,a,b⟩ := mid_range hp hh
  have c := (abs_le.mp (res_err hp h)).1
  have d := (abs_le.mp (res_err hp (h+1))).2
  push_cast at c d
  rw [correction,abs_le]; constructor <;> linarith
def visitShape (p : ℝ) (h i : ℕ) :=
  mesh h ^ 2 * resistance p i * (mid p h - resistance p i)
def crossShape (p : ℝ) (h i : ℕ) :=
  let x := resistance p i
  let l := 1-upProb p i
  mesh h ^ 2 * ((x+l)*(mid p h-x-l)+l^2)
lemma profile_form (h : ℕ) (hh : 0 < h) (u a e : ℝ) (i : ℕ) :
    mesh h ^ 2 * (((i:ℝ)+a)*((h:ℝ)+u-((i:ℝ)+a))+e) =
    Q a (u-a) (a*(u-a)+e) (mesh h) (mesh h*i) := by
  unfold mesh Q; field_simp; ring

lemma shape_profile (hp : 0 < p ∧ p < 1) (hh : 0 < h) (r : ℕ) (X : ℕ → ℝ)
    (l e : ℝ) (hl : |l| ≤ 1) (he : |e| ≤ 1)
    (t : ∀ i : ℕ, i%2=r → X i =
      mesh h ^ 2 * ((resistance p i+l)*(mid p h-resistance p i-l)+e)) :
    Profile h r (correction p h) X := by
  let a := resistance p r - r + l
  let u := correction p h
  have hb : |a| ≤ 2 := by
    have m := res_err hp r; push_cast at m
    exact (abs_add_le _ _).trans (by linarith)
  have hc : |u-a| ≤ 4 := (abs_sub _ _).trans ((add_le_add (corr_bound hp hh) hb).trans (by norm_num))
  have hd : |a*(u-a)+e| ≤ 30 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [mul_le_mul hb hc (abs_nonneg _) (by norm_num)]
  refine ⟨a,u-a,_,hb.trans (by norm_num),hc.trans (by norm_num),hd,by unfold u; ring,?_⟩
  intro i _ hi
  have rel : resistance p i+l = (i:ℝ)+a := by
    have eq : (i:ℤ)%2=(r:ℤ)%2 := by omega
    unfold a resistance; rw [eq]; push_cast; ring
  rw [t _ hi,show mid p h-resistance p i-l = (h:ℝ)+u-(resistance p i+l) by
    unfold u correction; ring,rel,profile_form h hh]
lemma visit_profile (hp : 0 < p ∧ p < 1) (hh : 0 < h) (r : ℕ) :
    Profile h r (correction p h) (visitShape p h) := by
  apply shape_profile hp hh r _ 0 0 (by norm_num) (by norm_num)
  intro i _
  simp [visitShape,mul_assoc]
lemma cross_profile (hp : 0 < p ∧ p < 1) (hh : 0 < h) (r : ℕ) :
    Profile h r (correction p h) (crossShape p h) := by
  have b : |1-upProb p r| ≤ 1 := by
    unfold upProb; rw [abs_le]; split <;> constructor <;> linarith
  apply shape_profile hp hh r _ _ ((1-upProb p r)^2) b
    (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) b)
  intro i hi
  have eq : (i:ℤ)%2=(r:ℤ)%2 := by omega
  simp only [crossShape,upProb,eq]
#print axioms visit_profile
#print axioms cross_profile
end Corner.Mesh

end
end
-- Source module KernelBounds
section

open Finset
noncomputable section
namespace Corner.Mesh
variable {p q M : ℝ} {m n h r l : ℕ}
def V (p : ℝ) (h : ℕ) (rev : Bool) (i : ℕ) :=
  visitShape p h (if rev then h-i else i)
def kernel (p q : ℝ) (h m r : ℕ) (rev : Bool) :=
  mesh h * gridSum (h-m-(if rev then 1 else 0)) r (V p h rev) (V q h rev)
def halfCount (p q : ℝ) (h : ℕ) :=
  2*p*(mesh h*gridSum h 0 (crossShape p h) (visitShape q h)) +
  2*(1-p)*(mesh h*gridSum h 1 (crossShape p h) (visitShape q h))
def edgeCount (p q : ℝ) (h : ℕ) := halfCount p q h + halfCount q p h
def corr (p q : ℝ) (h : ℕ) := correction p h + correction q h
def approxB (p q : ℝ) (h m : ℕ) := approx (m/h:ℝ) (mesh h) (corr p q h)
def err (M : ℝ) (h m : ℕ) := M*mesh h^2*((m:ℝ)+1)
lemma grid_bound {X Y : ℕ → ℝ} {u v : ℝ} (good : Correct M) (hh : 0 < h)
    (hr : r ≤ 1) (e : n+m+l=h) (hl : l ≤ 1) (a : Profile h r u X)
    (b : Profile h ((n+r)%2) v Y) :
    |mesh h * gridSum n r X Y - approx (m/h:ℝ) (mesh h) (u+v)| ≤ err M h m := by
  obtain ⟨x,y,d,B,C,D,k,hx,hy,hd,hB,hC,hD,hk,rfl,rfl,g⟩ := grid_exact hr hh e hl a b
  rw [g]
  have ma : (m/h:ℝ) ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ) < h)).mpr (by exact_mod_cast (by omega : m ≤ h))
  exact (good _ _ _ _ _ _ _ _ _ hx hy hd hB hC hD (by positivity) ma
    (mesh_pos hh).le (mesh_le hh) hk).trans_eq (by unfold err mesh; ring)
lemma V_profile (hp : 0 < p ∧ p < 1) (hh : 0 < h) (r : ℕ) (rev : Bool) :
    Profile h r (correction p h) (V p h rev) := by
  cases rev
  · exact visit_profile hp hh r
  · exact (visit_profile hp hh _).reflect hh
theorem kernel_bound (good : Correct M) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hm : m < h) (hr : r ≤ 1) (rev : Bool) :
    |kernel p q h m r rev - approxB p q h m| ≤ err M h m := by
  have hh : 0 < h := by omega
  unfold kernel approxB corr
  refine grid_bound (l:=if rev then 1 else 0) good hh hr ?_ ?_
    (V_profile hp hh r rev) (V_profile hq hh _ rev) <;> split <;> omega
lemma half_bound (good : Correct M) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hh : 0 < h) :
    |halfCount p q h - 2*approxB p q h 0| ≤ 2*err M h 0 := by
  have b (r : ℕ) (hr : r ≤ 1) :
      |mesh h * gridSum h r (crossShape p h) (visitShape q h) - approxB p q h 0| ≤
      err M h 0 :=
    grid_bound (l:=0) good hh hr (by omega) (by decide)
      (cross_profile hp hh r) (visit_profile hq hh _)
  have a := abs_le.mp (b 0 (by decide))
  have c := abs_le.mp (b 1 (by decide))
  have k := hp.1.le
  have t := sub_nonneg.mpr hp.2.le
  unfold halfCount
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left a.1 k,mul_le_mul_of_nonneg_left c.1 t]
  · linarith [mul_le_mul_of_nonneg_left a.2 k,mul_le_mul_of_nonneg_left c.2 t]
theorem edge_bound (good : Correct M) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hh : 0 < h) :
    |edgeCount p q h - 4*approxB p q h 0| ≤ 4*err M h 0 := by
  have a := abs_le.mp (half_bound good hp hq hh)
  have b := abs_le.mp (half_bound good hq hp hh)
  rw [show approxB q p h 0 = approxB p q h 0 by unfold approxB corr; rw [add_comm]] at b
  unfold edgeCount
  rw [abs_le]; constructor <;> linarith
#print axioms kernel_bound
#print axioms edge_bound
end Corner.Mesh

end
end
-- Source module PhaseWeights
section


open Finset
noncomputable section
namespace Corner.Mesh
set_option maxHeartbeats 1500000
variable {h : ℕ} {p q : ℝ}
def rayFactor (p : ℝ) (h : ℕ) := 2*(1 - upProb p h)
def eta (p : ℝ) (h : ℕ) :=
  rayFactor p h * ((h:ℝ) / resistance p h) * ((h:ℝ) / resistance p (h+1)) * weight p h
lemma eta_eq (hp : 0 < p ∧ p < 1) (hh : 0 < h) :
    eta p h = (h:ℝ)^2*excursionMass p h / flux p * weight p h := by
  have a := resistance_pos hp (show 0 < (h:ℤ) by omega)
  have b := resistance_pos hp (show 0 < (h:ℤ)+1 by omega)
  have e := flux_pos hp
  have t := (resistance_diff p h).1
  unfold eta rayFactor excursionMass
  rw [←t]
  field_simp
lemma factor_bound (hh : 4 ≤ h) {y : ℝ} (hy : |y-h| ≤ 2) :
    |(h:ℝ)/y| ≤ 2 ∧ |(h:ℝ)/y-1| ≤ 4 * mesh h := by
  have a : (4:ℝ) ≤ h := by exact_mod_cast hh
  have g := (abs_le.mp hy).1
  have b : 0 < y := by linarith
  have c : 0 < (h:ℝ) := by linarith
  constructor
  · rw [abs_of_nonneg (by positivity),div_le_iff₀ b]; linarith
  · rw [div_sub_one b.ne',abs_div,abs_of_pos b,abs_sub_comm,div_le_iff₀ b,mesh,
      ←mul_div_assoc,div_mul_eq_mul_div]
    exact hy.trans ((le_div_iff₀ c).mpr (by linarith))
lemma ray_bound (hp : 0 < p ∧ p < 1) (h : ℕ) : |rayFactor p h| ≤ 2 := by
  unfold rayFactor upProb; rw [abs_le]; split <;> constructor <;> linarith
lemma grow {a b u v z : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ 2) (he : |a-v| ≤ z)
    (hd : |b-1| ≤ 4*mesh h) : |a*b| ≤ u*2 ∧ |a*b-v| ≤ u*(4*mesh h)+z := by
  have hu := (abs_nonneg a).trans ha
  constructor
  · rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hu
  · rw [show a*b-v=a*(b-1)+(a-v) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul ha hd (abs_nonneg _) hu) he
lemma eta_bounds (hp : 0 < p ∧ p < 1) (hh : 4 ≤ h) :
    |eta p h| ≤ 16 ∧ |eta p h-rayFactor p h| ≤ 56*mesh h := by
  have e := res_err hp h
  have f := res_err hp (h+1)
  push_cast at e f
  have x := factor_bound hh (e.trans (by norm_num : (1:ℝ) ≤ 2))
  have y := factor_bound (y:=resistance p (h+1)) hh (by
    rw [abs_le] at f ⊢; constructor <;> linarith)
  have z := factor_bound hh (corr_bound hp (show 0 < h by omega))
  have i := grow (h:=h) (ray_bound hp h) x.1
    (show |rayFactor p h-rayFactor p h| ≤ 0 by simp) x.2
  have j := grow i.1 y.1 i.2 y.2
  have k := grow j.1 z.1 j.2 z.2
  exact ⟨k.1.trans_eq (by norm_num),k.2.trans_eq (by ring)⟩

abbrev Phase := Bool × Bool
def phase (p : Bias) (i : Bool) := if i then 1-p.val else p.val
lemma phase_ok (p : Bias) (i : Bool) : 0 < phase p i ∧ phase p i < 1 := by
  have := p.property
  unfold phase; split
  · have a := p.property.1; have b := p.property.2; constructor <;> linarith
  · exact p.property
def phaseFactor (p q : Bias) (a : Phase) (h : ℕ) :=
  rayFactor (phase p a.1) h * rayFactor (phase q a.2) h
def phaseMass (p q : Bias) (a : Phase) (h : ℕ) :=
  eta (phase p a.1) h * eta (phase q a.2) h
theorem factor_sum (p q : Bias) (h : ℕ) : ∑ a : Phase, phaseFactor p q a h = 4 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,phaseFactor,rayFactor,upProb,phase,
    ite_true,Bool.false_eq_true,ite_false]
  split <;> ring
lemma mass_bounds (p q : Bias) (a : Phase) (hh : 4 ≤ h) :
    |phaseMass p q a h| ≤ 256 ∧ |phaseMass p q a h-phaseFactor p q a h| ≤ 1008*mesh h := by
  obtain ⟨x,e⟩ := eta_bounds (phase_ok p a.1) hh
  obtain ⟨y,f⟩ := eta_bounds (phase_ok q a.2) hh
  have k := ray_bound (phase_ok q a.2) h
  unfold phaseMass phaseFactor
  constructor
  · rw [abs_mul]
    exact (mul_le_mul x y (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · rw [show ∀ a b c d : ℝ, a*b-c*d = a*(b-d)+(a-c)*d by intros; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul x f (abs_nonneg _) (by norm_num))
      (mul_le_mul e k (abs_nonneg _) ((abs_nonneg _).trans e))).trans_eq (by ring)
#print axioms mass_bounds
end Corner.Mesh

end
end
-- Source module Deletion
section


open Finset
noncomputable section
namespace Corner.Mesh
set_option maxHeartbeats 1200000
def bitDiff (i j : Bool) : ℕ := if i=j then 0 else 1
def reverseChild (a b : Phase) (h m : ℕ) : Bool :=
  decide ((bitDiff a.1 b.1+bitDiff a.2 b.2)%2 ≠ (h-m)%2)
def indexChild (a b : Phase) (h m : ℕ) :=
  ((bitDiff a.1 b.1)+(if reverseChild a b h m then h+1 else 0))%2
def coeff (p q : ℝ) (a b : Phase) (h m : ℕ) :=
  kernel p q h m (indexChild a b h m) (reverseChild a b h m)
def removed (p q : ℝ) (a : Phase) (W : Phase → ℕ → ℝ) (h m : ℕ) :=
  ∑ b, coeff p q a b h m * W b m
def residualCount (p q : ℝ) (a : Phase) (W : Phase → ℕ → ℝ) (h : ℕ) :=
  edgeCount p q h - ∑ m ∈ range h, removed p q a W h m
def predCount (p q : ℝ) (w : ℕ → ℝ) (h : ℕ) :=
  4*approxB p q h 0 - ∑ m ∈ range h, approxB p q h m * w m
structure SplitMass (W : Phase → ℕ → ℝ) (w : ℕ → ℝ) : Prop where
  pos : ∀ b m, 0 ≤ W b m
  total : ∀ m, ∑ b, W b m = w m
  bound : ∀ h, ∑ m ∈ range h, w m ≤ 4

variable {p q M : ℝ} {W : Phase → ℕ → ℝ} {w : ℕ → ℝ} {h m : ℕ}
lemma SplitMass.nonneg (s : SplitMass W w) (n : ℕ) : 0 ≤ w n :=
  (sum_nonneg fun b _ => s.pos b n).trans_eq (s.total n)
lemma SplitMass.tail (s : SplitMass W w) (n : ℕ) :
    0 ≤ 4-∑ i ∈ range n, w i ∧ 4-∑ i ∈ range n, w i ≤ massSum w n := by
  refine ⟨sub_nonneg.mpr (s.bound n),?_⟩
  rw [complement_sum]
  refine sub_le_sub_left (sum_le_sum fun i hi => ?_) _
  have ⟨l,u⟩ := ratio01 hi
  apply mul_le_of_le_one_left (s.nonneg i)
  unfold overlap
  have g := pow_le_pow_of_le_one l u (by decide : 2 ≤ 3)
  linarith [show 0 ≤ ((i:ℝ)/n)^5 by positivity]
lemma SplitMass.cost (s : SplitMass W w) (n : ℕ) : 1 ≤ budget w n := by
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (by positivity) (s.nonneg i))

lemma one_deletion (s : SplitMass W w) (good : Correct M)
    (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (a : Phase) (hm : m < h) :
    |removed p q a W h m - approxB p q h m*w m| ≤ err M h m * w m := by
  rw [removed,←s.total,mul_sum,mul_sum,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [←sub_mul,abs_mul,abs_of_nonneg (s.pos b m)]
  have t : indexChild a b h m ≤ 1 := by unfold indexChild; omega
  exact mul_le_mul_of_nonneg_right (kernel_bound good hp hq hm t (reverseChild a b h m)) (s.pos b m)

lemma deletion_error (s : SplitMass W w) (good : Correct M) (hM : 1 ≤ M)
    (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (a : Phase) (hh : 0 < h) :
    |residualCount p q a W h - predCount p q w h| ≤
      8*M*mesh h^2 * budget w h := by
  unfold residualCount predCount
  rw [show ∀ x y z t : ℝ, x-y-(z-t)=(x-z)-(y-t) by intros;ring,←sum_sub_distrib]
  refine (abs_sub _ _).trans ((add_le_add (edge_bound good hp hq hh)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm =>
      one_deletion s good hp hq a (mem_range.mp hm)))).trans ?_)
  have e : 4*err M h 0 + ∑ m ∈ range h, err M h m*w m =
      M*mesh h^2*(3 + budget w h + ∑ m ∈ range h, w m) := by
    simp only [err,Nat.cast_zero,budget,mul_assoc,add_mul,one_mul,sum_add_distrib,←mul_sum]
    ring
  rw [e,show 8*M*mesh h^2 * budget w h = M*mesh h^2*(8*budget w h) by ring]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) (sq_nonneg _))
  linarith [s.cost h,s.bound h]

lemma pred_formula (p q : ℝ) (w : ℕ → ℝ) (h : ℕ) :
    predCount p q w h = massSum w h/60 + mesh h*corr p q h/24*(4-∑ m ∈ range h,w m) := by
  unfold predCount approxB approx
  rw [complement_sum]
  simp only [Nat.cast_zero,zero_div,add_mul,sum_add_distrib,div_mul_eq_mul_div,←sum_div,←mul_sum]
  rw [show overlap 0 = 1 by unfold overlap;norm_num]
  ring
#print axioms deletion_error
end Corner.Mesh

end
end
-- Source module PhaseError
section

open Finset
noncomputable section
namespace Corner.Mesh
set_option maxHeartbeats 1600000
variable {M p q : ℝ} {h : ℕ} {W : Phase → ℕ → ℝ} {w : ℕ → ℝ}
def allowance (w : ℕ → ℝ) (h : ℕ) := massSum w h + budget w h / h
lemma SplitMass.allow (s : SplitMass W w) (n : ℕ) :
    0 ≤ massSum w n ∧ massSum w n ≤ allowance w n :=
  ⟨(s.tail n).1.trans (s.tail n).2,le_add_of_nonneg_right
    (div_nonneg (by linarith [s.cost n]) (by positivity))⟩
lemma pred_bound (s : SplitMass W w) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hh : 0 < h) :
    |predCount p q w h - massSum w h/60| ≤ mesh h*massSum w h := by
  have c : |corr p q h| ≤ 4 := (abs_add_le _ _).trans (by
    linarith [corr_bound hp hh,corr_bound hq hh])
  have g := (mesh_pos hh).le
  rw [pred_formula,add_sub_cancel_left,abs_mul,abs_div,abs_mul,abs_of_nonneg g,
    abs_of_nonneg (s.tail h).1]
  apply mul_le_mul _ (s.tail h).2 (s.tail h).1 g
  rw [abs_of_pos (by norm_num : (0:ℝ)<24),div_le_iff₀ (by norm_num)]
  nlinarith
lemma residual_bound (s : SplitMass W w) (good : Correct M) (hM : 1 ≤ M)
    (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (a : Phase) (hh : 0 < h) :
    |residualCount p q a W h - massSum w h/60| ≤
      8*M*(mesh h*allowance w h) := by
  refine (abs_sub_le _ (predCount p q w h) _).trans
    ((add_le_add (deletion_error s good hM hp hq a hh) (pred_bound s hp hq hh)).trans ?_)
  have z := mul_nonneg (mesh_pos hh).le (s.allow h).1
  have t := mul_le_mul_of_nonneg_right (show 1 ≤ 8*M by linarith) z
  unfold allowance
  rw [show budget w h / h = mesh h*budget w h by unfold mesh;ring]
  linarith
def normalized (p q : Bias) (a : Phase) (W : Phase → ℕ → ℝ) (h : ℕ) :=
  4*phaseMass p q a h * residualCount (phase p a.1) (phase q a.2) a W h
lemma normalized_bound (s : SplitMass W w) (good : Correct M) (hM : 1 ≤ M)
    (p q : Bias) (a : Phase) (hh : 4 ≤ h) :
    |normalized p q a W h - phaseFactor p q a h/15*massSum w h| ≤
      (8192*M+68)*(mesh h*allowance w h) := by
  have g : 0 < h := by omega
  have u := residual_bound s good hM (phase_ok p a.1) (phase_ok q a.2) a g
  have v := mass_bounds p q a hh
  let X := residualCount (phase p a.1) (phase q a.2) a W h
  have eq : normalized p q a W h - phaseFactor p q a h/15*massSum w h =
      4*phaseMass p q a h*(X-massSum w h/60) +
      (phaseMass p q a h - phaseFactor p q a h)*(massSum w h/15) := by
    unfold normalized X; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (4:ℝ),abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_mul (_ - _), abs_of_nonneg (div_nonneg (s.allow h).1 (by norm_num : (0:ℝ) ≤ 15))]
  have p1 := mul_le_mul (mul_le_mul_of_nonneg_left v.1 (by norm_num : (0:ℝ) ≤ 4)) u
    (abs_nonneg _) (by norm_num)
  have p2 := mul_le_mul v.2 (div_le_div_of_nonneg_right (s.allow h).2 (by norm_num : (0:ℝ) ≤ 15))
    (div_nonneg (s.allow h).1 (by norm_num)) (mul_nonneg (by norm_num) (mesh_pos g).le)
  have t := mul_nonneg (mesh_pos g).le ((s.allow h).1.trans (s.allow h).2)
  unfold X
  linarith
#print axioms normalized_bound
end Corner.Mesh

end
end
-- Source module Scalar
section

open Finset Filter
noncomputable section
namespace Corner.Mesh
variable {W : Phase → ℕ → ℝ} {w : ℕ → ℝ} {p q : Bias}
def Balance (p q : Bias) (W : Phase → ℕ → ℝ) :=
  ∀ h : ℕ, 4 ≤ h → ∀ a, (h:ℝ)*W a h = normalized p q a W h
theorem scalar_recurrence (s : SplitMass W w) (b : Balance p q W) : Rec w := by
  obtain ⟨M,hM,good⟩ := uniform
  refine ⟨s.nonneg,s.bound,4*(8192*M+68),by linarith,?_⟩
  filter_upwards [eventually_ge_atTop 4] with h hh
  have e : (∑ a, (normalized p q a W h - phaseFactor p q a h/15*massSum w h)) =
      (h:ℝ)*w h - 4/15*massSum w h := by
    simp_rw [←b h hh]
    rw [sum_sub_distrib,←mul_sum,←sum_mul,←sum_div,s.total,factor_sum]
  have t := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s:=univ) fun a _ => normalized_bound s good hM p q a hh)
  rw [e,sum_const,nsmul_eq_mul,show (univ : Finset Phase).card = 4 by decide,
    Nat.cast_ofNat] at t
  have h0 : 0 < h := by omega
  rw [defect,show (h:ℝ)^2*w h-4/15*h*massSum w h =
    h*((h:ℝ)*w h - 4/15*massSum w h) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (h:ℝ))]
  refine (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (h:ℝ))).trans_eq ?_
  change _ = _ * allowance w h
  unfold mesh; field_simp
theorem scalar_height (s : SplitMass W (pop p q)) (b : Balance p q W)
    (geometric : ¬surfaceOrder (pop p q)) :
    Scale (pop p q) (-(1+alpha)) (fun _ => True) :=
  height_exponent (scalar_recurrence s b) geometric
#print axioms scalar_recurrence
#print axioms scalar_height
end Corner.Mesh

end
end
-- Source module GreenValues
section

noncomputable section
namespace Corner.Mesh
set_option maxHeartbeats 1800000
variable {h i : ℕ} {p : ℝ}
def scaleFactor (p : ℝ) (h : ℕ) := 2*(h:ℝ)*weight p h / flux p
def visit (p : ℝ) (h i : ℕ) :=
  let a := resistance p i
  (2*a - (1/resistance p h + 1/resistance p (h+1))*a^2)/flux p
def traverse (p : ℝ) (h i : ℕ) :=
  let a := resistance p i
  let b := resistance p (i+1)
  2 + 2*upProb p i * ((2*a - (1/resistance p h + 1/resistance p (h+1))*a*b)/flux p)
lemma recip (hp : 0 < p ∧ p < 1) (hh : 0 < h) :
    1/resistance p h + 1/resistance p (h+1) = 2 / mid p h := by
  have a := resistance_pos hp (show 0 < (h:ℤ) by omega)
  have b := resistance_pos hp (show 0 < (h:ℤ)+1 by omega)
  unfold mid
  field_simp; ring
lemma visit_eq (hp : 0 < p ∧ p < 1) (hh : 0 < h) (i : ℕ) :
    visit p h i = scaleFactor p h * visitShape p h i := by
  have a := flux_pos hp
  have b := (mid_range hp hh).1
  unfold visit
  rw [recip hp hh]
  unfold scaleFactor weight visitShape mesh
  field_simp
lemma traverse_eq (hp : 0 < p ∧ p < 1) (hh : 0 < h) (i : ℕ) :
    traverse p h i = scaleFactor p h * (2*upProb p i * crossShape p h i) := by
  have a := flux_pos hp
  have b := (mid_range hp hh).1
  have f : flux p = 2*upProb p i*(1-upProb p i) := by
    unfold flux upProb; split <;> ring
  have g := (resistance_diff p i).1
  unfold traverse crossShape
  rw [recip hp hh,show resistance p (i+1) = resistance p i + 2*(1-upProb p i) by linarith]
  unfold scaleFactor weight mesh
  dsimp only
  field_simp
  rw [f]
  ring
@[simp] lemma visit_zero (p : ℝ) (h : ℕ) : visit p h 0 = 0 := by simp [visit]
def rawHalf (p q : ℝ) (h : ℕ) :=
  ∑ i ∈ Finset.range h, traverse p h i * visit q h (h-i)
def rawTotal (p q : ℝ) (h : ℕ) := rawHalf p q h + rawHalf q p h
def pairScale (p q : ℝ) (h : ℕ) := (h:ℝ)*scaleFactor p h*scaleFactor q h
lemma scale_cancels (hp : 0 < p ∧ p < 1) {q : ℝ} (hq : 0 < q ∧ q < 1) (hh : 0 < h) :
    (h:ℝ)*excursionMass p h*excursionMass q h *pairScale p q h = 4*eta p h*eta q h := by
  rw [eta_eq hp hh,eta_eq hq hh]
  unfold pairScale scaleFactor; ring
#print axioms traverse_eq
end Corner.Mesh

end
end
-- Source module RawCounts
section

open Finset
noncomputable section
namespace Corner.Mesh
variable {h : ℕ} {p q : ℝ}
lemma raw_side (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (hh : 0 < h) (r : ℕ) :
    ∑ i ∈ (range (h+1)).filter (fun i => i%2=r), traverse p h i * visit q h (h-i) =
    pairScale p q h*(2*upProb p r*(mesh h * gridSum h r (crossShape p h) (visitShape q h))) := by
  unfold gridSum
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have e : (i:ℤ)%2=(r:ℤ)%2 := by have := (mem_filter.mp hi).2; omega
  rw [traverse_eq hp hh,visit_eq hq hh]
  unfold pairScale mesh upProb
  rw [e]; field_simp
lemma raw_side_sum (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (hh : 0 < h) :
    rawHalf p q h = pairScale p q h * halfCount p q h := by
  let f := fun i : ℕ => traverse p h i * visit q h (h-i)
  have k : rawHalf p q h = ∑ i ∈ range (h+1), f i := by
    simp [sum_range_succ,f,rawHalf]
  have c : (range (h+1)).filter (fun i => ¬ i%2=0) =
      (range (h+1)).filter (fun i => i%2=1) := by
    ext; simp only [mem_filter,mem_range]; omega
  rw [k,←sum_filter_add_sum_filter_not (range (h+1)) (fun i => i%2=0),c]
  unfold f
  rw [raw_side hp hq hh,raw_side hp hq hh,halfCount,mul_add]
  norm_num [upProb]
lemma total_eq (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (hh : 0 < h) :
    rawTotal p q h = pairScale p q h * edgeCount p q h := by
  rw [rawTotal,raw_side_sum hp hq hh,raw_side_sum hq hp hh,edgeCount,mul_add,
    show pairScale q p h=pairScale p q h by unfold pairScale;ring]
def rawKernel (p q : ℝ) (h m r : ℕ) (rev : Bool) :=
  gridSum (h-m-(if rev then 1 else 0)) r
    (fun i => visit p h (if rev then h-i else i)) (fun i => visit q h (if rev then h-i else i))
lemma raw_eq (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (hh : 0 < h)
    (m r : ℕ) (rev : Bool) :
    rawKernel p q h m r rev = pairScale p q h * kernel p q h m r rev := by
  unfold rawKernel kernel gridSum
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [visit_eq hp hh,visit_eq hq hh,V,pairScale,mesh]
  field_simp
#print axioms total_eq
#print axioms raw_eq
end Corner.Mesh

end
end
-- Source module GreenRecurrence
section

open Finset
noncomputable section
namespace Corner.Mesh
def rawRemoval (p q : ℝ) (a : Phase) (W : Phase → ℕ → ℝ) (h m : ℕ) :=
  ∑ b : Phase, rawKernel p q h m (indexChild a b h m) (reverseChild a b h m)*W b m
def rawRemainder (p q : ℝ) (a : Phase) (W : Phase → ℕ → ℝ) (h : ℕ) :=
  rawTotal p q h - ∑ m ∈ range h, rawRemoval p q a W h m
def ExactDeletion (p q : Bias) (W : Phase → ℕ → ℝ) :=
  ∀ h : ℕ, 4 ≤ h → ∀ a : Phase,
    let x := phase p a.1
    let y := phase q a.2
    W a h = excursionMass x h * excursionMass y h * rawRemainder x y a W h
variable {W : Phase → ℕ → ℝ} {w : ℕ → ℝ} {p q : Bias}
lemma raw_remainder {x y : ℝ} (hp : 0 < x ∧ x < 1) (hq : 0 < y ∧ y < 1) {h : ℕ}
    (hh : 0 < h) (a : Phase) (W : Phase → ℕ → ℝ) :
    rawRemainder x y a W h = pairScale x y h * residualCount x y a W h := by
  rw [rawRemainder,total_eq hp hq hh,residualCount,mul_sub,mul_sum]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [rawRemoval,removed,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [raw_eq hp hq hh,mul_assoc]; rfl
theorem ExactDeletion.balance (d : ExactDeletion p q W) : Balance p q W := by
  intro h hh a
  have h0 : 0 < h := by omega
  have x := phase_ok p a.1
  have y := phase_ok q a.2
  rw [d h hh a,raw_remainder x y h0,normalized,phaseMass]
  linear_combination residualCount (phase p a.1) (phase q a.2) a W h * scale_cancels x y h0
theorem recurrence_of_deletion (s : SplitMass W w) (d : ExactDeletion p q W) :
    Rec w := scalar_recurrence s d.balance
theorem exponent_of_deletion (s : SplitMass W (pop p q)) (d : ExactDeletion p q W)
    (g : ¬surfaceOrder (pop p q)) :
    Scale (pop p q) (-(1+alpha)) (fun _ => True) :=
  scalar_height s d.balance g
#print axioms recurrence_of_deletion
#print axioms exponent_of_deletion
end Corner.Mesh

end
end
-- Source module ErasureLaw
section

open MeasureTheory Set
noncomputable section
namespace Corner
abbrev Bounds := Bool → ℤ
def linesOf (r t : Bounds) := {l : Line | r l.1 < l.2 ∧ l.2 ≤ t l.1}
def leap (r t j : ℤ) := if j ≤ r then j else j + (t-r)
def skip (r t : Bounds) (u : Line) : Line := (u.1,leap (r u.1) (t u.1) u.2)
def eraseLines (r t : Bounds) (w : Pattern) := w ∘ skip r t
variable {r t : Bounds}
lemma leap_inj {a c : ℤ} (k : a ≤ c) : Function.Injective (leap a c) := by
  intro x y h; unfold leap at h; split_ifs at h <;> omega
lemma skip_inj (k : r ≤ t) : Function.Injective (skip r t) := by
  rintro ⟨b,x⟩ ⟨d,y⟩ e
  simp only [skip,Prod.mk.injEq] at e
  obtain ⟨rfl,e⟩ := e
  rw [leap_inj (k b) e]
lemma skip_avoids (r t : Bounds) (i : Line) : skip r t i ∉ linesOf r t := by
  simp only [linesOf,mem_ofPred_eq,skip,leap]
  split <;> omega
lemma erase_meas (r t : Bounds) : Measurable (eraseLines r t) :=
  Measurable.of_eval fun i => measurable_pi_apply (skip r t i)
theorem erase_law (p q : Bias) (k : r ≤ t) :
    (law p q).map (eraseLines r t) = law p q := by
  classical
  let f : Line ↪ Line := ⟨_,skip_inj k⟩
  let g := Function.invFun f
  have li : Function.LeftInverse g f := Function.leftInverse_invFun f.injective
  apply Measure.eq_infinitePi (coin p q)
  intro s T m
  have e : eraseLines r t ⁻¹' Set.pi (s : Set Line) T =
      Set.pi (↑(s.map f) : Set Line) (fun j => T (g j)) := by
    ext w
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,Finset.mem_map]
    constructor
    · rintro h j ⟨i,hi,rfl⟩; rw [li i]; exact h i hi
    · intro h i hi
      have u := h (f i) ⟨i,hi,rfl⟩
      rw [li i] at u; exact u
  rw [Measure.map_apply (erase_meas _ _) (MeasurableSet.pi (Finset.countable_toSet _)
    (fun i _ => m i)),e,law,Measure.infinitePi_pi _ (fun i _ => m _),Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [li i]; rfl
theorem erase_independent (p q : Bias) (k : r ≤ t) {D E : Set Pattern}
    (m : MeasurableSet D) (n : MeasurableSet E) (u : depends D (linesOf r t)) :
    (law p q).real (D ∩ eraseLines r t ⁻¹' E) = (law p q).real D * (law p q).real E := by
  have h : depends (eraseLines r t ⁻¹' E) (linesOf r t)ᶜ := by
    intro w v e
    have l : eraseLines r t w = eraseLines r t v := funext fun j =>
      e (show skip r t j ∈ (linesOf r t)ᶜ from skip_avoids r t j)
    rw [mem_preimage,mem_preimage,l]
  rw [disjoint_factor p q m ((erase_meas r t) n) u h disjoint_compl_right]
  congr 1
  unfold Measure.real
  rw [←Measure.map_apply (erase_meas _ _) n,erase_law p q k]
#print axioms erase_independent
end Corner

end
end
-- Source module EraseWalk
section

namespace Corner
variable {w : Pattern} {d e m : ℤ} {r t : Bounds}
lemma walk_diff (w : Pattern) (d : ℤ) (b : Bool) (x : ℤ) :
    walk w d b x - walk w d b (x-1) = d*dx w b x := by
  unfold walk; rw [←mul_sub,alt_step]
lemma difference_induction {f g : ℤ → ℤ} {a j : ℤ} (l : a ≤ j)
    (e : ∀ i, a < i → i ≤ j → f i - f (i-1) = g i - g (i-1)) :
    f j - f a = g j - g a := by
  obtain ⟨n,eq⟩ : ∃ n : ℕ, j = a+n := ⟨(j-a).toNat,by omega⟩
  subst j
  induction n with
  | zero => simp
  | succ n ih =>
    have z := ih (by omega) (fun i hi hj => e i hi (by omega))
    have k := e _ (by omega) le_rfl
    rw [show a+((n+1:ℕ):ℤ)-1=a+n by omega] at k
    omega
lemma local_walk {v : Pattern} (E : Set.EqOn w v (linesOf r t)) (d : ℤ) (b : Bool)
    {j : ℤ} (l : r b ≤ j) (u : j ≤ t b) :
    walk w d b j - walk w d b (r b) = walk v d b j - walk v d b (r b) := by
  apply difference_induction l
  intro i hi hj
  have e : w (b,i) = v (b,i) := E (show (b,i) ∈ linesOf r t from ⟨hi,hj.trans u⟩)
  rw [walk_diff,walk_diff]
  simp [dx,e]
lemma Pair.period (k : Pair w e r t m) (b : Bool) :
    t b % 2 = r b % 2 := by
  have a := walk_parity k.1 w b (r b)
  have z := walk_parity k.1 w b (t b)
  rw [(k.2.2.2 b).2.1,a] at z; exact z.symm
lemma Pair.reset (k : Pair w e r t m) (d : ℤ) (b : Bool) :
    walk w d b (t b) = walk w d b (r b) := by
  have j := (k.2.2.2 b).2.1
  unfold walk at *
  have E : altitude w b (t b) = altitude w b (r b) := by
    rcases k.1 with rfl|rfl <;> omega
  rw [E]
lemma Pair.erase_walk (k : Pair w e r t m) (d : ℤ) (b : Bool) {a j : ℤ}
    (l : a ≤ r b) (h : a ≤ j) :
    walk (eraseLines r t w) d b j - walk (eraseLines r t w) d b a =
      walk w d b (leap (r b) (t b) j) - walk w d b a := by
  let g := fun i => walk w d b (leap (r b) (t b) i)
  have ga : g a = walk w d b a := by simp [g,leap,l]
  conv_rhs => rhs; rw [←ga]
  apply difference_induction (g:=g) h
  intro i _ _
  have e : walk w d b (leap (r b) (t b) (i-1)) =
      walk w d b (leap (r b) (t b) i - 1) := by
    by_cases u : i = r b+1
    · rw [u,show leap (r b) (t b) (r b+1-1) = r b by unfold leap; split <;> omega,
        show leap (r b) (t b) (r b+1) - 1 = t b by unfold leap; split <;> omega,k.reset]
    · congr 1; unfold leap; split_ifs <;> omega
  have y : leap (r b) (t b) i % 2 = i % 2 := by
    have := k.period b; unfold leap; split <;> omega
  unfold g
  rw [e,walk_diff,walk_diff]
  unfold dx
  rw [y]; rfl
#print axioms Pair.erase_walk
end Corner


end
-- Source module Splice
section


namespace Corner
set_option maxHeartbeats 900000
variable {w : Pattern} {d e h m : ℤ} {a r t : Bounds}
lemma splice_iff {X Y : ℤ → ℤ} {a c r t : ℤ} (ar : a < r) (rt : r < t) (tc : t < c)
    (jump : ∀ j, a ≤ j → Y j - Y a = X (leap r t j) - X a)
    (safe : ∀ j, r < j → j ≤ t → X a < X j ∧ X j ≤ X a+h ∧ (X j = X a+h → X r = X a+h)) :
    Exc X a c h ↔ Exc Y a (c-(t-r)) h := by
  have z := jump (c-(t-r)) (by omega)
  rw [show leap r t (c-(t-r))=c by unfold leap; split <;> omega] at z
  have go (j : ℤ) (l : a < j) (u : j < c-(t-r)) :
      a < leap r t j ∧ leap r t j < c := by unfold leap; split <;> omega
  have back (j : ℤ) (l : a < j) (u : j < c) (v : j ≤ r ∨ t < j) :
      ∃ i, a < i ∧ i < c-(t-r) ∧ leap r t i = j := by
    rcases v with v|v
    · exact ⟨j,l,by omega,by simp [leap,v]⟩
    · exact ⟨j-(t-r),by omega,by omega,by unfold leap; split <;> omega⟩
  constructor
  · rintro ⟨_,k,b,j,l,u,e⟩
    refine ⟨by omega,by omega,?_,?_⟩
    · intro i il iu
      have y := go i il iu
      have := b _ y.1 y.2
      have := jump i il.le
      omega
    · by_cases g : j ≤ r ∨ t < j
      · obtain ⟨i,il,iu,v⟩ := back j l u g
        have m := jump i il.le; rw [v] at m
        exact ⟨i,il,iu,by omega⟩
      · have p := (safe j (by omega) (by omega)).2.2 e
        have q := jump r ar.le; rw [show leap r t r = r by simp [leap]] at q
        exact ⟨r,ar,by omega,by omega⟩
  · rintro ⟨_,k,b,j,l,u,e⟩
    have y := go j l u
    have v := jump j l.le
    refine ⟨by omega,by omega,?_,_,y.1,y.2,by omega⟩
    intro i il iu
    by_cases g : i ≤ r ∨ t < i
    · obtain ⟨o,ol,ou,F⟩ := back i il iu g
      have M := jump o ol.le; rw [F] at M
      have := b o ol ou; omega
    · have := safe i (by omega) (by omega); omega

lemma Pair.safe (k : Pair w e r t m) (g : Child w d a h e r m) (b : Bool)
    (j : ℤ) (l : r b < j) (u : j ≤ t b) :
    walk w d b (a b) < walk w d b j ∧ walk w d b j ≤ walk w d b (a b)+h ∧
    (walk w d b j = walk w d b (a b)+h → walk w d b (r b) = walk w d b (a b)+h) := by
  obtain ⟨_,k0,k1,_⟩ := k.2.2.2 b
  have range : walk w e b (r b) ≤ walk w e b j ∧ walk w e b j ≤ walk w e b (r b)+m := by
    rcases u.eq_or_lt with rfl|z
    · have := k.2.2.1; omega
    · have := k1 j l z; omega
  have mh := k.2.2.1
  rcases g.2 with ⟨v,c,F⟩|⟨v,c,F⟩
  · have i := c b
    have s := c (!b)
    subst e
    unfold baseRise at *
    cases b <;> simp only [Bool.not_false,Bool.not_true] at * <;> omega
  · have i := c b
    subst e
    unfold baseRise at i
    simp only [walk,neg_mul] at range i ⊢
    omega
#print axioms splice_iff
#print axioms Pair.safe
end Corner


end
-- Source module LocalBox
section


open Set MeasureTheory
namespace Corner
variable {w v : Pattern} {e m : ℤ} {r t : Bounds} {s : Finset Site} {x : Site}
lemma loop_eq : Loop w s x ↔ component w x = ↑s := by
  constructor
  · exact fun l => Set.ext fun z => (l.mem z).symm
  · intro e
    have m (z : Site) : z ∈ s ↔ z ∈ component w x := by rw [e]; rfl
    refine ⟨?_,m⟩
    intro z hz y f
    obtain ⟨n,t⟩ := (m _).mp hz
    exact (m y).mpr ⟨n+1,Or.inr ⟨z,t,f⟩⟩
lemma loop_meas (s : Finset Site) (x : Site) : MeasurableSet {w | Loop w s x} := by
  simp only [loop_eq]; exact comp_exact x s
lemma spans_meas (r t : Bounds) (s : Finset Site) : MeasurableSet {w | Spans w r t s} := by
  rw [show {w | Spans w r t s} =
    (⋃ x : Site, {w | Loop w s x}) ∩ {_w : Pattern | ∃ f : Frame s, f.lo = r ∧ f.hi = t}
    by ext; simp [Spans]]
  exact (MeasurableSet.iUnion (loop_meas s)).inter (MeasurableSet.const _)
lemma Pair.transfer (p : Pair w e r t m) (g : EqOn w v (linesOf r t)) :
    Pair v e r t m := by
  refine ⟨p.1,p.2.1,p.2.2.1,?_⟩
  intro b
  obtain ⟨l,k,u,j,jl,jr,wj⟩ := p.2.2.2 b
  have h := local_walk g e b (show r b ≤ t b by omega) le_rfl
  refine ⟨l,by omega,?_,j,jl,jr,?_⟩
  · intro i il ir
    have := local_walk g e b il.le ir.le
    have := u i il ir
    omega
  · have := local_walk g e b jl.le jr.le
    omega
lemma Loop.transfer (p : Loop w s x) (e : ∀ z ∈ s, ∀ y, edge w z y ↔ edge v z y) :
    Loop v s x := by
  have hv : closed v s := fun z hz y t => p.hc z hz y ((e _ hz _).mpr t)
  have le {z : Site} (n : ℕ) (u : reach w x n z) : reach v x n z := by
    induction n generalizing z with
    | zero => exact u
    | succ n ih =>
      rcases u with g|⟨y,hy,m⟩
      · exact Or.inl (ih g)
      · exact Or.inr ⟨y,ih hy,(e y ((p.mem _).mpr ⟨n,hy⟩) z).mp m⟩
  refine ⟨hv,fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨n,h⟩ := (p.mem _).mp hz
    exact ⟨n,le n h⟩
  · rintro ⟨n,h⟩
    induction n generalizing z with
    | zero => change z=x at h; subst z; exact (p.mem _).mpr (self _ _)
    | succ n ih =>
      rcases h with g|⟨y,hy,m⟩
      · exact ih _ g
      · exact hv y (ih _ hy) z m
lemma spans_transfer (p : Spans w r t s) (g : EqOn w v (linesOf r t)) : Spans v r t s := by
  obtain ⟨⟨o,l⟩,f,rfl,rfl⟩ := p
  refine ⟨⟨o,l.transfer ?_⟩,f,rfl,rfl⟩
  intro z hz y
  have i := g (show (true,z.1) ∈ linesOf f.lo f.hi from f.inside z hz true)
  have j := g (show (false,z.2) ∈ linesOf f.lo f.hi from f.inside z hz false)
  simp only [edge,vertical,horizontal,i,j]
def boxEvent (e m : ℤ) (r t : Bounds) (s : Finset Site) :=
  {w : Pattern | Pair w e r t m ∧ Spans w r t s}
theorem box_dep (e m : ℤ) (r t : Bounds) (s : Finset Site) :
    depends (boxEvent e m r t s) (linesOf r t) := by
  intro w v g
  exact ⟨fun h => ⟨h.1.transfer g,spans_transfer h.2 g⟩,
    fun h => ⟨h.1.transfer g.symm,spans_transfer h.2 g.symm⟩⟩
lemma walk_meas (b : Bool) (e j : ℤ) : Measurable (fun w => walk w e b j) :=
  measurable_const.mul (altitude_meas b j)
lemma fixed_exc_meas (b : Bool) (e a c m : ℤ) :
    MeasurableSet {w | Exc (walk w e b) a c m} := by
  have M := walk_meas b e
  simp only [Exc,ofPred_and,ofPred_forall,ofPred_exists,imp_iff_not_or,ofPred_or]
  refine (MeasurableSet.const _).inter ((measurableSet_eq_fun (M c) (M a)).inter
    ((MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iUnion fun j => ?_)))
  · exact (MeasurableSet.iInter fun _ => MeasurableSet.const _).union
      ((MeasurableSet.iInter fun _ => MeasurableSet.const _).union
      ((measurableSet_lt (M a) (M j)).inter (measurableSet_le (M j) ((M a).add measurable_const))))
  · exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_eq_fun (M j) ((M a).add measurable_const)))
lemma box_meas (e m : ℤ) (r t : Bounds) (s : Finset Site) : MeasurableSet (boxEvent e m r t s) := by
  change MeasurableSet ({w | Pair w e r t m} ∩ {w | Spans w r t s})
  refine MeasurableSet.inter ?_ (spans_meas ..)
  rw [show {w | Pair w e r t m} =
      {_w : Pattern | (e=1 ∨ e= -1) ∧ compatible e r m ∧ 0 < m} ∩
      ⋂ b, {w | Exc (walk w e b) (r b) (t b) m} by ext; simp [Pair,and_assoc]]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun _ => fixed_exc_meas ..)
#print axioms box_dep
#print axioms box_meas
end Corner


end
-- Source module Marked
section

open MeasureTheory Set
namespace Corner
def permitted (d h e m : ℤ) (i : Bounds) :=
  m < h ∧ ((e = d ∧ (∀ b, 1 ≤ i b) ∧ i true+i false = h-m) ∨
    (e = -d ∧ (∀ b, m < i b ∧ i b ≤ h) ∧ i true+i false = h+1+m))
def mark (b : Bool) (d h a r i : ℤ) := { w : Pattern |
  (walk w d b r - walk w d b a = i) ∧ ∃ c, r < c ∧ Exc (walk w d b) a c h }
def marks (d h : ℤ) (a r i : Bounds) :=
  mark true d h (a true) (r true) (i true) ∩ mark false d h (a false) (r false) (i false)
def containsAt (d h : ℤ) (a r t i : Bounds) := {w : Pattern |
  baseRise w d a r = i ∧ ∀ b, ∃ c, t b < c ∧ Exc (walk w d b) (a b) c h}
lemma mark_meas (b : Bool) (d h a r i : ℤ) : MeasurableSet (mark b d h a r i) := by
  simp only [mark,ofPred_and,ofPred_exists]
  exact (measurableSet_eq_fun ((walk_meas b d r).sub (walk_meas b d a)) measurable_const).inter
    (MeasurableSet.iUnion fun c => (MeasurableSet.const _).inter (fixed_exc_meas ..))
lemma mark_dep (b : Bool) (d h a r i : ℤ) : depends (mark b d h a r i) (band b) := by
  intro w v e
  have k (x : ℤ) : walk w d b x = walk v d b x := by
    have t (u : Bool) (n : ℕ) : trail w (b,u) n = trail v (b,u) n := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold increment
      rw [e (show line (b,u) j ∈ band b from rfl)]
    simp only [walk,altitude,t]
  simp only [mark,mem_ofPred_eq,funext k]
lemma marks_iff {w : Pattern} {d h : ℤ} {a r i : Bounds} :
    w ∈ marks d h a r i ↔ w ∈ containsAt d h a r r i := by
  simp only [marks,mark,mem_inter_iff,mem_ofPred_eq,containsAt,funext_iff,Bool.forall_bool,
    baseRise]
  tauto
variable {w : Pattern} {d h e m : ℤ} {a r t i : Bounds}
lemma Pair.splice_marks (k : Pair w e r t m) (g : permitted d h e m i)
    (l : ∀ b, a b < r b) :
    w ∈ containsAt d h a r t i ↔ eraseLines r t w ∈ marks d h a r i := by
  rw [marks_iff]
  have y : baseRise (eraseLines r t w) d a r = baseRise w d a r := by
    funext b
    unfold baseRise
    rw [k.erase_walk d b (l b).le (l b).le,show leap (r b) (t b) (r b)=r b by simp [leap]]
  simp only [containsAt,mem_ofPred_eq,y]
  refine and_congr_right fun u => forall_congr' fun b => ?_
  have C : Child w d a h e r m := by unfold Child; rw [u]; exact g
  have v := (k.2.2.2 b).1
  have S (c : ℤ) (tc : t b < c) := splice_iff (l b) (by omega : r b < t b) tc
    (fun j hj => k.erase_walk d b (l b).le hj) (k.safe C b)
  constructor
  · rintro ⟨c,j,E⟩; exact ⟨_,by omega,(S c j).mp E⟩
  · rintro ⟨c,j,E⟩
    refine ⟨c+(t b-r b),by omega,(S _ (by omega)).mpr ?_⟩
    rw [add_sub_cancel_right]; exact E
theorem marked_deletion (p q : Bias) (s : Finset Site) (g : permitted d h e m i)
    (l : ∀ b, a b < r b) :
    (law p q).real (boxEvent e m r t s ∩ containsAt d h a r t i) =
    (law p q).real (boxEvent e m r t s) *
      ((law p q).real (mark true d h (a true) (r true) (i true)) *
       (law p q).real (mark false d h (a false) (r false) (i false))) := by
  by_cases hrt : r ≤ t
  · have E : boxEvent e m r t s ∩ containsAt d h a r t i =
        boxEvent e m r t s ∩ eraseLines r t ⁻¹' marks d h a r i := by
      ext z
      exact and_congr_right fun b => Pair.splice_marks b.1 g l
    have dis : Disjoint (band true) (band false) := Set.disjoint_left.mpr
      fun j u v => (by decide : true ≠ false) ((show j.1 = true from u).symm.trans v)
    rw [E,marks,erase_independent p q hrt (box_meas ..) ((mark_meas ..).inter (mark_meas ..))
      (box_dep e m r t s)]
    rw [disjoint_factor p q (mark_meas ..) (mark_meas ..) (mark_dep true d h _ _ _)
      (mark_dep false d h _ _ _) dis]
  · have E : boxEvent e m r t s = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun z hz => hrt (fun b => ?_)
      exact le_trans (Int.le_add_one (le_refl _)) (hz.1.2.2.2 b).1.le
    simp [E]
#print axioms marked_deletion
end Corner


end
-- Source module Descent
section

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Corner
def fallAt (b : Bool) (d H x i : ℤ) (n : ℕ) := {w : Pattern |
  walk w d b (x+n) = walk w d b x-i ∧
    ∀ j, x ≤ j → j < x+n →
      walk w d b x-i < walk w d b j ∧ walk w d b j < walk w d b x-i+H}
def fall (b : Bool) (d H x i : ℤ) := ⋃ n, fallAt b d H x i n
variable {w : Pattern} {b : Bool} {d H x i : ℤ} {n : ℕ}
lemma fallAt_meas (b : Bool) (d H x i : ℤ) (n : ℕ) :
    MeasurableSet (fallAt b d H x i n) := by
  have m := walk_meas b d
  simp only [fallAt,ofPred_and,ofPred_forall,imp_iff_not_or,ofPred_or]
  refine (measurableSet_eq_fun (m _) ((m _).sub measurable_const)).inter
    (MeasurableSet.iInter fun j => ?_)
  exact (MeasurableSet.iInter fun _ => MeasurableSet.const _).union
    ((MeasurableSet.iInter fun _ => MeasurableSet.const _).union
    ((measurableSet_lt ((m _).sub measurable_const) (m j)).inter
      (measurableSet_lt (m j) (((m _).sub measurable_const).add measurable_const))))
lemma fall_meas (b : Bool) (d H x i : ℤ) : MeasurableSet (fall b d H x i) :=
  MeasurableSet.iUnion (fallAt_meas b d H x i)
lemma fall_time {k : ℕ} (a : w ∈ fallAt b d H x i n) (c : w ∈ fallAt b d H x i k) :
    n = k := by
  obtain ⟨t,u⟩ := a
  obtain ⟨e,f⟩ := c
  rcases lt_trichotomy n k with l|l|l
  · have := f (x+n) (by omega) (by omega); omega
  · exact l
  · have := u (x+k) (by omega) (by omega); omega
lemma fall_parity (hd : d=1 ∨ d= -1) (a : w ∈ fallAt b d H x i n) :
    (n:ℤ)%2=i%2 := by
  have j := walk_parity hd w b (x+n)
  have k := walk_parity hd w b x
  rw [a.1] at j; omega
lemma fall_iff (hd : d=1 ∨ d= -1) (_hh : 0 < H) (hi : 0 ≤ i) :
    w ∈ fall b d H x i ↔ ∃ j, x ≤ j ∧ walk w d b j ≤ walk w d b x-i ∧
      ∀ k, x ≤ k → k < j → walk w d b k < walk w d b x-i+H := by
  classical
  rw [fall,mem_iUnion]
  constructor
  · rintro ⟨n,e,u⟩
    exact ⟨x+n,by omega,e.le,fun k a b => (u k a b).2⟩
  · rintro ⟨j,l,f,u⟩
    have h : ∃ n : ℕ, walk w d b (x+n) ≤ walk w d b x-i :=
      ⟨(j-x).toNat,by rwa [show x+↑(j-x).toNat=j by omega]⟩
    let t := x + ↑(Nat.find h)
    have a : x ≤ t := by unfold t; omega
    have z : t ≤ j := by
      have := Nat.find_min' h (m:=(j-x).toNat) (by rwa [show x+↑(j-x).toNat=j by omega])
      unfold t; omega
    have before (k : ℤ) (kl : x ≤ k) (ku : k < t) : walk w d b x-i < walk w d b k := by
      have p := Nat.find_min h (m:=(k-x).toNat) (by unfold t at ku; omega)
      rw [show x+↑(k-x).toNat=k by omega] at p
      omega
    have endpt : walk w d b t = walk w d b x-i := by
      have q : walk w d b t ≤ walk w d b x-i := Nat.find_spec h
      rcases a.eq_or_lt with e|e
      · rw [e] at q ⊢; omega
      · have := before (t-1) (by omega) (by omega)
        have := walk_step hd w b t; omega
    exact ⟨Nat.find h,endpt,fun k kl ku => ⟨before k kl ku,u k kl (lt_of_lt_of_le ku z)⟩⟩
lemma fall_union (hd : d=1 ∨ d= -1) (hh : 0 < H) (hi : 0 ≤ i) (x : ℤ) (b : Bool) :
    fall b d H x i = ⋃ n, advance b (-d) H n x (H-i) := by
  ext w
  have e (t : ℕ) : w ∈ advance b (-d) H t x (H-i) ↔
      ∃ j, x ≤ j ∧ j ≤ x + (t:ℤ) ∧ walk w d b j ≤ walk w d b x-i ∧
        ∀ k, x ≤ k → k < j → walk w d b k < walk w d b x-i+H := by
    have k := advance_iff (w:=w) (b:=b) (d:= -d) hh t x (walk w (-d) b x-(H-i))
    rw [sub_sub_cancel] at k
    rw [k]
    simp only [walk,neg_mul]
    exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (by omega) (forall_congr' fun k =>
        imp_congr_right fun _ => imp_congr_right fun _ => by omega)))
  rw [fall_iff hd hh hi,mem_iUnion]
  simp only [e]
  exact ⟨fun ⟨j,l,v,u⟩ => ⟨(j-x).toNat,j,l,by omega,v,u⟩,fun ⟨_,j,l,_,v,u⟩ => ⟨j,l,v,u⟩⟩
#print axioms fall_union
end Corner

end
end
-- Source module DescentMass
section

open Set MeasureTheory Filter
open scoped Topology Function
noncomputable section
namespace Corner
variable {d H i a x : ℤ}
def ruin (p : ℝ) (H i : ℤ) := 1-resistance p i/resistance p H
lemma effective_reflect (p q : Bias) (b : Bool) (hd : d=1 ∨ d= -1)
    (par : (x-i)%2=a%2) (H : ℤ) :
    effective p q b (-d) (x-(H-i)) =
      if H%2=0 then 1-effective p q b d a else effective p q b d a := by
  unfold effective; split_ifs <;> first | omega | ring
lemma res_reflect (p : ℝ) (H i : ℤ) :
    resistance (if H%2=0 then 1-p else p) (H-i) =
      resistance p H - resistance p i := by
  unfold resistance; push_cast; split_ifs <;> first | omega | ring
lemma advance_limit (p q : Bias) (b : Bool) (d H x i : ℤ) (hd : d=1 ∨ d= -1)
    (hh : 0 < H) (hi : 0 ≤ i) (hu : i ≤ H) :
    (law p q).real (⋃ t, advance b d H t x i) =
      resistance (effective p q b d (x-i)) i / resistance (effective p q b d (x-i)) H := by
  have e (t : ℕ) : (law p q).real (advance b d H t x i) =
      success (effective p q b d (x-i)) H t i := by
    simpa [Pins.area,Pins.blank] using advance_mass p q hd H t
      (s:=Pins.blank) (a:=x) (b:=b) (by simp [ahead,Pins.blank]) i
  have m : Monotone (fun t => advance b d H t x i) :=
    monotone_nat_of_le_succ (advance_inc b d H x i)
  have L := tendsto_measure_iUnion_atTop (μ:=law p q) m
  have L' : Tendsto (fun t => (law p q).real (advance b d H t x i)) atTop
      (𝓝 ((law p q).real (⋃ t, advance b d H t x i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp L
  simp only [e] at L'
  exact tendsto_nhds_unique L' (success_limit (effective_ok ..) hh hi hu)
theorem fall_mass (p q : Bias) (b : Bool) (hd : d=1 ∨ d= -1) (hh : 0 < H) (hi : 0 ≤ i)
    (hu : i ≤ H) (par : (x-i)%2=a%2) :
    (law p q).real (fall b d H x i) = ruin (effective p q b d a) H i := by
  rw [fall_union hd hh hi,advance_limit p q _ _ _ _ _ (by omega) hh (by omega) (by omega),
    effective_reflect p q b hd par,res_reflect,ruin]
  have g := res_reflect (effective p q b d a) H 0
  rw [sub_zero,resistance_zero,sub_zero] at g
  rw [g,sub_div,div_self (resistance_pos (effective_ok ..) hh).ne']
lemma fall_hasSum (p q : Bias) (b : Bool) (hd : d=1 ∨ d= -1) (hh : 0 < H) (hi : 0 ≤ i)
    (hu : i ≤ H) (par : (x-i)%2=a%2) :
    HasSum (fun n => (law p q).real (fallAt b d H x i n)) (ruin (effective p q b d a) H i) := by
  have dis : Pairwise (Disjoint on fallAt b d H x i) :=
    fun _ _ e => Set.disjoint_left.mpr fun _ u v => e (fall_time u v)
  have t := measure_iUnion (μ:=law p q) dis (fallAt_meas b d H x i)
  have s := ENNReal.hasSum_toReal (ne_of_eq_of_ne t.symm (measure_ne_top _ _))
  rw [←ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),←t] at s
  rw [←fall_mass p q b hd hh hi hu par]
  exact s
#print axioms fall_hasSum
end Corner

end
end
-- Source module Reversed
section

open Set MeasureTheory
noncomputable section
namespace Corner
variable {w : Pattern} {d H i a x : ℤ} {b : Bool} {n : ℕ}
def ascent (b : Bool) (d H a i : ℤ) (n : ℕ) := {w : Pattern |
  walk w d b (a+n) = walk w d b a+i ∧
  ∀ j, a < j → j ≤ a+n → walk w d b a < walk w d b j ∧ walk w d b j < walk w d b a+H}
lemma ascend_meas (b : Bool) (d H a i : ℤ) (n : ℕ) : MeasurableSet (ascent b d H a i n) := by
  have m := walk_meas b d
  simp only [ascent,ofPred_and,ofPred_forall,imp_iff_not_or,ofPred_or]
  refine (measurableSet_eq_fun (m _) ((m _).add measurable_const)).inter
    (MeasurableSet.iInter fun j => ?_)
  exact (MeasurableSet.iInter fun _ => MeasurableSet.const _).union
    ((MeasurableSet.iInter fun _ => MeasurableSet.const _).union
      ((measurableSet_lt (m a) (m j)).inter (measurableSet_lt (m j) ((m a).add measurable_const))))
lemma ascend_parity (hd : d=1 ∨ d= -1) (t : w ∈ ascent b d H a i n) :
    (n:ℤ)%2 = i%2 := by
  have j := walk_parity hd w b (a+n)
  have k := walk_parity hd w b a
  rw [t.1] at j; omega
lemma reflect_walk (w : Pattern) (b : Bool) (d y : ℤ) (hy : y%2 = 1) {j : ℤ} (hj : x ≤ j) :
    walk (pull (y,y) w) d b j - walk (pull (y,y) w) d b x =
      walk w d b (y-1-j) - walk w d b (y-1-x) := by
  apply difference_induction (g:=fun s => walk w d b (y-1-s)) hj
  intro t _ _
  have i : pull (y,y) w (b,t) = w (b,y-t) := by
    simp [pull,relabel,shift,hy]
  rw [walk_diff,show y-1-t=y-t-1 by omega, show y-1-(t-1)=y-t by omega]
  have f := walk_diff w d b (y-t)
  have m : dx (pull (y,y) w) b t = -dx w b (y-t) := by
    unfold dx; rw [i]; split_ifs <;> omega
  rw [m,mul_neg]; omega
lemma reversed_event (b : Bool) (d H a i : ℤ) (n : ℕ) (pn : (n:ℤ)%2=i%2) :
    let y := a+n+(a+i)+1
    ascent b d H a i n = pull (y,y) ⁻¹' fallAt b d H (a+i) i n := by
  intro y
  ext w
  let F := walk (pull (y,y) w) d b
  let G := walk w d b
  have y1 : y%2=1 := by unfold y; omega
  have t (j : ℤ) (hj : a+i ≤ j) :
      F j - F (a+i) = G (y-1-j)-G (a+n) := by
    have e := reflect_walk w b d y y1 hj
    rw [show y-1-(a+i)=a+n by unfold y; omega] at e
    exact e
  have e := t (a+i+n) (by omega)
  rw [show y-1-(a+i+n)=a by unfold y; omega] at e
  simp only [mem_preimage,fallAt,ascent,mem_ofPred_eq]
  unfold F G at *
  constructor
  · rintro ⟨m,g⟩
    refine ⟨by omega,?_⟩
    intro j jl jr
    have := t j jl
    have := g (y-1-j) (by unfold y; omega) (by unfold y; omega)
    omega
  · rintro ⟨m,g⟩
    refine ⟨by omega,?_⟩
    intro j jl jr
    have l : a+i ≤ y-1-j := by unfold y; omega
    have u := t (y-1-j) l
    rw [show y-1-(y-1-j)=j by omega] at u
    have := g _ l (by unfold y; omega)
    omega
theorem ascent_mass (p q : Bias) (hd : d=1 ∨ d= -1) (b : Bool) (H a i : ℤ) (n : ℕ) :
    (law p q).real (ascent b d H a i n) = (law p q).real (fallAt b d H (a+i) i n) := by
  by_cases u : (n:ℤ)%2 = i%2
  · rw [reversed_event b d H a i n u]
    unfold Measure.real
    rw [←Measure.map_apply (pull_meas _) (fallAt_meas ..),law_pull]
  · have e : ascent b d H a i n = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => u (ascend_parity hd h)
    have f : fallAt b d H (a+i) i n = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => u (fall_parity hd h)
    rw [e,f]
#print axioms ascent_mass
end Corner

end
end
-- Source module Bridges
section

open Set MeasureTheory
noncomputable section
namespace Corner
variable {w v : Pattern} {d H a i x : ℤ} {b : Bool} {n : ℕ}
def pastLines (b : Bool) (x : ℤ) := {l : Line | l.1=b ∧ l.2 ≤ x}
def futureLines (b : Bool) (x : ℤ) := {l : Line | l.1=b ∧ x < l.2}
lemma walk_on {j : ℤ} (hj : a ≤ j) (d : ℤ)
    (t : ∀ y, a < y → y ≤ j → w (b,y) = v (b,y)) :
    walk w d b j - walk w d b a = walk v d b j - walk v d b a := by
  apply difference_induction hj
  intro y l u
  rw [walk_diff,walk_diff]
  simp only [dx,t y l u]
lemma ascent_dep (b : Bool) (d H a i : ℤ) (n : ℕ) :
    depends (ascent b d H a i n) (pastLines b (a+n)) := by
  intro w v e
  have h (j : ℤ) (l : a ≤ j) (u : j ≤ a+n) :=
    walk_on (w:=w) (v:=v) (b:=b) l d (fun y _ k => e (show (b,y) ∈ pastLines b (a+n)
      from ⟨rfl,k.trans u⟩))
  have r := h _ (by omega) le_rfl
  simp only [ascent,mem_ofPred_eq]
  refine and_congr (by omega) (forall_congr' fun j =>
    imp_congr_right fun l => imp_congr_right fun u => ?_)
  have := h j l.le u; omega
lemma fall_dep (b : Bool) (d H x i : ℤ) :
    depends (fall b d H x i) (futureLines b x) := by
  intro w v e
  have h (j : ℤ) (l : x ≤ j) :=
    walk_on (w:=w) (v:=v) (b:=b) l d (fun y k _ => e (show (b,y) ∈ futureLines b x
      from ⟨rfl,k⟩))
  simp only [fall,mem_iUnion,fallAt,mem_ofPred_eq]
  refine exists_congr fun n => ?_
  have r := h (x+n) (by omega)
  refine and_congr (by omega) (forall_congr' fun j =>
    imp_congr_right fun l => imp_congr_right fun _ => ?_)
  have := h j l; omega
def bridge (b : Bool) (d H a i : ℤ) (n : ℕ) :=
  ascent b d H a i n ∩ fall b d H (a+n) i
lemma bridge_sum (p q : Bias) (b : Bool) (a : ℤ) (hd : d=1 ∨ d= -1) (hh : 0 < H)
    (hi : 0 ≤ i) (hu : i ≤ H) :
    HasSum (fun n => (law p q).real (bridge b d H a i n)) (ruin (effective p q b d a) H i ^ 2) := by
  have h := fall_hasSum p q b hd hh hi hu (by simp : (a+i-i)%2=a%2)
  rw [sq]
  refine (h.mul_right _).congr_fun ?_
  intro n
  have D : Disjoint (pastLines b (a+n)) (futureLines b (a+n)) :=
    Set.disjoint_left.mpr fun _ u v => v.2.not_ge u.2
  rw [bridge,disjoint_factor p q (ascend_meas ..) (fall_meas ..) (ascent_dep b d H a i n)
      (fall_dep b d H (a+n) i) D, ←ascent_mass p q hd]
  by_cases t : (n:ℤ)%2=i%2
  · rw [fall_mass p q b hd hh hi hu (show (a+n-i)%2=a%2 by omega)]
  · have z : ascent b d H a i n = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => t (ascend_parity hd h)
    simp [z]
#print axioms bridge_sum
end Corner

end
end
-- Source module VisitFormula
section


open Set MeasureTheory
noncomputable section
namespace Corner
variable {w : Pattern} {d H a i x : ℤ} {b : Bool} {n : ℕ}
def envelope (X : ℤ → ℤ) (a c H : ℤ) :=
  X c = X a ∧ ∀ j, a < j → j < c → X a < X j ∧ X j < X a+H
lemma bridge_iff (hi : 0 < i) : w ∈ bridge b d H a i n ↔
    walk w d b (a+n) - walk w d b a = i ∧
    ∃ c, a+n < c ∧ envelope (walk w d b) a c H := by
  constructor
  · rintro ⟨⟨l,u⟩,t⟩
    obtain ⟨m,v,r⟩ := mem_iUnion.mp t
    have z : m ≠ 0 := by
      intro k; subst m
      rw [Nat.cast_zero,add_zero] at v
      omega
    refine ⟨by omega,a+n+m,by omega,by omega,?_⟩
    intro j jl jr
    by_cases e : j ≤ a+n
    · exact u _ jl e
    · have := r j (by omega) jr; omega
  · rintro ⟨e,c,l,k,u⟩
    have t : a < a+n := by
      by_contra! h
      rw [show a+(n:ℤ) = a by omega] at e
      omega
    refine ⟨⟨by omega,fun j jl jr => u _ jl (by omega)⟩,mem_iUnion.mpr
      ⟨(c-(a+n)).toNat,?_,?_⟩⟩
    · rw [show a+↑n+↑(c-(a+↑n)).toNat=c by omega]; omega
    · intro j jl jr
      have := u j (by omega) (by omega); omega
lemma bridge_mono (hi : 0 < i) :
    bridge b d H a i n ⊆ bridge b d (H+1) a i n := by
  intro w hw
  obtain ⟨e,c,l,k,u⟩ := (bridge_iff hi).mp hw
  refine (bridge_iff hi).mpr ⟨e,c,l,k,?_⟩
  intro j jl jr; have := u j jl jr; omega
lemma bridge_meas (b : Bool) (d H a i : ℤ) (n : ℕ) : MeasurableSet (bridge b d H a i n) :=
  (ascend_meas ..).inter (fall_meas ..)
lemma mark_eq (hi : 0 < i) (b : Bool) (d H a : ℤ) (n : ℕ) :
    mark b d H a (a+n) i = bridge b d (H+1) a i n \ bridge b d H a i n := by
  ext w
  rw [mem_sdiff,bridge_iff hi,bridge_iff hi]
  constructor
  · rintro ⟨e,c,l,u,k,z,j,jl,jr,f⟩
    refine ⟨⟨e,c,l,k,fun y yl yr => by have := z y yl yr; omega⟩,?_⟩
    rintro ⟨_,t,tl,q,r⟩
    rcases lt_or_ge j t with jt|jt
    · have := r j jl jt; omega
    · have := z t (by omega) (by omega); omega
  · rintro ⟨⟨e,c,l,k,z⟩,u⟩
    have t : a < a+n := by
      by_contra! h; rw [show a+(n:ℤ)=a by omega] at e; omega
    refine ⟨e,c,l,by omega,k,fun y yl yr => by have := z y yl yr; omega,?_⟩
    by_contra! v
    apply u
    refine ⟨e,c,l,k,?_⟩
    intro j jl jr; have := v j jl jr; have := z j jl jr; omega
lemma ruin_diff (p : ℝ) (hp : 0 < p ∧ p < 1) {H : ℕ} (_hh : 0 < H) (i : ℕ) :
    ruin p (H+1) i ^ 2 - ruin p H i ^ 2 = excursionMass p H * Mesh.visit p H i := by
  have t := flux_pos hp
  unfold ruin excursionMass Mesh.visit
  dsimp only
  field_simp
  ring
theorem visit_mass (p q : Bias) (b : Bool) (a : ℤ) (hd : d=1 ∨ d= -1) {H i : ℕ}
    (hi : 0 < i) (hu : i ≤ H) :
    HasSum (fun n : ℕ => (law p q).real (mark b d H a (a+n) i))
      (excursionMass (effective p q b d a) H * Mesh.visit (effective p q b d a) H i) := by
  have z : 0 < (i:ℤ) := by omega
  rw [←ruin_diff _ (effective_ok ..) (show 0 < H by omega)]
  refine ((bridge_sum p q b a hd (by omega : 0 < (H:ℤ)+1) z.le (by omega)).sub
    (bridge_sum p q b a hd (by omega : 0 < (H:ℤ)) z.le (by omega))).congr_fun ?_
  intro n
  rw [mark_eq z,measureReal_sdiff (bridge_mono z) (bridge_meas ..)]
#print axioms visit_mass
end Corner

end
end
-- Source module Tonelli
section

open MeasureTheory Set
open scoped Function
namespace Corner
lemma joint_sum {α β : Type} {F : α × β → ℝ} {g : α → ℝ} {a : ℝ}
    (p : 0 ≤ F) (r : ∀ i, HasSum (fun j => F (i,j)) (g i)) (h : HasSum g a) :
    HasSum F a := by
  have t : (fun i => ∑' j, F (i,j)) = g := funext fun i => (r i).tsum_eq
  have s := (summable_prod_of_nonneg p).mpr ⟨fun i => (r i).summable,by rw [t]; exact h.summable⟩
  have e := s.tsum_prod
  rw [show ∑' i, ∑' j, F (i,j) = a by change ∑' i, (fun i => ∑' j, F (i,j)) i = a;
                                       rw [t]; exact h.tsum_eq] at e
  exact e ▸ s.hasSum
lemma swap_sum {α β : Type} {F : α → β → ℝ} {g : α → ℝ} {h : β → ℝ} {a : ℝ}
    (p : ∀ i j, 0 ≤ F i j) (r : ∀ i, HasSum (F i) (g i)) (s : ∀ j, HasSum (fun i => F i j) (h j))
    (t : HasSum g a) : HasSum h a := by
  have z : HasSum (Function.uncurry F) a := joint_sum (fun x => p x.1 x.2) r t
  have k : HasSum (fun x : β × α => F x.2 x.1) a :=
    (Equiv.prodComm β α).hasSum_iff.mpr z
  exact k.prod_fiberwise s
lemma event_sum {ι : Type} [Countable ι] (p q : Bias) {E : ι → Set Pattern}
    (m : ∀ i, MeasurableSet (E i)) (dis : Pairwise (Disjoint on E)) :
    HasSum (fun i => (law p q).real (E i)) ((law p q).real (⋃ i,E i)) := by
  have t := measure_iUnion (μ:=law p q) dis m
  have s := ENNReal.hasSum_toReal (ne_of_eq_of_ne t.symm (measure_ne_top _ _))
  rw [←ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),←t] at s
  exact s
lemma Exc.finish {X : ℤ → ℤ} {a c d h k : ℤ}
    (p : Exc X a c h) (q : Exc X a d k) : c=d := by
  have u := p.1
  have v := q.1
  rcases lt_trichotomy c d with r|r|r
  · exact ((q.2.2.1 c (by omega) r).1.ne p.2.1.symm).elim
  · exact r
  · exact ((p.2.2.1 d (by omega) r).1.ne q.2.1.symm).elim
end Corner


end
-- Source module VisitTimes
section

open Set MeasureTheory
open scoped Function
noncomputable section
namespace Corner
def single (b : Bool) (d H a c : ℤ) := {w : Pattern | Exc (walk w d b) a c H}
def atVisit (b : Bool) (d H a c i j : ℤ) := single b d H a c ∩
  {w : Pattern | a < j ∧ j < c ∧ walk w d b j - walk w d b a = i}
def visitCount (w : Pattern) (b : Bool) (d a c i : ℤ) :=
  ((Finset.Ioo a c).filter (fun j => walk w d b j - walk w d b a = i)).card
def visitMean (p q : Bias) (b : Bool) (d H a c i : ℤ) :=
  ∑ j ∈ Finset.Ioo a c, (law p q).real (atVisit b d H a c i j)
lemma single_sum (p q : Bias) (b : Bool) (a : ℤ) {d H : ℤ} (hd : d=1 ∨ d= -1) (hh : 0 < H) :
    HasSum (fun c => (law p q).real (single b d H a c))
      (excursionMass (effective p q b d a) H) := by
  have e : (⋃ c, single b d H a c) = excursionEvent b d H a := by
    ext; simp [single,excursionEvent]
  rw [←excursion_probability p q hd hh b a,←e]
  exact event_sum p q (fun _ => fixed_exc_meas ..) (fun _ _ z =>
    Set.disjoint_left.mpr fun _ x y => z (Exc.finish x y))
lemma atVisit_meas (b : Bool) (d H a c i j : ℤ) : MeasurableSet (atVisit b d H a c i j) := by
  simp only [atVisit,single,ofPred_and]
  exact (fixed_exc_meas ..).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_eq_fun ((walk_meas b d j).sub (walk_meas b d a)) measurable_const)))
lemma visit_over_time (p q : Bias) (b : Bool) (d H a c i : ℤ) :
    HasSum (fun j => (law p q).real (atVisit b d H a c i j)) (visitMean p q b d H a c i) := by
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have e : atVisit b d H a c i j = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => hj (Finset.mem_Ioo.mpr ⟨h.2.1,h.2.2.1⟩)
  simp [e]
lemma visit_over_end (p q : Bias) (b : Bool) (d H a i j : ℤ) :
    HasSum (fun c => (law p q).real (atVisit b d H a c i j))
      (if a < j then (law p q).real (mark b d H a j i) else 0) := by
  have k := event_sum p q (E:=fun c => atVisit b d H a c i j) (fun _ => atVisit_meas ..)
    (fun _ _ z => Set.disjoint_left.mpr fun _ x y => z (Exc.finish x.1 y.1))
  split
  next e =>
    have u : (⋃ c, atVisit b d H a c i j) = mark b d H a j i := by
      ext w
      rw [mem_iUnion]
      exact ⟨fun ⟨c,r,_,s,t⟩ => ⟨t,c,s,r⟩,fun ⟨t,c,s,r⟩ => ⟨c,r,e,s,t⟩⟩
    rw [u] at k; exact k
  next e =>
    have u : (⋃ c, atVisit b d H a c i j) = ∅ := by ext w; simp [atVisit,e]
    simpa only [u,measureReal_empty] using k
theorem visit_mean_sum (p q : Bias) (b : Bool) (a : ℤ) {d : ℤ} (hd : d=1 ∨ d= -1) {H i : ℕ}
    (hi : 0 < i) (hu : i ≤ H) :
    HasSum (fun c => visitMean p q b d H a c i)
      (excursionMass (effective p q b d a) H * Mesh.visit (effective p q b d a) H i) := by
  refine swap_sum (F:=fun j c => (law p q).real (atVisit b d H a c i j))
    (fun _ _ => measureReal_nonneg) (visit_over_end p q b d H a i)
    (fun c => visit_over_time p q b d H a c i) ?_
  have inj : Function.Injective (fun n : ℕ => a+(n:ℤ)) := by intro n m; dsimp; omega
  refine (inj.hasSum_iff ?_).mp ?_
  · intro j hj
    have t : ¬a < j := fun u => hj ⟨(j-a).toNat,by dsimp; omega⟩
    exact ite_eq_right t
  · refine (visit_mass p q b a hd hi hu).congr_fun ?_
    intro n
    simp only [Function.comp_apply]
    split
    · rfl
    next e =>
      have f : mark b d H a (a+n) i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        have u := hw.1
        rw [show a+(n:ℤ)=a by omega] at u; omega
      simp [f]
#print axioms visit_mean_sum
end Corner

end
end
-- Source module Incidence
section

open Finset MeasureTheory
noncomputable section
namespace Corner
def atStep (b : Bool) (d H a c i j : ℤ) := single b d H a c ∩
  {w : Pattern | low w d b j - walk w d b a = i}
def stepMean (p q : Bias) (b : Bool) (d H a c i : ℤ) :=
  ∑ j ∈ Ioc a c, (law p q).real (atStep b d H a c i j)
lemma atStep_meas (b : Bool) (d H a c i j : ℤ) : MeasurableSet (atStep b d H a c i j) :=
  (fixed_exc_meas ..).inter (measurableSet_eq_fun
    (((walk_meas b d j).min (walk_meas b d (j-1))).sub (walk_meas b d a)) measurable_const)
lemma visit_outside (b : Bool) (d H a c i j : ℤ) (h : j ≤ a ∨ c ≤ j) :
    atVisit b d H a c i j = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro w ⟨_,l,u,_⟩; omega
lemma step_incidence (p q : Bias) (b : Bool) {d : ℤ} (hd : d=1 ∨ d= -1)
    (H a c i j : ℤ) (hi : 0 < i) (l : a < j) (u : j ≤ c) :
    (law p q).real (atStep b d H a c (i-1) j) + (law p q).real (atStep b d H a c i j) =
    (law p q).real (atVisit b d H a c i (j-1)) + (law p q).real (atVisit b d H a c i j) := by
  have ds : Disjoint (atStep b d H a c (i-1) j) (atStep b d H a c i j) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨_,v⟩ ⟨_,z⟩
    change low w d b j - walk w d b a = i-1 at v
    change low w d b j - walk w d b a = i at z
    omega
  have dv : Disjoint (atVisit b d H a c i (j-1)) (atVisit b d H a c i j) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨_,_,_,v⟩ ⟨_,_,_,z⟩
    have := walk_step hd w b j; omega
  rw [←measureReal_union ds (atStep_meas ..),←measureReal_union dv (atVisit_meas ..)]
  congr 1
  ext w
  by_cases he : w ∈ single b d H a c
  · have e : walk w d b c = walk w d b a := he.2.1
    have f : j=c → walk w d b j = walk w d b a := by rintro rfl; exact e
    have g : j-1=a → walk w d b (j-1) = walk w d b a := by intro h; rw [h]
    have := walk_step hd w b j
    simp only [atStep,atVisit,he,low,Set.mem_union,Set.mem_inter_iff,Set.mem_ofPred_eq,true_and]
    omega
  · simp [atStep,atVisit,he]
lemma mean_incidence (p q : Bias) (b : Bool) {d : ℤ} (hd : d=1 ∨ d= -1)
    (H a c i : ℤ) (hi : 0 < i) :
    stepMean p q b d H a c (i-1) + stepMean p q b d H a c i =
    2*visitMean p q b d H a c i := by
  let f := fun j => (law p q).real (atVisit b d H a c i j)
  have A : ∑ j ∈ Ioc a c, f j = ∑ j ∈ Ioo a c,f j := by
    symm
    apply sum_subset (fun _ hj => mem_Ioc.mpr ⟨(mem_Ioo.mp hj).1,(mem_Ioo.mp hj).2.le⟩)
    intro j hj h
    simp only [mem_Ioc,mem_Ioo] at hj h
    simp [f,visit_outside b d H a c i j (by omega)]
  have B : ∑ j ∈ Ioc a c, f (j-1) = ∑ j ∈ Ioo a c,f j := by
    trans ∑ j ∈ Ico a c, f j
    · apply sum_bij' (fun j _ => j-1) (fun j _ => j+1)
      all_goals simp only [mem_Ico,mem_Ioc]; intros; first | trivial | omega
    symm
    apply sum_subset (fun _ hj => mem_Ico.mpr ⟨(mem_Ioo.mp hj).1.le,(mem_Ioo.mp hj).2⟩)
    intro j hj h
    simp only [mem_Ico,mem_Ioo] at hj h
    simp [f,visit_outside b d H a c i j (by omega)]
  unfold stepMean visitMean
  rw [←sum_add_distrib]
  trans ∑ j ∈ Ioc a c, (f (j-1)+f j)
  · exact sum_congr rfl fun j hj => step_incidence p q b hd H a c i j hi (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2
  · rw [sum_add_distrib,B,A,two_mul]
#print axioms mean_incidence
end Corner

end
end
-- Source module Traversal
section

open Finset MeasureTheory
noncomputable section
namespace Corner
lemma mean_start (p q : Bias) (b : Bool) (d H a c : ℤ) :
    stepMean p q b d H a c 0 = 2 * (law p q).real (single b d H a c) := by
  by_cases v : a+1 < c
  · have k (j : ℤ) (hj : j ∈ Ioc a c) : atStep b d H a c 0 j =
        if j=a+1 ∨ j=c then single b d H a c else ∅ := by
      ext w
      obtain ⟨l,r⟩ := mem_Ioc.mp hj
      by_cases t : w ∈ single b d H a c
      · have e : walk w d b c = walk w d b a := t.2.1
        have f := t.2.2.1
        simp only [atStep,Set.mem_inter_iff,t,true_and,Set.mem_ofPred_eq,low]
        split
        next g =>
          refine iff_of_true ?_ t
          rcases g with rfl|rfl
          · rw [add_sub_cancel_right]; have := f _ l v; omega
          · have := f (j-1) (by omega) (by omega); omega
        next g =>
          have := f j l (by omega)
          have := f (j-1) (by omega) (by omega)
          exact iff_of_false (by omega) (Set.notMem_empty _)
      · split <;> simp [atStep,t]
    have g (j : ℤ) (hj : j ∈ Ioc a c) : (law p q).real (atStep b d H a c 0 j) =
        (if j=a+1 then (law p q).real (single b d H a c) else 0) +
        (if j=c then (law p q).real (single b d H a c) else 0) := by
      rw [k j hj]; split_ifs <;> first | omega | simp
    rw [stepMean,sum_congr rfl g,sum_add_distrib,two_mul]
    simp [le_of_lt v,show a < c by omega]
  · have s : single b d H a c = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => v h.1
    simp [stepMean,atStep,s]
lemma Mesh.traverse_add {p : ℝ} (hp : 0 < p ∧ p < 1) (h i : ℕ) :
    traverse p h i + traverse p h (i+1) = 2 * visit p h (i+1) := by
  have g := flux_pos hp
  have e : upProb p i + upProb p (i+1) = 1 := by
    unfold upProb; split_ifs <;> first | omega | ring
  have f : flux p = 2*upProb p i*(1-upProb p i) := by
    unfold flux upProb; split <;> ring
  have a := (resistance_diff p i).1
  have t := (resistance_diff p (i+1)).1
  simp only [traverse,visit,Nat.cast_succ]
  rw [show resistance p i = resistance p (i+1)-2*(1-upProb p i) by linarith,
    show resistance p ((i:ℤ)+1+1)=resistance p (i+1)+2*(1-upProb p (i+1)) by linarith,
    show upProb p (i+1) = 1-upProb p i by linarith]
  field_simp
  rw [f]
  ring
theorem step_mean_sum (p q : Bias) (b : Bool) (a : ℤ) {d : ℤ} (hd : d=1 ∨ d= -1)
    {H i : ℕ} (hu : i < H) :
    HasSum (fun c => stepMean p q b d H a c i)
      (excursionMass (effective p q b d a) H * Mesh.traverse (effective p q b d a) H i) := by
  induction i with
  | zero =>
    have g := single_sum p q b a hd (by omega : 0 < (H:ℤ))
    simpa [mean_start,Mesh.traverse,mul_comm] using g.mul_left 2
  | succ i ih =>
    have e := visit_mean_sum p q b a hd (show 0 < i+1 by omega) hu.le
    have z := (e.mul_left 2).sub (ih (by omega))
    have f := Mesh.traverse_add (effective_ok p q b d a) H i
    rw [show 2*(excursionMass (effective p q b d a) H * Mesh.visit (effective p q b d a) H (i+1)) -
        excursionMass (effective p q b d a) H * Mesh.traverse (effective p q b d a) H i =
        excursionMass (effective p q b d a) H * Mesh.traverse (effective p q b d a) H (i+1)
        by linear_combination -excursionMass (effective p q b d a) H*f] at z
    refine z.congr_fun ?_
    intro c
    have r := mean_incidence p q b hd H a c ((i:ℤ)+1) (by omega)
    rw [add_sub_cancel_right] at r
    rw [Nat.cast_succ]; linarith
#print axioms step_mean_sum
end Corner

end
end
-- Source module Expected
section

open MeasureTheory Set Finset
open scoped ENNReal
noncomputable section
namespace Corner
def Mean (p q : Bias) (F : Pattern → ℝ≥0∞) (a : ℝ) : Prop :=
  Measurable F ∧ (∫⁻ w, F w ∂law p q) = ENNReal.ofReal a
variable {p q : Bias} {F G : Pattern → ℝ≥0∞} {x y : ℝ}
lemma Mean.replace (h : Mean p q F x) (e : ∀ w, G w = F w) : Mean p q G x := by
  rw [funext e]; exact h
lemma Mean.sum {ι : Type} [Countable ι] {f : ι → Pattern → ℝ≥0∞} {g : ι → ℝ}
    (a : ∀ i, Mean p q (f i) (g i)) (b : ∀ i, 0 ≤ g i) (c : HasSum g x) :
    Mean p q (fun w => ∑' i, f i w) x := by
  constructor
  · exact Measurable.tsum fun i => (a i).1
  · rw [lintegral_tsum (fun i => (a i).1.aemeasurable),←c.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg b c.summable]
    exact tsum_congr fun i => (a i).2
lemma Mean.finite {ι : Type} (s : Finset ι) {f : ι → Pattern → ℝ≥0∞} {g : ι → ℝ}
    (a : ∀ i ∈ s, Mean p q (f i) (g i)) (b : ∀ i ∈ s, 0 ≤ g i) :
    Mean p q (fun w => ∑ i ∈ s, f i w) (∑ i ∈ s, g i) := by
  constructor
  · exact Finset.measurable_fun_sum s fun i hi => (a i hi).1
  · rw [lintegral_finsetSum s (fun i hi => (a i hi).1),ENNReal.ofReal_sum_of_nonneg b]
    exact sum_congr rfl fun i hi => (a i hi).2
lemma Mean.plus (h : Mean p q F x) (k : Mean p q G y) (a : 0 ≤ x) (b : 0 ≤ y) :
    Mean p q (fun w => F w + G w) (x+y) := by
  exact ⟨h.1.add k.1,by rw [lintegral_add_left h.1,h.2,k.2,ENNReal.ofReal_add a b]⟩
def countMark (D : Set Pattern) (k : ℕ) := D.indicator (fun _ => (k:ℝ≥0∞))
lemma mark_mean (p q : Bias) {D : Set Pattern} (m : MeasurableSet D) (k : ℕ) :
    Mean p q (countMark D k) ((law p q).real D * k) := by
  refine ⟨measurable_const.indicator m,?_⟩
  unfold countMark
  rw [lintegral_indicator_const m,ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal,ENNReal.ofReal_natCast,mul_comm]
lemma unit_mean (p q : Bias) {D : Set Pattern} (m : MeasurableSet D) :
    Mean p q (countMark D 1) ((law p q).real D) := by simpa using mark_mean p q m 1
lemma independent_marks {α β : Type} (s : Finset α) (t : Finset β)
    {A : α → Set Pattern} {B : β → Set Pattern} (p q : Bias)
    (ma : ∀ i, MeasurableSet (A i)) (mb : ∀ j, MeasurableSet (B j))
    (e : ∀ i j, (law p q).real (A i ∩ B j) = (law p q).real (A i)*(law p q).real (B j)) :
    Mean p q (fun w => (∑ i ∈ s, countMark (A i) 1 w)*(∑ j ∈ t, countMark (B j) 1 w))
      ((∑ i ∈ s, (law p q).real (A i)) * (∑ j ∈ t, (law p q).real (B j))) := by
  simp_rw [sum_mul,mul_sum]
  refine Mean.finite _ (fun i _ => ?_) (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg measureReal_nonneg measureReal_nonneg)
  refine Mean.finite _ (fun j _ => ?_) (fun _ _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
  rw [←e]
  apply (unit_mean p q ((ma i).inter (mb j))).replace
  intro w
  by_cases u : w ∈ A i <;> by_cases v : w ∈ B j <;> simp [countMark,u,v]
#print axioms independent_marks
end Corner

end
end
-- Source module MeanBox
section


open MeasureTheory Set Finset
open scoped ENNReal
noncomputable section
namespace Corner
lemma walk_band {w v : Pattern} {b : Bool} (e : EqOn w v (band b)) (d : ℤ) :
    walk w d b = walk v d b := by
  funext x
  have t (u : Bool) (n : ℕ) : trail w (b,u) n = trail v (b,u) n := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold increment
    rw [e (show line (b,u) j ∈ band b from rfl)]
  simp only [walk,altitude,t]
lemma visit_dep (b : Bool) (d H a c i j : ℤ) :
    depends (atVisit b d H a c i j) (band b) := by
  intro w v e
  simp only [atVisit,single,mem_inter_iff,mem_ofPred_eq,walk_band e d]
lemma step_dep (b : Bool) (d H a c i j : ℤ) :
    depends (atStep b d H a c i j) (band b) := by
  intro w v e
  simp only [atStep,single,mem_inter_iff,mem_ofPred_eq,low,walk_band e d]
def fixedPair (d H : ℤ) (a c : Bounds) :=
  single true d H (a true) (c true) ∩ single false d H (a false) (c false)
lemma fixed_iff (w : Pattern) (b : Bool) (d H : ℤ) (a c : Bounds) :
    w ∈ fixedPair d H a c ↔ w ∈ single b d H (a b) (c b) ∧
      w ∈ single (!b) d H (a (!b)) (c (!b)) := by
  cases b <;> simp [fixedPair,and_comm]
def sideMean (p q : Bias) (b : Bool) (d H : ℤ) (a c : Bounds) (i : ℤ) :=
  visitMean p q b d H (a b) (c b) i * stepMean p q (!b) d H (a (!b)) (c (!b)) (H-i)
lemma side_pos (p q : Bias) (b : Bool) (d H : ℤ) (a c : Bounds) (i : ℤ) :
    0 ≤ sideMean p q b d H a c i :=
  mul_nonneg (sum_nonneg fun _ _ => measureReal_nonneg) (sum_nonneg fun _ _ => measureReal_nonneg)
def counted (D : Set Pattern) (f : Pattern → ℕ) :=
  D.indicator (fun w => (f w:ℝ≥0∞))
lemma side_integral (p q : Bias) (b : Bool) (d H : ℤ) (a c : Bounds) (i : ℤ) :
    Mean p q (counted (fixedPair d H a c) (fun w =>
      visits w d a c b i * steps w d a c (!b) (H-i))) (sideMean p q b d H a c i) := by
  have g : Disjoint (band b) (band (!b)) := by
    apply Set.disjoint_left.mpr
    intro j h e
    have t : b = !b := (show j.1=b from h).symm.trans e
    cases b <;> contradiction
  have e := independent_marks (Finset.Ioo (a b) (c b)) (Finset.Ioc (a (!b)) (c (!b))) p q
    (atVisit_meas b d H (a b) (c b) i) (atStep_meas (!b) d H (a (!b)) (c (!b)) (H-i))
    (fun j k => disjoint_factor p q (atVisit_meas ..) (atStep_meas ..)
      (visit_dep b d H _ _ _ j) (step_dep (!b) d H _ _ _ k) g)
  apply e.replace
  intro w
  have u : w ∈ fixedPair d H a c ↔ _ := fixed_iff w b d H a c
  by_cases h : w ∈ single b d H (a b) (c b)
  · by_cases v : w ∈ single (!b) d H (a (!b)) (c (!b))
    · rw [counted,indicator_of_mem (u.mpr ⟨h,v⟩)]
      unfold visits steps
      rw [Nat.cast_mul,←Finset.sum_boole,←Finset.sum_boole]
      congr 1
      · apply sum_congr rfl
        intro j hj
        simp [countMark,atVisit,h,(Finset.mem_Ioo.mp hj).1,(Finset.mem_Ioo.mp hj).2,indicator]
      · apply sum_congr rfl
        intro j _
        simp [countMark,atStep,v,indicator]
    · simp [counted,u,v,countMark,atStep,indicator]
  · simp [counted,u,h,countMark,atVisit,indicator]
#print axioms side_integral
end Corner

end
end
-- Source module TotalMean
section


open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner
def endpoints (b : Bool) : Bounds ≃ ℤ × ℤ where
  toFun c := (c b, c (!b))
  invFun z u := if u = b then z.1 else z.2
  left_inv c := by funext u; cases u <;> cases b <;> simp
  right_inv z := by cases b <;> simp
def preCount (d : ℤ) (a : Bounds) (h : ℕ) (w : Pattern) :=
  ∑' c : Bounds, counted (fixedPair d h a c) (fun v => total v d a c h) w
lemma two_sums {f g : ℤ → ℝ} {x y : ℝ} (b : Bool)
    (u : HasSum f x) (v : HasSum g y) (p : ∀ i, 0 ≤ f i) (q : ∀ i, 0 ≤ g i) :
    HasSum (fun c : Bounds => f (c b)*g (c (!b))) (x*y) := by
  apply ((endpoints b).hasSum_iff (f := fun z => f z.1 * g z.2)).mpr
  exact joint_sum (fun z => mul_nonneg (p z.1) (q z.2)) (fun i => v.mul_left (f i)) (u.mul_right y)
set_option maxHeartbeats 800000 in
lemma side_sum (p q : Bias) (b : Bool) {d : ℤ} (hd : d=1 ∨ d= -1) (a : Bounds)
    {h j : ℕ} (hj : j<h) :
    let x := effective p q b d (a b)
    let y := effective p q (!b) d (a (!b))
    HasSum (fun c => sideMean p q b d h a c (h-j))
      (excursionMass x h * excursionMass y h * (Mesh.traverse y h j * Mesh.visit x h (h-j))) := by
  intro x y
  have u := visit_mean_sum p q b (a b) hd (by omega : 0<h-j) (by omega : h-j ≤ h)
  have v := step_mean_sum p q (!b) (a (!b)) hd hj
  rw [show excursionMass x h * excursionMass y h * (Mesh.traverse y h j * Mesh.visit x h (h-j)) =
    excursionMass x h * Mesh.visit x h (h-j) * (excursionMass y h * Mesh.traverse y h j) by rw [mul_comm (Mesh.traverse ..),mul_mul_mul_comm]]
  unfold sideMean
  rw [show (h:ℤ)-(j:ℤ) = ↑(h-j) by omega, show (h:ℤ)-↑(h-j) = j by omega]
  exact two_sums (f:=fun c => visitMean p q b d h (a b) c ↑(h-j))
    (g:=fun c => stepMean p q (!b) d h (a (!b)) c j) b u v (fun _ => sum_nonneg fun _ _ => measureReal_nonneg)
    (fun _ => sum_nonneg fun _ _ => measureReal_nonneg)
lemma half_sum (p q : Bias) (b : Bool) {d : ℤ} (hd : d=1 ∨ d= -1) (a : Bounds) (h : ℕ) :
    let x := effective p q b d (a b)
    let y := effective p q (!b) d (a (!b))
    HasSum (fun c => ∑ j ∈ range h, sideMean p q b d h a c (h-j))
      (excursionMass x h * excursionMass y h * Mesh.rawHalf y x h) := by
  intro x y
  rw [Mesh.rawHalf,mul_sum]
  exact hasSum_sum fun j hj => side_sum p q b hd a (mem_range.mp hj)
theorem preCount_mean (p q : Bias) {d : ℤ} (hd : d=1 ∨ d= -1) (a : Bounds) (h : ℕ) :
    let x := effective p q true d (a true)
    let y := effective p q false d (a false)
    Mean p q (preCount d a h) (excursionMass x h * excursionMass y h * Mesh.rawTotal x y h) := by
  intro x y
  have t := half_sum p q true hd a h
  have f := half_sum p q false hd a h
  simp only [Bool.not_true,Bool.not_false] at t f
  rw [Mesh.rawTotal,add_comm,mul_add]
  nth_rw 2 [mul_comm (excursionMass x h) (excursionMass y h)]
  unfold preCount
  refine Mean.sum (fun c => ?_) (fun c => add_nonneg
    (sum_nonneg fun _ _ => side_pos ..) (sum_nonneg fun _ _ => side_pos ..)) (t.add f)
  apply Mean.replace (Mean.plus
    (Mean.finite (range h) (fun j _ => side_integral p q true d h a c (h-j))
      (fun _ _ => side_pos ..))
    (Mean.finite (range h) (fun j _ => side_integral p q false d h a c (h-j))
      (fun _ _ => side_pos ..))
    (sum_nonneg fun _ _ => side_pos ..) (sum_nonneg fun _ _ => side_pos ..))
  intro w
  by_cases e : w ∈ fixedPair d h a c
  · simp only [counted,Set.indicator_of_mem e,total,Nat.cast_sum,Nat.cast_add,←sum_add_distrib]
    refine sum_bij' (fun i _ => ((h:ℤ)-i).toNat) (fun j _ => (h:ℤ)-j)
      ?_ ?_ ?_ ?_ ?_ <;> simp only [mem_range,mem_Icc] <;> intros <;>
      try omega
    rename_i i hi
    rw [show (↑h:ℤ) - ↑((↑h:ℤ)-i).toNat = i by omega]
    rfl
  · simp [counted,e]
#print axioms preCount_mean
end Corner

end
end
-- Source module OuterLength
section

open Set MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner
def outerLen (d : ℤ) (a : Bounds) (h : ℕ) (w : Pattern) :=
  ∑' c : Bounds, ∑' s : Finset Site, countMark (boxEvent d h a c s) s.card w
lemma outer_meas (d : ℤ) (a : Bounds) (h : ℕ) : Measurable (outerLen d a h) :=
  Measurable.tsum fun _ => Measurable.tsum fun _ => measurable_const.indicator (box_meas ..)
variable {w : Pattern} {d : ℤ} {a c : Bounds} {h : ℕ}
lemma Pair.fixed (p : Pair w d a c h) : w ∈ fixedPair d h a c :=
  ⟨p.2.2.2 true,p.2.2.2 false⟩
lemma Pair.finish (p : Pair w d a c h) {r : Bounds} (v : w ∈ fixedPair d h a r) : c = r := by
  funext b
  exact (p.2.2.2 b).finish (((fixed_iff w b d h a r).mp v).1)
lemma Pair.outer {s : Finset Site} (p : Pair w d a c h) (u : Spans w a c s) :
    outerLen d a h w = ↑s.card := by
  unfold outerLen
  rw [tsum_eq_single c,tsum_eq_single s,countMark,indicator_of_mem (show w ∈ boxEvent d h a c s from ⟨p,u⟩)]
  · intro t ht
    exact indicator_of_notMem (fun e : w ∈ boxEvent d h a c t => ht (p.spanning.unique e.2 u)) _
  · intro r hr
    exact ENNReal.tsum_eq_zero.mpr fun t => indicator_of_notMem
      (fun e : w ∈ boxEvent d h a r t => hr (p.finish e.1.fixed).symm) _
lemma outer_zero (k : ¬ ∃ c, Pair w d a c h) : outerLen d a h w = 0 :=
  ENNReal.tsum_eq_zero.mpr fun c => ENNReal.tsum_eq_zero.mpr fun s => indicator_of_notMem
    (fun e : w ∈ boxEvent d h a c s => k ⟨c,e.1⟩) _
lemma Pair.before (p : Pair w d a c h) : preCount d a h w = ↑(total w d a c h) := by
  unfold preCount
  rw [tsum_eq_single c,counted,indicator_of_mem p.fixed]
  intro r hr
  exact indicator_of_notMem (fun e => hr (p.finish e).symm) _
theorem outer_le (d : ℤ) (a : Bounds) (h : ℕ) (w : Pattern) :
    outerLen d a h w ≤ preCount d a h w := by
  by_cases g : ∃ c, Pair w d a c h
  · obtain ⟨c,p⟩ := g
    obtain ⟨s,u⟩ := p.exists_spanning
    rw [p.outer u,p.before,p.accounting u,Nat.cast_add]
    exact le_self_add
  · rw [outer_zero g]; exact bot_le
def outerWeight (p q : Bias) (d : ℤ) (a : Bounds) (h : ℕ) :=
  (∫⁻ w, outerLen d a h w ∂law p q).toReal
theorem outer_mean (p q : Bias) (hd : d=1 ∨ d= -1) (a : Bounds) (h : ℕ) :
    Mean p q (outerLen d a h) (outerWeight p q d a h) := by
  refine ⟨outer_meas ..,(ENNReal.ofReal_toReal ?_).symm⟩
  apply ne_of_lt
  apply lt_of_le_of_lt (lintegral_mono (outer_le d a h))
  rw [(preCount_mean p q hd a h).2]
  exact ENNReal.ofReal_lt_top
#print axioms outer_mean
end Corner


end
end
-- Source module WeightedErase
section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner
lemma contains_meas (d h : ℤ) (a r t i : Bounds) : MeasurableSet (containsAt d h a r t i) := by
  have z : {w | baseRise w d a r = i} =
      ⋂ b, {w | walk w d b (r b) - walk w d b (a b) = i b} := by
    ext w; simp [funext_iff,baseRise]
  simp only [containsAt,ofPred_and,z,ofPred_forall,ofPred_exists]
  exact (MeasurableSet.iInter fun b => measurableSet_eq_fun
    ((walk_meas b d (r b)).sub (walk_meas b d (a b))) measurable_const).inter
      (MeasurableSet.iInter fun b => MeasurableSet.iUnion fun c =>
        (MeasurableSet.const _).inter (fixed_exc_meas ..))
def markLen (d h : ℤ) (a : Bounds) (e : ℤ) (m : ℕ) (r i : Bounds) (w : Pattern) :=
  ∑' t : Bounds, ∑' s : Finset Site,
    countMark (boxEvent e m r t s ∩ containsAt d h a r t i) s.card w
def markProd (p q : Bias) (d h : ℤ) (a r i : Bounds) :=
  (law p q).real (mark true d h (a true) (r true) (i true)) *
  (law p q).real (mark false d h (a false) (r false) (i false))
lemma markProd_nonneg (p q : Bias) (d h : ℤ) (a r i : Bounds) :
    0 ≤ markProd p q d h a r i := mul_nonneg measureReal_nonneg measureReal_nonneg
lemma mark_integral (p q : Bias) (D : Set Pattern) (hd : MeasurableSet D) (n : ℕ) :
    (∫⁻ w, countMark D n w ∂law p q) = ENNReal.ofReal ((law p q).real D) * n := by
  rw [(mark_mean p q hd n).2, ENNReal.ofReal_mul measureReal_nonneg,ENNReal.ofReal_natCast]
theorem weighted_erasure (p q : Bias) {d h e : ℤ} {m : ℕ} {a r i : Bounds}
    (he : e=1 ∨ e= -1) (g : permitted d h e m i) (l : ∀ b, a b < r b) :
    Mean p q (markLen d h a e m r i) (outerWeight p q e r m * markProd p q d h a r i) := by
  have k (t : Bounds) (s : Finset Site) :=
    (box_meas e m r t s).inter (contains_meas d h a r t i)
  have u (t : Bounds) (s : Finset Site) := (mark_mean p q (k t s) s.card).1
  have v (t : Bounds) (s : Finset Site) := (mark_mean p q (box_meas e m r t s) s.card).1
  refine ⟨Measurable.tsum fun t => Measurable.tsum (u t),?_⟩
  rw [ENNReal.ofReal_mul (show 0 ≤ outerWeight p q e r m from ENNReal.toReal_nonneg),
    ←(outer_mean p q he r m).2]
  unfold markLen outerLen
  rw [lintegral_tsum (fun t => (Measurable.tsum (u t)).aemeasurable),
    lintegral_tsum (fun t => (Measurable.tsum (v t)).aemeasurable),←ENNReal.tsum_mul_right]
  refine tsum_congr fun t => ?_
  rw [lintegral_tsum (fun s => (u t s).aemeasurable),
    lintegral_tsum (fun s => (v t s).aemeasurable),←ENNReal.tsum_mul_right]
  refine tsum_congr fun s => ?_
  rw [mark_integral p q _ (k t s),mark_integral p q _ (box_meas ..),marked_deletion p q s g l,
    ENNReal.ofReal_mul measureReal_nonneg,markProd,mul_right_comm]
#print axioms weighted_erasure
end Corner


end
end
-- Source module Shifting
section


open MeasureTheory
noncomputable section
namespace Corner
def byAxis (u : Site) (b : Bool) := if b then u.1 else u.2
variable {u : Site} (g : evenShift u)
include g
lemma axis_even (b : Bool) : byAxis u b % 2 = 0 := by cases b; exact g.2; exact g.1
lemma step_shift (w : Pattern) (b : Bool) (j : ℤ) :
    dx (pull u w) b j = dx w b (j+byAxis u b) := by
  have e := axis_even g b
  simp only [dx,pull,Function.comp_apply,relabel,Equiv.coe_fn_mk,shift,
    ←show byAxis u b = (if b then u.1 else u.2) from rfl,e,ite_true,
    show (j+byAxis u b)%2=j%2 by omega]
lemma alt_shift (w : Pattern) (b : Bool) (j : ℤ) :
    altitude (pull u w) b j = altitude w b (j+byAxis u b) - altitude w b (byAxis u b) := by
  have e (x : ℤ) := (alt_step (pull u w) b x).trans
    ((step_shift g w b x).trans (alt_step w b (x+byAxis u b)).symm)
  induction j using Int.induction_on with
  | zero => simp [altitude,trail]
  | succ n ih =>
    have t := e (↑n+1)
    rw [add_sub_cancel_right,show (↑n:ℤ)+1+byAxis u b-1=↑n+byAxis u b by omega] at t
    omega
  | pred n ih =>
    have t := e (-↑n)
    rw [show -(↑n:ℤ)+byAxis u b-1= -↑n-1+byAxis u b by omega] at t
    omega
lemma walk_shift (w : Pattern) (d : ℤ) (b : Bool) (j : ℤ) :
    walk (pull u w) d b j = walk w d b (j+byAxis u b) - walk w d b (byAxis u b) := by
  simp only [walk,alt_shift g,mul_sub]
lemma pair_shift {w : Pattern} {d h : ℤ} {a c : Bounds} (p : Pair (pull u w) d a c h) :
    Pair w d (a+byAxis u) (c+byAxis u) h := by
  refine ⟨p.1,?_,p.2.2.1,?_⟩
  · have k := p.2.1
    simp only [compatible,Pi.add_apply,byAxis,ite_true,Bool.false_eq_true,ite_false] at *
    have := g.1; have := g.2; omega
  intro b
  have ⟨e,t,f,x,y,z,k⟩ := p.2.2.2 b
  simp only [walk_shift g] at t f k
  simp only [Pi.add_apply]
  refine ⟨by omega,by omega,?_,x+byAxis u b,by omega,by omega,by omega⟩
  intro j hj jk
  have v := f (j-byAxis u b) (by omega) (by omega)
  rw [sub_add_cancel] at v
  omega
lemma view_shift (b : Bool) (z : Site) :
    (view b (move u z)).1 = (view b z).1 + byAxis u b := by
  rw [move_eq g]; cases b <;> rfl
def shiftFrame {s : Finset Site} (f : Frame s) (k : evenShift u) :
    Frame (s.map (move u).toEmbedding) where
  lo := f.lo+byAxis u
  hi := f.hi+byAxis u
  inside := by
    intro z hz b
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    simpa only [Equiv.toEmbedding_apply,view_shift k,Pi.add_apply,add_lt_add_iff_right,
      add_le_add_iff_right] using f.inside x hx b
  left := by
    intro b
    obtain ⟨z,hz,e⟩ := f.left b
    refine ⟨_,Finset.mem_map_of_mem _ hz,?_⟩
    simp only [Equiv.toEmbedding_apply,view_shift k,e,Pi.add_apply]; omega
  right := by
    intro b
    obtain ⟨z,hz,e⟩ := f.right b
    refine ⟨_,Finset.mem_map_of_mem _ hz,?_⟩
    simp only [Equiv.toEmbedding_apply,view_shift k,e,Pi.add_apply]
lemma spans_shift {w : Pattern} {a c : Bounds} {s : Finset Site}
    (v : Spans (pull u w) a c s) :
    Spans w (a+byAxis u) (c+byAxis u) (s.map (move u).toEmbedding) := by
  obtain ⟨⟨x,l⟩,f,rfl,rfl⟩ := v
  refine ⟨⟨move u x,loop_eq.mpr ?_⟩,shiftFrame f g,rfl,rfl⟩
  rw [←comp_image,loop_eq.mp l,Finset.coe_map]
  rfl
lemma weight_shift_le (p q : Bias) (a : Bounds) (d : ℤ) (h : ℕ) :
    (∫⁻ w, outerLen d a h w ∂law p q) ≤ (∫⁻ w, outerLen d (a+byAxis u) h w ∂law p q) := by
  calc
    _ = ∫⁻ w, outerLen d a h (pull u w) ∂law p q := by
      rw [←lintegral_map (outer_meas ..) (pull_meas _),law_pull]
    _ ≤ _ := by
      apply lintegral_mono
      intro w
      dsimp only
      by_cases k : ∃ c, Pair (pull u w) d a c h
      · obtain ⟨c,t⟩ := k
        obtain ⟨s,v⟩ := t.exists_spanning
        rw [t.outer v,(pair_shift g t).outer (spans_shift g v),Finset.card_map]
      · rw [outer_zero k]; exact bot_le
omit g in
theorem weight_parity (p q : Bias) {a r : Bounds} (d : ℤ) (h : ℕ)
    (k : ∀ b, a b % 2 = r b % 2) :
    outerWeight p q d a h = outerWeight p q d r h := by
  have le {x y : Bounds} (e : ∀ b, x b % 2 = y b % 2) :
      (∫⁻ w, outerLen d x h w ∂law p q) ≤ (∫⁻ w, outerLen d y h w ∂law p q) := by
    let v : Site := (y true-x true,y false-x false)
    have t : evenShift v := by
      have := e true; have := e false
      unfold evenShift v; dsimp; omega
    have eq : x+byAxis v=y := by
      funext b; cases b <;> simp [byAxis,v]
    simpa only [eq] using weight_shift_le t p q x d h
  exact congrArg ENNReal.toReal (le_antisymm (le k) (le fun b => (k b).symm))
#print axioms weight_parity
end Corner


end
end
-- Source module Starts
section

noncomputable section
namespace Corner.Mesh
def bitAt (d x : ℤ) := decide (¬(x%2=0 ↔ d=1))
def phaseAt (d : ℤ) (a : Bounds) : Phase := (bitAt d (a true),bitAt d (a false))
def orient (A : Phase) (h : ℕ) : ℤ :=
  if (A.1.toNat + A.2.toNat + h)%2=0 then 1 else -1
def start (A : Phase) (h : ℕ) (b : Bool) : ℤ :=
  if (if b then A.1 else A.2) = decide (orient A h = 1) then -1 else 0
lemma orient_sign (A : Phase) (h : ℕ) : orient A h=1 ∨ orient A h= -1 := by
  unfold orient; split <;> simp
lemma start_compat (A : Phase) (h : ℕ) : compatible (orient A h) (start A h) h := by
  obtain ⟨x,y⟩ := A
  cases x <;> cases y <;> simp [compatible,start,orient] <;> split_ifs <;> omega
lemma start_phase (A : Phase) (h : ℕ) : phaseAt (orient A h) (start A h) = A := by
  obtain ⟨x,y⟩ := A
  rcases orient_sign (x,y) h with e|e <;> cases x <;> cases y <;>
    simp [phaseAt,start,bitAt,e]
lemma bit_parity (d x : ℤ) :
    (bitAt d x).toNat = (x + (if d=1 then 0 else 1))%2 := by
  simp [bitAt,Bool.toNat]; split_ifs <;> omega
lemma phase_sign {a : Bounds} {d : ℤ} {h : ℕ} (hd : d=1 ∨ d= -1) (g : compatible d a h) :
    orient (phaseAt d a) h = d := by
  have u := bit_parity d (a true)
  have v := bit_parity d (a false)
  unfold compatible at g
  simp only [orient,phaseAt]
  rcases hd with rfl|rfl <;> simp only [ite_true,show (-1:ℤ) ≠ 1 by decide,ite_false] at * <;> split_ifs <;> omega
lemma bit_eq {d x y : ℤ} : bitAt d x = bitAt d y ↔ x%2 = y%2 := by
  constructor
  · intro e
    have k := bit_parity d x
    rw [e] at k
    have := bit_parity d y
    omega
  · intro e; simp [bitAt,e]
def W (p q : Bias) (A : Phase) (h : ℕ) :=
  outerWeight p q (orient A h) (start A h) h
lemma W_nonneg (p q : Bias) (A : Phase) (h : ℕ) : 0 ≤ W p q A h :=
  ENNReal.toReal_nonneg
theorem weight_at (p q : Bias) {a : Bounds} {d : ℤ} {h : ℕ}
    (hd : d=1 ∨ d= -1) (g : compatible d a h) :
    outerWeight p q d a h = W p q (phaseAt d a) h := by
  have e := phase_sign hd g
  have t := start_phase (phaseAt d a) h
  rw [e] at t
  rw [W,e]
  apply weight_parity
  intro b
  apply bit_eq (d:=d) |>.mp
  cases b
  · exact congrArg Prod.snd t.symm
  · exact congrArg Prod.fst t.symm
lemma phase_x (p q : Bias) (d : ℤ) (a : Bounds) :
    effective p q true d (a true) = phase p (phaseAt d a).1 := by
  simp [phaseAt,bitAt,phase,effective,marginal]
lemma phase_y (p q : Bias) (d : ℤ) (a : Bounds) :
    effective p q false d (a false) = phase q (phaseAt d a).2 := by
  simp [phaseAt,bitAt,phase,effective,marginal]
#print axioms weight_at
end Corner.Mesh


end
end
-- Source module Credits
section


open MeasureTheory Set Finset
open scoped ENNReal
noncomputable section
namespace Corner
lemma Loop.change_base {w : Pattern} {s : Finset Site} {x y : Site} (l : Loop w s x)
    (k : y ∈ s) : Loop w s y := by
  have sub : component w y ⊆ ↑s := by
    rintro z ⟨n,h⟩
    induction n generalizing z with
    | zero => change z=y at h; rwa [h]
    | succ n ih =>
      rcases h with p|⟨t,p,e⟩
      · exact ih p
      · exact l.hc _ (ih p) _ e
  have f := s.finite_toSet.subset sub
  have m := loop_of_finite f
  rwa [l.equal m k ((m.mem _).mpr (self ..))]
namespace Mesh
def credit (h : ℕ) (A : Phase) (x : Site) := {w : Pattern |
    ∃ c s, w ∈ boxEvent (orient A h) h (start A h) c s ∧ x ∈ s}
lemma credit_sum (h : ℕ) (A : Phase) (w : Pattern) :
    outerLen (orient A h) (start A h) h w =
      ∑' x : Site, countMark (credit h A x) 1 w := by
  by_cases g : ∃ c, Pair w (orient A h) (start A h) c h
  · obtain ⟨c,p⟩ := g
    obtain ⟨s,k⟩ := p.exists_spanning
    have e (x : Site) : w ∈ credit h A x ↔ x ∈ s := by
      refine ⟨?_,fun u => ⟨c,s,⟨p,k⟩,u⟩⟩
      rintro ⟨t,r,⟨q,v⟩,hr⟩
      obtain rfl := p.finish q.fixed
      rwa [←p.spanning.unique v k]
    rw [p.outer k,tsum_eq_sum (s:=s)]
    · simp [countMark,Set.indicator,e]
    · intro x hx; simp [countMark,e,hx]
  · rw [outer_zero g]
    symm
    apply ENNReal.tsum_eq_zero.mpr
    intro x
    apply indicator_of_notMem
    rintro ⟨c,s,hc,_⟩
    exact g ⟨c,hc.1⟩
lemma credit_unique {h m : ℕ} {A B : Phase} {x : Site} {w : Pattern}
    (p : w ∈ credit h A x) (q : w ∈ credit m B x) : h=m ∧ A=B := by
  obtain ⟨c,s,⟨u,⟨_,l⟩,f,a,b⟩,e⟩ := p
  obtain ⟨t,r,⟨v,⟨_,k⟩,g,j,z⟩,d⟩ := q
  obtain rfl := l.equal k e d
  have eq := frame_unique f g
  have lo := a.symm.trans (eq.1.trans j)
  have hi := b.symm.trans (eq.2.trans z)
  rw [lo,hi] at u
  obtain ⟨sg,ht⟩ := u.unique v
  refine ⟨by omega,?_⟩
  have r := start_phase A h
  rw [sg,lo,start_phase] at r
  exact r.symm
lemma credit_anchor {h : ℕ} {A : Phase} {x : Site} {w : Pattern} (p : w ∈ credit h A x) :
    ∃ y ∈ offsets 1, w ∈ anchored x y := by
  obtain ⟨c,s,⟨_,⟨_,l⟩,f,a,_⟩,e⟩ := p
  refine ⟨lower f,?_,(l.change_base e).anchor f⟩
  rw [offsets,Finset.mem_Icc]
  change (0 ≤ f.lo true+1 ∧ 0 ≤ f.lo false+1) ∧ f.lo true+1 ≤ (↑(1:ℕ):ℤ) ∧ f.lo false+1 ≤ (↑(1:ℕ):ℤ)
  rw [a]
  unfold start; split_ifs <;> omega
lemma credit_bound (n : ℕ) (x : Site) (w : Pattern) :
    ∑ h ∈ range n, ∑ A : Phase, countMark (credit h A x) 1 w ≤
    ∑ y ∈ offsets 1, countMark (anchored x y) 1 w := by
  by_cases e : ∃ h ∈ range n, ∃ A, w ∈ credit h A x
  · obtain ⟨h,hh,A,k⟩ := e
    obtain ⟨y,hy,v⟩ := credit_anchor k
    rw [sum_eq_single_of_mem h hh,sum_eq_single_of_mem A (mem_univ _)]
    · apply le_trans _ (single_le_sum (f := fun y => countMark (anchored x y) 1 w)
        (fun _ _ => bot_le) hy)
      simp [countMark,k,v]
    · exact fun B _ n => indicator_of_notMem (fun u => n (credit_unique u k).2) _
    · intro j _ ne
      exact sum_eq_zero fun B _ => indicator_of_notMem (fun u => ne (credit_unique u k).1) _
  · push Not at e
    exact le_trans (le_of_eq (sum_eq_zero fun h hh => sum_eq_zero fun A _ =>
      indicator_of_notMem (e h hh A) _)) bot_le
#print axioms credit_bound
end Mesh
end Corner

end
end
-- Source module AnchorBudget
section

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner
lemma sum_exchange {α β : Type} (s : Finset α) (f : α → β → ℝ≥0∞) :
    (∑' x, ∑ a ∈ s, f a x) = ∑ a ∈ s, ∑' x, f a x :=
  Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
lemma phase_budget (p q : Bias) (r : Site) :
    ∑ x ∈ offsets 1, law p q (anchored x (x-r)) =
    ∑ y ∈ offsets 1, law p q (anchored (y+r) y) := by
  apply sum_bij' (fun x _ => residue (x-r)) (fun y _ => residue (y+r))
  · exact fun _ _ => residue_mem _
  · exact fun _ _ => residue_mem _
  · exact fun _ hx => residue_cancel hx r
  · intro y hy; simpa [sub_eq_add_neg] using residue_cancel hy (-r)
  · intro x _
    let u := residue (x-r) - (x-r)
    have h : evenShift u := by
      simp only [evenShift,u,residue,Prod.fst_sub,Prod.snd_sub]
      omega
    have k := Measure.map_apply (μ:=law p q) (pull_meas u) (anchor_meas x (x-r))
    rw [law_pull,anchor_pull h,show x+u = residue (x-r)+r by unfold u; abel,
      show x-r+u = residue (x-r) by unfold u; abel] at k
    exact k
theorem anchor_budget (p q : Bias) :
    (∑' x : Site, ∑ y ∈ offsets 1, law p q (anchored x y)) ≤ 4 := by
  have t (y : Site) : (∑' x : Site, law p q (anchored x y)) =
      ∑' r : Site, law p q (anchored (y+r) y) :=
    ((Equiv.addLeft y).tsum_eq (fun x => law p q (anchored x y))).symm
  rw [sum_exchange]
  simp_rw [t]
  rw [←sum_exchange]
  simp_rw [←phase_budget]
  rw [sum_exchange]
  have k (x : Site) : (∑' r : Site, law p q (anchored x (x-r))) ≤ 1 := by
    rw [←measure_iUnion _ (fun r => anchor_meas x (x-r))]
    · exact prob_le_one
    · intro r s ne
      exact Set.disjoint_left.mpr fun _ a b => ne (by
        have eq := anchor_unique a b
        ext <;> simp [Prod.ext_iff] at eq ⊢ <;> omega)
  apply le_trans (sum_le_sum fun x _ => k x)
  rw [sum_const,show (offsets 1).card = 4 by decide]
  norm_num
#print axioms anchor_budget
end Corner


end
end
-- Source module Split
section


open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner.Mesh
def totalW (p q : Bias) (h : ℕ) := ∑ A, W p q A h
lemma budget_integral (p q : Bias) :
    (∫⁻ w, ∑' x : Site, ∑ y ∈ offsets 1, countMark (anchored x y) 1 w ∂law p q) ≤ 4 := by
  have k (x y : Site) := unit_mean p q (anchor_meas x y)
  rw [lintegral_tsum (fun x => (Finset.measurable_fun_sum _
    (fun y _ => (k x y).1)).aemeasurable)]
  refine le_trans (le_of_eq (tsum_congr fun x => ?_)) (anchor_budget p q)
  rw [lintegral_finsetSum _ (fun y _ => (k x y).1)]
  exact sum_congr rfl fun y _ => (k x y).2.trans ofReal_measureReal
theorem split_mass (p q : Bias) : SplitMass (W p q) (totalW p q) := by
  refine ⟨W_nonneg p q,fun _ => rfl,fun n => ?_⟩
  have k (h : ℕ) (A : Phase) := outer_mean p q (orient_sign A h) (start A h) h
  have t (h : ℕ) := Mean.finite univ (fun A _ => k h A) (fun A _ => W_nonneg p q A h)
  have f := Mean.finite (range n) (fun h _ => t h)
    (fun h _ => sum_nonneg fun A _ => W_nonneg p q A h)
  have le : ENNReal.ofReal (∑ h ∈ range n, totalW p q h) ≤ 4 := by
    rw [show ENNReal.ofReal (∑ h ∈ range n, totalW p q h) = _ from f.2.symm]
    refine le_trans (lintegral_mono ?_) (budget_integral p q)
    intro w
    dsimp only
    simp_rw [credit_sum]
    have r := ENNReal.tsum_le_tsum fun x => credit_bound n x w
    simp_rw [sum_exchange (range n),sum_exchange univ] at r
    exact r
  simpa using (ENNReal.ofReal_le_iff_le_toReal (by norm_num : (4:ℝ≥0∞) ≠ ⊤)).mp le
#print axioms split_mass
end Corner.Mesh


end
end
-- Source module Grid
section

open Finset
noncomputable section
namespace Corner.Mesh
abbrev Cell := ℕ × Phase × ℕ
def backwards (A : Phase) (h : ℕ) (z : Cell) := reverseChild A z.2.1 h z.1
def width (A : Phase) (h : ℕ) (z : Cell) := h-z.1-(if backwards A h z then 1 else 0)
def axisI (A : Phase) (h : ℕ) (z : Cell) (b : Bool) :=
  let j := if b then z.2.2 else width A h z-z.2.2
  if backwards A h z then h-j else j
def rises (A : Phase) (h : ℕ) (z : Cell) (b : Bool) : ℤ := axisI A h z b
def indices (A B : Phase) (h m : ℕ) :=
  (range (width A h (m,B,0)+1)).filter (fun j => j%2=indexChild A B h m)
def valid (A : Phase) (h : ℕ) (z : Cell) := z.1<h ∧ z.2.2 ∈ indices A z.2.1 h z.1
def signed (d : ℤ) (A : Phase) (h : ℕ) (z : Cell) := if backwards A h z then -d else d
variable {A B : Phase} {h m j : ℕ} {z : Cell} {a r : Bounds} {d e : ℤ}
lemma valid_iff : valid A h z ↔ z.1<h ∧ z.2.2 ≤ width A h z ∧
    z.2.2%2=indexChild A z.2.1 h z.1 := by
  simp only [valid,indices,mem_filter,mem_range,Nat.lt_succ_iff]; rfl
lemma axis_bound (v : valid A h z) (b : Bool) : axisI A h z b ≤ h := by
  obtain ⟨u,t,_⟩ := valid_iff.mp v
  cases b <;> cases g : backwards A h z <;> simp [axisI,width,g] at t ⊢ <;> omega
lemma sign_good (hd : d=1 ∨ d= -1) :
    signed d A h z=1 ∨ signed d A h z= -1 := by unfold signed; split <;> omega
lemma allowed (v : valid A h z) (k : ∀ b, 0 < axisI A h z b) (d : ℤ) :
    permitted d h (signed d A h z) z.1 (rises A h z) := by
  obtain ⟨u,t,_⟩ := valid_iff.mp v
  cases g : backwards A h z
  · refine ⟨by omega,Or.inl ⟨by simp [signed,g],fun b => by have := k b; unfold rises; omega,?_⟩⟩
    simp [rises,axisI,width,g] at t ⊢
    omega
  · refine ⟨by omega,Or.inr ⟨by simp [signed,g],?_,?_⟩⟩
    · intro b; cases b <;> simp [rises,axisI,width,g] at t ⊢ <;> omega
    · simp [rises,axisI,width,g] at t ⊢; omega
lemma diff_val (x y : Bool) : bitDiff x y = (x.toNat+y.toNat)%2 := by
  cases x <;> cases y <;> decide
lemma diff_mod (x y d e : ℤ) :
    (bitDiff (bitAt d x) (bitAt e y) : ℤ) =
      (y-x+(if e=1 then 0 else 1)+(if d=1 then 0 else 1))%2 := by
  have := bit_parity d x
  have := bit_parity e y
  rw [diff_val]; omega
lemma diff_inj (x y t : Bool) (v : bitDiff x y=bitDiff x t) : y=t := by
  cases x <;> cases y <;> cases t <;> simp_all [bitDiff]
#print axioms allowed
end Corner.Mesh


end
end
-- Source module CellPhase
section

noncomputable section
namespace Corner.Mesh
variable {A : Phase} {h : ℕ} {z : Cell} {a r : Bounds} {d : ℤ}
lemma diff_bound (x y : Bool) : bitDiff x y ≤ 1 := by unfold bitDiff; split <;> omega
def chooseBit (A : Phase) (b : Bool) := if b then A.1 else A.2
lemma grid_parity (v : valid A h z) (b : Bool) :
    (bitDiff (chooseBit A b) (chooseBit z.2.1 b) : ℤ) =
      (rises A h z b + (if backwards A h z then 1 else 0))%2 := by
  obtain ⟨u,t,j⟩ := valid_iff.mp v
  have k := diff_bound A.1 z.2.1.1
  have l := diff_bound A.2 z.2.1.2
  unfold indexChild at j
  unfold width backwards at t
  cases g : reverseChild A z.2.1 h z.1 <;>
    have e := g <;> simp [reverseChild] at e <;> cases b <;>
    simp [chooseBit,rises,axisI,width,backwards,g] at t j ⊢ <;> omega
lemma bit_at_coord (a : Bounds) (d : ℤ) (b : Bool) :
    chooseBit (phaseAt d a) b = bitAt d (a b) := by cases b <;> rfl
def parityRise (a r i : Bounds) := ∀ b, (r b - a b)%2 = i b%2
lemma cell_phase (hd : d=1 ∨ d= -1) (v : valid (phaseAt d a) h z)
    (k : parityRise a r (rises (phaseAt d a) h z)) :
    phaseAt (signed d (phaseAt d a) h z) r = z.2.1 := by
  have e (b : Bool) :
      chooseBit (phaseAt (signed d (phaseAt d a) h z) r) b = chooseBit z.2.1 b := by
    apply diff_inj (chooseBit (phaseAt d a) b)
    have t := grid_parity v b
    rw [bit_at_coord,bit_at_coord]
    rw [bit_at_coord] at t
    have u := diff_mod (a b) (r b) d (signed d (phaseAt d a) h z)
    have l := k b
    unfold signed at *
    split_ifs at * <;> omega
  exact Prod.ext (e true) (e false)
lemma compat_child {e : ℤ} {m : ℕ} {i : Bounds} (hd : d=1 ∨ d= -1)
    (g : compatible d a h) (f : permitted d h e m i) (k : parityRise a r i) :
    compatible e r m := by
  have x := k true
  have y := k false
  unfold compatible at g ⊢
  rcases f with ⟨_,⟨t,_,v⟩|⟨t,_,v⟩⟩ <;> split_ifs at * <;> omega
#print axioms cell_phase
end Corner.Mesh


end
end
-- Source module InverseGrid
section

noncomputable section
namespace Corner.Mesh
variable {A : Phase} {h m : ℕ} {a r i : Bounds} {d e : ℤ}
lemma child_index (hd : d=1 ∨ d= -1) (g : permitted d h e m i)
    (k : parityRise a r i) :
    ∃ z, valid (phaseAt d a) h z ∧ z.1=m ∧ signed d (phaseAt d a) h z=e ∧
      rises (phaseAt d a) h z=i := by
  let X := phaseAt d a
  let Y := phaseAt e r
  have u : (bitDiff X.1 Y.1 : ℤ) =
      (r true-a true+(if e=1 then 0 else 1)+(if d=1 then 0 else 1))%2 :=
    diff_mod .. 
  have v : (bitDiff X.2 Y.2 : ℤ) =
      (r false-a false+(if e=1 then 0 else 1)+(if d=1 then 0 else 1))%2 :=
    diff_mod ..
  have t := k true
  have f := k false
  change ∃ z, valid X h z ∧ z.1=m ∧ signed d X h z=e ∧ rises X h z=i
  rcases g with ⟨lt,⟨s,p,l⟩|⟨s,p,l⟩⟩
  · have x := p true
    have y := p false
    have b : reverseChild X Y h m = false := by
      simp only [reverseChild,decide_eq_false_iff_not,not_not]
      split_ifs at u v <;> omega
    refine ⟨(m,Y,(i true).toNat),?_,rfl,?_,?_⟩
    · rw [valid_iff]
      simp only [width,backwards,indexChild,b,Bool.false_eq_true,ite_false]
      split_ifs at u <;> omega
    · simp [signed,backwards,b,s]
    · funext o; cases o <;> simp [rises,axisI,width,backwards,b] <;> omega
  · obtain ⟨x,x'⟩ := p true
    obtain ⟨y,y'⟩ := p false
    have b : reverseChild X Y h m = true := by
      simp only [reverseChild,decide_eq_true_eq]
      split_ifs at u v <;> omega
    refine ⟨(m,Y,((h:ℤ)-i true).toNat),?_,rfl,?_,?_⟩
    · rw [valid_iff]
      simp only [width,backwards,indexChild,b,ite_true]
      split_ifs at u <;> omega
    · simp [signed,backwards,b,s]
    · funext o; cases o <;> simp [rises,axisI,width,backwards,b] <;> omega
lemma cell_inj {z y : Cell} (v : valid A h z) (w : valid A h y)
    (m : z.1=y.1) (b : z.2.1=y.2.1) (i : rises A h z=rises A h y) : z=y := by
  obtain ⟨r,B,j⟩ := z
  obtain ⟨s,C,k⟩ := y
  dsimp only at m b
  subst s C
  have l := congrFun i true
  have x := (valid_iff.mp v).2.1
  have t := (valid_iff.mp w).2.1
  simp only [rises,axisI,width,backwards,ite_true] at l x t
  have : j=k := by split_ifs at * <;> omega
  rw [this]
#print axioms child_index
end Corner.Mesh


end
end
-- Source module MarkedMass
section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Mesh
def pointProb (p q : Bias) (b : Bool) (d : ℤ) (h : ℕ) (a r i : ℤ) :=
  if 0 < i ∧ a<r then (law p q).real (mark b d h a r i) else 0
lemma point_pos (p q : Bias) (b : Bool) (d : ℤ) (h : ℕ) (a r i : ℤ) :
    0 ≤ pointProb p q b d h a r i := by
  unfold pointProb; split; exact measureReal_nonneg; exact le_rfl
lemma point_sum (p q : Bias) (b : Bool) (a : ℤ) {d : ℤ} (hd : d=1 ∨ d= -1)
    {h i : ℕ} (hu : i ≤ h) :
    HasSum (fun r => pointProb p q b d h a r i)
      (excursionMass (effective p q b d a) h * visit (effective p q b d a) h i) := by
  by_cases hi : 0 < i
  · have inj : Function.Injective (fun n : ℕ => a+(n:ℤ)) := by intro n m; dsimp; omega
    refine (inj.hasSum_iff ?_).mp ?_
    · intro j hj
      have t : ¬a < j := fun u => hj ⟨(j-a).toNat,by dsimp; omega⟩
      simp [pointProb,t]
    refine (visit_mass p q b a hd hi hu).congr_fun ?_
    intro n
    simp only [Function.comp_apply,pointProb]
    split
    · rfl
    next e =>
      have f : mark b d h a (a+n) i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        have z := hw.1
        rw [show a+n=a by omega] at z
        omega
      simp [f]
  · simp [pointProb,show i=0 by omega]
def pointPair (p q : Bias) (d : ℤ) (h : ℕ) (a r i : Bounds) :=
  pointProb p q true d h (a true) (r true) (i true) *
  pointProb p q false d h (a false) (r false) (i false)
lemma pair_pos (p q : Bias) (d : ℤ) (h : ℕ) (a r i : Bounds) :
    0 ≤ pointPair p q d h a r i := mul_nonneg (point_pos ..) (point_pos ..)
lemma point_parity (p q : Bias) (b : Bool) {d : ℤ} (hd : d=1 ∨ d= -1)
    {h : ℕ} {a r i : ℤ} (u : pointProb p q b d h a r i ≠ 0) :
    (r-a)%2 = i%2 := by
  by_contra e
  have z : mark b d h a r i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have := hw.1
    have := walk_parity hd w b r
    have := walk_parity hd w b a
    omega
  simp [pointProb,z] at u
def eligible (a r i : Bounds) := ∀ b, 0 < i b ∧ a b<r b
instance (a r i : Bounds) : Decidable (eligible a r i) := by unfold eligible; infer_instance
def piece (d : ℤ) (h : ℕ) (a : Bounds) (z : Cell) (r : Bounds) :=
  let A := phaseAt d a
  let i := rises A h z
  if eligible a r i then markLen d h a (signed d A h z) z.1 r i else 0
lemma piece_mean (p q : Bias) {d : ℤ} {h : ℕ} {a : Bounds} {z : Cell}
    (hd : d=1 ∨ d= -1) (g : compatible d a h) (v : valid (phaseAt d a) h z) (r : Bounds) :
    Mean p q (piece d h a z r)
      (W p q z.2.1 z.1 * pointPair p q d h a r (rises (phaseAt d a) h z)) := by
  let A := phaseAt d a
  let i := rises A h z
  let e := signed d A h z
  have he : e=1 ∨ e= -1 := sign_good hd
  change Mean p q (if eligible a r i then markLen d h a e z.1 r i else 0)
    (W p q z.2.1 z.1 * pointPair p q d h a r i)
  by_cases k : eligible a r i
  · have u := allowed v (fun b => by have t : 0 < (axisI A h z b : ℤ) := (k b).1; exact_mod_cast t) d
    have l := weighted_erasure p q he u (fun b => (k b).2)
    have j : pointPair p q d h a r i = markProd p q d h a r i := by
      simp only [pointPair,pointProb,ite_eq_left (k _),markProd]
    rw [ite_eq_left k]
    by_cases t : pointPair p q d h a r i = 0
    · rw [←j,t,mul_zero] at l
      rw [t,mul_zero]; exact l
    · have b : parityRise a r i := by
        unfold pointPair at t
        intro b
        cases b
        · exact point_parity p q false hd (right_ne_zero_of_mul t)
        · exact point_parity p q true hd (left_ne_zero_of_mul t)
      rw [←j,weight_at p q he (compat_child hd g u b),cell_phase hd v b] at l
      exact l
  · have t : pointPair p q d h a r i = 0 := by
      unfold eligible at k
      push Not at k
      obtain ⟨b,y⟩ := k
      have : ¬ (0 < i b ∧ a b < r b) := by omega
      cases b <;> simp [pointPair,pointProb,this]
    rw [ite_eq_right k,t,mul_zero]
    exact ⟨measurable_zero,by simp⟩
#print axioms piece_mean
end Corner.Mesh


end
end
-- Source module ExpectedRemoval
section

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner.Mesh
def eachMass (p q : Bias) (A : Phase) (h : ℕ) (z : Cell) :=
  let x := phase p A.1
  let y := phase q A.2
  excursionMass x h * excursionMass y h *
    (visit x h (axisI A h z true) * visit y h (axisI A h z false) * W p q z.2.1 z.1)
def contributions (d : ℤ) (h : ℕ) (a : Bounds) (z : Cell) (w : Pattern) :=
  ∑' r : Bounds, piece d h a z r w
def removedLen (d : ℤ) (h : ℕ) (a : Bounds) (w : Pattern) :=
  ∑ m ∈ range h, ∑ B : Phase, ∑ j ∈ indices (phaseAt d a) B h m, contributions d h a (m,B,j) w
variable {d : ℤ} {h : ℕ} {a : Bounds} {z : Cell}
lemma contributions_mean (p q : Bias) (hd : d=1 ∨ d= -1) (g : compatible d a h)
    (v : valid (phaseAt d a) h z) :
    Mean p q (contributions d h a z) (eachMass p q (phaseAt d a) h z) ∧
      0 ≤ eachMass p q (phaseAt d a) h z := by
  let A := phaseAt d a
  have u := point_sum p q true (a true) hd (axis_bound v true)
  have t := point_sum p q false (a false) hd (axis_bound v false)
  rw [phase_x] at u
  rw [phase_y] at t
  have S := (two_sums true u t (fun _ => point_pos ..) (fun _ => point_pos ..)).mul_left
    (W p q z.2.1 z.1)
  have eq : HasSum (fun r => W p q z.2.1 z.1 * pointPair p q d h a r (rises A h z))
      (eachMass p q A h z) := by
    unfold eachMass
    dsimp only [A]
    rw [←mul_assoc,mul_comm _ (W ..),←mul_mul_mul_comm]
    exact S
  have nn (r : Bounds) := mul_nonneg (W_nonneg p q z.2.1 z.1)
    (pair_pos p q d h a r (rises A h z))
  exact ⟨Mean.sum (piece_mean p q hd g v) nn eq,eq.nonneg nn⟩
theorem removed_mean (p q : Bias) (hd : d=1 ∨ d= -1) (g : compatible d a h) :
    let A := phaseAt d a
    let x := phase p A.1
    let y := phase q A.2
    Mean p q (removedLen d h a)
      (excursionMass x h * excursionMass y h * ∑ m ∈ range h, rawRemoval x y A (W p q) h m) ∧
    0 ≤ excursionMass x h * excursionMass y h * ∑ m ∈ range h, rawRemoval x y A (W p q) h m := by
  intro A x y
  have t (m : ℕ) (hm : m ∈ range h) (B : Phase) (j : ℕ) (hj : j ∈ indices A B h m) :=
    contributions_mean p q hd g (z:=(m,B,j)) ⟨mem_range.mp hm,hj⟩
  have u (m : ℕ) (hm : m ∈ range h) (B : Phase) :=
    Mean.finite (indices A B h m) (fun j hj => (t m hm B j hj).1) (fun j hj => (t m hm B j hj).2)
  have r (m : ℕ) (hm : m ∈ range h) (B : Phase) :=
    sum_nonneg (s:=indices A B h m) (fun j hj => (t m hm B j hj).2)
  have k (m : ℕ) (hm : m ∈ range h) := Mean.finite univ (fun B _ => u m hm B) (fun B _ => r m hm B)
  have l (m : ℕ) (hm : m ∈ range h) := sum_nonneg (s:=univ) fun B _ => r m hm B
  simp only [rawRemoval,rawKernel,gridSum,sum_mul,mul_sum]
  exact ⟨Mean.finite _ k l,sum_nonneg l⟩
#print axioms removed_mean
end Corner.Mesh


end
end
-- Source module Owner
section

open Finset
noncomputable section
namespace Corner.Mesh
def owns (w : Pattern) (d : ℤ) (h : ℕ) (a : Bounds) (z : Cell)
    (r t : Bounds) (s : Finset Site) : Prop :=
  let A := phaseAt d a
  let i := rises A h z
  eligible a r i ∧ w ∈ boxEvent (signed d A h z) z.1 r t s ∩ containsAt d h a r t i
variable {w : Pattern} {d : ℤ} {a c r t : Bounds} {h : ℕ} {z : Cell} {s : Finset Site}
lemma owns.parent (u : owns w d h a z r t s) (hd : d=1 ∨ d= -1) (g : compatible d a h)
    (hh : 0 < h) : ∃ c, Pair w d a c h := by
  choose c hc using u.2.2.2
  exact ⟨c,hd,g,by omega,fun b => (hc b).2⟩
lemma owns.parity (u : owns w d h a z r t s) (hd : d=1 ∨ d= -1) :
    parityRise a r (rises (phaseAt d a) h z) := by
  intro b
  have l := congrFun u.2.2.1 b
  unfold baseRise at l
  have := walk_parity hd w b (r b)
  have := walk_parity hd w b (a b)
  omega
lemma owns.inner (u : owns w d h a z r t s) (v : valid (phaseAt d a) h z)
    (p : Pair w d a c h) : Inner w d a c h s := by
  refine ⟨_,r,t,_,u.2.1.1,?_,?_,u.2.1.2⟩
  · intro b
    obtain ⟨k,hk,l⟩ := u.2.2.2 b
    rw [←l.finish (p.2.2.2 b)]
    exact ⟨(u.1 b).2,hk⟩
  · unfold Child
    rw [u.2.2.1]
    exact allowed v (fun b => by have k := (u.1 b).1; unfold rises at k; exact_mod_cast k) d
lemma has_owner (p : Pair w d a c h) (l : Inner w d a c h s) :
    ∃ z, valid (phaseAt d a) h z ∧ ∃ r t, owns w d h a z r t s := by
  obtain ⟨e,r,t,m,k,u,j,v⟩ := l
  have := k.2.2.1
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, m=n := ⟨m.toNat,by omega⟩
  have b : parityRise a r (baseRise w d a r) := by
    intro o
    have := walk_parity p.1 w o (r o)
    have := walk_parity p.1 w o (a o)
    unfold baseRise; omega
  obtain ⟨z,hz,hm,he,hi⟩ := child_index p.1 (m:=n) j b
  refine ⟨z,hz,r,t,?_⟩
  simp only [owns,hm,he,hi,Set.mem_inter_iff]
  refine ⟨?_,⟨k,v⟩,rfl,fun o => ⟨c o,(u o).2,p.2.2.2 o⟩⟩
  intro o
  have y := (k.2.2.2 o).1
  exact ⟨sub_pos.mpr ((p.2.2.2 o).2.2.1 _ (u o).1 (by have := (u o).2; omega)).1,(u o).1⟩
lemma owns.unique {y : Cell} {r' t' : Bounds} (u : owns w d h a z r t s)
    (v : owns w d h a y r' t' s) (hd : d=1 ∨ d= -1)
    (vz : valid (phaseAt d a) h z) (vy : valid (phaseAt d a) h y) :
    z=y ∧ r=r' ∧ t=t' := by
  obtain ⟨_,f,hf,kf⟩ := u.2.1.2
  obtain ⟨_,g,hg,kg⟩ := v.2.1.2
  have eq := frame_unique f g
  obtain rfl := hf.symm.trans (eq.1.trans hg)
  obtain rfl := kf.symm.trans (eq.2.trans kg)
  obtain ⟨e,l⟩ := u.2.1.1.unique v.2.1.1
  have p := cell_phase hd vz (u.parity hd)
  rw [e,cell_phase hd vy (v.parity hd)] at p
  exact ⟨cell_inj vz vy (by omega) p.symm (u.2.2.1.symm.trans v.2.2.1),rfl,rfl⟩
#print axioms has_owner
#print axioms owns.unique
end Corner.Mesh


end
end
-- Source module Allocation
section

open Finset
open scoped ENNReal
noncomputable section
namespace Corner.Mesh
open Classical in
def fee (w : Pattern) (d : ℤ) (h : ℕ) (a : Bounds) (s : Finset Site) (z : Cell)
    (r t : Bounds) : ℝ≥0∞ := if owns w d h a z r t s then s.card else 0
def allocated (w : Pattern) (d : ℤ) (h : ℕ) (a : Bounds) (s : Finset Site) :=
  ∑ m ∈ range h, ∑ B : Phase, ∑ j ∈ indices (phaseAt d a) B h m,
    ∑' r : Bounds, ∑' t : Bounds, fee w d h a s (m,B,j) r t
variable {w : Pattern} {d : ℤ} {a c : Bounds} {h : ℕ} {s : Finset Site}
lemma fee_sum (w : Pattern) (d : ℤ) (h : ℕ) (a : Bounds) (z : Cell) :
    contributions d h a z w =
      ∑' s : Finset Site, ∑' r : Bounds, ∑' t : Bounds, fee w d h a s z r t := by
  conv => rhs; rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [ENNReal.tsum_comm]
  by_cases k : eligible a r (rises (phaseAt d a) h z)
  · simp only [piece,k,ite_true,markLen]
    refine tsum_congr fun t => tsum_congr fun s => ?_
    by_cases b : w ∈ boxEvent (signed d (phaseAt d a) h z) z.1 r t s ∩
        containsAt d h a r t (rises (phaseAt d a) h z)
    · rw [countMark,Set.indicator_of_mem b,fee,ite_eq_left (show owns w d h a z r t s from ⟨k,b⟩)]
    · rw [countMark,Set.indicator_of_notMem b,fee,ite_eq_right (show ¬owns w d h a z r t s from fun u => b u.2)]
  · simp [piece,k,fee,owns]
lemma allocation_sum (w : Pattern) (d : ℤ) (h : ℕ) (a : Bounds) :
    removedLen d h a w = ∑' s, allocated w d h a s := by
  simp only [allocated,removedLen,fee_sum,sum_exchange]
lemma unpaid (e : ∀ z, valid (phaseAt d a) h z → ∀ r t, ¬ owns w d h a z r t s) :
    allocated w d h a s = 0 := by
  refine sum_eq_zero fun m hm => sum_eq_zero fun B _ => sum_eq_zero fun j hj =>
    ENNReal.tsum_eq_zero.mpr fun r => ENNReal.tsum_eq_zero.mpr fun t => ?_
  exact ite_eq_right (e (m,B,j) ⟨mem_range.mp hm,hj⟩ r t)
lemma paid (hd : d=1 ∨ d= -1) {z : Cell} (v : valid (phaseAt d a) h z)
    {r t : Bounds} (k : owns w d h a z r t s) :
    allocated w d h a s = ↑s.card := by
  obtain ⟨m,B,j⟩ := z
  have e {l : ℕ} {C : Phase} {i : ℕ} (hl : l ∈ range h) (hi : i ∈ indices (phaseAt d a) C h l)
      (u y : Bounds) (b : ¬(l=m ∧ C=B ∧ i=j ∧ u=r ∧ y=t)) :
      fee w d h a s (l,C,i) u y = 0 := by
    apply ite_eq_right
    intro g
    obtain ⟨eq,h1,h2⟩ := owns.unique g k hd ⟨mem_range.mp hl,hi⟩ v
    simp only [Prod.mk.injEq] at eq
    exact b ⟨eq.1,eq.2.1,eq.2.2,h1,h2⟩
  have hm : m ∈ range h := mem_range.mpr v.1
  have hj : j ∈ indices (phaseAt d a) B h m := v.2
  unfold allocated
  rw [sum_eq_single_of_mem m hm,sum_eq_single_of_mem B (mem_univ _),sum_eq_single_of_mem j hj,
    tsum_eq_single r,tsum_eq_single t]
  · exact ite_eq_left k
  · exact fun y hy => e hm hj r y (fun u => hy u.2.2.2.2)
  · exact fun u hu => ENNReal.tsum_eq_zero.mpr fun y => e hm hj u y (fun v => hu v.2.2.2.1)
  · exact fun i hi ne => ENNReal.tsum_eq_zero.mpr fun u => ENNReal.tsum_eq_zero.mpr fun y =>
      e hm hi u y (fun v => ne v.2.2.1)
  · exact fun C _ ne => sum_eq_zero fun i hi => ENNReal.tsum_eq_zero.mpr fun u =>
      ENNReal.tsum_eq_zero.mpr fun y => e hm hi u y (fun v => ne v.2.1)
  · exact fun l hl ne => sum_eq_zero fun C _ => sum_eq_zero fun i hi => ENNReal.tsum_eq_zero.mpr fun u =>
      ENNReal.tsum_eq_zero.mpr fun y => e hl hi u y (fun v => ne v.1)
theorem allocation (p : Pair w d a c h) :
    removedLen d h a w = ∑ s ∈ inners w d a c h, (s.card:ℝ≥0∞) := by
  rw [allocation_sum,tsum_eq_sum (s:=inners w d a c h)]
  · refine sum_congr rfl fun s hs => ?_
    obtain ⟨z,v,r,t,k⟩ := has_owner p ((p.inner_iff s).mp hs)
    exact paid p.1 v k
  · exact fun s hs => unpaid fun z v _ _ k => hs ((p.inner_iff s).mpr (k.inner v p))
#print axioms allocation
end Corner.Mesh


end
end
-- Source module BiasedRecurrence
section

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner.Mesh
variable {d : ℤ} {h : ℕ} {a : Bounds}
lemma partition_edges (hd : d=1 ∨ d= -1) (g : compatible d a h) (hh : 0<h) (w : Pattern) :
    preCount d a h w = outerLen d a h w + removedLen d h a w := by
  by_cases e : ∃ c, Pair w d a c h
  · obtain ⟨c,p⟩ := e
    obtain ⟨s,k⟩ := p.exists_spanning
    rw [p.before,p.outer k,allocation p,p.accounting k,Nat.cast_add,Nat.cast_sum]
  · have k (c : Bounds) : w ∉ fixedPair d h a c := by
      intro v
      exact e ⟨c,hd,g,by omega,fun b => ((fixed_iff w b d h a c).mp v).1⟩
    have z (s : Finset Site) : allocated w d h a s = 0 :=
      unpaid fun _ _ _ _ t => e (t.parent hd g hh)
    rw [outer_zero e,allocation_sum,ENNReal.tsum_eq_zero.mpr z,zero_add]
    exact ENNReal.tsum_eq_zero.mpr fun c => Set.indicator_of_notMem (k c) _
lemma gross_pos (p q : Bias) (hd : d=1 ∨ d= -1) (a : Bounds) (h : ℕ) :
    let x := effective p q true d (a true)
    let y := effective p q false d (a false)
    0 ≤ excursionMass x h * excursionMass y h * rawTotal x y h := by
  intro x y
  have l (b : Bool) := (half_sum p q b hd a h).nonneg
    (fun c => sum_nonneg fun j _ => side_pos ..)
  rw [rawTotal,mul_add]
  apply add_nonneg
  · rw [mul_comm (excursionMass x h)]
    exact l false
  · exact l true
theorem exact_deletion (p q : Bias) : ExactDeletion p q (W p q) := by
  intro h hh A x y
  let d := orient A h
  let a := start A h
  have hd := orient_sign A h
  have g := start_compat A h
  have k := start_phase A h
  have r := removed_mean p q hd g
  have b := preCount_mean p q hd a h
  have nn := gross_pos p q hd a h
  simp only [phase_x,phase_y,a,k] at nn b
  simp only [k] at r
  have l := (outer_mean p q hd a h).plus r.1 (W_nonneg p q A h) r.2
  have t := (l.replace (G:=preCount d a h) (partition_edges hd g (by omega))).2
  have eq := ENNReal.ofReal_eq_ofReal_iff nn (add_nonneg (W_nonneg p q A h) r.2) |>.mp
    (b.2.symm.trans t)
  rw [rawRemainder,mul_sub]
  exact eq_sub_of_add_eq eq.symm
theorem biased_recurrence (p q : Bias) : Rec (totalW p q) :=
  recurrence_of_deletion (split_mass p q) (exact_deletion p q)
theorem biased_height (p q : Bias) (g : ¬surfaceOrder (totalW p q)) :
    Scale (totalW p q) (-(1+alpha)) (fun _ => True) :=
  height_exponent (biased_recurrence p q) g
#print axioms exact_deletion
#print axioms biased_recurrence
#print axioms biased_height
end Corner.Mesh


end
end
-- Source module HeightMass
section

open Filter Finset
open scoped Topology
noncomputable section
namespace Corner.Mesh
theorem biased_alternative (p q : Bias) :
    surfaceOrder (totalW p q) ∨ Scale (totalW p q) (-(1+alpha)) (fun _ => True) :=
  or_iff_not_imp_left.mpr (biased_height p q)
theorem vertex_bound (p q : Bias) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      totalW p q n ≤ C*(n:ℝ)^(-(1+alpha)) ∧
      4 - (∑ j ∈ range n, totalW p q j) ≤ C/(n:ℝ)^alpha := by
  have r := biased_recurrence p q
  obtain ⟨K,k,l⟩ := first_w r
  obtain ⟨B,b,e⟩ := coarse (first_system r)
  refine ⟨max K B,lt_max_of_lt_left k,?_⟩
  filter_upwards [l,e,eventually_gt_atTop 0] with n hn en h
  have t : 0 < (n:ℝ) := by positivity
  constructor
  · rw [Real.rpow_neg t.le,Real.rpow_add t,Real.rpow_one,←div_eq_mul_inv,mul_comm (n:ℝ),div_mul_eq_div_div]
    apply (le_div_iff₀ t).mpr
    rw [mul_comm]
    exact hn.trans (div_le_div_of_nonneg_right (le_max_left ..) (by positivity))
  · have u := (running_bound r n).1.1
    exact (le_abs_self _).trans (u.trans ((le_abs_self _).trans
      (en.trans (div_le_div_of_nonneg_right (le_max_right ..) (by positivity)))))
theorem total_sum (p q : Bias) : HasSum (totalW p q) 4 := by
  have r := biased_recurrence p q
  obtain ⟨C,hc,e⟩ := vertex_bound p q
  have t : Tendsto (fun n : ℕ => (n:ℝ)^alpha) atTop atTop :=
    (tendsto_rpow_atTop alpha_bounds.1).comp tendsto_natCast_atTop_atTop
  have l : Tendsto (fun n : ℕ => 4-C/(n:ℝ)^alpha) atTop (𝓝 4) := by
    simpa using (tendsto_const_nhds (x:=(4:ℝ))).sub ((tendsto_const_nhds (x:=C)).div_atTop t)
  apply (hasSum_iff_tendsto_nat_of_nonneg r.pos _).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
    (e.mono fun n hn => sub_le_comm.mp hn.2) (Eventually.of_forall r.bound)
#print axioms total_sum
#print axioms biased_alternative
end Corner.Mesh


end
end
-- Source module FaceShift
section

open Set
noncomputable section
namespace Corner
def faceMap (u : ℤ) : ℤ ≃ ℤ where
  toFun x := if u%2=0 then x+u else u-1-x
  invFun x := if u%2=0 then x-u else u-1-x
  left_inv := by intro x; split_ifs <;> simp
  right_inv := by intro x; split_ifs <;> simp
lemma face_step (u : Site) (w : Pattern) (j : ℤ) :
    dx (pull u w) true j = altitude w true (faceMap u.1 j) -
      altitude w true (faceMap u.1 (j-1)) := by
  simp only [faceMap,Equiv.coe_fn_mk]
  by_cases g : u.1%2=0
  · simp only [g,ite_true,show j-1+u.1=j+u.1-1 by omega,alt_step]
    simp only [dx,pull,Function.comp_apply,relabel,Equiv.coe_fn_mk,shift,g,ite_true,show (j+u.1)%2=j%2 by omega]
  · have t := alt_step w true (u.1-j)
    rw [show u.1-j-1=u.1-1-j by omega] at t
    simp only [ite_eq_right g,show u.1-1-(j-1)=u.1-j by omega]
    simp only [dx,pull,Function.comp_apply,relabel,shift,Equiv.coe_fn_mk,ite_true,ite_eq_right g] at t ⊢
    split_ifs at * <;> omega
lemma face_alt (u : Site) (w : Pattern) (j : ℤ) :
    altitude (pull u w) true j = altitude w true (faceMap u.1 j) - altitude w true (faceMap u.1 0) := by
  have e (x : ℤ) := (alt_step (pull u w) true x).trans (face_step u w x)
  induction j using Int.induction_on with
  | zero => simp [altitude,trail]
  | succ n ih => have t := e (↑n+1); rw [add_sub_cancel_right] at t; omega
  | pred n ih => have t := e (-↑n); omega
def covered (w : Pattern) (x : Site) (i : ℤ) :=
  (∃ y ∈ component w x, y.1 ≤ i+1) ∧ ∃ z ∈ component w x, i ≤ z.1
lemma covered_shift (u : Site) (w : Pattern) (x : Site) (i : ℤ) :
    covered (pull u w) x i ↔ covered w (move u x) (faceMap u.1 i) := by
  unfold covered
  rw [←comp_image]
  simp only [Set.exists_mem_image]
  simp only [move,faceMap,shift,Equiv.coe_fn_mk,Equiv.prodCongr_apply,Prod.map_fst]
  by_cases g : u.1%2=0
  · simp only [ite_eq_left g]
    constructor <;> rintro ⟨⟨z,hz,e⟩,y,hy,l⟩ <;>
      exact ⟨⟨z,hz,by omega⟩,y,hy,by omega⟩
  · simp only [ite_eq_right g]
    rw [and_comm]
    constructor <;> rintro ⟨⟨z,hz,e⟩,y,hy,l⟩ <;>
      exact ⟨⟨z,hz,by omega⟩,y,hy,by omega⟩
lemma covered_frame {w : Pattern} {x : Site} {s : Finset Site} (l : Loop w s x)
    (f : Frame s) (i : ℤ) : covered w x i ↔ f.lo true ≤ i ∧ i ≤ f.hi true := by
  constructor
  · rintro ⟨⟨y,hy,e⟩,z,hz,t⟩
    have k : f.lo true < y.1 := (f.inside y ((l.mem _).mpr hy) true).1
    have u : z.1 ≤ f.hi true := (f.inside z ((l.mem _).mpr hz) true).2
    omega
  · intro e
    obtain ⟨y,hy,k⟩ := f.left true
    obtain ⟨z,hz,t⟩ := f.right true
    change y.1 = _ at k
    change z.1 = _ at t
    exact ⟨⟨y,(l.mem _).mp hy,by omega⟩,z,(l.mem _).mp hz,by omega⟩
#print axioms covered_frame
end Corner


end
end
-- Source module HeightShift
section

open MeasureTheory Set
noncomputable section
namespace Corner
variable {w : Pattern} {x : Site} {s : Finset Site}
def spread (w : Pattern) (_x : Site) (i j : ℤ) :=
  |altitude w true i - altitude w true j|
lemma Loop.spanHeight (l : Loop w s x) (f : Frame s) :
    (∀ i j, covered w x i → covered w x j → spread w x i j ≤ height w s x f) ∧
    ∃ i j, covered w x i ∧ covered w x j ∧ spread w x i j = height w s x f := by
  let d := direction w s x
  let X := walk w d true
  let h := height w s x f
  let a := f.lo true
  let c := f.hi true
  have p : Pair w d f.lo f.hi h := l.pair f
  have q : Exc X a c h := p.2.2.2 true
  have b (i : ℤ) (e : covered w x i) : X a ≤ X i ∧ X i ≤ X a+h := by
    have t : a ≤ i ∧ i ≤ c := (covered_frame l f i).mp e
    have y := q.2.1
    have := p.2.2.1
    by_cases g : a < i ∧ i < c
    · have := q.2.2.1 i g.1 g.2; omega
    · rcases (show i=a ∨ i=c by omega) with rfl|rfl <;> omega
  have r (i j : ℤ) : spread w x i j = |X i-X j| := by
    have : d=1 ∨ d= -1 := p.1
    rcases this with g|g <;> simp [spread,X,walk,g,neg_add_eq_sub,abs_sub_comm]
  constructor
  · intro i j u v
    rw [r,abs_le]
    have := b i u; have := b j v
    change -h ≤ _ ∧ _ ≤ h
    omega
  · obtain ⟨i,u,v,t⟩ := q.2.2.2
    refine ⟨i,a,(covered_frame l f i).mpr ⟨u.le,v.le⟩,
      (covered_frame l f a).mpr ⟨le_rfl,u.le.trans v.le⟩,?_⟩
    rw [r,t,add_sub_cancel_left,abs_of_pos p.2.2.1]
lemma spread_shift (u : Site) (w : Pattern) (x : Site) (i j : ℤ) :
    spread (pull u w) x i j = spread w (move u x) (faceMap u.1 i) (faceMap u.1 j) := by
  simp only [spread,face_alt,sub_sub_sub_cancel_right]
lemma height_shift {u : Site} {t : Finset Site} (l : Loop (pull u w) s x) (f : Frame s)
    (k : Loop w t (move u x)) (g : Frame t) :
    height (pull u w) s x f = height w t (move u x) g := by
  obtain ⟨e,i,j,a,b,h⟩ := l.spanHeight f
  obtain ⟨d,r,v,z,y,m⟩ := k.spanHeight g
  obtain ⟨r,rfl⟩ := (faceMap u.1).surjective r
  obtain ⟨v,rfl⟩ := (faceMap u.1).surjective v
  rw [←h,←m,spread_shift]
  exact le_antisymm ((d _ _ ((covered_shift ..).mp a) ((covered_shift ..).mp b)).trans_eq m.symm)
    (by rw [←spread_shift,←spread_shift]; exact (e _ _ ((covered_shift ..).mpr z)
      ((covered_shift ..).mpr y)).trans_eq h.symm)
lemma atHeight_pull (u x : Site) (h : ℕ) :
    pull u ⁻¹' atHeight x h = atHeight (move u x) h := by
  ext w
  have fin : (component (pull u w) x).Finite ↔ (component w (move u x)).Finite := by
    rw [←comp_image,Set.finite_image_iff (move u).injective.injOn]
  by_cases b : (component (pull u w) x).Finite
  · have l := loop_of_finite b
    have k := loop_of_finite (fin.mp b)
    obtain ⟨f⟩ := l.frame
    obtain ⟨g⟩ := k.frame
    rw [mem_preimage,l.atHeight_iff f,k.atHeight_iff g,height_shift l f k g]
  · exact iff_of_false (fun e => b (height_partition e).1)
      (fun e => b (fin.mpr (height_partition e).1))
#print axioms atHeight_pull
end Corner


end
end
-- Source module Charges
section

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner.Mesh
def charge (n : ℕ) (x y : Site) := atHeight x n ∩ anchored x y
lemma charge_meas (n : ℕ) (x y : Site) : MeasurableSet (charge n x y) :=
  (height_meas x n).inter (anchor_meas x y)
lemma height_phase (p q : Bias) (n : ℕ) (r : Site) :
    ∑ x ∈ offsets 1, law p q (charge n x (x-r)) =
    ∑ y ∈ offsets 1, law p q (charge n (y+r) y) := by
  apply sum_bij' (fun x _ => residue (x-r)) (fun y _ => residue (y+r))
  · exact fun _ _ => residue_mem _
  · exact fun _ _ => residue_mem _
  · exact fun _ hx => residue_cancel hx r
  · intro y hy; simpa [sub_eq_add_neg] using residue_cancel hy (-r)
  · intro x _
    let u := residue (x-r) - (x-r)
    have h : evenShift u := by
      simp only [evenShift,u,residue,Prod.fst_sub,Prod.snd_sub]
      omega
    have k := Measure.map_apply (μ:=law p q) (pull_meas u) (charge_meas n x (x-r))
    rw [law_pull,charge,Set.preimage_inter,atHeight_pull,move_eq h,anchor_pull h,show x+u = residue (x-r)+r by unfold u; abel,
      show x-r+u = residue (x-r) by unfold u; abel] at k
    exact k
theorem height_budget (p q : Bias) (n : ℕ) :
    (∑' x : Site, ∑ y ∈ offsets 1, law p q (charge n x y)) ≤ ENNReal.ofReal (pop p q n) := by
  have t (y : Site) : (∑' x : Site, law p q (charge n x y)) =
      ∑' r : Site, law p q (charge n (y+r) y) :=
    ((Equiv.addLeft y).tsum_eq (fun x => law p q (charge n x y))).symm
  rw [sum_exchange]
  simp_rw [t]
  rw [←sum_exchange]
  simp_rw [←height_phase]
  rw [sum_exchange]
  have k (x : Site) : (∑' r : Site, law p q (charge n x (x-r))) ≤ law p q (atHeight origin n) := by
    rw [←measure_iUnion _ (fun r => charge_meas n x (x-r))]
    · have j := Measure.map_apply (μ:=law p q) (pull_meas x) (height_meas origin n)
      rw [law_pull,atHeight_pull,move_zero] at j
      rw [j]
      exact measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)
    · intro r s ne
      exact Set.disjoint_left.mpr fun _ a b => ne (by
        have eq := anchor_unique a.2 b.2
        ext <;> simp [Prod.ext_iff] at eq ⊢ <;> omega)
  apply le_trans (sum_le_sum fun x _ => k x)
  rw [sum_const,show (offsets 1).card = 4 by decide]
  rw [pop,ENNReal.ofReal_mul (by norm_num),ofReal_measureReal,nsmul_eq_mul]
  norm_num
lemma charge_integral (p q : Bias) (n : ℕ) :
    (∫⁻ w, ∑' x : Site, ∑ y ∈ offsets 1, countMark (charge n x y) 1 w ∂law p q) ≤ ENNReal.ofReal (pop p q n) := by
  have k (x y : Site) := unit_mean p q (charge_meas n x y)
  rw [lintegral_tsum (fun x => (Finset.measurable_fun_sum _
    (fun y _ => (k x y).1)).aemeasurable)]
  refine le_trans (le_of_eq (tsum_congr fun x => ?_)) (height_budget p q n)
  rw [lintegral_finsetSum _ (fun y _ => (k x y).1)]
  exact sum_congr rfl fun y _ => (k x y).2.trans ofReal_measureReal
#print axioms charge_integral
end Corner.Mesh

end
end
-- Source module VertexLaw
section

open MeasureTheory Finset Filter
open scoped ENNReal
noncomputable section
namespace Corner.Mesh
lemma credit_height {w : Pattern} {h : ℕ} {A : Phase} {x : Site} (v : w ∈ credit h A x) :
    w ∈ atHeight x h := by
  obtain ⟨c,s,⟨p,⟨_,l⟩,f,a,b⟩,e⟩ := v
  have k := l.change_base e
  have g := k.pair f
  rw [a,b] at g
  exact (k.atHeight_iff f h).mpr (g.unique p).2
lemma credit_charge (h : ℕ) (x : Site) (w : Pattern) :
    ∑ A : Phase, countMark (credit h A x) 1 w ≤
    ∑ y ∈ offsets 1, countMark (charge h x y) 1 w := by
  by_cases e : ∃ A, w ∈ credit h A x
  · obtain ⟨A,k⟩ := e
    obtain ⟨y,hy,v⟩ := credit_anchor k
    have j : w ∈ charge h x y := ⟨credit_height k,v⟩
    rw [sum_eq_single_of_mem A (mem_univ _)]
    · apply le_trans _ (single_le_sum (f := fun y => countMark (charge h x y) 1 w)
        (fun _ _ => bot_le) hy)
      simp [countMark,k,j]
    · exact fun B _ n => Set.indicator_of_notMem (fun u => n (credit_unique u k).2) _
  · push Not at e
    exact le_trans (le_of_eq (sum_eq_zero fun A _ => Set.indicator_of_notMem (e A) _)) bot_le
lemma totalW_le (p q : Bias) (h : ℕ) : totalW p q h ≤ pop p q h := by
  have k (A : Phase) := outer_mean p q (orient_sign A h) (start A h) h
  have f := Mean.finite univ (fun A _ => k A) (fun A _ => W_nonneg p q A h)
  apply (ENNReal.ofReal_le_ofReal_iff (pop_nonneg ..)).mp
  rw [show ENNReal.ofReal (totalW p q h) = _ from f.2.symm]
  refine le_trans (lintegral_mono ?_) (charge_integral p q h)
  intro w
  dsimp only
  simp_rw [credit_sum]
  have r := ENNReal.tsum_le_tsum fun x => credit_charge h x w
  rw [sum_exchange] at r
  exact r
theorem vertex_law (p q : Bias) : totalW p q = pop p q := by
  funext h
  refine (totalW_le p q h).eq_or_lt.resolve_right fun e => ?_
  have a := total_sum p q
  have b := pop_total p q
  have r := a.summable.tsum_lt_tsum (totalW_le p q) e b.summable
  rw [a.tsum_eq,b.tsum_eq] at r
  exact (lt_irrefl _) r
theorem origin_recurrence (p q : Bias) : Rec (pop p q) := by
  rw [←vertex_law]; exact biased_recurrence p q
theorem origin_bound (p q : Bias) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      pop p q n ≤ C*(n:ℝ)^(-(1+alpha)) ∧
      4 - (∑ j ∈ range n, pop p q j) ≤ C/(n:ℝ)^alpha := by
  rw [←vertex_law]; exact vertex_bound p q
theorem origin_alternative (p q : Bias) :
    surfaceOrder (pop p q) ∨ Scale (pop p q) (-(1+alpha)) (fun _ => True) := by
  rw [←vertex_law]; exact biased_alternative p q
#print axioms vertex_law
#print axioms origin_recurrence
#print axioms origin_bound
#print axioms origin_alternative
end Corner.Mesh


end
end
-- Source module FastClimb
section

noncomputable section
namespace Corner
namespace Duration
lemma cube_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (l : -2 ≤ y-x) (u : y-x ≤ 2) :
    y^3 ≤ x^3 + 3*x^2*(y-x) + 4*(y+2*x) := by
  have b : (y-x)^2 ≤ 4 := by nlinarith
  linear_combination (y+2*x)*b
lemma cube_avg {p x y z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ 1-p)
    (e : p*y+(1-p)*z=x)
    (u : y^3 ≤ x^3 + 3*x^2*(y-x) + 4*(y+2*x))
    (v : z^3 ≤ x^3 + 3*x^2*(z-x) + 4*(z+2*x)) :
    p*y^3 + (1-p)*z^3 ≤ x^3 + 12*x := by
  linear_combination p*u + (1-p)*v + (3*x^2+4)*e
variable {p : ℝ} {H i : ℤ}
lemma cubic (hp : 0 < p ∧ p < 1) (hi : 0 < i) :
    upProb p i * resistance p (i+1)^3 + (1-upProb p i)*resistance p (i-1)^3 ≤
      resistance p i ^ 3 + 12 * resistance p i := by
  obtain ⟨a,b⟩ := resistance_diff p i
  have h : 0 < upProb p i ∧ upProb p i < 1 := by unfold upProb; split <;> constructor <;> linarith
  have u : 0 ≤ resistance p (i-1) := by simpa using (resistance_inc hp).monotone (by omega : 0 ≤ i-1)
  have v := (resistance_pos hp hi).le
  exact cube_avg h.1.le (by linarith) (harmonic p i)
    (cube_step v (resistance_pos hp (by omega)).le (by linarith) (by linarith))
    (cube_step v u (by linarith) (by linarith))
theorem fast (hp : 0 < p ∧ p < 1) (hh : 0 < H) (t : ℕ) (hi : 0 ≤ i) (hu : i ≤ H) :
    (resistance p H)^3 * success p H t i ≤
      (resistance p i)^3 + 12*t*resistance p i := by
  induction t generalizing i with
  | zero =>
    rw [success]
    split
    · simp [show i=H by omega]
    · have : 0 ≤ resistance p i := by simpa using (resistance_inc hp).monotone hi
      simp only [mul_zero,Nat.cast_zero,zero_mul,add_zero]
      positivity
  | succ t ih =>
    rw [success]
    split
    · rw [show i=H by omega,mul_one]
      exact le_add_of_nonneg_right (by have := resistance_pos hp hh; positivity)
    split
    · simp [show i=0 by omega]
    have h : 0 < upProb p i ∧ upProb p i < 1 := by unfold upProb; split <;> constructor <;> linarith
    have u : 0 < upProb p i := h.1
    have v : 0 < 1-upProb p i := by linarith
    have a := ih (i:=i+1) (by omega) (by omega)
    have b := ih (i:=i-1) (by omega) (by omega)
    rw [Nat.cast_succ]
    linear_combination (upProb p i)*a + (1-upProb p i)*b + cubic hp (by omega : 0 < i)
      + (12*t : ℝ)*harmonic p i
#print axioms fast
end Duration
end Corner


end
end
-- Source module FirstPeak
section

open Set MeasureTheory
noncomputable section
namespace Corner.Duration
def first (b : Bool) (d H a : ℤ) (n : ℕ) := {w : Pattern |
  walk w d b (a+n) = walk w d b a+H ∧
  ∀ j, a < j → j < a+n → walk w d b a < walk w d b j ∧ walk w d b j < walk w d b a+H}
variable {w : Pattern} {b : Bool} {d H a : ℤ} {n m : ℕ}
lemma first_meas (b : Bool) (d H a : ℤ) (n : ℕ) : MeasurableSet (first b d H a n) := by
  have k := walk_meas b d
  simp only [first,ofPred_and,ofPred_forall,imp_iff_not_or,ofPred_or]
  refine (measurableSet_eq_fun (k _) ((k _).add measurable_const)).inter
    (MeasurableSet.iInter fun j => ?_)
  exact (MeasurableSet.iInter fun _ => MeasurableSet.const _).union
    ((MeasurableSet.iInter fun _ => MeasurableSet.const _).union
      ((measurableSet_lt (k a) (k j)).inter (measurableSet_lt (k j) ((k a).add measurable_const))))
lemma first_dep (b : Bool) (d H a : ℤ) (n : ℕ) :
    depends (first b d H a n) (pastLines b (a+n)) := by
  intro w v e
  have k (j : ℤ) (l : a ≤ j) (u : j ≤ a+n) :=
    walk_on (w:=w) (v:=v) (b:=b) l d (fun y _ t => e (show (b,y) ∈ pastLines b (a+n)
      from ⟨rfl,t.trans u⟩))
  have t := k (a+n) (by omega) le_rfl
  simp only [first,mem_ofPred_eq]
  refine and_congr (by omega) (forall_congr' fun j =>
    imp_congr_right fun l => imp_congr_right fun u => ?_)
  have := k j l.le u.le; omega
lemma first_pos (hh : 0 < H) (u : w ∈ first b d H a n) : 0 < n := by
  by_contra! e
  have k := u.1
  rw [show a+n=a by omega] at k
  omega
lemma first_unique (hh : 0 < H) (u : w ∈ first b d H a n) (v : w ∈ first b d H a m) :
    n=m := by
  have := first_pos hh u
  have := first_pos hh v
  rcases lt_trichotomy n m with t|t|t
  · exact ((v.2 (a+n) (by omega) (by omega)).2.ne u.1).elim
  · exact t
  · exact ((u.2 (a+m) (by omega) (by omega)).2.ne v.1).elim
lemma before_iff (hh : 0 < H) (u : w ∈ first b d H a n) (t : ℕ) :
    w ∈ crest b d H a t ↔ n ≤ t+1 := by
  have e : w ∈ crest b d H a t ↔ ∃ j, a+1 ≤ j ∧ j ≤ a+1 + (t:ℤ) ∧ walk w d b a+H ≤ walk w d b j ∧
        ∀ k, a+1 ≤ k → k < j → walk w d b a < walk w d b k := by
    rw [←advance_iff hh,gain_step,add_sub_cancel_left]; rfl
  rw [e]
  have := first_pos hh u
  constructor
  · rintro ⟨j,l,r,k,_⟩
    by_contra! p
    exact k.not_gt (u.2 j (by omega) (by omega)).2
  · intro k
    exact ⟨a+n,by omega,by omega,u.1.ge,fun j h g => (u.2 j h g).1⟩
lemma first_of_exc (hh : 0 < H) {c : ℤ} (e : Exc (walk w d b) a c H) :
    ∃ n, w ∈ first b d H a n ∧ a+n<c := by
  classical
  have v : ∃ n : ℕ, walk w d b (a+n) = walk w d b a + H := by
    obtain ⟨j,l,_,k⟩ := e.2.2.2
    exact ⟨(j-a).toNat,by rwa [show a+↑(j-a).toNat=j by omega]⟩
  have g := Nat.find_spec v
  have l : a < a+Nat.find v := by
    by_contra! u
    rw [show a+↑(Nat.find v)=a by omega] at g
    omega
  have t : a+↑(Nat.find v)<c := by
    obtain ⟨j,x,y,k⟩ := e.2.2.2
    have z := Nat.find_min' v (m:=(j-a).toNat) (by rwa [show a+↑(j-a).toNat=j by omega])
    omega
  refine ⟨_,⟨g,?_⟩,t⟩
  intro j hj uj
  have k := Nat.find_min v (m:=(j-a).toNat) (by omega)
  rw [show a+↑(j-a).toNat=j by omega] at k
  have z := e.2.2.1 j hj (by omega)
  omega
#print axioms first_of_exc
end Corner.Duration


end
end
-- Source module FirstLaw
section

open Set MeasureTheory
noncomputable section
namespace Corner.Duration
variable {w : Pattern} {b : Bool} {d H a : ℤ} {n m : ℕ}
lemma leg_iff (hh : 0 < H) (k : w ∈ first b d H a n) :
    Exc (walk w d b) a (a+n+m) H ↔ w ∈ fallAt b d (H+1) (a+n) H m := by
  have t := k.1
  have := first_pos hh k
  constructor
  · intro e
    refine ⟨by have := e.2.1; omega,?_⟩
    intro j l u
    have := e.2.2.1 j (by omega) u
    omega
  · intro e
    have u := e.1
    have z : 0 < m := by
      by_contra! g
      rw [show a+n+m=a+n by omega] at u
      omega
    refine ⟨by omega,by omega,?_,a+n,by omega,by omega,t⟩
    intro j l r
    rcases lt_or_ge j (a+n) with s|s
    · have := k.2 j l s; omega
    · have := e.2 j s r; omega
lemma first_fall (hh : 0 < H) (b : Bool) (d a : ℤ) (n : ℕ) :
    first b d H a n ∩ excursionEvent b d H a =
    first b d H a n ∩ fall b d (H+1) (a+n) H := by
  ext w
  refine and_congr_right fun k => ?_
  constructor
  · rintro ⟨c,e⟩
    obtain ⟨l,u,v⟩ := first_of_exc hh e
    obtain rfl := first_unique hh k u
    exact mem_iUnion.mpr ⟨(c-(a+n)).toNat,(leg_iff hh k).mp (by
      rwa [show a+n+↑(c-(a+n)).toNat=c by omega])⟩
  · intro g
    obtain ⟨m,t⟩ := mem_iUnion.mp g
    exact ⟨_,(leg_iff hh k).mpr t⟩
lemma first_factor (p q : Bias) (b : Bool) (a : ℤ) (n : ℕ) (hd : d=1 ∨ d= -1) (hh : 0 < H) :
    (law p q).real (first b d H a n ∩ excursionEvent b d H a) =
    (law p q).real (first b d H a n) * ruin (effective p q b d a) (H+1) H := by
  have dis : Disjoint (pastLines b (a+n)) (futureLines b (a+n)) :=
    Set.disjoint_left.mpr fun _ u v => v.2.not_ge u.2
  rw [first_fall hh,disjoint_factor p q (first_meas ..) (fall_meas ..) (first_dep b d H a n)
    (fall_dep b d (H+1) (a+n) H) dis]
  by_cases g : (a+n-H)%2=a%2
  · rw [fall_mass p q b hd (by omega : 0 < H+1) hh.le (by omega) g]
  have z : first b d H a n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have u := walk_parity hd w b (a+n)
    have := walk_parity hd w b a
    rw [hw.1] at u; omega
  simp [z]
#print axioms first_factor
end Corner.Duration


end
end
-- Source module SlowLeg
section


open MeasureTheory Set
noncomputable section
namespace Corner.Duration
variable {b : Bool} {d H a : ℤ} {t : ℕ}
def early (b : Bool) (d H a : ℤ) (t : ℕ) :=
  ⋃ n : Fin (t+2), first b d H a n
def slow (b : Bool) (d H a : ℤ) (t : ℕ) :=
  excursionEvent b d H a \ early b d H a t
lemma early_meas (b : Bool) (d H a : ℤ) (t : ℕ) : MeasurableSet (early b d H a t) :=
  MeasurableSet.iUnion fun _ => first_meas ..
lemma slow_meas (b : Bool) (d H a : ℤ) (t : ℕ) : MeasurableSet (slow b d H a t) :=
  (excursion_meas ..).diff (early_meas ..)
lemma slow_dep (b : Bool) (d H a : ℤ) (t : ℕ) : depends (slow b d H a t) (band b) := by
  intro w v e
  simp only [slow,early,mem_sdiff,mem_iUnion,first,mem_ofPred_eq,walk_band e d,axis_dep b d H a w v e]
lemma slow_length {w : Pattern} (hh : 0 < H) (k : w ∈ slow b d H a t)
    {c : ℤ} (e : Exc (walk w d b) a c H) : a+↑t+1<c := by
  obtain ⟨n,u,l⟩ := first_of_exc hh e
  by_contra! g
  exact k.2 (mem_iUnion.mpr ⟨⟨n,by omega⟩,u⟩)
lemma early_bound (p q : Bias) (b : Bool) (a : ℤ) (t : ℕ)
    (hd : d=1 ∨ d= -1) (hh : 0 < H) :
    (law p q).real (early b d H a t) ≤
      effective p q b d a * success (effective p q b d a) H t 1 := by
  have u : early b d H a t ⊆ crest b d H a t := by
    intro w hw
    obtain ⟨n,k⟩ := mem_iUnion.mp hw
    exact (before_iff hh k t).mpr (by omega)
  have e := crest_mass p q hd hh t (s:=Pins.blank) (b:=b) (a:=a) (by simp [ahead,Pins.blank])
  simpa [Pins.area,Pins.blank] using (measureReal_mono (μ:=law p q)
    (inter_subset_inter_left Pins.blank.area u)).trans_eq e
theorem slow_formula (p q : Bias) (b : Bool) (a : ℤ) (t : ℕ)
    (hd : d=1 ∨ d= -1) (hh : 0 < H) :
    (law p q).real (slow b d H a t) =
    excursionMass (effective p q b d a) H -
    (law p q).real (early b d H a t) * ruin (effective p q b d a) (H+1) H := by
  let D (n : Fin (t+2)) := first b d H a n
  let E := excursionEvent b d H a
  have dis {i j : Fin (t+2)} (ne : i≠j) : Disjoint (D i) (D j) :=
    Set.disjoint_left.mpr fun _ u v => ne (Fin.ext (first_unique hh u v))
  have x := event_sum p q (E:=D) (fun _ => first_meas ..) (fun _ _ ne => dis ne)
  have y := event_sum p q (E:=fun n => D n ∩ E)
    (fun _ => (first_meas ..).inter (excursion_meas ..))
    (fun _ _ ne => (dis ne).mono inter_subset_left inter_subset_left)
  rw [←iUnion_inter] at y
  have v := (x.mul_right (ruin (effective p q b d a) (H+1) H)).congr_fun
    (g:=fun n => (law p q).real (D n ∩ E)) (fun n => first_factor p q b a n hd hh)
  have z : slow b d H a t = E \ (early b d H a t ∩ E) := by unfold slow E; ext; simp
  rw [z,measureReal_sdiff inter_subset_right ((early_meas ..).inter (excursion_meas ..)),
    show (law p q).real (early b d H a t ∩ E) = _ from y.unique v]
  rw [excursion_probability p q hd hh]
  rfl
#print axioms slow_formula
end Corner.Duration


end
end
-- Source module SlowBound
section

open Set MeasureTheory
noncomputable section
namespace Corner.Duration
variable {p : ℝ} {H : ℤ} {t : ℕ}
lemma fast_half (hp : 0 < p ∧ p < 1) (hh : 0 < H) (ht : 8+24*(t:ℝ) ≤ resistance p H^2) :
    p * success p H t 1 ≤ flux p / resistance p H / 2 := by
  have g := fast hp hh t (i:=1) (by omega) (by omega)
  have l := resistance_pos hp hh
  have r := resistance_pos hp (by decide : (0:ℤ)<1)
  have u : resistance p 1 ≤ 2 := by norm_num [resistance]; linarith
  have k : (resistance p 1)^2 ≤ 4 := by nlinarith
  have e : flux p = p*resistance p 1 := by norm_num [flux,resistance]; ring
  have b : 2*resistance p H*success p H t 1 ≤ resistance p 1 := by
    apply le_of_mul_le_mul_left _ (pow_pos l 2)
    linear_combination 2*g + 2*resistance p 1*k + resistance p 1*ht
  rw [e,le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ l]
  have := hp.1
  linear_combination p*b
lemma excursion_fact (hp : 0 < p ∧ p < 1) (hh : 0 < H) :
    excursionMass p H = flux p / resistance p H * ruin p (H+1) H := by
  have := resistance_pos hp hh
  have := resistance_pos hp (by omega : 0 < H+1)
  unfold excursionMass ruin
  field_simp
theorem slow_lower (P Q : Bias) (b : Bool) (a : ℤ) {d : ℤ} (hd : d=1 ∨ d= -1)
    (hh : 0 < H) (ht : 8+24*(t:ℝ) ≤ resistance (effective P Q b d a) H^2) :
    excursionMass (effective P Q b d a) H / 2 ≤ (law P Q).real (slow b d H a t) := by
  have hp := effective_ok P Q b d a
  have k := (early_bound P Q b a t hd hh).trans (fast_half hp hh ht)
  have l : 0 ≤ ruin (effective P Q b d a) (H+1) H := by
    rw [ruin,sub_nonneg,div_le_iff₀ (resistance_pos hp (by omega : 0 < H+1)),one_mul]
    exact (resistance_inc hp (by omega : H < H+1)).le
  rw [slow_formula P Q b a t hd hh,excursion_fact hp hh]
  linarith [mul_le_mul_of_nonneg_right k l]
lemma even_mass (hp : 0 < p ∧ p < 1) (hh : 2 ≤ H) (he : H%2=0) :
    flux p * (1-p) ≤ (H:ℝ)^2 * excursionMass p H := by
  have k : (2:ℝ) ≤ H := by exact_mod_cast hh
  have t : 0 < (H:ℝ)+2*(1-p) := by linarith
  have l : 0 < (H:ℝ) := by linarith
  have g : resistance p (H+1) = H+2*(1-p) := by
    simp only [resistance,show (H+1)%2 ≠ 0 by omega,ite_false,Int.cast_add,Int.cast_one]; ring
  rw [excursionMass,g,show resistance p H = H by simp [resistance,he]]
  have f := flux_pos hp
  field_simp
  rw [mul_comm (1-p) 2,show 1-(H:ℝ)/((H:ℝ)+2*(1-p)) = 2*(1-p)/((H:ℝ)+2*(1-p)) by field_simp; ring, ←mul_div_assoc,le_div_iff₀ t]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1-p) (by linarith : 0 ≤ (H:ℝ)-2*(1-p))]
#print axioms slow_lower
end Corner.Duration


end
end
-- Source module Separated
section

open MeasureTheory Set
noncomputable section
namespace Corner.Duration
lemma exc_separate {X : ℤ → ℤ} {a c r s H : ℤ} (e : Exc X a c H) (f : Exc X r s H)
    (t : a < r) : c ≤ r := by
  by_contra! k
  have l := (e.2.2.1 r t k).1
  have u : s < c := by
    rcases lt_trichotomy s c with v|v|v
    · exact v
    · have := e.2.1
      have y := f.2.1
      rw [v] at y; omega
    · have := e.2.1
      have := (f.2.2.1 c k v).1; omega
  obtain ⟨j,p,q,g⟩ := f.2.2.2
  have := (e.2.2.1 j (by omega) (by omega)).2
  omega
lemma slow_unique {w : Pattern} {d H a r : ℤ} {b : Bool} {t : ℕ} (hh : 0 < H)
    (k : w ∈ slow b d H a t) (v : w ∈ slow b d H r t)
    (l : a ≤ r+t) (u : r ≤ a+t) : a=r := by
  obtain ⟨c,e⟩ := k.1
  obtain ⟨s,f⟩ := v.1
  have := slow_length hh k e
  have := slow_length hh v f
  rcases lt_trichotomy a r with p|p|p
  · have := exc_separate e f p; omega
  · exact p
  · have := exc_separate f e p; omega
def tall (n : ℕ) := 16*n
def spanTime (n : ℕ) := 4*n^2
def places (n : ℕ) := Fin (n^2) × Fin (n^2)
def startAt {n : ℕ} (z : Fin (n^2) × Fin (n^2)) (b : Bool) : ℤ :=
  if b then 2*(z.1.val:ℤ) else 2*(z.2.val:ℤ)
def selected (n : ℕ) (z : Fin (n^2) × Fin (n^2)) :=
  slow true 1 (tall n) (startAt z true) (spanTime n) ∩
  slow false 1 (tall n) (startAt z false) (spanTime n)
lemma start_range {n : ℕ} (z : Fin (n^2) × Fin (n^2)) (b : Bool) :
    0 ≤ startAt z b ∧ startAt z b ≤ spanTime n := by
  unfold startAt spanTime; split <;> omega
lemma start_even {n : ℕ} (z : Fin (n^2) × Fin (n^2)) (b : Bool) : (startAt z b)%2=0 := by
  unfold startAt; split <;> omega
lemma compatible_start {n : ℕ} (z : Fin (n^2) × Fin (n^2)) :
    compatible 1 (startAt z) (tall n) := by
  have := start_even z true; have := start_even z false
  simp only [compatible,tall,ite_true]; omega
lemma selected_meas (n : ℕ) (z : Fin (n^2) × Fin (n^2)) : MeasurableSet (selected n z) :=
  (slow_meas ..).inter (slow_meas ..)
theorem unique_selected {n : ℕ} (hn : 0 < n) {w : Pattern} {z y : Fin (n^2) × Fin (n^2)}
    (k : w ∈ selected n z) (v : w ∈ selected n y) : z=y := by
  have h : 0 < (tall n : ℤ) := by unfold tall; positivity
  have l (b : Bool) : startAt z b ≤ startAt y b+spanTime n := by
    have := start_range z b; have := start_range y b; omega
  have u (b : Bool) : startAt y b ≤ startAt z b+spanTime n := by
    have := start_range z b; have := start_range y b; omega
  have x := slow_unique h k.1 v.1 (l true) (u true)
  have y' := slow_unique h k.2 v.2 (l false) (u false)
  simp only [startAt,ite_true,Bool.false_eq_true,ite_false] at x y'
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
#print axioms unique_selected
end Corner.Duration


end
end
-- Source module Selection
section

open MeasureTheory Set
noncomputable section
namespace Corner.Duration
def retain (p : Bias) := flux p * (1-p.val) / 512
lemma retain_pos (p : Bias) : 0 < retain p := by
  have := flux_pos p.property
  have := p.property.2
  unfold retain; exact div_pos (mul_pos (flux_pos p.property) (by linarith)) (by norm_num)
lemma retain_axis (p q : Bias) {n : ℕ} (hn : 0 < n) (b : Bool) (a : ℤ) (e : a%2=0) :
    flux (marginal p q b) * (1-marginal p q b) / 512 ≤
      (n:ℝ)^2 * (law p q).real (slow b 1 (tall n) a (spanTime n)) := by
  have hp := effective_ok p q b 1 a
  have eq : effective p q b 1 a = marginal p q b := by simp only [effective,e,ite_true]
  have hh : (2:ℤ) ≤ tall n := by unfold tall; omega
  have he : (↑(tall n):ℤ)%2=0 := by unfold tall; omega
  have ht : 8+24*(spanTime n:ℝ) ≤ resistance (effective p q b 1 a) (tall n)^2 := by
    rw [resistance,ite_eq_left he]
    have u : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [Int.cast_natCast,add_zero]
    simp only [spanTime,tall,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    nlinarith
  have v := slow_lower p q b a (Or.inl rfl) (by omega : 0 < (tall n:ℤ)) ht
  have u := even_mass hp hh he
  rw [←eq]
  rw [Int.cast_natCast,show (tall n : ℝ)=16*n by simp [tall]] at u
  linear_combination u/512 + (n:ℝ)^2*v
theorem select_lower (p q : Bias) {n : ℕ} (hn : 0<n) (z : Fin (n^2) × Fin (n^2)) :
    retain p * retain q ≤ (n:ℝ)^4 * (law p q).real (selected n z) := by
  have u : retain p ≤ _ := retain_axis p q hn true (startAt z true) (start_even z true)
  have t : retain q ≤ _ := retain_axis p q hn false (startAt z false) (start_even z false)
  have v := mul_le_mul u t (retain_pos q).le ((retain_pos p).le.trans u)
  have dis : Disjoint (band true) (band false) := Set.disjoint_left.mpr
    fun _ a b => (by decide : true ≠ false) ((show _ = true from a).symm.trans b)
  rw [selected,disjoint_factor p q (slow_meas ..) (slow_meas ..) (slow_dep true 1 _ _ _) (slow_dep false 1 _ _ _) dis]
  exact v.trans_eq (by ring)
theorem selected_lower (p q : Bias) {n : ℕ} (hn : 0<n) :
    retain p * retain q ≤ (law p q).real (⋃ z, selected n z) := by
  have k := event_sum p q (selected_meas n) (fun _ _ e =>
    Set.disjoint_left.mpr fun _ a b => e (unique_selected hn a b))
  have v := Finset.sum_le_sum (s:=Finset.univ) fun z _ => select_lower p q hn z
  have a := k.tsum_eq
  rw [tsum_fintype] at a
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,a] at v
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at v
  rw [show (n:ℝ)^2*n^2=(n:ℝ)^4 by ring] at v
  exact le_of_mul_le_mul_left v (by positivity)
#print axioms selected_lower
end Corner.Duration


end
end
-- Source module ShortMacroscopic
section

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Corner.Duration
open Mesh
def short (n K : ℕ) (z : Fin (n^2) × Fin (n^2)) :=
  selected n z ∩ {w | outerLen 1 (startAt z) (tall n) w < (↑(K*n^2) : ℝ≥0∞)}
lemma short_meas (n K : ℕ) (z : Fin (n^2) × Fin (n^2)) : MeasurableSet (short n K z) :=
  (selected_meas n z).inter (measurableSet_lt (outer_meas ..) measurable_const)
lemma price (p q : Bias) (n K : ℕ) (z : Fin (n^2) × Fin (n^2)) :
    ((law p q).real (selected n z) - (law p q).real (short n K z)) * (K*n^2:ℕ) ≤ pop p q (tall n) := by
  let D := selected n z \ short n K z
  have m : MeasurableSet D := (selected_meas n z).diff (short_meas n K z)
  have b : countMark D (K*n^2) ≤ outerLen 1 (startAt z) (tall n) := by
    intro w
    by_cases e : w ∈ D
    · rw [countMark,indicator_of_mem e]
      exact le_of_not_gt fun u => e.2 ⟨e.1,u⟩
    · rw [countMark,indicator_of_notMem e]; exact bot_le
  have t := lintegral_mono (μ:=law p q) b
  have hd : (1:ℤ)=1 ∨ (1:ℤ)= -1 := Or.inl rfl
  rw [(mark_mean p q m _).2,(outer_mean p q hd _ _).2,weight_at p q hd (compatible_start z)] at t
  have l := (ENNReal.ofReal_le_ofReal_iff (W_nonneg ..)).mp t
  rw [←measureReal_sdiff (show short n K z ⊆ selected n z from inter_subset_left) (short_meas ..)]
  refine l.trans ?_
  rw [←vertex_law,totalW]
  exact Finset.single_le_sum (fun i _ => W_nonneg p q i _) (Finset.mem_univ _)
def existsShort (n K : ℕ) := ⋃ z, short n K z
lemma size_cost (p q : Bias) {n : ℕ} (hn : 0<n) (K : ℕ) :
    (retain p * retain q - (law p q).real (existsShort n K)) * K ≤ (n:ℝ)^2 * pop p q (tall n) := by
  have t := event_sum p q (selected_meas n) (fun _ _ e =>
    Set.disjoint_left.mpr fun _ a b => e (unique_selected hn a b))
  have u := event_sum p q (short_meas n K) (fun _ _ e =>
    Set.disjoint_left.mpr fun _ a b => e (unique_selected hn a.1 b.1))
  have a := t.tsum_eq
  have b := u.tsum_eq
  rw [tsum_fintype] at a b
  have s := Finset.sum_le_sum (s:=Finset.univ) fun z _ => price p q n K z
  rw [←Finset.sum_mul,Finset.sum_sub_distrib,a,b,
    Finset.sum_const,nsmul_eq_mul] at s
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at s
  apply le_of_mul_le_mul_left _ (pow_pos (by positivity : (0:ℝ)<n) 2)
  unfold existsShort
  linear_combination s + ((n:ℝ)^2*K) * selected_lower p q hn
theorem macroscopic (p q : Bias) (g : surfaceOrder (pop p q)) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, retain p * retain q / 2 ≤ (law p q).real (existsShort n K) := by
  obtain ⟨B,hB,v⟩ := g
  have u : 0 < retain p * retain q := mul_pos (retain_pos p) (retain_pos q)
  obtain ⟨K,hK⟩ := exists_nat_gt (B / (retain p * retain q))
  have k : 0 < (K:ℝ) := lt_trans (div_pos hB u) hK
  obtain ⟨N,hN⟩ := eventually_atTop.mp v
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n t hn
  have l := size_cost p q hn K
  have b := hN (tall n) (by unfold tall; omega)
  rw [show (tall n : ℝ)=16*n by simp [tall]] at b
  apply le_of_mul_le_mul_right _ k
  linarith [(div_lt_iff₀ u).mp hK]
#print axioms macroscopic
end Corner.Duration


end
end
-- Source module ShortTrace
section

open MeasureTheory Set
noncomputable section
namespace Corner.Duration
variable {w : Pattern} {x y : Site} {m : ℕ}
def least (w : Pattern) (x : Site) (m : ℕ) (y : Site) :=
  reach w x m y ∧ ∀ i < m, ¬reach w x i y
lemma geodesic (e : least w x m y) : ∃ f : ℕ → Site, f 0=x ∧ f m=y ∧
    (∀ j ≤ m, least w x j (f j)) ∧ (∀ j < m, edge w (f j) (f (j+1))) := by
  induction m generalizing y with
  | zero =>
    have t : y=x := e.1
    exact ⟨fun _ => y,t,rfl,fun j hj => by rwa [show j=0 by omega],fun _ hj => by omega⟩
  | succ m ih =>
    rcases e.1 with l|⟨z,k,t⟩
    · exact (e.2 m (by omega) l).elim
    have g : least w x m z := by
      refine ⟨k,?_⟩
      intro j hj v
      exact e.2 (j+1) (by omega) (Or.inr ⟨z,v,t⟩)
    obtain ⟨f,u,b,c,d⟩ := ih g
    let a (i : ℕ) := if i ≤ m then f i else y
    have r : a (m+1)=y := by simp [a]
    have s (i : ℕ) (hi : i ≤ m) : a i = f i := ite_eq_left hi
    refine ⟨a,(s 0 (by omega)).trans u,r,?_,?_⟩
    · intro j hj
      rcases hj.eq_or_lt with h|h
      · rwa [h,r]
      · rw [s j (by omega)]; exact c _ (by omega)
    · intro j hj
      rw [s j (by omega)]
      rcases (show j ≤ m by omega).eq_or_lt with h|h
      · rwa [h,b,r]
      · rw [s (j+1) (by omega)]; exact d j h
lemma short_path {s : Finset Site} (l : Loop w s x) (v : y ∈ s) :
    ∃ m < s.card, ∃ f : ℕ → Site, f 0=x ∧ f m=y ∧
      (∀ j ≤ m, f j ∈ s) ∧ (∀ j < m, edge w (f j) (f (j+1))) := by
  classical
  have u : ∃ n, reach w x n y := (l.mem y).mp v
  let m := Nat.find u
  have h : least w x m y := ⟨Nat.find_spec u,fun i hi => Nat.find_min u hi⟩
  obtain ⟨f,g,t,k,r⟩ := geodesic h
  have a (i : ℕ) (hi : i ≤ m) := (l.mem (f i)).mpr ⟨i,(k i hi).1⟩
  refine ⟨m,?_,f,g,t,a,r⟩
  have b : Set.InjOn f ↑(Finset.range (m+1)) := by
    intro i hi j hj e
    have pi := k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have pj := k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [e] at pi
    exact le_antisymm (le_of_not_gt fun z => pi.2 _ z pj.1) (le_of_not_gt fun z => pj.2 _ z pi.1)
  have z : (Finset.range (m+1)).image f ⊆ s := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact a _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have q := Finset.card_le_card z
  rw [Finset.card_image_of_injOn b,Finset.card_range] at q
  exact q
lemma edge_width (e : edge w x y) : |x.1-y.1| ≤ 1 ∧ |x.2-y.2| ≤ 1 := by
  rcases e with rfl|rfl <;> simp only [vertical,horizontal,partner,abs_le] <;> split_ifs <;> omega
lemma trace_width {f : ℕ → Site} (r : ∀ i < m, edge w (f i) (f (i+1))) (i j : ℕ)
    (u : i ≤ j) (v : j ≤ m) :
    |(f i).1-(f j).1| ≤ (j:ℤ)-i ∧ |(f i).2-(f j).2| ≤ (j:ℤ)-i := by
  induction j, u using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have := ih (by omega)
    have := edge_width (r j (by omega))
    simp only [abs_le] at *
    omega
#print axioms short_path
end Corner.Duration


end
end
-- Source module MacroscopicTrace
section

open MeasureTheory Set Filter
noncomputable section
namespace Corner.Duration
def hasTrace (n K : ℕ) := {w : Pattern | ∃ m ≤ K*n^2, ∃ f : ℕ → Site,
    (n^2:ℕ) ≤ |(f 0).1 - (f m).1| ∧
    (∀ j ≤ m, 0 ≤ (f j).1 ∧ (f j).1 ≤ (↑(K+4):ℤ)*n^2 ∧
        0 ≤ (f j).2 ∧ (f j).2 ≤ (↑(K+4):ℤ)*n^2) ∧
    (∀ i ≤ m, ∀ j ≤ m, |score w (f i) - score w (f j)| ≤ 3) ∧
    (∀ j < m, edge w (f j) (f (j+1)))}
theorem short_trace {n K : ℕ} (hn : 0 < n) : existsShort n K ⊆ hasTrace n K := by
  intro w hw
  obtain ⟨z,l,t⟩ := mem_iUnion.mp hw
  obtain ⟨c,u⟩ := l.1.1
  obtain ⟨d,v⟩ := l.2.1
  let a := startAt z
  let r : Bounds := fun b => if b then c else d
  have h : 0 < (tall n:ℤ) := by unfold tall; positivity
  have p : Pair w 1 a r (tall n) :=
    ⟨Or.inl rfl,compatible_start z,h,fun b => by cases b; exact v; exact u⟩
  obtain ⟨s,k⟩ := p.exists_spanning
  change outerLen 1 a (tall n) w < (↑(K*n^2):ENNReal) at t
  rw [p.outer k] at t
  have card : s.card < K*n^2 := by exact_mod_cast t
  obtain ⟨⟨o,e⟩,b,g,j⟩ := k
  obtain ⟨x,hx,q⟩ := b.left true
  obtain ⟨y,hy,z'⟩ := b.right true
  obtain ⟨m,hm,f,i0,im,mem,step⟩ := short_path (e.change_base hx) hy
  have width (i : ℕ) (hi : i ≤ m) := trace_width step 0 i (by omega) hi
  have bound (y : Site) (hy : y ∈ s) (b' : Bool) :
      0 ≤ (view b' y).1 ∧ (view b' y).1 ≤ (↑(K+4):ℤ)*n^2 := by
    obtain ⟨x',hx',f'⟩ := b.left b'
    obtain ⟨m',hm',r',o',d',_,step'⟩ := short_path (e.change_base hx') hy
    have l' := trace_width step' 0 m' (by omega) le_rfl
    rw [o',d'] at l'
    have k' := b.inside y hy b'
    rw [g] at f' k'
    have y' := start_range z b'
    unfold a at f' k'
    unfold spanTime at y'
    simp only [Nat.cast_add,Nat.cast_ofNat,add_mul,←Nat.cast_pow]
    simp only [abs_le] at l'
    cases b' <;> simp [view] at f' k' ⊢ <;> rw [←Nat.cast_pow] <;> omega
  refine ⟨m,by omega,f,?_,?_,?_,step⟩
  · rw [i0,im]
    rw [g] at q
    rw [j] at z'
    change x.1 = startAt z true + 1 at q
    change y.1 = c at z'
    have k' := slow_length h l.1 u
    unfold spanTime at k'; rw [le_abs]; omega
  · exact fun i hi => ⟨(bound _ (mem i hi) true).1,(bound _ (mem i hi) true).2,
      bound _ (mem i hi) false⟩
  · intro i hi j' hj
    have := level_component ((e.mem _).mp (mem i hi))
    have := level_component ((e.mem _).mp (mem j' hj))
    have := level_close w (f i)
    have := level_close w (f j')
    rw [abs_le]; omega
def traceDecay (p q : Bias) := ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (law p q).real (hasTrace n K) < ε
theorem nonvanishing (p q : Bias) (g : traceDecay p q) : ¬surfaceOrder (pop p q) := by
  intro f
  obtain ⟨K,u⟩ := macroscopic p q f
  have t := g K (retain p*retain q/2) (div_pos (mul_pos (retain_pos p) (retain_pos q)) (by norm_num))
  obtain ⟨n,⟨a,b⟩,c⟩ := ((u.and t).and (eventually_gt_atTop 0)).exists
  exact b.not_ge (a.trans (measureReal_mono (short_trace c)))
#print axioms short_trace
#print axioms nonvanishing
end Corner.Duration


end
end
-- Source module TraceExtension
section


open Set
open scoped NNReal
noncomputable section
namespace Corner.Duration
def capped (m : ℕ) (x : ℝ) := min (max x 0) (m:ℝ)
lemma capped_lip (m : ℕ) : LipschitzWith 1 (capped m) :=
  ((LipschitzWith.id (α:=ℝ)).max_const 0).min_const m
lemma capped_range (m : ℕ) (x : ℝ) : 0 ≤ capped m x ∧ capped m x ≤ m :=
  ⟨le_min (le_max_right ..) (by positivity),min_le_right ..⟩
lemma capped_at {i m : ℕ} (hi : i ≤ m) : capped m i = i := by
  rw [capped,max_eq_left (by positivity),min_eq_left (by exact_mod_cast hi)]
def sample (m : ℕ) (t : ℝ) := ⌊capped m (m*t)⌋₊
lemma sample_le (m : ℕ) (t : ℝ) : sample m t ≤ m := by
  have k := capped_range m (m*t)
  have l : (sample m t:ℝ) ≤ m := (Nat.floor_le k.1).trans k.2
  exact_mod_cast l
lemma extend_index {m : ℕ} (g : ℕ → ℤ)
    (w : ∀ i j, i ≤ j → j ≤ m → |g i-g j| ≤ (j:ℤ)-i) :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ ∀ i : ℕ, i ≤ m → f i = g i := by
  let a (x : ℝ) : ℝ := g ⌊x⌋₊
  let s : Set ℝ := {x | ∃ i : ℕ, i ≤ m ∧ (i:ℝ)=x}
  have e (i : ℕ) : a i = g i := by simp [a]
  have u (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
      |(g i:ℝ)-g j| ≤ |(i:ℝ)-j| := by
    rcases le_total i j with k|k
    · rw [abs_sub_comm (i:ℝ),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast k : (i:ℝ) ≤ j))]
      exact_mod_cast w i j k hj
    · rw [abs_sub_comm (g i:ℝ),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast k : (j:ℝ) ≤ i))]
      exact_mod_cast w j i k hi
  have l : LipschitzOnWith 1 a s := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    simpa only [e,Real.dist_eq,NNReal.coe_one,one_mul] using u i j hi hj
  obtain ⟨f,k,h⟩ := l.extend_real
  exact ⟨f,k,fun i hi => (h (show (i:ℝ) ∈ s from ⟨i,hi,rfl⟩)).symm.trans (e i)⟩
lemma coordinate {n m K : ℕ} (hn : 0 < n) (hm : m ≤ K*n^2) (g : ℕ → ℤ)
    (u : ∀ i ≤ m, 0 ≤ g i ∧ g i ≤ (↑(K+4):ℤ)*n^2)
    (w : ∀ i j, i ≤ j → j ≤ m → |g i-g j| ≤ (j:ℤ)-i) :
    ∃ F ∈ boxPaths (K+4) K, F 0 = (g 0:ℝ)/n^2 ∧ F 1 = (g m:ℝ)/n^2 ∧
      ∀ t, |F t-(g (sample m t):ℝ)/n^2| ≤ 1/(n:ℝ)^2 := by
  obtain ⟨f,h,e⟩ := extend_index g w
  let B := ((K:ℝ)+4)*n^2
  let G (x : ℝ) := min (max (f x) 0) B
  have l : LipschitzWith 1 G := (h.max_const 0).min_const B
  have j (i : ℕ) (hi : i ≤ m) : G i = g i := by
    have t : (g i:ℝ) ≤ B := by unfold B; exact_mod_cast (u i hi).2
    unfold G
    rw [e i hi,max_eq_left (by exact_mod_cast (u i hi).1),min_eq_left t]
  let F (t : ℝ) := G (capped m (m*t)) / (n:ℝ)^2
  have b : 0 < (n:ℝ)^2 := by positivity
  refine ⟨F,⟨?_,?_⟩,?_,?_,?_⟩
  · intro x
    refine ⟨div_nonneg (le_min (le_max_right ..) (by unfold B; positivity)) b.le,?_⟩
    exact (div_le_iff₀ b).mpr (min_le_right ..)
  · change LipschitzWith (K:ℝ≥0) F
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have t := (l.comp (capped_lip m)).dist_le_mul (m*x) (m*y)
    simp only [Real.dist_eq,Function.comp_apply,NNReal.coe_one,one_mul,
      ←mul_sub,abs_mul,Nat.abs_cast] at t
    unfold F
    rw [Real.dist_eq,Real.dist_eq,←sub_div,abs_div,abs_of_pos b,div_le_iff₀ b]
    have a : (m:ℝ) ≤ (K:ℝ)*n^2 := by exact_mod_cast hm
    simpa only [NNReal.coe_natCast,mul_assoc,mul_comm,mul_left_comm] using
      t.trans (mul_le_mul_of_nonneg_right a (abs_nonneg _))
  · have e0 : G 0 = g 0 := by simpa using j 0 (Nat.zero_le _)
    simp [F,capped,e0]
  · unfold F
    rw [mul_one,capped_at le_rfl,j m le_rfl]
  · intro t
    unfold F
    rw [←j _ (sample_le m t),←sub_div,abs_div,abs_of_pos b]
    refine div_le_div_of_nonneg_right ?_ b.le
    have k := l.dist_le_mul (capped m (m*t)) (sample m t)
    simp only [NNReal.coe_one,one_mul,Real.dist_eq] at k
    refine k.trans ?_
    unfold sample
    have r := Nat.floor_le (capped_range m (m*t)).1
    rw [abs_of_nonneg (sub_nonneg.mpr r)]
    linarith [Nat.lt_floor_add_one (capped m (m*t))]
#print axioms coordinate
end Corner.Duration


end
end
-- Source module TraceWindow
section

open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
namespace Corner.Duration
def lattice (s : Site) (b : Bool) : ℤ := if b then s.1 else s.2
def landing (w : Pattern) (b : Bool) (n : ℕ) (h : ℤ) (x y v ε r : ℝ) :=
  ∃ s : Site, |score w s - h| ≤ 3 ∧
    |(lattice s b:ℝ)/n^2-(x+r)| < ε*r ∧ |(lattice s (!b):ℝ)/n^2-(y+v*r)| < ε*r
def align (n K J : ℕ) (ε : ℝ) := {w : Pattern |
  ∃ (b : Bool) (h : ℤ) (x y v : ℝ), |v| ≤ 1 ∧ |x| ≤ K+8 ∧ |y| ≤ K+8 ∧
    ∀ j ∈ Finset.Icc J (2*J), landing w b n h x y v ε (radius j) ∧
      landing w b n h x y v ε (radius j/2)}
lemma radius_le {j l : ℕ} (u : j ≤ l) : radius l ≤ radius j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) u
lemma radius_one (j : ℕ) : radius j ≤ 1 := by
  simpa [radius] using radius_le (Nat.zero_le j)
lemma from_fit {w : Pattern} {n K J L : ℕ} {ε : ℝ} {b : Bool} {h : ℤ} {F G : ℝ → ℝ}
    (k : fits F G (ε/2) J) (p : F ∈ boxPaths (K+4) K) (q : G ∈ boxPaths (K+4) K)
    (e : 0 < ε) (u : ε ≤ 1) (g : J ≤ L) (t : 1/(n:ℝ)^2 ≤ ε/2 * (radius (2*L)/2))
    (close : ∀ s, ∃ z : Site, |score w z-h| ≤ 3 ∧
      |F s-(lattice z b:ℝ)/n^2| ≤ 1/(n:ℝ)^2 ∧ |G s-(lattice z (!b):ℝ)/n^2| ≤ 1/(n:ℝ)^2) :
    w ∈ align n K J ε := by
  obtain ⟨x,y,v,hv,a⟩ := k
  have R := radius_one J
  have P := radius_pos J
  have ⟨s,l,r⟩ := (a J (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).1
  have b₁ := p.1 s
  have b₂ := q.1 s
  rw [Set.mem_Icc] at b₁ b₂
  rw [abs_lt] at l r
  have a₁ := mul_le_mul_of_nonneg_right (abs_le.mp hv).1 P.le
  have a₂ := mul_le_mul_of_nonneg_right (abs_le.mp hv).2 P.le
  have a₃ := mul_le_mul_of_nonneg_right u P.le
  refine ⟨b,h,x,y,v,hv,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  have step (d : ℝ) (l : radius (2*L)/2 ≤ d) (v' : localMatch F G x y v (ε/2) d) :
      landing w b n h x y v ε d := by
    obtain ⟨z,i,j⟩ := v'
    obtain ⟨o,ho,u₁,u₂⟩ := close z
    have B := t.trans (mul_le_mul_of_nonneg_left l (by positivity))
    rw [abs_le] at u₁ u₂
    rw [abs_lt] at i j
    exact ⟨o,ho,abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  intro j hj
  have H := radius_le (show j ≤ 2*L by have := Finset.mem_Icc.mp hj; omega)
  exact ⟨step _ (by linarith [radius_pos j]) (a j hj).1,step _ (by linarith) (a j hj).2⟩
#print axioms from_fit
end Corner.Duration


end
end
-- Source module WindowTransfer
section

open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
namespace Corner.Duration
lemma trace_fit {n K J L : ℕ} {ε : ℝ} (e : 0 < ε) (u : ε ≤ 1)
    (t : 1/(n:ℝ)^2 ≤ ε/2 * (radius (2*L)/2)) (hn : 0 < n)
    (k : ∀ p ∈ eligible (K+4) 1 K, ∃ j ∈ Finset.Icc J L, p ∈ anyMatch (ε/2) j) :
    hasTrace n K ⊆ ⋃ j ∈ Finset.Icc J L, align n K j ε := by
  rintro w ⟨m,hm,f,v,r,g,l⟩
  obtain ⟨F,hF,a,b,P⟩ := coordinate hn hm (fun j => (f j).1)
    (fun j hj => ⟨(r j hj).1,(r j hj).2.1⟩) (fun i j x y => (trace_width l i j x y).1)
  obtain ⟨G,hG,_,_,Q⟩ := coordinate hn hm (fun j => (f j).2)
    (fun j hj => (r j hj).2.2) (fun i j x y => (trace_width l i j x y).2)
  have d : 1 ≤ |F 0-F 1| := by
    rw [a,b,←sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < n^2),
      le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast v
  obtain ⟨j,hj,s⟩ := k (F,G) ⟨⟨hF,hG⟩,d⟩
  have z := (Finset.mem_Icc.mp hj).2
  refine mem_iUnion₂.mpr ⟨j,hj,?_⟩
  rcases s with s|s
  · exact from_fit (b:=true) (h:=score w (f 0)) s hF hG e u z t fun x =>
      ⟨f (sample m x),g _ (sample_le m x) 0 (by omega),P x,Q x⟩
  · exact from_fit (b:=false) (h:=score w (f 0)) s hG hF e u z t fun x =>
      ⟨f (sample m x),g _ (sample_le m x) 0 (by omega),Q x,P x⟩
theorem trace_windows {ε : ℝ} (e : 0 < ε) (u : ε ≤ 1) (K J : ℕ) :
    ∃ L ≥ J, ∀ᶠ n : ℕ in atTop, hasTrace n K ⊆ ⋃ j ∈ Finset.Icc J L, align n K j ε := by
  obtain ⟨L,z,v⟩ := finite_window (A:=(K:ℝ)+4) (K:=K) (c:=1) (by norm_num)
    (show 0 < ε/2 by positivity) J
  have t : Tendsto (fun n : ℕ => 1/(n:ℝ)^2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have d : 0 < ε/2 * (radius (2*L)/2) := by have := radius_pos (2*L); positivity
  refine ⟨L,z,?_⟩
  filter_upwards [t.eventually (gt_mem_nhds d),eventually_gt_atTop 0] with n b hn
  exact trace_fit e u (le_of_lt b) hn v
#print axioms trace_windows
end Corner.Duration


end
end
-- Source module SmallBall
section

open MeasureTheory Set
noncomputable section
namespace Corner.Bands
def kernel (D x : ℝ) := D/(D+x^2)
def avg (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x + a*(f (x+2)+f (x-2)-2*f x)
lemma rational_step {D a : ℝ} (hd : 128 ≤ D) (ha : 0 < a) (hb : a ≤ 1) (x : ℝ) :
    (1+a/D)*avg a (kernel D) x ≤ kernel (D+128) x := by
  have h : 0 < D := by linarith
  have g : 0 < D+x^2 := by positivity
  let R := (D+(x+2)^2)*(D+(x-2)^2)
  have e : 0 < R := by unfold R; positivity
  have r : (D+x^2)^2/2 ≤ R := by
    unfold R
    nlinarith [sq_nonneg (D+x^2),mul_nonneg (show 0 ≤ D-16 by linarith) (sq_nonneg x)]
  have s : R ≤ 2*(D+x^2)^2 := by
    unfold R; nlinarith [sq_nonneg (D-8),sq_nonneg (x^2),mul_nonneg h.le (sq_nonneg x)]
  have eq : avg a (kernel D) x = D/(D+x^2) * (1 + 8*a*(3*x^2-D-4)/R) := by
    unfold avg kernel R
    field_simp; ring
  have k : (1+a/D)*(1 + 8*a*(3*x^2-D-4)/R) ≤ 1 + 64*x^2/(D*(D+x^2)) := by
    field_simp
    have u : a*R + (D+a)*8*a*(3*x^2-D-4) ≤ 32*x^2*(D+x^2) := by
      have l : a*a ≤ 1 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left s ha.le,
        mul_le_mul_of_nonneg_right hb (show 0 ≤ D*x^2 by positivity),
        mul_le_mul_of_nonneg_right l (sq_nonneg x),
        mul_nonneg ha.le (sq_nonneg D),mul_nonneg ha.le h.le,sq_nonneg a,
        mul_nonneg (sq_nonneg a) h.le,sq_nonneg (x^2),
        mul_le_mul_of_nonneg_right hb (sq_nonneg (x^2)),
        mul_le_mul_of_nonneg_right hd (sq_nonneg x),mul_nonneg h.le (sq_nonneg x)]
    linear_combination (D+x^2)*u + (64*x^2)*r
  rw [eq,mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left k (by positivity))
  unfold kernel
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ D-128 by linarith) (sq_nonneg x),sq_nonneg (x^2)]
#print axioms rational_step
end Corner.Bands


end
end
-- Source module Smoothing
section

noncomputable section
namespace Corner.Bands
def smooth (a D : ℝ) (t : ℕ) :=
  1 + a/128*Real.log ((D+128*t)/D)
def major (a D : ℝ) (t : ℕ) (x : ℝ) := 2 * kernel (D+128*t) x / smooth a D t
variable {a D : ℝ}
lemma smooth_one (ha : 0 < a) (hd : 0 < D) (t : ℕ) : 1 ≤ smooth a D t := by
  have k := Real.log_nonneg ((le_div_iff₀ hd).mpr
    (show 1*D ≤ D+128*t by linarith [Nat.cast_nonneg (α:=ℝ) t]))
  unfold smooth; exact le_add_of_nonneg_right (by positivity)
lemma smooth_step (ha : 0 < a) (hd : 0 < D) (t : ℕ) :
    smooth a D (t+1) ≤ (1+a/(D+128*t))*smooth a D t := by
  let r : ℝ := D+128*t
  have p : 0 < r := by unfold r; positivity
  have l : 0 < (r+128)/r := by positivity
  have e : smooth a D (t+1) = smooth a D t + a/128*Real.log ((r+128)/r) := by
    unfold smooth
    rw [show D+128*↑(t+1) = r+128 by unfold r; push_cast; ring,
      show (r+128)/D = (r+128)/r * (r/D) by field_simp,Real.log_mul l.ne' (by positivity)]
    unfold r; ring
  rw [e,add_mul,one_mul]
  apply add_le_add le_rfl
  calc
    _ ≤ a/128*((r+128)/r-1) := by gcongr; exact Real.log_le_sub_one_of_pos l
    _ = a/r := by field_simp; ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (smooth_one ha hd _)
lemma major_step (ha : 0 < a) (hb : a ≤ 1) (hd : 128 ≤ D) (t : ℕ) (x : ℝ) :
    avg a (major a D t) x ≤ major a D (t+1) x := by
  have d : 0 < D := by linarith
  let r : ℝ := D+128*t
  have l : 128 ≤ r := by unfold r; linarith [Nat.cast_nonneg (α:=ℝ) t]
  have r0 : 0 < r := by linarith
  have u : 0 < smooth a D t := lt_of_lt_of_le zero_lt_one (smooth_one ha d _)
  have v : 0 < smooth a D (t+1) := lt_of_lt_of_le zero_lt_one (smooth_one ha d _)
  have y : 0 ≤ kernel (r+128) x := by unfold kernel; positivity
  have e : avg a (major a D t) x = 2 * avg a (kernel r) x / smooth a D t := by
    unfold avg major r; ring
  rw [e,major,show D+128*↑(t+1) = r+128 by unfold r; push_cast; ring]
  have w : 0 < 1+a/r := by positivity
  apply le_trans _ (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) y) v (smooth_step ha d t))
  change 2 * _ / _ ≤ _ / ((1+a/r)*_)
  rw [div_le_div_iff₀ u (mul_pos w u)]
  linear_combination 2*smooth a D t * rational_step l ha hb x
#print axioms major_step
end Corner.Bands


end
end
-- Source module Pairs
section

open Set MeasureTheory
noncomputable section
namespace Corner.Bands
def rate (p q : Bias) (b : Bool) := marginal p q b * (1-marginal p q b)
lemma rate_bounds (p q : Bias) (b : Bool) : 0 < rate p q b ∧ rate p q b ≤ 1 := by
  have t : 0 < marginal p q b ∧ marginal p q b < 1 := by cases b; exact q.property; exact p.property
  unfold rate
  exact ⟨mul_pos t.1 (by linarith),by nlinarith⟩
def pairPin (s : Pins) (b : Bool) (x : ℤ) (u v : Bool) :=
  (s.add (b,x+1) u).add (b,x+2) v
lemma ahead_pair {s : Pins} {b : Bool} {x : ℤ} (h : ahead s b x) (u v : Bool) :
    ahead (pairPin s b x u v) b (x+2) := by
  simpa [pairPin,show x+1+1=x+2 by omega] using still_ahead (still_ahead h u) v
lemma pin_change {s : Pins} {b : Bool} {x : ℤ} {u v : Bool} {w : Pattern}
    (h : ahead s b x) (e : x%2=0) (t : w ∈ (pairPin s b x u v).area) :
    w ∈ s.area ∧ altitude w b (x+2) = altitude w b x+2*jump u v := by
  have k := still_ahead h u
  have r : (b,x+2) ∉ (s.add (b,x+1) u).seen := k _ (by omega)
  obtain ⟨a,c⟩ := (Pins.split r v w).mp t
  obtain ⟨l,d⟩ := (Pins.split (h (x+1) (by omega)) u w).mp a
  have f := alt_step w b (x+1)
  have g := alt_step w b (x+2)
  simp only [dx,c,d,show (x+1)%2=1 by omega,show (x+2)%2≠1 by omega,ite_true,ite_false,
    add_sub_cancel_right,show x+2-1=x+1 by omega] at f g
  refine ⟨l,?_⟩
  cases u <;> cases v <;> simp [sign,jump] at f g ⊢ <;> omega
lemma cap_pair {p q : Bias} {D : Set Pattern} {s : Pins} {b : Bool} {x : ℤ}
    (m : MeasurableSet D) (h : ahead s b x) (f : ℝ → ℝ) (z : ℝ)
    (g : ∀ u v, Cap p q D (pairPin s b x u v) (f (z + 2*jump u v))) :
    Cap p q D s (avg (rate p q b) f z) := by
  have t (u : Bool) : (b,x+2) ∉ (s.add (b,x+1) u).seen := still_ahead h u _ (by omega)
  have y (u : Bool) := cap_step m (t u) (g u true) (g u false)
  apply cap_weaken (cap_step m (h (x+1) (by omega)) (y true) (y false))
  simp [jump,biasAt,marginal,rate,avg,sub_eq_add_neg]
  split <;> ring_nf <;> exact le_rfl
#print axioms cap_pair
end Corner.Bands


end
end
-- Source module Concentration
section

open MeasureTheory Set
noncomputable section
namespace Corner.Bands
variable {a D : ℝ}
lemma major_init (x : ℝ) (hd : 128 ≤ D) (hx : x^2 ≤ D) :
    1 ≤ major a D 0 x := by
  have := show 0 < D by linarith
  simp only [major,smooth,kernel,Nat.cast_zero,mul_zero,add_zero,div_self (by positivity : D≠0),
    Real.log_one,div_one]
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith
lemma cap_terminal {p q : Bias} {D : Set Pattern} {s : Pins} {x : ℝ}
    (h : 0 ≤ x) (v : ∀ w ∈ D, w ∈ s.area → 1 ≤ x) : Cap p q D s x := by
  by_cases z : (D ∩ s.area).Nonempty
  · obtain ⟨w,j,t⟩ := z
    exact (measureReal_mono inter_subset_right).trans
      (le_mul_of_one_le_left measureReal_nonneg (v w j t))
  · rw [Cap,Set.not_nonempty_iff_eq_empty.mp z,measureReal_empty]
    exact mul_nonneg h measureReal_nonneg
lemma concentrate {p q : Bias} {b : Bool} {D : ℝ} {E : Set Pattern}
    (m : MeasurableSet E) (hd : 128 ≤ D) (t : ℕ) {x : ℤ} (e : x%2=0)
    {s : Pins} (h : ahead s b x) (z : ℝ)
    (l : ∀ w ∈ E, w ∈ s.area →
      (z + ((altitude w b (x+2*t):ℝ) - altitude w b x))^2 ≤ D) :
    Cap p q E s (major (rate p q b) D t z) := by
  have hp := rate_bounds p q b
  have d : 0 < D := by linarith
  induction t generalizing x s z with
  | zero =>
    have y := lt_of_lt_of_le zero_lt_one (smooth_one hp.1 d 0)
    refine cap_terminal (by unfold major kernel; positivity) (fun w k v => major_init z hd ?_)
    simpa using l w k v
  | succ t ih =>
    apply cap_weaken _ (major_step hp.1 hp.2 hd t z)
    refine cap_pair m h _ _ fun u v => ih (by omega) (ahead_pair h u v) _ ?_
    intro w k g
    obtain ⟨j,r⟩ := pin_change h e g
    have a := l w k j
    rw [show x+2*↑(t+1)=x+2+2*↑t by omega] at a
    rw [r]
    push_cast
    convert a using 2
    ring
def narrow (b : Bool) (x : ℤ) (t : ℕ) (z D : ℝ) :=
  {w : Pattern | (z+((altitude w b (x+2*t):ℝ)-altitude w b x))^2 ≤ D}
lemma narrow_meas (b : Bool) (x : ℤ) (t : ℕ) (z D : ℝ) : MeasurableSet (narrow b x t z D) := by
  have g (i : ℤ) : Measurable (fun w => (altitude w b i:ℝ)) :=
    (measurable_of_countable (fun a : ℤ => (a:ℝ))).comp (altitude_meas b i)
  exact measurableSet_le ((measurable_const.add
    ((g (x+2*t)).sub (g x))).pow_const 2) measurable_const
theorem interval_bound (p q : Bias) (b : Bool) {x : ℤ} (e : x%2=0)
    (t : ℕ) (z : ℝ) (hd : 128 ≤ D) :
    (law p q).real (narrow b x t z D) ≤ 2 / smooth (rate p q b) D t := by
  have l := concentrate (p:=p) (q:=q) (narrow_meas b x t z D) hd t e (b:=b)
    (s:=Pins.blank) (by simp [ahead,Pins.blank]) z (fun _ k _ => k)
  have h : 0 < D := by linarith
  have k : kernel (D+128*t) z ≤ 1 := by
    rw [kernel,div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have j : (law p q).real (narrow b x t z D) ≤ major (rate p q b) D t z := by
    simpa [Cap,Pins.area,Pins.blank] using l
  exact j.trans (div_le_div_of_nonneg_right (by linarith)
    (zero_le_one.trans (smooth_one (rate_bounds ..).1 h t)))
#print axioms interval_bound
end Corner.Bands


end
end
-- Source module Oscillation
section

open Set MeasureTheory
noncomputable section
namespace Corner.Bands
def mg (s : ℝ) (t : ℕ) (x : ℝ) := Real.exp (s*x + 8*s^2*t)
lemma mg_step {s a : ℝ} (h : |2*s| ≤ 1) (ha : 0 < a) (hb : a ≤ 1) (t : ℕ) (x : ℝ) :
    avg a (mg s t) x ≤ mg s (t+1) x := by
  have k := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2
  have l := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by simpa using h : |-(2*s)| ≤ 1))).2
  have g : 1+a*(Real.exp (2*s)+Real.exp (-(2*s))-2) ≤ Real.exp (8*s^2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [mul_le_mul_of_nonneg_left
      (show Real.exp (2*s)+Real.exp (-(2*s))-2 ≤ 8*s^2 by nlinarith) ha.le,
      mul_le_mul_of_nonneg_right hb (sq_nonneg s)]
  have u := mul_le_mul_of_nonneg_left g (Real.exp_pos (s*x+8*s^2*t)).le
  unfold avg mg
  rw [show s*(x+2)+8*s^2*t=s*x+8*s^2*t+2*s by ring,
    show s*(x-2)+8*s^2*t=s*x+8*s^2*t+ -(2*s) by ring,
    show s*x+8*s^2*↑(t+1)=s*x+8*s^2*t+8*s^2 by push_cast; ring,
    Real.exp_add _ (2*s),Real.exp_add _ (-(2*s)),Real.exp_add _ (8*s^2)]
  linarith
def hit (b : Bool) (x : ℤ) (t : ℕ) (s R : ℝ) :=
  {w : Pattern | ∃ j : ℕ, j ≤ t ∧ R ≤ s*((altitude w b (x+2*j):ℝ)-altitude w b x)}
lemma alt_real (b : Bool) (x : ℤ) : Measurable (fun w => (altitude w b x:ℝ)) :=
  (measurable_of_countable (fun a : ℤ => (a:ℝ))).comp (altitude_meas b x)
lemma hit_meas (b : Bool) (x : ℤ) (t : ℕ) (s R : ℝ) : MeasurableSet (hit b x t s R) := by
  simp only [hit,ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter
    (measurableSet_le measurable_const (measurable_const.mul
      ((alt_real b (x+2*j)).sub (alt_real b x))))
lemma peak_cap {p q : Bias} {b : Bool} {E : Set Pattern} (m : MeasurableSet E) {s : ℝ}
    (h : |2*s| ≤ 1) (t : ℕ) {x : ℤ} (e : x%2=0) {r : Pins} (l : ahead r b x) (z R : ℝ)
    (v : ∀ w ∈ E, w ∈ r.area → ∃ j : ℕ, j ≤ t ∧
      R ≤ s*(z+((altitude w b (x+2*j):ℝ)-altitude w b x))) :
    Cap p q E r (mg s t z / Real.exp R) := by
  have u := rate_bounds p q b
  have one (k : R ≤ s*z) : 1 ≤ mg s t z / Real.exp R := by
    rw [le_div_iff₀ (Real.exp_pos _),one_mul,mg,Real.exp_le_exp]
    exact k.trans (le_add_of_nonneg_right (by positivity))
  induction t generalizing x r z with
  | zero =>
    refine cap_terminal (by unfold mg; positivity) (fun w k g => one ?_)
    obtain ⟨j,hj,a⟩ := v w k g
    simpa [show j=0 by omega] using a
  | succ t ih =>
    by_cases g : R ≤ s*z
    · exact cap_terminal (by unfold mg; positivity) fun _ _ _ => one g
    have y : avg (rate p q b) (fun y => mg s t y / Real.exp R) z ≤
        mg s (t+1) z / Real.exp R := by
      apply le_trans _ (div_le_div_of_nonneg_right (mg_step h u.1 u.2 t z) (Real.exp_pos R).le)
      unfold avg; apply le_of_eq; ring
    apply cap_weaken _ y
    refine cap_pair m l _ _ fun i j => ih (by omega) (ahead_pair l i j) _ ?_ ?_
    case refine_2 =>
      intro k
      rw [le_div_iff₀ (Real.exp_pos _),one_mul,mg,Real.exp_le_exp]
      exact k.trans (le_add_of_nonneg_right (by positivity))
    intro w k f
    obtain ⟨a,c⟩ := pin_change l e f
    obtain ⟨n,hn,b'⟩ := v w k a
    cases n with
    | zero => exact (g (by simpa using b')).elim
    | succ n =>
      refine ⟨n,by omega,?_⟩
      rw [show x+2*↑(n+1)=x+2+2*↑n by omega] at b'
      rw [c]; push_cast
      convert b' using 2; ring
#print axioms peak_cap
end Corner.Bands


end
end
-- Source module Shake
section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
def strip (b : Bool) (x y : ℤ) : Set Line := {i | i.1=b ∧ x < i.2 ∧ i.2 ≤ y}
lemma shift_diff {w v : Pattern} {b : Bool} {x y : ℤ} (e : EqOn w v (strip b x y))
    {j : ℤ} (l : x ≤ j) (u : j ≤ y) :
    altitude w b j - altitude w b x = altitude v b j - altitude v b x := by
  simpa only [walk,one_mul] using walk_on (b:=b) (w:=w) (v:=v) l 1
    (fun z k r => e (show (b,z) ∈ strip b x y from ⟨rfl,k,r.trans u⟩))
lemma hit_dep (b : Bool) (x : ℤ) (t : ℕ) (s R : ℝ) :
    depends (hit b x t s R) (strip b x (x+2*t)) := by
  intro w v e
  simp only [hit,mem_ofPred_eq]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have k := shift_diff e (j:=x+2*j) (by omega) (by omega)
  rw [←Int.cast_sub,k,Int.cast_sub]
lemma hit_bound (p q : Bias) (b : Bool) {x : ℤ} (e : x%2=0) (t : ℕ) {s : ℝ}
    (h : |2*s| ≤ 1) (R : ℝ) :
    (law p q).real (hit b x t s R) ≤ Real.exp (8*s^2*t - R) := by
  have k := peak_cap (p:=p) (q:=q) (hit_meas b x t s R) h t e (b:=b) (r:=Pins.blank)
    (by simp [ahead,Pins.blank]) 0 R (fun w j _ => by simpa only [hit,mem_ofPred_eq,zero_add] using j)
  simpa [Cap,Pins.blank,Pins.area,mg,Real.exp_sub] using k
def shaking (b : Bool) (x : ℤ) (t : ℕ) (s : ℝ) (m : ℕ) :=
  hit b x t (2*s) (2*m) ∪ hit b x t (-(2*s)) (2*m)
lemma shake_meas (b : Bool) (x : ℤ) (t : ℕ) (s : ℝ) (m : ℕ) :
    MeasurableSet (shaking b x t s m) :=
  (hit_meas ..).union (hit_meas ..)
lemma shake_tail (p q : Bias) (b : Bool) {x : ℤ} (e : x%2=0) {t : ℕ} {s : ℝ}
    (h : |4*s| ≤ 1) (g : s^2*t ≤ 1) (m : ℕ) :
    (law p q).real (shaking b x t s m) ≤ 2 * Real.exp (32-2*m) := by
  have u := hit_bound p q b e t (s:=2*s) (by rw [show 2*(2*s)=4*s by ring]; exact h) (2*m)
  have v := hit_bound p q b e t (s:=-(2*s)) (by rw [show 2* -(2*s)= -(4*s) by ring,abs_neg]; exact h) (2*m)
  unfold shaking; rw [two_mul (Real.exp _)]
  apply (measureReal_union_le _ _).trans
  exact add_le_add (u.trans (Real.exp_le_exp.mpr (by linarith)))
    (v.trans (Real.exp_le_exp.mpr (by linarith)))
def load (b : Bool) (x : ℤ) (t : ℕ) (s : ℝ) (w : Pattern) : ℝ≥0∞ :=
  ∑' m : ℕ, (shaking b x t s m).indicator (fun _ => ENNReal.ofReal (Real.exp (m+1))) w
def ceilingCost := 2 * Real.exp 33 * (1-Real.exp (-1))⁻¹
lemma ceiling_pos : 0 < ceilingCost := by
  have h : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  unfold ceilingCost; positivity
lemma load_bound (p q : Bias) (b : Bool) {x : ℤ} (e : x%2=0) {t : ℕ} {s : ℝ}
    (h : |4*s| ≤ 1) (g : s^2*t ≤ 1) :
    (∫⁻ w, load b x t s w ∂law p q) ≤ ENNReal.ofReal ceilingCost := by
  have l := (hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left (2*Real.exp 33)
  unfold load ceilingCost
  rw [lintegral_tsum (fun m => (measurable_const.indicator (shake_meas ..)).aemeasurable),
    ←l.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) l.summable]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [lintegral_indicator_const (shake_meas ..),←ofReal_measureReal,
    ←ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (mul_le_mul_of_nonneg_left (shake_tail p q b e h g m) (Real.exp_pos _).le)
  rw [←Real.exp_nat_mul,mul_left_comm,←Real.exp_add,mul_assoc,←Real.exp_add]
  apply le_of_eq; congr 2; ring
#print axioms load_bound
end Corner.Bands


end
end
-- Source module BlockCosts
section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace Corner.Bands
lemma coords_le (s : Set Line) : coords s ≤ (inferInstanceAs (MeasurableSpace Pattern)) := by
  refine iSup_le fun i => iSup_le fun _ => (measurable_pi_apply i).comap_le
lemma independent_cells (p q : Bias) {s t : Set Line} (d : Disjoint s t) :
    Indep (coords s) (coords t) (law p q) := by
  let M (i : Line) : MeasurableSpace Pattern := MeasurableSpace.comap (fun w => w i) inferInstance
  have l (i : Line) : M i ≤ (inferInstanceAs (MeasurableSpace Pattern)) :=
    (measurable_pi_apply i).comap_le
  have k : iIndep M (law p q) :=
    iIndepFun_infinitePi (P:=coin p q) (X:=fun _ x => x) (fun _ => measurable_id)
  exact indep_iSup_of_disjoint l k d
structure Cost (p q : Bias) (s : Set Line) (F : Pattern → ℝ≥0∞) (c : ℝ) : Prop where
  pos : 0 ≤ c
  meas : Measurable F
  localFn : ∀ w v, EqOn w v s → F w=F v
  bound : (∫⁻ w, F w ∂law p q) ≤ ENNReal.ofReal c
variable {p q : Bias} {s t : Set Line} {F G : Pattern → ℝ≥0∞} {a b : ℝ}
lemma Cost.restricted (u : Cost p q s F a) : Measurable[coords s, inferInstance] F := by
  intro D h
  exact restricted_meas (u.meas h) (fun w v k => by simp only [mem_preimage,u.localFn w v k])
lemma Cost.extend (u : Cost p q s F a) (h : s ⊆ t) (k : a ≤ b) : Cost p q t F b :=
  ⟨u.pos.trans k,u.meas,fun w v e => u.localFn w v (e.mono h),u.bound.trans (ENNReal.ofReal_le_ofReal k)⟩
lemma Cost.mul (u : Cost p q s F a) (v : Cost p q t G b) (d : Disjoint s t) :
    Cost p q (s ∪ t) (fun w => F w * G w) (a*b) := by
  refine ⟨mul_nonneg u.pos v.pos,u.meas.mul v.meas,fun w y e => ?_,?_⟩
  · rw [u.localFn w y (e.mono subset_union_left),v.localFn w y (e.mono subset_union_right)]
  · rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (coords_le s) (coords_le t) (independent_cells p q d) u.restricted v.restricted,
      ENNReal.ofReal_mul u.pos]
    exact mul_le_mul' u.bound v.bound
lemma Cost.plus (u : Cost p q s F a) (v : Cost p q t G b) :
    Cost p q (s ∪ t) (fun w => F w + G w) (a+b) := by
  refine ⟨add_nonneg u.pos v.pos,u.meas.add v.meas,fun w y e => ?_,?_⟩
  · rw [u.localFn w y (e.mono subset_union_left),v.localFn w y (e.mono subset_union_right)]
  · rw [lintegral_add_left u.meas,ENNReal.ofReal_add u.pos v.pos]
    exact add_le_add u.bound v.bound
lemma constant (p q : Bias) {a : ℝ} (ha : 0 ≤ a) : Cost p q ∅ (fun _ => ENNReal.ofReal a) a :=
  ⟨ha,measurable_const,fun _ _ _ => rfl,by simp⟩
lemma Cost.product {ι : Type} {D : ι → Set Line} {G : ι → Pattern → ℝ≥0∞} (r : Finset ι)
    (h : ∀ i ∈ r, Cost p q (D i) (G i) a)
    (d : ∀ i ∈ r, ∀ j ∈ r, i ≠ j → Disjoint (D i) (D j)) :
    Cost p q (⋃ i ∈ r, D i) (fun w => ∏ i ∈ r, G i w) (a^r.card) := by
  classical
  induction r using Finset.induction_on with
  | empty => simpa using constant p q (zero_le_one' ℝ)
  | @insert i r hi ih =>
    have k := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj l hl => d j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl))
    have t : Disjoint (D i) (⋃ j ∈ r, D j) := by
      apply Set.disjoint_left.mpr
      intro z u v
      obtain ⟨j,hj,f⟩ := mem_iUnion₂.mp v
      exact Set.disjoint_left.mp (d i (by simp) j (by simp [hj]) (by rintro rfl; contradiction)) u f
    simpa [Finset.prod_insert hi,hi,pow_succ',Finset.mem_insert] using (h i (by simp)).mul k t
#print axioms Cost.product
end Corner.Bands


end
end
-- Source module LoadCost
section

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Corner.Bands
lemma load_cost (p q : Bias) (b : Bool) {x : ℤ} (e : x%2=0) {t : ℕ} {s : ℝ}
    (h : |4*s| ≤ 1) (g : s^2*t ≤ 1) :
    Cost p q (strip b x (x+2*t)) (load b x t s) ceilingCost := by
  refine ⟨ceiling_pos.le,Measurable.tsum (fun m => measurable_const.indicator (shake_meas ..)),
    ?_,load_bound p q b e h g⟩
  intro w v k
  apply tsum_congr
  intro m
  have l : w ∈ shaking b x t s m ↔ v ∈ shaking b x t s m :=
    or_congr (hit_dep b x t _ _ w v k) (hit_dep b x t _ _ w v k)
  by_cases u : v ∈ shaking b x t s m
  · rw [indicator_of_mem u,indicator_of_mem (l.mpr u)]
  · rw [indicator_of_notMem u,indicator_of_notMem (mt l.mp u)]
lemma load_ge (w : Pattern) (b : Bool) (x : ℤ) (t : ℕ) (s : ℝ) {j : ℕ} (u : j ≤ t) :
    ENNReal.ofReal (Real.exp |s*((altitude w b (x+2*j):ℝ) - altitude w b x)|) ≤ load b x t s w := by
  let y := s*((altitude w b (x+2*j):ℝ) - altitude w b x)
  let m := ⌊|y|⌋₊
  have e : w ∈ shaking b x t s m := by
    have h : (m:ℝ) ≤ |y| := Nat.floor_le (abs_nonneg _)
    rcases le_abs.mp h with h|h
    · exact Or.inl ⟨j,u,by unfold y at h; linarith⟩
    · exact Or.inr ⟨j,u,by unfold y at h; linarith⟩
  unfold load
  refine le_trans ?_ (ENNReal.le_tsum m)
  rw [indicator_of_mem e]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (Nat.lt_floor_add_one |y|).le)
def drift (w : Pattern) (b : Bool) (i : ℤ) := (altitude w b (2*i):ℝ)
def segment (b : Bool) (l r : ℤ) := strip b (2*l) (2*r)
def toll (b : Bool) (l r : ℤ) (s : ℝ) := load b (2*l) (r-l).toNat s
lemma toll_cost (p q : Bias) (b : Bool) {l r : ℤ} {s : ℝ}
    (le : l ≤ r) (h : |4*s| ≤ 1) (g : s^2*((r:ℝ)-l) ≤ 1) :
    Cost p q (segment b l r) (toll b l r s) ceilingCost := by
  have E : (↑(r-l).toNat:ℝ) = r-(l:ℝ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub]
  have k := load_cost p q b (x:=2*l) (t:=(r-l).toNat) (by omega) h (by rwa [E])
  rw [show 2*l+2*↑(r-l).toNat=2*r by omega] at k
  exact k
lemma toll_ge (w : Pattern) (b : Bool) {l r i : ℤ} (s : ℝ) (u : l ≤ i) (v : i ≤ r) :
    ENNReal.ofReal (Real.exp |s*(drift w b i - drift w b l)|) ≤ toll b l r s w := by
  have k := load_ge w b (2*l) (r-l).toNat s (j:=(i-l).toNat) (by omega)
  rw [show 2*l+2*↑(i-l).toNat=2*i by omega] at k
  exact k
#print axioms toll_ge
end Corner.Bands


end
end
-- Source module Swing
section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
open Classical in
def swing (w : Pattern) (b : Bool) (l r : ℤ) : ℝ :=
  if h : l ≤ r then
    let d := Finset.Icc l r
    let z : (d ×ˢ d).Nonempty := ⟨(l,r),by simp [d,h]⟩
    (d ×ˢ d).sup' z (fun i => |drift w b i.1 - drift w b i.2|)
  else 0
variable {w : Pattern} {b : Bool} {l r m i j : ℤ}
lemma swing_ge (w : Pattern) (b : Bool) (u : l ≤ i) (v : i ≤ r) (x : l ≤ j) (y : j ≤ r) :
    |drift w b i - drift w b j| ≤ swing w b l r := by
  unfold swing
  rw [dite_eq_left (u.trans v)]
  exact Finset.le_sup' (f:=fun k : ℤ × ℤ => |drift w b k.1-drift w b k.2|)
    (b:=(i,j)) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨u,v⟩,Finset.mem_Icc.mpr ⟨x,y⟩⟩)
lemma swing_pos (w : Pattern) (b : Bool) (l r : ℤ) : 0 ≤ swing w b l r := by
  by_cases t : l ≤ r
  · exact (abs_nonneg _).trans (swing_ge w b le_rfl t t le_rfl)
  · simp [swing,t]
lemma swing_le {C : ℝ} (e : l ≤ r) (k : ∀ i j, l ≤ i → i ≤ r → l ≤ j → j ≤ r →
    |drift w b i - drift w b j| ≤ C) : swing w b l r ≤ C := by
  unfold swing
  rw [dite_eq_left e]
  apply Finset.sup'_le
  intro z h
  simp only [Finset.mem_product,Finset.mem_Icc] at h
  exact k _ _ h.1.1 h.1.2 h.2.1 h.2.2
lemma split_swing (w : Pattern) (b : Bool) (u : l ≤ m) (v : m ≤ r) :
    swing w b l r ≤ swing w b l m + swing w b m r := by
  apply swing_le (u.trans v)
  intro i j il ir jl jr
  rcases le_total i m with a|a <;> rcases le_total j m with c|c
  · exact le_add_of_le_of_nonneg (swing_ge w b il a jl c) (swing_pos ..)
  · exact (abs_sub_le _ (drift w b m) _).trans
      (add_le_add (swing_ge w b il a u le_rfl) (swing_ge w b le_rfl v c jr))
  · rw [abs_sub_comm]
    exact (abs_sub_le _ (drift w b m) _).trans
      (add_le_add (swing_ge w b jl c u le_rfl) (swing_ge w b le_rfl v a ir))
  · exact le_add_of_nonneg_of_le (swing_pos ..) (swing_ge w b a ir c jr)
lemma swing_toll (w : Pattern) (b : Bool) {s : ℝ} (hs : 0 ≤ s) (e : l ≤ r) :
    ENNReal.ofReal (Real.exp (s/2*swing w b l r)) ≤ toll b l r s w := by
  have k := Finset.exists_max_image (Finset.Icc l r) (fun i => |drift w b i-drift w b l|)
    ⟨l,Finset.mem_Icc.mpr ⟨le_rfl,e⟩⟩
  obtain ⟨j,hj,t⟩ := k
  have f : swing w b l r ≤ 2*|drift w b j -drift w b l| := by
    apply swing_le e
    intro i k il ir kl kr
    apply le_trans (abs_sub_le _ (drift w b l) _)
    rw [abs_sub_comm (drift w b l),two_mul]
    exact add_le_add (t i (Finset.mem_Icc.mpr ⟨il,ir⟩)) (t k (Finset.mem_Icc.mpr ⟨kl,kr⟩))
  refine le_trans ?_ (toll_ge w b s (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp,abs_mul,abs_of_nonneg hs]
  linarith [mul_le_mul_of_nonneg_left f hs]
#print axioms swing_toll
end Corner.Bands


end
end
-- Source module RandomCenter
section

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Corner.Bands
def levelDiff (w : Pattern) (b : Bool) (x y : ℤ) :=
  altitude w b (2*y)-altitude w b (2*x)
lemma diff_in (b : Bool) {x y l r : ℤ} (u : l ≤ x) (v : x ≤ r) (a : l ≤ y) (c : y ≤ r)
    {w w' : Pattern} (k : EqOn w w' (segment b l r)) :
    levelDiff w b x y=levelDiff w' b x y := by
  have e := shift_diff k (j:=2*x) (by omega) (by omega)
  have f := shift_diff k (j:=2*y) (by omega) (by omega)
  unfold levelDiff; omega
lemma diff_meas (b : Bool) (x y : ℤ) : Measurable (fun w => levelDiff w b x y) :=
  (altitude_meas ..).sub (altitude_meas ..)
def center (b : Bool) (x y i j : ℤ) (D : ℝ) :=
  {w : Pattern | ((levelDiff w (!b) i j:ℝ) + levelDiff w b x y)^2 ≤ D}
lemma center_meas (b : Bool) (x y i j : ℤ) (D : ℝ) : MeasurableSet (center b x y i j D) :=
  (measurable_of_countable (fun z : ℤ × ℤ => ((z.1:ℝ)+z.2)^2) |>.comp
    ((diff_meas (!b) i j).prodMk (diff_meas b x y))) measurableSet_Iic
lemma diff_axis (b : Bool) (x y : ℤ) {w v : Pattern} (e : EqOn w v (band b)) :
    levelDiff w b x y = levelDiff v b x y :=
  diff_in b (min_le_left x y) (le_max_left x y) (min_le_right ..) (le_max_right ..)
    (e.mono fun _ h => h.1)
theorem center_bound (p q : Bias) (b : Bool) (x y i j : ℤ) (u : x ≤ y) {D : ℝ} (hd : 128 ≤ D) :
    (law p q).real (center b x y i j D) ≤ 2 / smooth (rate p q b) D (y-x).toNat := by
  let L (k : ℤ) := {w : Pattern | levelDiff w (!b) i j = k}
  let R (k : ℤ) := {w : Pattern | ((k:ℝ) + levelDiff w b x y)^2 ≤ D}
  have ml (k : ℤ) : MeasurableSet (L k) := measurableSet_eq_fun (diff_meas ..) measurable_const
  have mr (k : ℤ) : MeasurableSet (R k) :=
    (measurable_of_countable (fun z : ℤ => ((k:ℝ)+z)^2) |>.comp (diff_meas b x y)) measurableSet_Iic
  have dis {k l : ℤ} (e : k ≠ l) : Disjoint (L k) (L l) :=
    Set.disjoint_left.mpr fun w a c => e ((show levelDiff w (!b) i j=k from a).symm.trans c)
  have a := event_sum p q ml (fun _ _ e => dis e)
  have c := event_sum p q (E:=fun k => L k ∩ R k) (fun k => (ml k).inter (mr k))
    (fun _ _ e => (dis e).mono inter_subset_left inter_subset_left)
  have l : (⋃ k, L k) = univ := by ext; simp [L]
  have r : (⋃ k, L k ∩ R k) = center b x y i j D := by ext; simp [L,R,center]
  rw [l,probReal_univ] at a
  rw [r] at c
  have t := a.mul_right (2 / smooth (rate p q b) D (y-x).toNat)
  rw [one_mul] at t
  refine hasSum_le (fun k => ?_) c t
  have d : Disjoint (band (!b)) (band b) := by
    apply Set.disjoint_left.mpr; intro l a t
    have : (!b)=b := (show l.1=(!b) from a).symm.trans t
    cases b <;> contradiction
  have kl : depends (L k) (band (!b)) := fun _ _ e => by simp only [L,mem_ofPred_eq,diff_axis _ i j e]
  have kr : depends (R k) (band b) := fun _ _ e => by simp only [R,mem_ofPred_eq,diff_axis _ x y e]
  rw [disjoint_factor p q (ml k) (mr k) kl kr d]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  have z := interval_bound p q b (x:=2*x) (by omega) (y-x).toNat k hd
  unfold narrow at z
  rw [show 2*x+2*↑(y-x).toNat=2*y by omega] at z
  simpa only [R,levelDiff,Int.cast_sub] using z
#print axioms center_bound
end Corner.Bands


end
end
-- Source module BandPrice
section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
variable {p q : Bias} {s t : Set Line} {E : Set Pattern} {F G : Pattern → ℝ≥0∞} {a b : ℝ}
def flag (D : Set Pattern) := D.indicator (fun _ => (1:ℝ≥0∞))
lemma flag_cost (p q : Bias) (m : MeasurableSet E) (k : depends E s)
    (z : (law p q).real E ≤ a) : Cost p q s (flag E) a := by
  refine ⟨measureReal_nonneg.trans z,measurable_const.indicator m,?_,?_⟩
  · intro w v h
    by_cases e : w ∈ E
    · rw [flag,indicator_of_mem e,indicator_of_mem ((k w v h).mp e)]
    · rw [flag,indicator_of_notMem e,indicator_of_notMem (mt (k w v h).mpr e)]
  · rw [flag,lintegral_indicator_const m,one_mul,←ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal z
lemma Cost.scale (u : Cost p q s F a) (k : 0 ≤ b) :
    Cost p q s (fun w => ENNReal.ofReal b * F w) (b*a) := by
  simpa using (constant p q k).mul u (by simp)
lemma Cost.bound_event (k : Cost p q s F a) (u : ∀ w ∈ E, 1 ≤ F w) :
    (law p q).real E ≤ a := by
  have l : E ⊆ {w | 1 ≤ F w} := fun w e => u w e
  apply le_trans (measureReal_mono l)
  apply (ENNReal.ofReal_le_ofReal_iff k.pos).mp
  rw [ofReal_measureReal]
  apply le_trans _ k.bound
  have m : MeasurableSet {w | 1 ≤ F w} := measurableSet_le measurable_const k.meas
  rw [←one_mul (law p q _),←lintegral_indicator_const m]
  exact lintegral_mono fun w => by
    by_cases e : w ∈ {w | 1 ≤ F w}
    · rw [indicator_of_mem e]; exact e
    · rw [indicator_of_notMem e]; exact bot_le
lemma seg_sub {b : Bool} {l r x y : ℤ} (u : l ≤ x) (v : y ≤ r) :
    segment b x y ⊆ segment b l r := by
  rintro z ⟨k,l',r'⟩; exact ⟨k,by omega,by omega⟩
lemma seg_sep {b : Bool} {l r x y : ℤ} (u : r ≤ x ∨ y ≤ l) :
    Disjoint (segment b l r) (segment b x y) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨_,a,c⟩ ⟨_,d,e⟩; omega
lemma seg_cross (b : Bool) (l r x y : ℤ) :
    Disjoint (segment b l r) (segment (!b) x y) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨k,_⟩ ⟨g,_⟩
  have : b=(!b) := k.symm.trans g
  cases b <;> contradiction
#print axioms Cost.bound_event
end Corner.Bands


end
end
-- Source module Tiles
section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
structure Tile where
  x : ℤ
  y : ℤ
  r : ℤ
namespace Tile
def area (z : Tile) (b : Bool) := segment b (min z.x z.y-z.r) (max z.x z.y+z.r)
def delay (z : Tile) (b : Bool) (s : ℝ) (w : Pattern) :=
  toll b (z.x-z.r) (z.x+z.r) s w + toll b (z.y-z.r) (z.y+z.r) s w
def diff (z : Tile) (b : Bool) (w : Pattern) := levelDiff w b z.x z.y
def noise (z : Tile) (b : Bool) (w : Pattern) :=
  swing w b (z.x-z.r) (z.x+z.r) + swing w b (z.y-z.r) (z.y+z.r)
lemma delay_cost (p q : Bias) (z : Tile) (b : Bool) {s : ℝ}
    (r : 0 ≤ z.r) (h : |4*s| ≤ 1) (g : s^2*(2*z.r) ≤ 1) :
    Cost p q (z.area b) (z.delay b s) (ceilingCost+ceilingCost) := by
  have k (x : ℤ) := toll_cost p q b (l:=x-z.r) (r:=x+z.r) (by omega) h
    (by push_cast; linarith)
  apply ((k z.x).plus (k z.y)).extend _ le_rfl
  exact union_subset (seg_sub (by omega) (by omega)) (seg_sub (by omega) (by omega))
lemma delay_ge (z : Tile) (b : Bool) (w : Pattern) {s : ℝ} (h : 0 ≤ s) (r : 0 ≤ z.r) :
    ENNReal.ofReal (Real.exp (s/4*z.noise b w)) ≤ z.delay b s w := by
  unfold delay noise
  rcases le_total (swing w b (z.x-z.r) (z.x+z.r)) (swing w b (z.y-z.r) (z.y+z.r)) with k|k
  · refine le_add_left (le_trans ?_ (swing_toll w b h (by omega)))
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]; linarith [mul_le_mul_of_nonneg_left k h]
  · refine le_add_right (le_trans ?_ (swing_toll w b h (by omega)))
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]; linarith [mul_le_mul_of_nonneg_left k h]
lemma diff_local (z : Tile) (b : Bool) (r : 0 ≤ z.r) {w v : Pattern} (k : EqOn w v (z.area b)) :
    z.diff b w = z.diff b v :=
  diff_in b (by omega) (by omega) (by omega) (by omega) k
end Tile
def charge (B : ℝ) := Real.exp (-B) * (2+4*ceilingCost)
def fee (b : Bool) (X Y : Tile) (D s B : ℝ) (w : Pattern) :=
  flag (center b X.x X.y Y.x Y.y D) w +
  ENNReal.ofReal (Real.exp (-B))*(1+(X.delay b s w+Y.delay (!b) s w))
lemma fee_cost (p q : Bias) (b : Bool) (X Y : Tile) {D s B : ℝ} (h : |4*s| ≤ 1)
    (r : 0 ≤ X.r) (t : 0 ≤ Y.r) (u : s^2*(2*X.r) ≤ 1) (v : s^2*(2*Y.r) ≤ 1)
    (k : (law p q).real (center b X.x X.y Y.x Y.y D) ≤ Real.exp (-B)) :
    Cost p q (X.area b ∪ Y.area (!b)) (fee b X Y D s B) (charge B) := by
  have g : depends (center b X.x X.y Y.x Y.y D) (X.area b ∪ Y.area (!b)) := by
    intro w v l
    have a := X.diff_local b r (l.mono subset_union_left)
    have c := Y.diff_local (!b) t (l.mono subset_union_right)
    unfold Tile.diff at a c
    simp only [center,mem_ofPred_eq,a,c]
  have m := flag_cost p q (center_meas ..) g k
  have y := (constant p q (zero_le_one' ℝ)).plus ((X.delay_cost p q b r h u).plus
    (Y.delay_cost p q (!b) t h v))
  have l := m.plus (y.scale (Real.exp_pos (-B)).le)
  unfold charge fee
  simpa only [empty_union,union_self,ENNReal.ofReal_one,
    show Real.exp (-B)+(Real.exp (-B))*(1+(ceilingCost+ceilingCost+(ceilingCost+ceilingCost))) =
      Real.exp (-B)*(2+4*ceilingCost) by ring] using l
#print axioms fee_cost
end Corner.Bands


end
end
-- Source module TileMatch
section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
def squared (B T : ℝ) := (1024*B*T)^2
def scaleAt (T : ℝ) := 1/(32*T)
lemma earn {x y : ℝ} {F G : ℝ≥0∞} (u : ENNReal.ofReal (Real.exp x) ≤ F)
    (v : ENNReal.ofReal (Real.exp y) ≤ G) (h : 0 ≤ x+y) : 1 ≤ F*G := by
  apply le_trans _ (mul_le_mul' u v)
  rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add,←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr h)
lemma tile_match (w : Pattern) (b : Bool) (X Y : Tile) (r : 0 ≤ X.r) (t : 0 ≤ Y.r)
    {B T Z : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T) (hz : 0 ≤ Z)
    (m : |(Y.diff (!b) w:ℝ) + X.diff b w| ≤ 10 + X.noise b w + Y.noise (!b) w + Z) :
    1 ≤ fee b X Y (squared B T) (scaleAt T) B w *
      ENNReal.ofReal (Real.exp (scaleAt T/4*Z)) := by
  have k : 0 < T := by linarith
  have hs : 0 < scaleAt T := by unfold scaleAt; positivity
  have zz : 1 ≤ ENNReal.ofReal (Real.exp (scaleAt T/4*Z)) := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by positivity))
  have c (x : ℝ) (hx : 128*B*T ≤ x) : 0 ≤ -B+scaleAt T/4*x := by
    unfold scaleAt; field_simp; linarith
  by_cases e : w ∈ center b X.x X.y Y.x Y.y (squared B T)
  · apply le_trans _ (le_mul_of_one_le_right' zz)
    rw [fee,flag,indicator_of_mem e]; exact le_self_add
  have big : 1024*B*T < |(Y.diff (!b) w:ℝ) + X.diff b w| := by
    by_contra! g
    apply e
    change ((Y.diff (!b) w:ℝ) + X.diff b w)^2 ≤ (1024*B*T)^2
    exact sq_le_sq.mpr (g.trans (le_abs_self _))
  unfold fee
  have alt : 128*B*T ≤ X.noise b w ∨ 128*B*T ≤ Y.noise (!b) w ∨ 128*B*T ≤ Z := by
    have := one_le_mul_of_one_le_of_one_le hB hT
    by_contra! u; linarith
  rcases alt with g|g|g
  · apply le_trans _ (le_mul_of_one_le_right' zz)
    exact le_add_left (earn le_rfl (le_add_left (le_add_right (X.delay_ge b w hs.le r))) (c _ g))
  · apply le_trans _ (le_mul_of_one_le_right' zz)
    exact le_add_left (earn le_rfl (le_add_left (le_add_left (Y.delay_ge (!b) w hs.le t))) (c _ g))
  · exact earn (le_add_left (le_mul_of_one_le_right' le_self_add)) le_rfl (c _ g)
#print axioms tile_match
end Corner.Bands


end
end
-- Source module Resolution
section

open Filter Set MeasureTheory
noncomputable section
namespace Corner.Bands
def factor (B : ℝ) := charge B * (1+ceilingCost)^2
def config (p q : Bias) (B : ℝ) (M : ℕ) :=
  1 ≤ B ∧ 64 ≤ M ∧ factor B ≤ 1/4096 ∧
  ∀ b (T : ℕ), 1 ≤ T → 2 / smooth (rate p q b) (squared B T) (M*T^2) ≤ Real.exp (-B)
lemma config_exists (p q : Bias) : ∃ B M, config p q B M := by
  have k : Tendsto (fun x => factor x) atTop (nhds 0) := by
    simpa [factor,charge] using! ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const
      (2+4*ceilingCost)).mul_const ((1+ceilingCost)^2)
  obtain ⟨B,r,d⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (k.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4096)))).exists
  have v : 0 < B := by linarith
  let C : ℝ := (1024*B)^2
  have cp : 0 < C := by unfold C; positivity
  have l : Tendsto (fun M : ℕ => Real.log ((M:ℝ)/C)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const cp)
  have t (b : Bool) : ∀ᶠ M : ℕ in atTop,
      2 / Real.exp (-B) ≤ rate p q b/128*Real.log ((M:ℝ)/C) :=
    (l.const_mul_atTop (div_pos (rate_bounds p q b).1 (by norm_num : (0:ℝ)<128))).eventually
      (eventually_ge_atTop _)
  obtain ⟨M,h,y⟩ := ((eventually_ge_atTop 64).and (Filter.eventually_all.mpr t)).exists
  refine ⟨B,M,r,h,d.le,?_⟩
  intro b T ht
  have tp : 0 < (T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have m0 : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have g : (M:ℝ)/C ≤ (squared B T + 128*↑(M*T^2))/squared B T := by
    rw [show squared B T = C*(T:ℝ)^2 by unfold squared C; ring,Nat.cast_mul,Nat.cast_pow]
    field_simp; linarith
  have u := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) g)
    (div_pos (rate_bounds p q b).1 (by norm_num : (0:ℝ)<128)).le
  have j : 2 / Real.exp (-B) ≤ smooth (rate p q b) (squared B T) (M*T^2) :=
    (y b).trans (u.trans (le_add_of_nonneg_left zero_le_one))
  exact (div_le_iff₀ (lt_of_lt_of_le (by positivity) j)).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ (Real.exp_pos _)).mp j)
#print axioms config_exists
end Corner.Bands


end
end
-- Source module Rings
section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
def box (a k : ℤ) (T : ℕ) : Tile :=
  ⟨a+k*T^2,a+2*k*T^2,if k=0 then 0 else 8*T^2⟩
def reachR (k : ℤ) (T : ℕ) := (if k=0 then 160 else 2*|k|+8)*(T:ℤ)^2
def disk (b : Bool) (a k : ℤ) (T : ℕ) :=
  segment b (a-reachR k T) (a+reachR k T)
def shell (b : Bool) (a k : ℤ) (T U : ℕ) := disk b a k T \ disk b a k U
lemma shell_in {T U : ℕ} (v : U ≤ T) (b : Bool) (a k : ℤ) :
    disk b a k U ⊆ disk b a k T := by
  have e : reachR k U ≤ reachR k T := by
    unfold reachR
    apply mul_le_mul_of_nonneg_left _ (by split <;> positivity)
    gcongr
  exact seg_sub (by omega) (by omega)
lemma box_shell (b : Bool) (a k : ℤ) {T U : ℕ} (l : 2*U ≤ T)
    (m : k=0 ∨ 64 ≤ |k|) :
    (box a k T).area b ⊆ shell b a k T U := by
  by_cases z : k=0
  · simp [box,z,Tile.area,segment,strip,Set.subset_def]
  have p := m.resolve_left z
  have v : 4*(U:ℤ)^2 ≤ (T:ℤ)^2 := by
    have g : 2*(U:ℤ) ≤ T := by exact_mod_cast l
    nlinarith
  have t : 2*(U:ℤ)^2 ≤ (T:ℤ)^2 := by nlinarith
  simp only [box,Tile.area,shell,disk,reachR,z,ite_false,segment,strip,Set.subset_def,
    mem_ofPred_eq,mem_sdiff]
  rcases le_total 0 k with h|h
  · rw [abs_of_nonneg h] at *
    have f := mul_le_mul_of_nonneg_right p (sq_nonneg (U:ℤ))
    have g := mul_le_mul_of_nonneg_right p (sq_nonneg (T:ℤ))
    have j := mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ k-8)
    have u : a+k*T^2 ≤ a+2*k*T^2 := by nlinarith
    rw [min_eq_left u,max_eq_right u]
    intro i hi
    refine ⟨⟨hi.1,by linarith [hi.2.1],by linarith [hi.2.2]⟩,fun e => ?_⟩
    linarith [hi.2.1,e.2.2]
  · rw [abs_of_nonpos h] at *
    have f := mul_le_mul_of_nonneg_right p (sq_nonneg (U:ℤ))
    have g := mul_le_mul_of_nonneg_right p (sq_nonneg (T:ℤ))
    have j := mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ -k-8)
    have u : a+2*k*T^2 ≤ a+k*T^2 := by nlinarith
    rw [min_eq_right u,max_eq_left u]
    intro i hi
    refine ⟨⟨hi.1,by linarith [hi.2.1],by linarith [hi.2.2]⟩,fun e => ?_⟩
    linarith [hi.2.2,e.2.1]
#print axioms box_shell
end Corner.Bands


end
end
-- Source module Carry
section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
def extra (w : Pattern) (b : Bool) (a k : ℤ) (T : ℕ) :=
  if k=0 then swing w b (a-reachR 0 T) (a+reachR 0 T) else 0
def carry (b : Bool) (a k : ℤ) (T : ℕ) (w : Pattern) :=
  ENNReal.ofReal (Real.exp (scaleAt T/4*extra w b a k T))
lemma extra_pos (w : Pattern) (b : Bool) (a k : ℤ) (T : ℕ) : 0 ≤ extra w b a k T := by
  unfold extra; split; exact swing_pos ..; exact le_rfl
lemma carry_ge (b : Bool) (a k : ℤ) (T : ℕ) (w : Pattern) : 1 ≤ carry b a k T w := by
  unfold carry
  rw [←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
    (mul_nonneg (by unfold scaleAt; positivity) (extra_pos ..)))
lemma carry_zero (b : Bool) (a k : ℤ) (w : Pattern) : carry b a k 0 w = 1 := by
  simp [carry,scaleAt]
lemma scale_small {T : ℕ} (h : 1 ≤ T) : |4*scaleAt T| ≤ 1 := by
  have u : (1:ℝ) ≤ T := by exact_mod_cast h
  unfold scaleAt
  rw [abs_of_nonneg (by positivity),←mul_div_assoc,div_le_iff₀ (by linarith)]
  linarith
lemma scale_width {T : ℕ} (h : 1 ≤ T) : (scaleAt T)^2 * (320*T^2) ≤ 1 := by
  have : 0 < (T:ℝ) := by exact_mod_cast (show 0<T by omega)
  unfold scaleAt; field_simp; norm_num
lemma flat_cost (p q : Bias) (b : Bool) (a : ℤ) {T U : ℕ} (h : 1 ≤ T)
    (e : U=0 ∨ T=2*U) :
    ∃ F, Cost p q (shell b a 0 T U) F (ceilingCost^2) ∧
    ∀ w, carry b a 0 T w * carry b a 0 T w ≤ F w * carry b a 0 U w := by
  let l := a-reachR 0 T
  let r := a+reachR 0 T
  let i := a-reachR 0 U
  let j := a+reachR 0 U
  have u : reachR 0 U ≤ reachR 0 T := by
    simp only [reachR,ite_true]
    have : U ≤ T := by omega
    gcongr
  have z : 0 ≤ reachR 0 U := by simp [reachR]
  have li : l ≤ i := by unfold l i; omega
  have ij : i ≤ j := by unfold i j; omega
  have jr : j ≤ r := by unfold j r; omega
  have d : (r:ℝ)-l = 320*T^2 := by unfold r l reachR; simp; ring
  have c (x y : ℤ) (v : l ≤ x) (w : y ≤ r) (t : x ≤ y) :=
    toll_cost p q b t (scale_small h)
      ((mul_le_mul_of_nonneg_left (show (y:ℝ)-x ≤ 320*T^2 by
        rw [←d]; gcongr) (sq_nonneg (scaleAt T))).trans (scale_width h))
  have f := (c l i le_rfl (ij.trans jr) li).mul (c j r (li.trans ij) le_rfl jr) (seg_sep (Or.inl ij))
  refine ⟨_,f.extend ?_ (sq ceilingCost).symm.le,?_⟩
  · intro o k
    change o ∈ segment b l r ∧ o ∉ segment b i j
    rcases k with ⟨g,t,v⟩|⟨g,t,v⟩ <;>
      exact ⟨⟨g,by omega,by omega⟩,fun ⟨_,w,y⟩ => by omega⟩
  intro w
  have s : 0 ≤ scaleAt T := by unfold scaleAt; positivity
  have a₁ := swing_toll w b s li
  have a₂ := swing_toll w b s jr
  have a₃ : scaleAt T/2*swing w b i j ≤ scaleAt U/4*swing w b i j := by
    rcases e with e|e
    · have y : i=j := by simp [i,j,reachR,e]
      have m : swing w b i j ≤ 0 := by
        refine swing_le ij fun x z l r p q => ?_
        simp [show x=z by omega]
      rw [le_antisymm m (swing_pos ..)]; simp
    · rw [show scaleAt T/2=scaleAt U/4 by rw [e]; unfold scaleAt; push_cast; ring]
  refine le_trans ?_ (mul_le_mul' (mul_le_mul' a₁ a₂) le_rfl)
  unfold carry
  simp only [extra,ite_true,←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp]
  change scaleAt T/4*swing w b l r + scaleAt T/4*swing w b l r ≤ _ + scaleAt U/4*swing w b i j
  linarith [mul_le_mul_of_nonneg_left (split_swing w b li (ij.trans jr)) s,
    mul_le_mul_of_nonneg_left (split_swing w b ij jr) s]
#print axioms flat_cost
end Corner.Bands


end
end
-- Source module RingCharge
section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
structure Grid where
  b : Bool
  x : ℤ
  y : ℤ
  k : ℤ
  sep : k=0 ∨ 64 ≤ |k|
namespace Grid
def zone (g : Grid) (M T : ℕ) := disk g.b g.x M T ∪ disk (!g.b) g.y g.k T
def annulus (g : Grid) (M T U : ℕ) := shell g.b g.x M T U ∪ shell (!g.b) g.y g.k T U
def X (g : Grid) (M T : ℕ) := box g.x M T
def Y (g : Grid) (T : ℕ) := box g.y g.k T
def test (g : Grid) (M T : ℕ) := {w : Pattern |
  |((g.Y T).diff (!g.b) w:ℝ) + (g.X M T).diff g.b w| ≤
    10 + (g.X M T).noise g.b w + (g.Y T).noise (!g.b) w + extra w (!g.b) g.y g.k T}
def debt (g : Grid) := carry (!g.b) g.y g.k
def base (g : Grid) (M T : ℕ) (B : ℝ) :=
  fee g.b (g.X M T) (g.Y T) (squared B T) (scaleAt T) B
variable {p q : Bias} {B : ℝ} {M T U : ℕ}
lemma cross (g : Grid) (M T U : ℕ) : Disjoint (disk g.b g.x M T) (disk (!g.b) g.y g.k U) :=
  seg_cross .. 
lemma step_disjoint (g : Grid) (M T U : ℕ) : Disjoint (g.annulus M T U) (g.zone M U) := by
  unfold annulus shell zone
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨disjoint_sdiff_left, (g.cross M T U).mono_left sdiff_subset⟩,
    (g.cross M U T).symm.mono_left sdiff_subset,disjoint_sdiff_left⟩
lemma rad_bound (x k : ℤ) (T : ℕ) : 0 ≤ (box x k T).r ∧ (box x k T).r ≤ 8*T^2 := by
  simp only [box]; split <;> constructor <;> first | exact le_rfl | positivity
lemma rate_width (h : 1 ≤ T) (x k : ℤ) :
    (scaleAt T)^2*(2*(box x k T).r) ≤ 1 := by
  have l : ((box x k T).r:ℝ) ≤ 8*T^2 := by exact_mod_cast (rad_bound x k T).2
  exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith : 2*((box x k T).r:ℝ) ≤ 320*T^2)
    (sq_nonneg _)) (scale_width h)
lemma base_cost (g : Grid) (v : config p q B M) (h : 1 ≤ T) (l : 2*U ≤ T) :
    Cost p q (g.annulus M T U) (g.base M T B) (charge B) := by
  have k : (g.X M T).x ≤ (g.X M T).y := by
    simp only [X,box]; nlinarith [show 0 ≤ (M:ℤ)*T^2 by positivity]
  have m : ((g.X M T).y-(g.X M T).x).toNat = M*T^2 := by
    simp only [X,box,show g.x+2*(M:ℤ)*T^2-(g.x+M*T^2)=M*(T:ℤ)^2 by ring]
    rw [←Nat.cast_pow]; omega
  have d : 128 ≤ squared B T := by
    have j : 1 ≤ (T:ℝ) := by exact_mod_cast h
    have w := one_le_mul_of_one_le_of_one_le v.1 j
    unfold squared; nlinarith
  have a := center_bound p q g.b _ _ (g.Y T).x (g.Y T).y k d
  rw [m] at a
  apply (fee_cost p q g.b (g.X M T) (g.Y T) (scale_small h) (rad_bound ..).1 (rad_bound ..).1
    (rate_width h ..) (rate_width h ..) (a.trans (v.2.2.2 g.b T h))).extend _ le_rfl
  exact union_subset_union (box_shell _ _ _ l (Or.inr (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast v.2.1))) (box_shell _ _ _ l g.sep)
#print axioms base_cost
end Grid
end Corner.Bands


end
end
-- Source module Multiscale
section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
lemma charge_pos (B : ℝ) : 0 < charge B := by have := ceiling_pos; unfold charge; positivity
lemma factor_pos (B : ℝ) : 0 < factor B := by
  have := charge_pos B; have := ceiling_pos; unfold factor; positivity
def sizeAt (t i : ℕ) := 2^i*t
lemma size_next (t i : ℕ) : sizeAt t (i+1) = 2*sizeAt t i := by unfold sizeAt; ring
namespace Grid
variable {p q : Bias} {B : ℝ} {M T U : ℕ}
lemma carry_step (g : Grid) (w : Pattern) (v : config p q B M) (h : 1 ≤ T)
    (r : w ∈ g.test M T) :
    1 ≤ g.base M T B w * g.debt T w :=
  tile_match w g.b (g.X M T) (g.Y T) (rad_bound ..).1 (rad_bound ..).1 v.1
    (by exact_mod_cast h) (extra_pos ..) r
lemma credit (g : Grid) (v : config p q B M) (h : 1 ≤ T) (l : U=0 ∨ T=2*U) :
    ∃ F, Cost p q (g.annulus M T U) F (factor B) ∧ ∀ w ∈ g.test M T,
       g.debt T w ≤ F w * g.debt U w := by
  have a := g.base_cost v h (show 2*U ≤ T by omega)
  have k := ceiling_pos
  have b := charge_pos B
  by_cases z : g.k=0
  · obtain ⟨f,c,d⟩ := flat_cost p q (!g.b) g.y h l
    have free : (g.Y T).area (!g.b) = ∅ := by
      ext i; simp [Y,z,box,Tile.area,segment,strip]
    have a' : Cost p q (shell g.b g.x M T U) (g.base M T B) (charge B) := by
      refine ⟨a.pos,a.meas,?_,a.bound⟩
      intro w y e
      have E := e.mono (box_shell g.b g.x (M:ℤ) (show 2*U ≤ T by omega)
        (Or.inr (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast v.2.1)))
      have x := (g.X M T).diff_local g.b (rad_bound ..).1 E
      have yy : (g.Y T).diff (!g.b) w = (g.Y T).diff (!g.b) y := by simp [Y,box,z,Tile.diff,levelDiff]
      have dx := ((g.X M T).delay_cost p q g.b (rad_bound ..).1 (scale_small h)
        (rate_width h ..)).localFn w y E
      have dy := ((g.Y T).delay_cost p q (!g.b) (rad_bound ..).1 (scale_small h)
        (rate_width h ..)).localFn w y (by rw [free]; exact Set.eqOn_empty ..)
      have m : w ∈ center g.b (g.X M T).x (g.X M T).y (g.Y T).x (g.Y T).y (squared B T) ↔
          y ∈ center g.b (g.X M T).x (g.X M T).y (g.Y T).x (g.Y T).y (squared B T) := by
        unfold Tile.diff at x yy
        simp only [center,mem_ofPred_eq,x,yy]
      simp only [base,fee,dx,dy,flag,indicator]
      split_ifs <;> first | rfl | tauto
    rw [←z] at c d
    have sep : Disjoint (shell g.b g.x M T U) (shell (!g.b) g.y g.k T U) :=
      (g.cross M T T).mono sdiff_subset sdiff_subset
    refine ⟨_,(a'.mul c sep).extend (Subset.rfl) ?_,?_⟩
    · unfold factor; exact mul_le_mul_of_nonneg_left (by nlinarith) b.le
    intro w e
    have u := g.carry_step w v h e
    calc
      _ ≤ g.base M T B w * g.debt T w * g.debt T w := le_mul_of_one_le_left' u
      _ = g.base M T B w * (g.debt T w * g.debt T w) := mul_assoc .. 
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right (d w) _
  · refine ⟨_,a.extend Subset.rfl ?_,?_⟩
    · unfold factor; exact le_mul_of_one_le_right b.le (by nlinarith)
    intro w e
    simpa [debt,carry,extra,z] using g.carry_step w v h e
#print axioms credit
end Grid
end Corner.Bands


end
end
-- Source module Repeated
section

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Corner.Bands.Grid
def repeatTest (g : Grid) (M t J : ℕ) := {w : Pattern | ∀ i ≤ J, w ∈ g.test M (sizeAt t i)}
theorem joint_cost (g : Grid) {p q : Bias} {B : ℝ} {M t : ℕ} (v : config p q B M)
    (h : 1 ≤ t) (J : ℕ) :
    ∃ F, Cost p q (g.zone M (sizeAt t J)) F (factor B ^ (J+1)) ∧
      ∀ w ∈ g.repeatTest M t J, g.debt (sizeAt t J) w ≤ F w := by
  have le (T U : ℕ) : g.annulus M T U ⊆ g.zone M T :=
    union_subset_union sdiff_subset sdiff_subset
  induction J with
  | zero =>
    obtain ⟨F,c,u⟩ := g.credit v (T:=sizeAt t 0) (by simpa [sizeAt] using h) (U:=0) (.inl rfl)
    refine ⟨F,c.extend (le ..) (by simp),fun w e => ?_⟩
    simpa only [debt,carry_zero,mul_one] using u w (e 0 le_rfl)
  | succ J ih =>
    obtain ⟨F,c,u⟩ := ih
    have y := size_next t J
    have z : 1 ≤ sizeAt t (J+1) := Nat.one_le_iff_ne_zero.mpr (by unfold sizeAt; positivity)
    obtain ⟨G,d,k⟩ := g.credit v z (.inr y)
    have a : sizeAt t J ≤ sizeAt t (J+1) := by omega
    have l : g.zone M (sizeAt t J) ⊆ g.zone M (sizeAt t (J+1)) :=
      union_subset_union (shell_in a ..) (shell_in a ..)
    refine ⟨_,(d.mul c (g.step_disjoint ..)).extend (union_subset (le ..) l) (by rw [pow_succ' _ (J+1)]),?_⟩
    intro w e
    exact (k w (e _ le_rfl)).trans (mul_le_mul_right (u w (fun i hi => e i (by omega))) _)
theorem joint_bound (g : Grid) {p q : Bias} {B : ℝ} {M t : ℕ} (v : config p q B M)
    (h : 1 ≤ t) (J : ℕ) :
    (law p q).real (g.repeatTest M t J) ≤ (1/4096:ℝ)^(J+1) := by
  obtain ⟨F,c,u⟩ := g.joint_cost v h J
  exact (c.bound_event (E:=g.repeatTest M t J)
    fun w k => (carry_ge ..).trans (u w k)).trans
    (pow_le_pow_left₀ (factor_pos _).le v.2.2.1 _)
#print axioms joint_bound
end Corner.Bands.Grid


end
end
-- Source module ParityLoss
section

open MeasureTheory Set
noncomputable section
namespace Corner.Bands
open Duration
def half (x : Site) (b : Bool) := lattice x b / 2
lemma round_step (w : Pattern) (b : Bool) (x : ℤ) :
    |(altitude w b x:ℝ) - drift w b (x/2)| ≤ 1 := by
  unfold drift
  have l := alt_step w b x
  have := dx_cases w b x
  have u : |altitude w b x-altitude w b (2*(x/2))| ≤ 1 := by
    rw [abs_le]
    rcases (show 2*(x/2)=x ∨ 2*(x/2)=x-1 by omega) with h|h <;> rw [h] <;> omega
  exact_mod_cast u
lemma score_error (w : Pattern) (b : Bool) (x : Site) {h : ℤ} (e : |score w x-h| ≤ 3) :
    |drift w b (half x b)+drift w (!b) (half x (!b))-h| ≤ 5 := by
  have k : |(altitude w true x.1:ℝ)+altitude w false x.2-h| ≤ 3 := by
    unfold score at e; exact_mod_cast e
  have u := round_step w true x.1
  have v := round_step w false x.2
  rw [abs_le] at k u v ⊢
  cases b <;> simp only [half,lattice,ite_true,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false]
    <;> constructor <;> linarith
lemma transfer_error (z : Tile) (w : Pattern) (b : Bool) (i j : ℤ)
    (a : |i-z.x| ≤ z.r) (c : |j-z.y| ≤ z.r) :
    |(z.diff b w:ℝ)-(drift w b j-drift w b i)| ≤ z.noise b w := by
  rw [abs_le] at a c
  have k := swing_ge w b (by omega : z.x-z.r ≤ i) (by omega : i ≤ z.x+z.r)
    (show z.x-z.r ≤ z.x by omega) (show z.x ≤ z.x+z.r by omega)
  have t := swing_ge w b (by omega : z.y-z.r ≤ j) (by omega : j ≤ z.y+z.r)
    (show z.y-z.r ≤ z.y by omega) (show z.y ≤ z.y+z.r by omega)
  rw [abs_le] at k t ⊢
  unfold Tile.noise Tile.diff levelDiff
  rw [Int.cast_sub]
  unfold drift at *
  constructor <;> linarith
lemma y_error (g : Grid) (w : Pattern) (T : ℕ) (i j : ℤ)
    (u : |i-(g.y+g.k*T^2)| ≤ (if g.k=0 then 160 else 8)*(T:ℤ)^2)
    (v : |j-(g.y+2*g.k*T^2)| ≤ (if g.k=0 then 160 else 8)*(T:ℤ)^2) :
    |((g.Y T).diff (!g.b) w:ℝ)-(drift w (!g.b) j-drift w (!g.b) i)| ≤
      (g.Y T).noise (!g.b) w + extra w (!g.b) g.y g.k T := by
  by_cases k : g.k=0
  · simp only [k,ite_true,mul_zero,zero_mul,add_zero,abs_le] at u v
    have z : (g.Y T).diff (!g.b) w = 0 := by simp [Grid.Y,box,k,Tile.diff,levelDiff]
    rw [z,Int.cast_zero,zero_sub,abs_neg,extra,ite_eq_left k]
    refine le_add_of_nonneg_of_le (add_nonneg (swing_pos ..) (swing_pos ..)) ?_
    simp only [reachR,ite_true]
    exact swing_ge _ _ (by omega) (by omega) (by omega) (by omega)
  · simp only [k,ite_false] at u v
    rw [extra,ite_eq_right k,add_zero]
    apply transfer_error <;> simp only [Grid.Y,box,k,ite_false] <;> assumption
#print axioms y_error
end Corner.Bands


end
end
-- Source module Rounded
section

open Set MeasureTheory
noncomputable section
namespace Corner.Bands
open Duration
def eps (M : ℕ) : ℝ := 1/(4*M)
def slack (k : ℤ) : ℤ := if k=0 then 64 else 1
def widthAt (k : ℤ) : ℤ := if k=0 then 160 else 8
def near (n t M : ℕ) (a k : ℤ) (x v : ℝ) :=
  |x*n^2/2-a| ≤ (t:ℝ)^2 ∧ |v*M-k| ≤ (slack k:ℝ)
lemma rounded {n t M T : ℕ} {a k z : ℤ} {x v r : ℝ} {c : ℤ} (hn : 0<n) (hm : 0<M)
    (ht : 1 ≤ t) (u : t ≤ T) (h : near n t M a k x v) (hc : c=1 ∨ c=2)
    (e : r*n^2/2=(c:ℝ)*M*T^2) (v' : |(z:ℝ)/n^2 - (x+v*r)| < eps M*r) :
    |z/2 - (a+c*k*T^2)| ≤ widthAt k*(T:ℤ)^2 := by
  have l : 0 < (n:ℝ)^2 := by positivity
  have p : 0 < (M:ℝ) := by positivity
  have d : (1:ℝ) ≤ T := by exact_mod_cast ht.trans u
  have g : |(z:ℝ)/2 - (x*(n:ℝ)^2/2 + c*(v*M)*T^2)| ≤ (T:ℝ)^2 := by
    have y := mul_lt_mul_of_pos_right v' (half_pos l)
    rw [←abs_of_pos (half_pos l),←abs_mul] at y
    rw [abs_of_pos (half_pos l),mul_comm (eps M),mul_right_comm,eps] at y
    have eq : ((z:ℝ)/n^2 - (x+v*r))*(n^2/2) =
        (z:ℝ)/2 - (x*(n:ℝ)^2/2 + c*(v*M)*T^2) := by
      rw [show (c:ℝ)*(v*M)*T^2 = v*(r*n^2/2) by rw [e]; ring]
      field_simp
    rw [eq,←mul_div_assoc r,e] at y
    refine y.le.trans ?_
    rcases hc with rfl|rfl <;> push_cast <;> field_simp <;> nlinarith
  have f : |((z/2:ℤ):ℝ) - (z:ℝ)/2| ≤ 1 := by
    have k : (z:ℝ) ≤ 2*((z/2:ℤ):ℝ)+1 := by exact_mod_cast (show z ≤ 2*(z/2)+1 by omega)
    have j : 2*((z/2:ℤ):ℝ) ≤ z := by exact_mod_cast (show 2*(z/2) ≤ z by omega)
    rw [abs_le]; constructor <;> linarith
  have q := abs_le.mp h.1
  have i := abs_le.mp h.2
  have w : (t:ℝ)^2 ≤ (T:ℝ)^2 := by gcongr
  have A := mul_le_mul_of_nonneg_right i.1 (sq_nonneg (T:ℝ))
  have B := mul_le_mul_of_nonneg_right i.2 (sq_nonneg (T:ℝ))
  have D : 1 ≤ (T:ℝ)^2 := by nlinarith
  have y : |((z/2:ℤ):ℝ) - ((a:ℝ)+c*k*T^2)| ≤ (widthAt k:ℝ)*(T:ℝ)^2 := by
    rw [abs_le] at g f ⊢
    rcases hc with rfl|rfl <;> by_cases b : k=0 <;>
      simp only [slack,widthAt,b,ite_true,ite_false,Int.cast_zero,Int.cast_one,Int.cast_ofNat] at A B g ⊢ <;>
      constructor <;> linarith only [D,w,A,B,g,f,q]
  exact_mod_cast y
#print axioms rounded
end Corner.Bands


end
end
-- Source module Landings
section

open Set MeasureTheory
noncomputable section
namespace Corner.Bands
open Duration
lemma on_tile {M n t T : ℕ} (hn : 0 < n) (hm : 0 < M) (ht : 1 ≤ t) (u : t ≤ T)
    (g : Grid) {x y v r : ℝ} {w : Pattern} {h : ℤ} (a : near n t M g.x M x 1)
    (b : near n t M g.y g.k y v)
    (e : r*n^2/2=2*(M:ℝ)*T^2)
    (l : landing w g.b n h x y v (eps M) r) (j : landing w g.b n h x y v (eps M) (r/2)) :
    w ∈ g.test M T := by
  obtain ⟨s,d,p,q⟩ := l
  obtain ⟨z,c,o,i⟩ := j
  have E : r/2*n^2/2=(1:ℤ)*(M:ℝ)*T^2 := by push_cast; linarith
  have H : r*n^2/2=(2:ℤ)*(M:ℝ)*T^2 := by push_cast; linarith
  have A := rounded hn hm ht u a (.inl rfl) E (z:=lattice z g.b) (by simpa using o)
  have B := rounded hn hm ht u a (.inr rfl) H (z:=lattice s g.b) (by simpa using p)
  have C := rounded hn hm ht u b (.inl rfl) E i
  have D := rounded hn hm ht u b (.inr rfl) H q
  simp only [widthAt,show (M:ℤ) ≠ 0 by omega,ite_false,one_mul] at A B
  rw [one_mul] at C
  have R := y_error g w T (half z (!g.b)) (half s (!g.b)) C D
  have L := transfer_error (g.X M T) w g.b (half z g.b) (half s g.b)
    (by simpa only [half,Grid.X,box,show (M:ℤ) ≠ 0 by omega,ite_false] using A)
    (by simpa only [half,Grid.X,box,show (M:ℤ) ≠ 0 by omega,ite_false] using B)
  have S := score_error w g.b s d
  have Z := score_error w g.b z c
  rw [abs_le] at R L S Z
  simp only [Grid.test,mem_ofPred_eq,abs_le]
  constructor <;> linarith
def tuned (n t M J : ℕ) :=
  ∀ i ≤ J, radius (2*J-i)*n^2/2 = 2*(M:ℝ)*(sizeAt t i)^2
lemma tuned_iff {n t M J : ℕ} (z : (n:ℝ)^2 = 4*M*t^2*(16:ℝ)^J) :
    tuned n t M J := by
  intro i hi
  rw [radius,sizeAt,z,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    one_div,inv_pow,show (16:ℝ)^J = 4^(2*J) by rw [pow_mul]; norm_num]
  rw [mul_pow,←pow_mul,mul_comm i, pow_mul (2:ℝ)]
  rw [show (2:ℝ)^2 = 4 by norm_num]
  rw [show (4:ℝ)^(2*J) = 4^(2*J-i)*4^i by rw [←pow_add,Nat.sub_add_cancel (by omega)]]
  field_simp; ring
#print axioms on_tile
end Corner.Bands


end
end
-- Source module Nets
section

open MeasureTheory Set
noncomputable section
namespace Corner.Bands
open Duration
def span (K M : ℕ) := 2*(K+8)*M
def net (A : ℕ) := Finset.Icc (-(A:ℤ)) (A:ℤ)
lemma net_card (A : ℕ) : (net A).card = 2*A+1 := by rw [net,Int.card_Icc]; omega
lemma net_choice (A : ℕ) {x : ℝ} (h : |x| ≤ A) :
    ∃ z ∈ net A, |x-z| ≤ 1 := by
  refine ⟨⌊x⌋,Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩
  · apply Int.le_floor.mpr; rw [Int.cast_neg,Int.cast_natCast]; exact (abs_le.mp h).1
  · exact Int.floor_le_floor (abs_le.mp h).2 |>.trans (by simp)
  · exact abs_le.mpr ⟨by linarith [Int.floor_le x],by linarith [Int.lt_floor_add_one x]⟩
lemma base_net {n M t J K : ℕ} (r : (n:ℝ)^2=4*M*t^2*(16:ℝ)^J)
    {x : ℝ} (h : |x| ≤ K+8) :
    ∃ z ∈ net (span K M * 16^J), |x*n^2/2-↑(z*(t:ℤ)^2)| ≤ (t:ℝ)^2 := by
  let y := x*2*M*(16:ℝ)^J
  have a : |y| ≤ (↑(span K M * 16^J):ℝ) := by
    unfold y span
    push_cast
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Nat.abs_cast,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 16^J)]
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (M:ℝ)*16^J by positivity)]
  obtain ⟨z,u,v⟩ := net_choice _ a
  refine ⟨z,u,?_⟩
  rw [r,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    show x*(4*(M:ℝ)*t^2*16^J)/2-z*(t:ℝ)^2=(y-z)*t^2 by unfold y; ring,
    abs_mul,abs_of_nonneg (sq_nonneg (t:ℝ))]
  exact mul_le_of_le_one_left (sq_nonneg _) v
def reduceSlope (k : ℤ) := if 64 ≤ |k| then k else 0
lemma slope_sep (k : ℤ) : reduceSlope k=0 ∨ 64 ≤ |reduceSlope k| := by
  unfold reduceSlope; split <;> simp_all
lemma choose_slope (M : ℕ) {v : ℝ} (h : |v| ≤ 1) :
    ∃ z ∈ net M, |v*M-reduceSlope z| ≤ (slack (reduceSlope z):ℝ) := by
  obtain ⟨z,u,t⟩ := net_choice M (x:=v*M)
    (by rw [abs_mul,Nat.abs_cast]; exact mul_le_of_le_one_left (by positivity) h)
  refine ⟨z,u,?_⟩
  by_cases k : 64 ≤ |z|
  · simpa [reduceSlope,k,slack,show z≠0 by intro f; simp [f] at k] using t
  · have lt : |(z:ℝ)| ≤ 63 := by
      exact_mod_cast (show |z| ≤ 63 by omega)
    rw [show reduceSlope z=0 by simp [reduceSlope,k]]
    norm_num only [slack,ite_true,Int.cast_zero,sub_zero,Int.cast_ofNat]
    rw [abs_le] at lt t ⊢; constructor <;> linarith
#print axioms choose_slope
end Corner.Bands


end
end
-- Source module CountGrid
section

open Set MeasureTheory Finset
noncomputable section
namespace Corner.Bands
open Duration
abbrev Code := (Bool × ℤ) × (ℤ × ℤ)
def pool (K M J : ℕ) : Finset Code :=
  ((Finset.univ : Finset Bool) ×ˢ net M) ×ˢ (net (span K M * 16^J) ×ˢ net (span K M * 16^J))
def decode (t : ℕ) (c : Code) : Grid :=
  ⟨c.1.1,c.2.1*(t:ℤ)^2,c.2.2*(t:ℤ)^2,reduceSlope c.1.2,slope_sep _⟩
theorem align_cover {n K M J t : ℕ} (hn : 0<n) (hm : 0<M) (ht : 1 ≤ t)
    (r : (n:ℝ)^2=4*M*t^2*(16:ℝ)^J) :
    align n K J (eps M) ⊆ ⋃ c ∈ pool K M J, (decode t c).repeatTest M t J := by
  rintro w ⟨b,h,x,y,v,l,X,Y,p⟩
  obtain ⟨a,u,z⟩ := base_net (K:=K) r X
  obtain ⟨d,i,k⟩ := base_net (K:=K) r Y
  obtain ⟨f,e,m⟩ := choose_slope M l
  let c : Code := ((b,f),(a,d))
  have q : c ∈ pool K M J := mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,e⟩,mem_product.mpr ⟨u,i⟩⟩
  refine mem_iUnion₂.mpr ⟨c,q,?_⟩
  intro j hj
  have g := p (2*J-j) (Finset.mem_Icc.mpr (by omega))
  have t' : t ≤ sizeAt t j := by
    unfold sizeAt
    exact Nat.le_mul_of_pos_left t (by positivity)
  have a₁ : near n t M (decode t c).x M x 1 := by
    refine ⟨z,?_⟩
    simp [slack,show M≠0 by omega]
  exact on_tile hn hm ht t' (decode t c) a₁ (v:=v) (y:=y) ⟨k,m⟩ (tuned_iff r j hj) g.1 g.2
def countConst (K M : ℕ) := 2*(2*M+1)*(2*span K M + 1)^2
lemma cardinal (K M J : ℕ) : (pool K M J).card ≤ countConst K M * 256^J := by
  simp only [pool,card_product,net_card,card_univ,Fintype.card_bool,countConst]
  rw [show 256^J = (16^J)^2 by rw [←pow_mul,mul_comm J,pow_mul]; norm_num]
  have u : 2*(span K M*16^J)+1 ≤ (2*span K M + 1)*16^J := by
    linarith [Nat.one_le_pow J 16 (by decide)]
  calc
    _ ≤ 2*(2*M+1)*(((2*span K M+1)*16^J)*((2*span K M+1)*16^J)) := by gcongr
    _ = _ := by ring
theorem align_prob {n K M J t : ℕ} (hn : 0<n) (ht : 1 ≤ t)
    {B : ℝ} {p q : Bias} (v : config p q B M)
    (r : (n:ℝ)^2=4*M*t^2*(16:ℝ)^J) :
    (law p q).real (align n K J (eps M)) ≤ countConst K M * (1/16:ℝ)^J := by
  have hm : 0<M := by have := v.2.1; omega
  apply le_trans (measureReal_mono (align_cover hn hm ht r) (measure_ne_top _ _))
  apply le_trans (measureReal_biUnion_finset_le _ _)
  apply le_trans (sum_le_sum fun c _ => (decode t c).joint_bound v ht J)
  rw [sum_const,nsmul_eq_mul]
  have c : ((pool K M J).card:ℝ) ≤ (countConst K M:ℝ)*256^J := by exact_mod_cast cardinal K M J
  refine le_trans (mul_le_mul_of_nonneg_right c (by positivity)) ?_
  rw [pow_succ,←mul_assoc,mul_assoc (countConst K M:ℝ),←mul_pow]
  norm_num
  exact mul_le_of_le_one_right (by positivity) (by norm_num)
#print axioms align_prob
end Corner.Bands


end
end
-- Source module FineScale
section

open Set Filter MeasureTheory
noncomputable section
namespace Corner.Bands
open Duration
lemma larger {p q : Bias} {B : ℝ} {M L : ℕ} (v : config p q B M) (u : M ≤ L) :
    config p q B L := by
  refine ⟨v.1,v.2.1.trans u,v.2.2.1,?_⟩
  intro b T ht
  have z : 0 < B := by linarith [v.1]
  have d : 0 < squared B T := by unfold squared; positivity
  have e := rate_bounds p q b
  apply le_trans _ (v.2.2.2 b T ht)
  apply div_le_div_of_nonneg_left (by norm_num) (lt_of_lt_of_le zero_lt_one (smooth_one e.1 d _))
  unfold smooth
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (div_pos e.1 (by norm_num)).le
  apply Real.log_le_log (by positivity)
  gcongr
lemma tuning {M L : ℕ} (h : 1 ≤ M) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ ∀ J ≤ L,
      ∃ t : ℕ, 1 ≤ t ∧ (n:ℝ)^2=4*↑(M^2:ℕ)*t^2*(16:ℝ)^J := by
  let n := (N+1)*(2*M*4^L)
  have a : 0 < 2*M*4^L := by positivity
  have g : N+1 ≤ n := Nat.le_mul_of_pos_right (N+1) a
  refine ⟨n,by omega,by omega,fun J t => ⟨(N+1)*4^(L-J),by exact Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩⟩
  unfold n
  push_cast
  rw [show (4:ℝ)^L = 4^(L-J)*4^J by rw [←pow_add,Nat.sub_add_cancel t],
    show (16:ℝ)^J = (4^J)^2 by rw [←pow_mul,mul_comm J,pow_mul]; norm_num]
  ring
lemma tail_sum (a : ℝ) (ha : 0 ≤ a) (J L : ℕ) :
    (∑ i ∈ Finset.Icc J L, a*(1/16:ℝ)^i) ≤ 2*a*(1/16:ℝ)^J := by
  let r := (1/16:ℝ)
  have t := (hasSum_geometric_of_lt_one (r:=r) (by norm_num [r]) (by norm_num [r])).mul_left (a*r^J)
  by_cases k : J ≤ L
  · have v : (∑ i ∈ Finset.Icc J L, a*(1/16:ℝ)^i) =
        ∑ i ∈ Finset.range (L-J+1), a*r^J*r^i := by
      refine Finset.sum_bij' (fun i _ => i-J) (fun i _ => J+i) ?_ ?_ ?_ ?_ ?_
      · simp only [Finset.mem_Icc,Finset.mem_range]; intros; omega
      · simp only [Finset.mem_Icc,Finset.mem_range]; intros; omega
      · simp only [Finset.mem_Icc]; intros; omega
      · intros; omega
      · intro i hi
        rw [mul_assoc,←pow_add,Nat.add_sub_of_le (Finset.mem_Icc.mp hi).1]
    rw [v]
    apply le_trans (t.summable.sum_le_tsum _ (fun _ _ => by unfold r; positivity))
    rw [t.tsum_eq]
    unfold r
    nlinarith [mul_nonneg ha (show 0 ≤ (1/16:ℝ)^J by positivity)]
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge k),Finset.sum_empty]; positivity
#print axioms tuning
end Corner.Bands


end
end
-- Source module Nonvanishing
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner
open Bands Duration
theorem rare_trace (p q : Bias) (K : ℕ) {ε : ℝ} (h : 0 < ε) :
    ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧ (law p q).real (hasTrace n K) < ε := by
  obtain ⟨B,M,v⟩ := config_exists p q
  have m : 1 ≤ M := by have := v.2.1; omega
  have t := larger v (show M ≤ M^2 by nlinarith)
  have b : 0 < eps (M^2) := by unfold eps; positivity
  have d : eps (M^2) ≤ 1 := by
    have g : (1:ℝ) ≤ (M^2:ℕ) := by exact_mod_cast (show 1 ≤ M^2 by nlinarith)
    unfold eps; rw [div_le_iff₀ (by linarith)]; linarith
  let a := (countConst K (M^2):ℝ)
  have l : Tendsto (fun j : ℕ => 2*a*(1/16:ℝ)^j) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/16:ℝ))
      (by norm_num) (by norm_num)).const_mul (2*a)
  obtain ⟨J,u⟩ := (l.eventually (gt_mem_nhds h)).exists
  obtain ⟨L,g,w⟩ := trace_windows b d K J
  obtain ⟨A,z⟩ := eventually_atTop.mp w
  intro N
  obtain ⟨n,y,k,r⟩ := tuning (L:=L) m (max A N)
  refine ⟨n,by omega,k,?_⟩
  apply lt_of_le_of_lt _ u
  apply le_trans (measureReal_mono (z n (by omega)) (measure_ne_top (law p q) _))
  apply le_trans (measureReal_biUnion_finset_le _ _)
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) (tail_sum a (by unfold a; positivity) J L)
  obtain ⟨s,l,e⟩ := r j (Finset.mem_Icc.mp hj).2
  exact align_prob k l t e
theorem nonvanishing (p q : Bias) : ¬surfaceOrder (pop p q) := by
  intro g
  obtain ⟨K,v⟩ := macroscopic p q g
  obtain ⟨N,u⟩ := eventually_atTop.mp v
  have e := div_pos (mul_pos (retain_pos p) (retain_pos q)) (by norm_num : (0:ℝ)<2)
  obtain ⟨n,h,a,b⟩ := rare_trace p q K e N
  exact b.not_ge ((u n h).trans (measureReal_mono (short_trace a)))
theorem sharp_height (p q : Bias) :
    Scale (pop p q) (-(1+alpha)) (fun _ => True) :=
  height_exponent (Mesh.origin_recurrence p q) (nonvanishing p q)
#print axioms rare_trace
#print axioms nonvanishing
#print axioms sharp_height
end Corner


end
end
-- Source module ExitBox
section

open Set MeasureTheory
noncomputable section
namespace Corner.Bands
def core (k : ℕ) := {i : Line | i.2.natAbs ≤ k}
lemma local_exit (k : ℕ) : depends (long origin k) (core k) := by
  have h (w v : Pattern) (e : EqOn w v (core k)) (m : w ∉ long origin k) :
      v ∉ long origin k := by
    have l := loop_of_finite ((finite_iff w origin).mpr ⟨k,m⟩)
    have a := l.transfer (v:=v) (by
      intro z hz y
      have r : boxDist z origin ≤ k :=
        le_of_not_gt fun t => m ⟨z,origin,(l.mem z).mp hz,self _ _,t⟩
      simp only [boxDist,origin,sub_zero,max_le_iff] at r
      have i := e (show (true,z.1) ∈ core k from r.1)
      have j := e (show (false,z.2) ∈ core k from r.2)
      simp only [edge,vertical,horizontal,i,j])
    rintro ⟨x,y,hx,hy,d⟩
    exact m ⟨x,y,(l.mem x).mp ((a.mem x).mpr hx),(l.mem y).mp ((a.mem y).mpr hy),d⟩
  intro w v e
  exact not_iff_not.mp ⟨h w v e,h v w e.symm⟩
lemma narrow_dep (b : Bool) (x : ℤ) (t : ℕ) (D : ℝ) :
    depends (narrow b x t 0 D) (strip b x (x+2*t)) := by
  intro w v e
  have h := shift_diff e (j:=x+2*t) (by omega) le_rfl
  simp only [narrow,mem_ofPred_eq,←Int.cast_sub,h]
lemma small_cost {p q : Bias} {B : ℝ} {M : ℕ} (v : config p q B M) :
    Real.exp (-B) ≤ 1/4096 := by
  have a := ceiling_pos
  have b : 1 ≤ (1+ceilingCost)^2 := by nlinarith
  apply le_trans _ v.2.2.1
  exact le_trans (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith : 1 ≤ 2+4*ceilingCost))
    (le_mul_of_one_le_right (charge_pos _).le b)
#print axioms local_exit
end Corner.Bands


end
end
-- Source module Strips
section

open Set MeasureTheory
noncomputable section
namespace Corner.Bands
def bundle (b : Bool) (x : ℤ) (t : ℕ) (D : ℝ) : ℕ → Set Pattern
  | 0 => univ
  | j+1 => narrow b x t 0 D ∩ bundle b (x+2*t) t D j
lemma bundle_data (b : Bool) (x : ℤ) (t : ℕ) (D : ℝ) (j : ℕ) :
    MeasurableSet (bundle b x t D j) ∧
    depends (bundle b x t D j) (strip b x (x+2*t*j)) := by
  induction j generalizing x with
  | zero => exact ⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl⟩
  | succ j ih =>
    rw [bundle]
    refine ⟨(narrow_meas ..).inter (ih _).1,?_⟩
    intro w v e
    rw [Nat.cast_succ,mul_add,mul_one] at e
    apply and_congr
    · apply narrow_dep b x t D w v
      rintro i ⟨f,l,h⟩
      exact e ⟨f,l,by have : 0 ≤ (2:ℤ)*t*j := by positivity
                      omega⟩
    · apply (ih _).2 w v
      rintro i ⟨f,l,h⟩
      exact e ⟨f,by omega,by omega⟩
theorem bundle_prob {p q : Bias} {B : ℝ} {M T : ℕ} (v : config p q B M)
    (h : 1 ≤ T) (b : Bool) {x : ℤ} (e : x%2=0) (j : ℕ) :
    (law p q).real (bundle b x (M*T^2) (squared B T) j) ≤ (1/4096:ℝ)^j := by
  induction j generalizing x with
  | zero => simp [bundle]
  | succ j ih =>
    have d : 128 ≤ squared B T := by
      have a : (1:ℝ) ≤ T := by exact_mod_cast h
      have c : 1024 ≤ 1024*B*T := by nlinarith [v.1]
      unfold squared; nlinarith
    rw [bundle,pow_succ' _ j]
    rw [disjoint_factor p q (narrow_meas ..) (bundle_data ..).1 (narrow_dep _ _ _ _)
      (bundle_data ..).2 (Set.disjoint_left.mpr (by rintro i ⟨_,_,l⟩ ⟨_,r,_⟩; omega))]
    exact mul_le_mul ((interval_bound p q b e _ _ d).trans
      ((v.2.2.2 b T h).trans (small_cost v))) (ih (by omega)) measureReal_nonneg (by norm_num)
#print axioms bundle_prob
end Corner.Bands


end
end
-- Source module ConfinedLoop
section

open Set MeasureTheory
noncomputable section
namespace Corner.Bands
def shallow (T : ℕ) := ⋃ i ∈ Finset.range (T+1), atHeight origin i
lemma trapped_bundle {w : Pattern} {d a c h : ℤ} {b : Bool} {T : ℕ} {B : ℝ}
    (s : d = 1 ∨ d = -1) (p : Exc (walk w d b) a c h)
    (u : h ≤ T) (k : 1 ≤ B) (x : ℤ) (t j : ℕ) (l : a < x) (r : x+2*t*j < c) :
    w ∈ bundle b x t (squared B T) j := by
  induction j generalizing x with
  | zero => exact mem_univ _
  | succ j ih =>
    rw [Nat.cast_succ,mul_add,mul_one] at r
    have v : 0 ≤ (2:ℤ)*t*j := by positivity
    rw [bundle]
    refine ⟨?_,ih _ (by omega) (by omega)⟩
    have m := p.2.2.1 x l (by omega)
    have n := p.2.2.1 (x+2*t) (by omega) (by omega)
    have e : |altitude w b (x+2*t) - altitude w b x| ≤ (T:ℤ) := by
      rw [abs_le]
      rcases s with rfl|rfl <;> unfold walk at m n <;> omega
    have y : |(altitude w b (x+2*t):ℝ) - altitude w b x| ≤ T := by exact_mod_cast e
    simp only [narrow,mem_ofPred_eq,zero_add,squared]
    apply sq_le_sq.mpr
    exact y.trans (le_abs.mpr (Or.inl (le_mul_of_one_le_left (by positivity) (by linarith))))
def base (k : ℕ) (z : Bool) : ℤ := if z then 2*k else -4*k
lemma trapped {k t j T : ℕ} {B : ℝ} (pk : 0 < k) (r : t*j ≤ k) (g : 1 ≤ B) :
    long origin (16*k) ∩ shallow T ⊆
      ⋃ z : Bool × Bool, long origin k ∩ bundle z.1 (base k z.2) t (squared B T) j := by
  rintro w ⟨a,m⟩
  obtain ⟨i,h,v⟩ := mem_iUnion₂.mp m
  obtain ⟨s,e,f,y⟩ := v
  have l := loop_eq.mpr e
  have q := (l.long_iff f _).mp a
  have u : w ∈ long origin k := (l.long_iff f k).mpr (by omega)
  have p := l.pair f
  have hi := Finset.mem_range.mp h
  unfold diam at q
  obtain ⟨b,d⟩ : ∃ b, 16*(k:ℤ)+1 < f.hi b - f.lo b := by
    by_cases i : 16*(k:ℤ)+1 < f.hi true - f.lo true
    · exact ⟨true,i⟩
    · exact ⟨false,by omega⟩
  have e0 := f.inside origin ((l.mem _).mpr (self _ _)) b
  have z : (view b origin).1 = 0 := by cases b <;> rfl
  have r' : (t:ℤ)*j ≤ k := by exact_mod_cast r
  by_cases hr : 4*(k:ℤ) < f.hi b
  · refine mem_iUnion.mpr ⟨(b,true),u,trapped_bundle p.1 (p.2.2.2 b) (by omega) g _ t j ?_ ?_⟩
    all_goals simp only [base,ite_true,mul_assoc]; omega
  · refine mem_iUnion.mpr ⟨(b,false),u,trapped_bundle p.1 (p.2.2.2 b) (by omega) g _ t j ?_ ?_⟩
    all_goals simp only [base,Bool.false_eq_true,ite_false,mul_assoc]; omega
#print axioms trapped
end Corner.Bands


end
end
-- Source module ThinLoop
section

open Set MeasureTheory Filter Finset
noncomputable section
namespace Corner.Bands
theorem thin_loop {p q : Bias} {B : ℝ} {M k T j : ℕ} (v : config p q B M)
    (pk : 0 < k) (h : 1 ≤ T) (r : M*T^2*j ≤ k) :
    (law p q).real (long origin (16*k) ∩ shallow T) ≤
      4 * tailProb p q k * (1/4096:ℝ)^j := by
  apply le_trans (measureReal_mono (trapped pk r v.1) (measure_ne_top (law p q) _))
  apply le_trans (measureReal_iUnion_fintype_le _)
  apply le_trans (b:=∑ _z : Bool × Bool, tailProb p q k * (1/4096:ℝ)^j)
  · apply sum_le_sum
    intro z _
    rw [disjoint_factor p q (long_meas ..) (bundle_data ..).1 (local_exit _) (bundle_data ..).2 ?_]
    · exact mul_le_mul_of_nonneg_left (bundle_prob v h _ (by unfold base; split <;> omega) j)
        measureReal_nonneg
    · apply Set.disjoint_left.mpr
      rintro i m ⟨_,l,u⟩
      change i.2.natAbs ≤ k at m
      have d : (↑(M*T^2):ℤ)*j ≤ k := by exact_mod_cast r
      rw [mul_assoc] at u
      unfold base at l u
      by_cases hz : z.2 = true
      · rw [ite_eq_left hz] at l; omega
      · rw [ite_eq_right hz] at u; omega
  · simp [Fintype.card_prod,mul_assoc]
lemma mass_heights (p q : Bias) (s : Finset ℕ) :
    (law p q).real (⋃ i ∈ s, atHeight origin i) = (∑ i ∈ s, pop p q i)/4 := by
  have d : (↑s : Set ℕ).PairwiseDisjoint (atHeight origin) := by
    intro k _ j _ e
    exact Set.disjoint_left.mpr fun _ a b => e ((height_partition b).2.2 k a)
  rw [measureReal_biUnion_finset d (fun i _ => height_meas ..)]
  simp only [pop,←mul_sum]; ring
lemma high_upper (p q : Bias) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, (law p q).real (shallow T)ᶜ * (T:ℝ)^alpha ≤ C := by
  obtain ⟨C,h,e⟩ := Mesh.origin_bound p q
  refine ⟨C,h,?_⟩
  filter_upwards [e,eventually_ge_atTop 1] with T v t
  have m : MeasurableSet (shallow T) := MeasurableSet.biUnion (countable_coe_iff.mp
    (by infer_instance : Countable (range (T+1)))) (fun i _ => height_meas ..)
  rw [measureReal_compl m,probReal_univ,shallow,mass_heights]
  have a : 0 < T := by omega
  apply (le_div_iff₀ (by positivity : 0 < (T:ℝ)^alpha)).mp
  rw [sum_range_succ]
  linarith [v.2,pop_nonneg p q T,show 0 < C/(T:ℝ)^alpha by positivity]
#print axioms thin_loop
end Corner.Bands


end
end
-- Source module TailStep
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Bands
lemma tail_step {p q : Bias} {B : ℝ} {M n k T : ℕ} (v : config p q B M)
    (a : 16*k ≤ n) (pk : 0 < k) (h : 1 ≤ T) (r : M*T^2 ≤ k) :
    tailProb p q n ≤ tailProb p q k / 1024 + (law p q).real (shallow T)ᶜ := by
  have e : long origin n ⊆ long origin (16*k) ∩ shallow T ∪ (shallow T)ᶜ := by
    rintro w ⟨x,y,i,j,t⟩
    by_cases g : w ∈ shallow T
    · exact Or.inl ⟨⟨x,y,i,j,by omega⟩,g⟩
    · exact Or.inr g
  apply le_trans (measureReal_mono e (measure_ne_top (law p q) _))
  apply le_trans (measureReal_union_le _ _)
  apply add_le_add_left
  have d := thin_loop v pk h (j:=1) (by simpa)
  rw [pow_one] at d; linarith
lemma scale_pick {M k N : ℕ} (m : 0 < M) (a : 1 ≤ N) (r : M*N^2 ≤ k) :
    ∃ T ≥ N, M*T^2 ≤ k ∧ k ≤ 4*M*T^2 := by
  let T := (k/M).sqrt
  have y : N ≤ T := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le m).mpr (by nlinarith))
  have z : T*T*M ≤ k := (Nat.le_div_iff_mul_le m).mp (Nat.sqrt_le _)
  have u : k < (T+1)*(T+1)*M := (Nat.div_lt_iff_lt_mul m).mp (Nat.lt_succ_sqrt _)
  refine ⟨T,y,by nlinarith,le_trans u.le ?_⟩
  have g : (T+1)*(T+1) ≤ 4*T^2 := by nlinarith
  nlinarith [Nat.mul_le_mul_right M g]
lemma gamma_bound {n k A : ℕ} (a : 1 ≤ A) (e : n ≤ A*k) :
    (n:ℝ)^gamma ≤ A * (k:ℝ)^gamma := by
  have g : 0 ≤ gamma ∧ gamma ≤ 1 := by unfold gamma; constructor <;> linarith [alpha_bounds]
  have b : (n:ℝ) ≤ (A:ℝ)*k := by exact_mod_cast e
  refine (Real.rpow_le_rpow (by positivity) b g.1).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast a : (1:ℝ) ≤ A) g.2).trans_eq (Real.rpow_one _)) (by positivity)
lemma gamma_square (T : ℕ) : ((T^2:ℕ):ℝ)^gamma = (T:ℝ)^alpha := by
  rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity)]
  congr 1; unfold gamma; norm_num; ring
end Corner.Bands


end
end
-- Source module DiameterUpper
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner
open Bands
theorem diameter_upper (p q : Bias) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, tailProb p q n * (n:ℝ)^gamma ≤ C := by
  obtain ⟨B,M,v⟩ := config_exists p q
  obtain ⟨D,d,y⟩ := high_upper p q
  obtain ⟨N,u⟩ := eventually_atTop.mp y
  have m : 0 < M := by have := v.2.1; omega
  let A := 16*M*(N+1)^2
  have g : 0 < gamma := by unfold gamma; linarith [alpha_bounds]
  let C := (A:ℝ)^gamma + 256*M*D
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases a : n ≤ A
    · have b : (n:ℝ)^gamma ≤ (A:ℝ)^gamma :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast a) g.le
      exact (mul_le_of_le_one_left (by positivity) (show tailProb p q n ≤ 1 from
        measureReal_le_one)).trans (b.trans (le_add_of_nonneg_right (by positivity)))
    let k := n/16
    have r : M*(N+1)^2 ≤ k := (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
      (by unfold A at a; nlinarith)
    have pk : 0 < k := lt_of_lt_of_le (by positivity) r
    obtain ⟨T,h,t,z⟩ := scale_pick m (by omega : 1 ≤ N+1) r
    have yk : 16*k ≤ n ∧ n ≤ 32*k := by unfold k at *; omega
    have f := tail_step v yk.1 pk (by omega : 1 ≤ T) t
    have e := gamma_bound (by decide : 1 ≤ 32) yk.2
    have w := gamma_bound (by omega : 1 ≤ 128*M) (by nlinarith : n ≤ 128*M*T^2)
    rw [gamma_square,Nat.cast_mul] at w
    have x := mul_le_mul_of_nonneg_left e (show 0 ≤ tailProb p q k from measureReal_nonneg)
    have b := mul_le_mul_of_nonneg_left w (show 0 ≤ (law p q).real (shallow T)ᶜ from
      measureReal_nonneg)
    push_cast at b x
    have p1 : tailProb p q k * (n:ℝ)^gamma ≤ 32*C := by linarith [ih k (by omega)]
    have p2 : (law p q).real (shallow T)ᶜ * (n:ℝ)^gamma ≤ 128*M*D := by
      linarith [mul_le_mul_of_nonneg_left (u T (by omega)) (Nat.cast_nonneg (α:=ℝ) M)]
    have e1 : 256*M*D ≤ C := le_add_of_nonneg_left (by positivity)
    linarith [mul_le_mul_of_nonneg_right f (show 0 ≤ (n:ℝ)^gamma by positivity)]
#print axioms diameter_upper
end Corner


end
end
-- Source module ShellWalk
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Bands
def overflow (n : ℕ) (H : ℝ) := {w : Pattern | ∃ i : ℤ, i.natAbs ≤ n ∧
    (∀ k : ℕ, k < i.natAbs → w ∈ long origin k) ∧ H ≤ |drift w true i|}
def jump (l : ℤ) (t : ℕ) (s H : ℝ) :=
    hit true (2*l) t s (s*H/4) ∪ hit true (2*l) t (-s) (s*H/4)
lemma jump_of {l i : ℤ} {w : Pattern} {H s : ℝ} {t : ℕ}
    (a : l ≤ i) (b : i ≤ l+t) (p : 0 < s)
    (e : H/4 ≤ |drift w true i - drift w true l|) : w ∈ jump l t s H := by
  rcases le_abs.mp e with v|v
  · left; refine ⟨(i-l).toNat,by omega,?_⟩
    rw [show 2*l+2*↑(i-l).toNat=2*i by omega]
    unfold drift at v; nlinarith
  · right; refine ⟨(i-l).toNat,by omega,?_⟩
    rw [show 2*l+2*↑(i-l).toNat=2*i by omega]
    unfold drift at v; nlinarith
lemma escape {k n : ℕ} {s : ℝ} (h : k ≤ n) (g : 0 < s) (H : ℝ) :
    overflow n H ⊆ overflow k (H/2) ∪
      (long origin k ∩ jump k (n-k) s H) ∪
      (long origin k ∩ jump (-(n:ℤ)) (n-k) s H) := by
  rintro w ⟨i,u,l,e⟩
  by_cases j : i.natAbs ≤ k
  · exact Or.inl (Or.inl ⟨i,j,l,by linarith [abs_nonneg (drift w true i)]⟩)
  have m := l k (by omega)
  by_cases t : w ∈ overflow k (H/2)
  · exact Or.inl (Or.inl t)
  have a (x : ℤ) (f : x.natAbs ≤ k) : |drift w true x| < H/2 :=
    lt_of_not_ge fun y => t ⟨x,f,fun r z => l r (by omega),y⟩
  by_cases r : 0 ≤ i
  · refine Or.inl (Or.inr ⟨m,jump_of (by omega) (by omega : i ≤ (k:ℤ)+↑(n-k)) g ?_⟩)
    linarith [abs_sub_abs_le_abs_sub (drift w true i) (drift w true k),
      a k (by omega),abs_nonneg (drift w true k)]
  · refine Or.inr ⟨m,?_⟩
    by_cases z : H/4 ≤ |drift w true i - drift w true (-(n:ℤ))|
    · exact jump_of (by omega) (by omega) g z
    apply jump_of (i:=-(k:ℤ)) (by omega) (by omega) g
    linarith [a (-(k:ℤ)) (by omega),
      abs_sub_abs_le_abs_sub (drift w true i) (drift w true (-(n:ℤ))),
      abs_abs_sub_abs_le (drift w true (-(k:ℤ))) (drift w true (-(n:ℤ))) |>.trans' (neg_le_abs _)]
#print axioms escape
end Corner.Bands


end
end
-- Source module ShellCost
section

open Set MeasureTheory
noncomputable section
namespace Corner.Bands
lemma jump_cost (p q : Bias) (l : ℤ) {k t : ℕ} {s H : ℝ}
    (u : (k:ℤ) ≤ l ∨ l+t ≤ -(k:ℤ)) (a : 0 < k) (h : |2*s| ≤ 1) (g : s^2*t ≤ 1) :
    (law p q).real (long origin k ∩ jump l t s H) ≤
      tailProb p q k * (2 * Real.exp (8-s*H/4)) := by
  have m : MeasurableSet (jump l t s H) := (hit_meas ..).union (hit_meas ..)
  have d : depends (jump l t s H) (strip true (2*l) (2*l+2*t)) :=
    fun w v e => or_congr (hit_dep _ _ _ _ _ w v e) (hit_dep _ _ _ _ _ w v e)
  have c : Disjoint (core k) (strip true (2*l) (2*l+2*t)) := by
    apply Set.disjoint_left.mpr
    rintro i m ⟨_,r,y⟩
    change i.2.natAbs ≤ k at m; omega
  rw [disjoint_factor p q (long_meas ..) m (local_exit _) d c]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  rw [two_mul]
  apply (measureReal_union_le _ _).trans
  exact add_le_add ((hit_bound p q true (by omega) _ h _).trans
    (Real.exp_le_exp.mpr (by linarith)))
    ((hit_bound p q true (by omega) _ (s:= -s) (by rw [mul_neg,abs_neg]; exact h) _).trans
    (Real.exp_le_exp.mpr (by linarith)))
lemma overflow_step (p q : Bias) {k n : ℕ} {R H : ℝ}
    (pk : 0 < k) (u : k ≤ n) (r : 1 ≤ R) (b : (n:ℝ) = R^2) (h : 0 < H) :
    (law p q).real (overflow n H)*H ≤
      2*((law p q).real (overflow k (H/2))*(H/2)) +
      32*Real.exp 8*tailProb p q k*R := by
  let s := 1/(2*R)
  have rp : 0 < R := by linarith
  have sp : 0 < s := by unfold s; positivity
  have x : |2*s| ≤ 1 := by rw [abs_of_pos (by positivity)]; unfold s; field_simp; linarith
  have y : s^2*↑(n-k) ≤ 1 := by
    rw [Nat.cast_sub u,b]; unfold s; field_simp; nlinarith
  have m := jump_cost p q k (H:=H) (Or.inl le_rfl) pk x y
  have t := jump_cost p q (-(n:ℤ)) (H:=H) (Or.inr (by omega)) pk x y
  have w := (measureReal_mono (escape u sp H) (measure_ne_top (law p q) _)).trans
    ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add le_rfl m)) t))
  have z : Real.exp (8-s*H/4)*H ≤ 8*Real.exp 8*R := by
    rw [Real.exp_sub,div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
    have j := Real.add_one_le_exp (s*H/4)
    have f : H ≤ 8*R*Real.exp (s*H/4) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (by linarith : s*H/4 ≤ Real.exp (s*H/4))
        (by positivity : 0 ≤ 8*R))
      unfold s; field_simp; linarith
    linarith [mul_le_mul_of_nonneg_left f (Real.exp_pos 8).le]
  linarith [mul_le_mul_of_nonneg_right w h.le,
    mul_le_mul_of_nonneg_left z (show 0 ≤ tailProb p q k from measureReal_nonneg)]
#print axioms overflow_step
end Corner.Bands


end
end
-- Source module OverflowBound
section

open Set MeasureTheory
noncomputable section
namespace Corner.Bands
lemma overflow_one (p q : Bias) {H : ℝ} (u : 0 < H) :
    (law p q).real (overflow 1 H) * H ≤ 2 := by
  by_cases h : H ≤ 2
  · exact (mul_le_of_le_one_left u.le measureReal_le_one).trans h
  have z : overflow 1 H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro w ⟨i,k,_,d⟩
    have t (r : Ray) : |trail w r 2| ≤ 2 := by
      rw [abs_le,trail_step,trail_step,trail_zero]
      have := step_size w r 0
      have := step_size w r 1
      omega
    have b : |altitude w true (2*i)| ≤ 2 := by
      rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl|rfl|rfl
      · exact t (true,false)
      · simp
      · exact t (true,true)
    exact h (d.trans (by unfold drift; exact_mod_cast b))
  simp [z]
lemma scale_growth (k : ℕ) :
    ((↑(256*k:ℕ):ℝ)^gamma) ≤ 4*(k:ℝ)^gamma := by
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have u : gamma ≤ (4:ℝ)⁻¹ := by unfold gamma; linarith [alpha_bounds]
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 256) u).trans
  rw [show (256:ℝ) = 4^(4:ℕ) by norm_num,←Real.rpow_natCast_mul (by norm_num)]
  norm_num
theorem overflow_bound (p q : Bias) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R → ∀ H : ℝ, 0 < H →
      (law p q).real (overflow (R^2) H) * H * (R:ℝ)^alpha ≤ C*R := by
  obtain ⟨D,d,t⟩ := diameter_upper p q
  let A := 2+256*Real.exp 8*D
  have a : 0 < A := by unfold A; positivity
  have f (j : ℕ) (H : ℝ) (h : 0 < H) :
      (law p q).real (overflow ((16^j)^2) H)*H*(↑(16^j:ℕ):ℝ)^alpha ≤ A*↑(16^j:ℕ) := by
    induction j generalizing H with
    | zero =>
      simp only [pow_zero,one_pow,Nat.cast_one,Real.one_rpow,mul_one]
      exact (overflow_one p q h).trans (le_add_of_nonneg_right (by positivity))
    | succ j ih =>
      let R := 16^j
      have r : 0 < R := by unfold R; positivity
      have m : (16^(j+1):ℕ) = 16*R := pow_succ' _ _
      rw [m,←gamma_square,show (16*R)^2 = 256*R^2 by ring]
      have v := overflow_step p q (k:=R^2) (n:=256*R^2) (R:=16*↑R)
        (by positivity) (by omega) (by exact_mod_cast (by omega : 1 ≤ 16*R))
        (by push_cast; ring) h
      have g := mul_le_mul v (scale_growth (R^2)) (by positivity)
        (by apply le_trans (mul_nonneg measureReal_nonneg h.le) v)
      have e := ih (H/2) (by positivity)
      rw [←gamma_square] at e
      change _ ≤ A*(R:ℝ) at e
      change (law p q).real (overflow (R^2) (H/2)) * _ * (↑(R^2:ℕ):ℝ)^gamma ≤ _ at e
      apply g.trans
      rw [Nat.cast_mul 16 R,Nat.cast_ofNat]
      have l := mul_le_mul_of_nonneg_right (t (R^2)) (show 0 ≤ Real.exp 8*R by positivity)
      unfold A at *
      linarith
  refine ⟨16*A,by positivity,?_⟩
  intro R r H h
  obtain ⟨j,l,b⟩ := exists_nat_pow_near (show 1 ≤ R by omega) (by decide : 1 < (16:ℕ))
  have e : overflow (R^2) H ⊆ overflow ((16^(j+1))^2) H := by
    rintro w ⟨i,k,z⟩
    exact ⟨i,k.trans (Nat.pow_le_pow_left b.le _),z⟩
  apply le_trans _ ((f (j+1) H h).trans ?_)
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (measureReal_mono e) h.le)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast b.le) alpha_bounds.1.le)
      (by positivity) (mul_nonneg measureReal_nonneg h.le)
  · rw [pow_succ',Nat.cast_mul,Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left (show (↑(16^j:ℕ):ℝ) ≤ R by exact_mod_cast l) a.le]
#print axioms overflow_bound
end Corner.Bands


end
end
-- Source module TallLoop
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Bands
lemma tall_cover {n T : ℕ} {H : ℝ} (t : 2*H+2 ≤ T) :
    (⋃ i ∈ Finset.Ico T (2*T), atHeight origin i) ⊆ long origin n ∪ overflow n H := by
  intro w hw
  obtain ⟨i,hi,s,e,f,y⟩ := mem_iUnion₂.mp hw
  have it := (Finset.mem_Ico.mp hi).1
  have l := loop_eq.mpr e
  by_cases k : w ∈ long origin n
  · exact Or.inl k
  right
  let D := diam f.lo f.hi
  have dn : D ≤ n := le_of_not_gt fun u => k ((l.long_iff f n).mpr u)
  have a := f.inside origin ((l.mem _).mpr (self _ _)) true
  change f.lo true < 0 ∧ (0:ℤ) ≤ f.hi true at a
  have b : f.hi true - f.lo true - 1 ≤ D := by unfold D diam; omega
  have d : 1 ≤ D := by have := Nat.odd_iff.mp (l.odd f); unfold D; omega
  have p := l.pair f
  obtain ⟨j,hj,mj,r⟩ := (p.2.2.2 true).2.2.2
  have u : |altitude w true j - altitude w true (f.lo true)| = (i:ℤ) := by
    rw [y] at r
    unfold walk at r
    rcases p.1 with dr|dr <;> rw [dr] at r
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  have v : |(altitude w true j:ℝ) - altitude w true (f.lo true)| = i := by exact_mod_cast u
  have z : ∃ x : ℤ, f.lo true ≤ x ∧ x ≤ f.hi true ∧ H ≤ |drift w true (x/2)| := by
    by_cases g : H ≤ |drift w true (j/2)|
    · exact ⟨j,hj.le,mj.le,g⟩
    refine ⟨f.lo true,le_rfl,by omega,?_⟩
    have m := round_step w true j
    have o := round_step w true (f.lo true)
    by_contra! hh
    rw [abs_le] at m o
    rw [abs_lt] at hh
    have gg := abs_lt.mp (lt_of_not_ge g)
    have ti : (T:ℝ) ≤ i := by exact_mod_cast it
    rcases le_abs.mp v.ge with h|h <;> linarith
  obtain ⟨x,jx,kx,rx⟩ := z
  exact ⟨x/2,by omega,fun k r => (l.long_iff f k).mpr (show k < D by omega),rx⟩
#print axioms tall_cover
end Corner.Bands


end
end
-- Source module HeightBand
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Bands
def heightBand (T : ℕ) := ⋃ i ∈ Finset.Ico T (2*T), atHeight origin i
lemma height_lower (p q : Bias) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℕ in atTop, c ≤ (law p q).real (heightBand T) * (T:ℝ)^alpha := by
  obtain ⟨a,A,b,_,u⟩ := sharp_height p q
  obtain ⟨N,m⟩ := eventually_atTop.mp u
  refine ⟨a/(4*2^(1+alpha)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with T e h
  have t : 0 < (T:ℝ) := by exact_mod_cast h
  have l : ∑ _i ∈ Finset.Ico T (2*T), a*(2*(T:ℝ))^(-(1+alpha)) ≤
      ∑ i ∈ Finset.Ico T (2*T), pop p q i := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨x,y⟩ := Finset.mem_Ico.mp hi
    apply le_trans _ (m i (by omega) trivial).1
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast y.le)
      (by linarith [alpha_bounds])) b.le
  rw [Finset.sum_const,Nat.card_Ico,show 2*T-T=T by omega,nsmul_eq_mul] at l
  rw [heightBand,mass_heights]
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right l
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ (T:ℝ)^alpha))
  rw [Real.rpow_neg (by positivity),Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_add t,Real.rpow_one]
  apply le_of_eq; field_simp
lemma choose_height {c C : ℝ} (x : 0 < c) (_y : 0 < C) :
    ∃ L : ℕ, 4 ≤ L ∧ 8*C*(L:ℝ)^alpha ≤ c*L := by
  obtain ⟨j,h⟩ := exists_nat_gt (8*C/c)
  let k := j+2
  refine ⟨k^2,by exact Nat.pow_le_pow_left (by unfold k; omega : 2 ≤ k) 2,?_⟩
  rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity)]
  have e : (8*C:ℝ) ≤ c*k := by
    have a := (div_lt_iff₀ x).mp h
    unfold k; push_cast; nlinarith
  have g : (1:ℝ) ≤ k := by exact_mod_cast (by unfold k; omega : 1 ≤ k)
  have a := Real.rpow_le_rpow_of_exponent_le g
    (by norm_num; linarith [alpha_bounds] : (↑(2:ℕ):ℝ)*alpha ≤ 1)
  rw [Real.rpow_one] at a
  exact (mul_le_mul e a (by positivity) (by positivity)).trans_eq (by ring)
#print axioms height_lower
end Corner.Bands


end
end
-- Source module SquareLower
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Bands
theorem square_lower (p q : Bias) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ R : ℕ in atTop,
      b ≤ tailProb p q (R^2) * (R:ℝ)^alpha := by
  obtain ⟨c,x,l⟩ := height_lower p q
  obtain ⟨C,y,e⟩ := overflow_bound p q
  obtain ⟨L,a,m⟩ := choose_height x y
  have lp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨N,u⟩ := eventually_atTop.mp l
  refine ⟨c/(2*(L:ℝ)^alpha),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with R k r
  have rp : 0 < (R:ℝ) := by positivity
  let H := (L:ℝ)*R/4
  have t : 4 ≤ L*R := by nlinarith
  have h : 2*H+2 ≤ ↑(L*R) := by
    have j : (4:ℝ) ≤ ↑(L*R) := by exact_mod_cast t
    unfold H; push_cast at *; linarith
  have d := u (L*R) (by nlinarith)
  have f : (law p q).real (heightBand (L*R)) ≤
      tailProb p q (R^2) + (law p q).real (overflow (R^2) H) :=
    (measureReal_mono (tall_cover h) (measure_ne_top (law p q) _)).trans (measureReal_union_le _ _)
  rw [Nat.cast_mul,Real.mul_rpow lp.le rp.le] at d
  have j := d.trans (mul_le_mul_of_nonneg_right f (by positivity))
  have z := e R r H (by unfold H; positivity)
  have s : (law p q).real (overflow (R^2) H)*(R:ℝ)^alpha * L ≤ 4*C := by
    apply le_of_mul_le_mul_right _ rp
    unfold H at z; linarith
  have g : 2*(law p q).real (overflow (R^2) H)*(R:ℝ)^alpha*(L:ℝ)^alpha ≤ c := by
    apply le_of_mul_le_mul_right _ lp
    linarith [mul_le_mul_of_nonneg_right s (show 0 ≤ (L:ℝ)^alpha by positivity)]
  rw [div_le_iff₀ (by positivity)]
  linarith
#print axioms square_lower
end Corner.Bands


end
end
-- Source module DiameterLaw
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner
open Bands
theorem sharp_diameter (p q : Bias) : Scale (tailProb p q) (-gamma) (fun _ => True) := by
  obtain ⟨b,h,e⟩ := square_lower p q
  obtain ⟨N,d⟩ := eventually_atTop.mp e
  obtain ⟨C,c,y⟩ := diameter_upper p q
  refine ⟨b/4,C,by positivity,c,?_⟩
  filter_upwards [eventually_ge_atTop (N*N),eventually_ge_atTop 1] with n r u _
  have v : 0 < n := by omega
  have g : 0 < (n:ℝ)^gamma := by positivity
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,←div_eq_mul_inv,div_le_iff₀ g,le_div_iff₀ g]
  refine ⟨?_,y n⟩
  let R := n.sqrt+1
  have a : N ≤ R := by have := Nat.le_sqrt.mpr r; unfold R; omega
  have z : n ≤ R^2 := by unfold R; rw [sq]; exact (Nat.lt_succ_sqrt n).le
  have m : R^2 ≤ 4*n := by
    have l : 1 ≤ n.sqrt := Nat.le_sqrt.mpr u
    unfold R; nlinarith [Nat.sqrt_le n]
  have t : tailProb p q (R^2) ≤ tailProb p q n := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro w ⟨x,y,hx,hy,f⟩
    exact ⟨x,y,hx,hy,by omega⟩
  have w := gamma_bound (by decide : 1 ≤ 4) m
  rw [gamma_square,Nat.cast_ofNat] at w
  linarith [(d R a).trans (mul_le_mul t w (by positivity)
    (show 0 ≤ tailProb p q n from measureReal_nonneg))]
theorem diameter_law (p q : Bias) :
    law p q allFinite = 1 ∧ Scale (tailProb p q) (-(5-Real.sqrt 17)/4) (fun _ => True) := by
  rw [neg_div,←gamma_value]
  exact ⟨finite_loops p q,sharp_diameter p q⟩
#print axioms sharp_diameter
#print axioms diameter_law
end Corner


end
end
-- Source module PassageAtom
section

noncomputable section
namespace Corner.Duration
variable {p : ℝ} {H i : ℤ}
def atom (p : ℝ) (H : ℤ) : ℕ → ℤ → ℝ
  | 0,i => if i = H then 1 else 0
  | n+1,i => if 0 < i ∧ i < H then
      upProb p i * atom p H n (i+1) + (1-upProb p i)*atom p H n (i-1) else 0
lemma up_valid (hp : 0 < p ∧ p < 1) (i : ℤ) : 0 < upProb p i ∧ upProb p i < 1 := by
  unfold upProb; split <;> constructor <;> linarith
lemma atom_nn (hp : 0 < p ∧ p < 1) (H : ℤ) (n : ℕ) (i : ℤ) : 0 ≤ atom p H n i := by
  induction n generalizing i with
  | zero => rw [atom]; split <;> norm_num
  | succ n ih =>
    obtain ⟨x,y⟩ := up_valid hp i
    rw [atom]
    split
    · exact add_nonneg (mul_nonneg x.le (ih _)) (mul_nonneg (by linarith) (ih _))
    · exact le_rfl
lemma atom_inc (_hh : 0 < H) (p : ℝ) (n : ℕ) (i : ℤ) :
    success p H (n+1) i = success p H n i + atom p H (n+1) i := by
  induction n generalizing i with
  | zero =>
    simp only [success,atom]
    split_ifs <;> first | omega | ring
  | succ n ih =>
    rw [success,atom]
    conv_rhs => lhs; rw [success]
    split_ifs <;> first | omega | ring1 | (rw [ih,ih]; ring)
lemma atom_support (big : 3 ≤ H) (hp : 0 < p ∧ p < 1) (n : ℕ) (l : 0 < i) (r : i < H) :
    0 < atom p H n i ↔ H-i ≤ n ∧ (n:ℤ)%2=(H-i)%2 := by
  induction n generalizing i with
  | zero => simp [atom,ne_of_lt r]; omega
  | succ n ih =>
    obtain ⟨x,y⟩ := up_valid hp i
    rw [atom,ite_eq_left ⟨l,r⟩]
    have a : 0 < atom p H n (i+1) ↔ (H-(i+1) ≤ n ∧ (n:ℤ)%2=(H-(i+1))%2 ∧
        (i+1=H → n=0)) := by
      by_cases e : i+1=H
      · cases n <;> simp [atom,e]
      · rw [ih (by omega) (by omega)]; omega
    have d : 0 < atom p H n (i-1) → H-(i-1) ≤ n ∧ (n:ℤ)%2=(H-(i-1))%2 := by
      by_cases e : 0 < i-1
      · exact (ih e (by omega)).mp
      · cases n <;> simp [atom,show ¬1 < i by omega,show i-1 ≠ H by omega]
    constructor
    · intro t
      by_cases g : 0 < atom p H n (i+1)
      · have := a.mp g; omega
      · have b : 0 < atom p H n (i-1) := by
          by_contra! j
          nlinarith
        have := d b; omega
    · intro k
      by_cases e : i+1=H ∧ n ≠ 0
      · have z : 0 < i-1 := by omega
        have b := (ih z (by omega)).mpr (by omega)
        exact add_pos_of_nonneg_of_pos (mul_nonneg x.le (atom_nn hp ..))
          (mul_pos (by linarith) b)
      · exact add_pos_of_pos_of_nonneg (mul_pos x (a.mpr (by omega)))
          (mul_nonneg (by linarith) (atom_nn hp ..))
end Corner.Duration


end
end
-- Source module PassageOrder
section

noncomputable section
namespace Corner.Duration
variable {p : ℝ} {H : ℤ}
lemma atom_order (hp : 0 < p ∧ p < 1) (H : ℤ) (n : ℕ) {i j : ℤ}
    (u : i ≤ j) (e : i%2=j%2) :
    atom p H n i * atom p H (n+2) j ≤ atom p H (n+2) i * atom p H n j := by
  induction n generalizing i j with
  | zero =>
    have k := mul_nonneg (atom_nn hp H 2 i) (atom_nn hp H 0 j)
    by_cases g : i=H
    · have t : atom p H 2 j = 0 := by rw [atom,ite_eq_right (by omega)]
      rw [t,mul_zero]; exact k
    · rw [show atom p H 0 i = 0 by simp [atom,g],zero_mul]; exact k
  | succ n ih =>
    by_cases a : i=j
    · rw [a,mul_comm]
    by_cases b : 0 < i ∧ i < H
    case neg =>
      rw [atom,ite_eq_right b,zero_mul]
      exact mul_nonneg (atom_nn hp ..) (atom_nn hp ..)
    by_cases c : 0 < j ∧ j < H
    case neg =>
      rw [show atom p H (n+1+2) j = 0 by rw [atom,ite_eq_right c],mul_zero]
      exact mul_nonneg (atom_nn hp ..) (atom_nn hp ..)
    have w (x : ℤ) (m : 0 < x ∧ x < H) (t : ℕ) :
        atom p H (t+1) x =
        upProb p x * atom p H t (x+1) + (1-upProb p x)*atom p H t (x-1) := by
      rw [atom,ite_eq_left m]
    rw [show n+1+2=n+2+1 by omega,w i b n,w j c (n+2),w i b (n+2),w j c n]
    obtain ⟨l,r⟩ := up_valid hp i
    obtain ⟨s,t⟩ := up_valid hp j
    have x : 0 < 1-upProb p i := by linarith
    have y : 0 < 1-upProb p j := by linarith
    linear_combination
      (upProb p i*upProb p j)*ih (i:=i+1) (j:=j+1) (by omega) (by omega) +
      (upProb p i*(1-upProb p j))*ih (i:=i+1) (j:=j-1) (by omega) (by omega) +
      ((1-upProb p i)*upProb p j)*ih (i:=i-1) (j:=j+1) (by omega) (by omega) +
      ((1-upProb p i)*(1-upProb p j))*ih (i:=i-1) (j:=j-1) (by omega) (by omega)
#print axioms atom_order
end Corner.Duration


end
end
-- Source module BarrierSquare
section

noncomputable section
namespace Corner.Duration
def speed (p : ℝ) (H : ℤ) := 1-32/(resistance p H)^2
def shield (p : ℝ) (H i : ℤ) := (barrierMass p H i)^2
variable {p : ℝ} {H i : ℤ}
lemma shield_pos (hp : 0 < p ∧ p < 1) (l : 0 < i) (r : i < H) :
    0 < shield p H i := by
  exact pow_pos (mul_pos (resistance_pos hp l) (sub_pos.mpr (resistance_inc hp r))) _
lemma speed_pos (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) : 0 < speed p H := by
  have e : (8:ℝ) ≤ resistance p H :=
    le_trans (by norm_num [resistance] : (8:ℝ) ≤ resistance p 8)
      ((resistance_inc hp).monotone (by omega))
  rw [speed,sub_pos,div_lt_iff₀ (by nlinarith : 0 < resistance p H^2)]
  nlinarith
lemma parabola (S x d : ℝ) (h : d^2 ≤ 4) :
    (S-2*x)^2*d^2/2 - 4*d^2 ≤
      ((x+d)*(S-(x+d))-x*(S-x))^2 := by
  linear_combination d^2*h +
    (1/2)*sq_nonneg ((S-2*x)*d-2*d^2)
lemma shield_step (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) (i : ℤ) :
    speed p H * shield p H i ≤
      upProb p i * shield p H (i+1) + (1-upProb p i)*shield p H (i-1) := by
  let S := resistance p H
  let B := barrierMass p H i
  have e : (8:ℝ) ≤ S :=
    le_trans (by norm_num [resistance] : (8:ℝ) ≤ resistance p 8)
      ((resistance_inc hp).monotone (by omega))
  obtain ⟨x,y⟩ := up_valid hp i
  have z : 0 < 1-upProb p i := by linarith
  obtain ⟨l,r⟩ := resistance_diff p i
  have f : flux p = 2*upProb p i*(1-upProb p i) := by
    unfold flux upProb; split <;> ring
  have b : flux p ≤ 1 := by unfold flux; nlinarith [sq_nonneg (2*p-1)]
  have m := parabola S (resistance p i) (2*(1-upProb p i)) (by nlinarith)
  have n := parabola S (resistance p i) (-2*upProb p i) (by nlinarith)
  rw [show resistance p i + 2*(1-upProb p i) = resistance p (i+1) by linarith] at m
  rw [show resistance p i + -2*upProb p i = resistance p (i-1) by linarith] at n
  have u : B^2 + flux p * (S^2 - 8*B - 8) ≤
      upProb p i * shield p H (i+1) + (1-upProb p i)*shield p H (i-1) := by
    have t := barrier_shift p H i
    rw [f] at t ⊢
    unfold B S shield barrierMass at *
    linear_combination (upProb p i)*m + (1-upProb p i)*n -
      2*(resistance p i * (resistance p H - resistance p i))*t
  apply le_trans _ u
  change (1-32/S^2)*B^2 ≤ _
  have g := flux_pos hp
  have d : 0 < S^2 := by nlinarith
  have j : 16 ≤ S^2 := by nlinarith
  field_simp
  linear_combination 32*B^2*b + (flux p/2)*sq_nonneg (S^2-8*B) +
    (flux p*S^2/2)*j
#print axioms shield_step
end Corner.Duration


end
end
-- Source module PassageRatio
section

open Finset
noncomputable section
namespace Corner.Duration
variable {p : ℝ} {H i : ℤ} {n : ℕ}
lemma shield_push (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) {b : ℝ} (v : 0 ≤ b)
    (h : ∀ i : ℤ, 0 < i → i < H → (n:ℤ)%2=(H-i)%2 → b*shield p H i ≤ atom p H n i) :
    ∀ i : ℤ, 0 < i → i < H → (↑(n+1:ℕ):ℤ)%2=(H-i)%2 →
      b*speed p H*shield p H i ≤ atom p H (n+1) i := by
  intro i l r e
  have u (j : ℤ) (x : 0 ≤ j) (y : j ≤ H) (k : (n:ℤ)%2=(H-j)%2) :
      b*shield p H j ≤ atom p H n j := by
    rcases x.eq_or_lt with z|z
    · rw [←z]; simpa [shield,barrierMass] using atom_nn hp H n 0
    rcases y.eq_or_lt with w|w
    · rw [w]; simpa [shield,barrierMass] using atom_nn hp H n H
    exact h j z w k
  have m := u (i+1) (by omega) (by omega) (by omega)
  have t := u (i-1) (by omega) (by omega) (by omega)
  obtain ⟨f,g⟩ := up_valid hp i
  have d : 0 < 1-upProb p i := by linarith
  rw [atom,ite_eq_left ⟨l,r⟩]
  linear_combination b*shield_step hp a i + (upProb p i)*m + (1-upProb p i)*t
theorem atom_ratio (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) (n : ℕ) :
    speed p H^2 * atom p H n 1 ≤ atom p H (n+2) 1 := by
  by_cases v : 0 < atom p H n 1
  case neg =>
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt v)).trans (atom_nn hp ..)
  have k := (atom_support (by omega : 3 ≤ H) hp n (by decide : (0:ℤ)<1) (by omega)).mp v
  let S := (Ioo (0:ℤ) H).filter (fun i => (n:ℤ)%2=(H-i)%2)
  have e : (1:ℤ) ∈ S := mem_filter.mpr ⟨mem_Ioo.mpr ⟨by decide,by omega⟩,k.2⟩
  obtain ⟨i,u,t⟩ := exists_min_image S (fun j => atom p H n j / shield p H j) ⟨1,e⟩
  obtain ⟨r,w⟩ := mem_filter.mp u
  obtain ⟨l,j⟩ := mem_Ioo.mp r
  have z := (atom_support (by omega : 3 ≤ H) hp n l j).mpr ⟨by omega,w⟩
  have o := shield_pos hp l j
  let b := atom p H n i / shield p H i
  have f : 0 ≤ b := (div_pos z o).le
  have h := shield_push hp a (n:=n) f (fun x m r p' =>
    (le_div_iff₀ (shield_pos hp m r)).mp (t x (mem_filter.mpr ⟨mem_Ioo.mpr ⟨m,r⟩,p'⟩)))
  have d := shield_push hp a (mul_nonneg f (speed_pos hp a).le) h i l j (by omega)
  have g : b*shield p H i = atom p H n i := div_mul_cancel₀ _ o.ne'
  have y : speed p H^2*atom p H n i ≤ atom p H (n+2) i := by
    rw [←g]; convert d using 1; ring
  apply le_of_mul_le_mul_right _ z
  linarith [mul_le_mul_of_nonneg_left y v.le,atom_order hp H n (by omega : (1:ℤ) ≤ i) (by omega)]
#print axioms atom_ratio
end Corner.Duration


end
end
-- Source module AtomCompare
section

noncomputable section
namespace Corner.Duration
variable {p : ℝ} {H : ℤ}
lemma speed_exp (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) :
    Real.exp (-(256/(H:ℝ)^2)) ≤ speed p H^2 := by
  have e : (8:ℝ) ≤ resistance p H :=
    le_trans (by norm_num [resistance] : (8:ℝ) ≤ resistance p 8)
      ((resistance_inc hp).monotone (by omega))
  have y : (10:ℝ) ≤ H := by exact_mod_cast a
  have d : 0 < (H:ℝ)^2 := by nlinarith
  have g : 0 < resistance p H := by linarith
  have k : Real.exp (-(128/(H:ℝ)^2)) ≤ speed p H := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (speed_pos hp a).le)
    unfold speed
    field_simp
    nlinarith [show (H:ℝ)^2 ≤ 2*resistance p H^2 by
      have h : (H:ℝ) ≤ resistance p H+1 := by unfold resistance; split <;> linarith
      nlinarith]
  rw [show -(256/(H:ℝ)^2) = 2* -(128/(H:ℝ)^2) by ring,two_mul,Real.exp_add,←sq]
  exact pow_le_pow_left₀ (Real.exp_pos _).le k _
lemma atom_compare (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) (n j : ℕ) :
    Real.exp (-(256/(H:ℝ)^2))^j * atom p H n 1 ≤ atom p H (n+2*j) 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,show n+2*(j+1) = n+2*j+2 by omega]
    exact (mul_le_mul (speed_exp hp a) ih (mul_nonneg (by positivity) (atom_nn hp ..))
      (sq_nonneg _)).trans (atom_ratio hp a _)
lemma atom_window (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) {n m : ℕ} {K : ℝ}
    (l : n ≤ m) (w : (↑m:ℝ) - n ≤ K*(H:ℝ)^2) (e : n%2=m%2) :
    Real.exp (-(256*K)) * atom p H n 1 ≤ atom p H m 1 := by
  obtain ⟨j,rfl⟩ : ∃ j, m=n+2*j := ⟨(m-n)/2,by omega⟩
  apply le_trans _ (atom_compare hp a n j)
  apply mul_le_mul_of_nonneg_right _ (atom_nn hp ..)
  rw [←Real.exp_nat_mul,Real.exp_le_exp]
  have z : 0 < (H:ℝ) := by exact_mod_cast (by omega : 0 < H)
  push_cast at w
  field_simp
  linarith
#print axioms atom_window
end Corner.Duration


end
end
-- Source module AtomSums
section

noncomputable section
namespace Corner.Duration
variable {p : ℝ} {H : ℤ}
lemma atom_upper (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) (n : ℕ) :
    (H:ℝ)^2 * Real.exp (-512) * atom p H (n+1) 1 * resistance p H ≤ miss p H n 1 := by
  have f : 0 < H := by omega
  let T := H.toNat^2
  have eq : (T:ℝ) = (H:ℝ)^2 := by
    unfold T; rw [Nat.cast_pow,←Int.cast_natCast,Int.toNat_of_nonneg f.le]
  have g (k : ℕ) (h : k ≤ T) :
      (k:ℝ)*Real.exp (-512)*atom p H (n+1) 1 + success p H n 1 ≤ success p H (n+2*k) 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have t : (k:ℝ) ≤ T := by exact_mod_cast (show k ≤ T by omega)
      have w := atom_window hp a (n:=n+1) (m:=n+2*k+1) (K:=2) (by omega)
        (by push_cast; linarith) (by omega)
      norm_num at w
      rw [show n+2*(k+1)=n+2*k+1+1 by omega,atom_inc f,atom_inc f,Nat.cast_succ]
      linarith [ih (by omega),atom_nn hp H (n+2*k+1+1) 1]
  have u := g T le_rfl
  rw [eq] at u
  have z := (success_error hp f (by decide : (0:ℤ) ≤ 1) (by omega) (n+2*T)).1
  unfold miss at *
  linarith [mul_le_mul_of_nonneg_left u (resistance_pos hp f).le]
lemma atom_lower_sum (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) (n : ℕ) {K : ℝ}
    (r : (n:ℝ) ≤ K*(H:ℝ)^2) (e : (n:ℤ)%2=(H-1)%2) :
    Real.exp (-(256*K))*success p H n 1 ≤ (n:ℝ)*atom p H n 1 := by
  have g (k : ℕ) (h : k ≤ n) :
      Real.exp (-(256*K))*success p H k 1 ≤ (k:ℝ)*atom p H n 1 := by
    induction k with
    | zero => simp [success,show ¬ H ≤ 1 by omega]
    | succ k ih =>
      have d : Real.exp (-(256*K)) * atom p H (k+1) 1 ≤ atom p H n 1 := by
        by_cases u : 0 < atom p H (k+1) 1
        · have l := (atom_support (by omega : 3 ≤ H) hp _ (by decide : (0:ℤ)<1) (by omega)).mp u
          exact atom_window hp a h (by linarith [Nat.cast_nonneg (α:=ℝ) (k+1)]) (by omega)
        · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (le_of_not_gt u)).trans (atom_nn hp ..)
      rw [atom_inc (by omega : 0 < H),Nat.cast_succ]
      linarith [ih (by omega)]
  exact g _ le_rfl
#print axioms atom_upper
#print axioms atom_lower_sum
end Corner.Duration


end
end
-- Source module CrestAtom
section

open Set MeasureTheory
noncomputable section
namespace Corner.Duration
variable {w : Pattern} {b : Bool} {a d H : ℤ}
lemma crest_at (hh : 0 < H) (t : ℕ) :
    w ∈ crest b d H a t ↔ ∃ j, a+1 ≤ j ∧ j ≤ a+1+(t:ℤ) ∧ walk w d b a+H ≤ walk w d b j ∧
        ∀ k, a+1 ≤ k → k < j → walk w d b a < walk w d b k := by
  rw [←advance_iff hh,gain_step,add_sub_cancel_left]; rfl
lemma first_diff (hd : d=1 ∨ d= -1) (hh : 0 < H) (b : Bool) (a : ℤ) (t : ℕ) :
    first b d H a (t+2) = crest b d H a (t+1) \ crest b d H a t := by
  ext w
  constructor
  · intro k
    exact ⟨(before_iff hh k _).mpr (by omega),mt (before_iff hh k _).mp (by omega)⟩
  rintro ⟨m,u⟩
  obtain ⟨j,l,r,e,g⟩ := (crest_at hh _).mp m
  have v : j=a+↑(t+2) := by
    by_contra! z
    exact u ((crest_at hh _).mpr ⟨j,l,by omega,e,g⟩)
  have f (x : ℤ) (s : a<x) (y : x<j) : walk w d b x < walk w d b a+H := by
    by_contra! z
    exact u ((crest_at hh _).mpr ⟨x,by omega,by omega,z,fun k i o => g k i (by omega)⟩)
  have k := f (j-1) (by omega) (by omega)
  have h := walk_step hd w b j
  refine ⟨by rw [←v]; omega,?_⟩
  intro x i s
  exact ⟨g x (by omega) (by omega),f x i (by omega)⟩
lemma real_crest (p q : Bias) (hd : d=1 ∨ d= -1) (hh : 0 < H) (b : Bool) (a : ℤ) (t : ℕ) :
    (law p q).real (crest b d H a t) =
    effective p q b d a * success (effective p q b d a) H t 1 := by
  simpa [Pins.area,Pins.blank] using crest_mass p q hd hh t (s:=Pins.blank)
    (b:=b) (a:=a) (by simp [ahead,Pins.blank])
theorem first_mass (p q : Bias) (hd : d=1 ∨ d= -1) (hh : 0 < H) (b : Bool) (a : ℤ) (t : ℕ) :
    (law p q).real (first b d H a (t+2)) =
    effective p q b d a * atom (effective p q b d a) H (t+1) 1 := by
  have m : MeasurableSet (crest b d H a t) := by
    have e : crest b d H a t = {w : Pattern | ∃ j, a+1 ≤ j ∧ j ≤ a+1+(t:ℤ) ∧
        walk w d b a+H ≤ walk w d b j ∧
        ∀ k, a+1 ≤ k → k < j → walk w d b a < walk w d b k} :=
      Set.ext fun _ => crest_at hh _
    rw [e]
    simp only [ofPred_exists,ofPred_and,ofPred_forall,imp_iff_not_or,ofPred_or]
    exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((measurableSet_le ((walk_meas b d a).add measurable_const)
      (walk_meas b d j)).inter (MeasurableSet.iInter fun k => (MeasurableSet.iInter fun _ => MeasurableSet.const _).union
      ((MeasurableSet.iInter fun _ => MeasurableSet.const _).union (measurableSet_lt (walk_meas b d a) (walk_meas b d k))))))
  have e : crest b d H a t ⊆ crest b d H a (t+1) := fun _ h => advance_inc b d H _ _ t h
  rw [first_diff hd hh,measureReal_sdiff e m,real_crest p q hd hh,real_crest p q hd hh,
    atom_inc hh]
  ring
#print axioms first_mass
end Corner.Duration


end
end
-- Source module MissBlocks
section

noncomputable section
namespace Corner.Duration
variable {p : ℝ} {H i : ℤ} {t : ℕ}
lemma miss_step (p : ℝ) (l : 0 < i) (r : i < H) (n : ℕ) :
    miss p H (n+1) i = upProb p i*miss p H n (i+1) +
      (1-upProb p i)*miss p H n (i-1) := by
  unfold miss
  rw [success,ite_eq_right r.not_ge,ite_eq_right l.not_ge]
  linear_combination -harmonic p i
lemma miss_half (hp : 0 < p ∧ p < 1) (a : 0 < H) (l : 0 ≤ i) (r : i ≤ H)
    (g : resistance p H^2 ≤ t*flux p) :
    miss p H t i ≤ resistance p i / 2 := by
  obtain ⟨b,e⟩ := success_error hp a l r t
  have d : 0 < resistance p H := resistance_pos hp a
  apply le_of_mul_le_mul_left _ (pow_pos d 2)
  unfold barrierMass at e
  linarith [mul_le_mul_of_nonneg_right g b,mul_nonneg d.le (sq_nonneg (resistance p i))]
lemma miss_shift (hp : 0 < p ∧ p < 1) (a : 0 < H)
    (g : resistance p H^2 ≤ t*flux p) (n : ℕ) (l : 0 ≤ i) (r : i ≤ H) :
    miss p H (t+n) i ≤ miss p H n i / 2 := by
  induction n generalizing i with
  | zero =>
    by_cases u : H ≤ i
    · rw [show i=H by omega]
      cases t <;> simp [miss,success]
    rw [Nat.add_zero,show miss p H 0 i = resistance p i by simp [miss,success,u]]
    exact miss_half hp a l r g
  | succ n ih =>
    rw [←Nat.add_assoc]
    by_cases u : i=H
    · simp [u,miss,success]
    by_cases v : i=0
    · simp [v,miss,success,a.not_ge]
    have x : 0 < i := by omega
    have y : i < H := by omega
    rw [miss_step p x y,miss_step p x y]
    obtain ⟨b,d⟩ := up_valid hp i
    have z : 0 < 1-upProb p i := by linarith
    linear_combination (upProb p i)*ih (i:=i+1) (by omega) (by omega) +
      (1-upProb p i)*ih (i:=i-1) (by omega) (by omega)
lemma miss_decay (hp : 0 < p ∧ p < 1) (a : 0 < H) (g : resistance p H^2 ≤ t*flux p)
    {j n : ℕ} (e : t*j ≤ n) (l : 0 ≤ i) (r : i ≤ H) :
    miss p H n i ≤ (1/2:ℝ)^j*resistance p i := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero,one_mul,miss]
    exact sub_le_self _ (mul_nonneg (resistance_pos hp a).le (success_bound hp ..).1)
  | succ j ih =>
    rw [Nat.mul_succ] at e
    have x := miss_shift hp a g (n-t) l r
    rw [show t+(n-t)=n by omega] at x
    rw [pow_succ]
    linarith [ih (n:=n-t) (by omega)]
#print axioms miss_decay
end Corner.Duration


end
end
-- Source module PassageBounds
section

open MeasureTheory
noncomputable section
namespace Corner.Duration
variable {H d : ℤ}
lemma first_flux (p : ℝ) : p * resistance p 1 = flux p := by
  norm_num [resistance,flux]; ring
theorem first_upper (P Q : Bias) (hd : d=1 ∨ d= -1) (a : 10 ≤ H) (b : Bool) (x : ℤ)
    (n t j : ℕ) (e : t*j ≤ n)
    (g : resistance (effective P Q b d x) H^2 ≤ t*flux (effective P Q b d x)) :
    (law P Q).real (first b d H x (n+2)) * (H:ℝ)^2 * resistance (effective P Q b d x) H ≤
      Real.exp 512 * (1/2:ℝ)^j * flux (effective P Q b d x) := by
  let p := effective P Q b d x
  have h := effective_ok P Q b d x
  have u : 0 < H := by omega
  have k := (atom_upper h a n).trans (miss_decay h u g e (by decide : (0:ℤ) ≤ 1) (by omega))
  rw [Real.exp_neg] at k
  rw [first_mass P Q hd u,←first_flux]
  apply le_of_mul_le_mul_left _ (inv_pos.mpr (Real.exp_pos 512))
  rw [show (Real.exp 512)⁻¹ * (Real.exp 512 * (1/2:ℝ)^j *
      (p*resistance p 1)) = p*((1/2:ℝ)^j*resistance p 1) by
    field_simp]
  linarith [mul_le_mul_of_nonneg_left k h.1.le]
theorem first_lower (P Q : Bias) (hd : d=1 ∨ d= -1) (a : 10 ≤ H) (b : Bool) (x : ℤ)
    (n : ℕ) (K : ℝ) (r : (↑(n+1:ℕ):ℝ) ≤ K*(H:ℝ)^2)
    (e : (↑(n+1:ℕ):ℤ)%2=(H-1)%2)
    (g : resistance (effective P Q b d x) H^2 ≤ ↑(n+1:ℕ)*flux (effective P Q b d x)) :
    Real.exp (-(256*K)) * flux (effective P Q b d x) / 2 ≤
      (law P Q).real (first b d H x (n+2)) * K * (H:ℝ)^2 * resistance (effective P Q b d x) H := by
  have h := effective_ok P Q b d x
  have u : 0 < H := by omega
  have w := (atom_lower_sum h a _ r e).trans (mul_le_mul_of_nonneg_right r (atom_nn h ..))
  have v := miss_half h u (by decide : (0:ℤ) ≤ 1) (by omega) g
  unfold miss at v
  rw [first_mass P Q hd u,←first_flux]
  have d := mul_le_mul_of_nonneg_left w (resistance_pos h u).le
  have b' := mul_le_mul_of_nonneg_left v (Real.exp_pos (-(256*K))).le
  linarith [mul_le_mul_of_nonneg_left d h.1.le,mul_le_mul_of_nonneg_left b' h.1.le]
#print axioms first_upper
#print axioms first_lower
end Corner.Duration


end
end
-- Source module CutEdges
section

namespace Corner
variable {w v : Pattern} {d h y : ℤ} {a c A C : Bounds}
  {s t : Finset Site} {o : Site} {b : Bool}
lemma Pair.span_point (p : Pair w d a c h) (m : Spans w a c s) (x : o ∈ s) :
    OnContour w d a c h o := by
  obtain ⟨⟨z,l⟩,f,rfl,rfl⟩ := m
  have k := l.change_base x
  obtain ⟨rfl,rfl⟩ := p.unique (k.pair f)
  exact ⟨f.inside _ x,k.threshold_eq f⟩
lemma Pair.cut_marks (p : Pair w d a c h) (m : Spans w a c s)
    (e : Peak w d a c h (!b) y) :
    view b (a b+1,y) ∈ s ∧ view b (c b,y) ∈ s := by
  obtain ⟨⟨z,l⟩,f,rfl,rfl⟩ := m
  have k := p.span_point (s:=s) ⟨⟨z,l⟩,f,rfl,rfl⟩ ((l.mem _).mpr (self _ _))
  exact (p.flanks l f k b e e.1 e.2.1).2.2
lemma cut_edge {x z : Site} (u : (view b x).2 ≤ y) (r : y < (view b z).2)
    (m : edge w x z) :
    (view b x).2 = y ∧ z=across w b x ∧ partner (w (b,(view b x).1)) y = y+1 := by
  have e : z=across w b x := by
    cases b <;> rcases m with rfl|rfl <;>
      simp only [view,across,vertical,horizontal,ite_true,Bool.false_eq_true,ite_false,
        Prod.snd_swap] at * <;> first | rfl | omega
  rw [e,view_across] at r
  simp only at r
  refine ⟨?_,e,?_⟩
  · unfold partner at r; split at r <;> omega
  · have i : (view b x).2 = y := by unfold partner at r; split at r <;> omega
    rw [i] at r
    unfold partner at r ⊢; split at r <;> split <;> first | omega | contradiction
theorem Pair.transfer_crossing (p : Pair w d a c h) (m : Spans w a c s)
    (q : Pair v d A C h) (n : Spans v A C t)
    (e : Peak w d a c h (!b) y) (g : Peak v d A C h (!b) y)
    (l : a b = A b) (r : c b = C b) (same : ∀ i, w (b,i) = v (b,i))
    {x z : Site} (k : x ∈ s) (u : (view b x).2 ≤ y) (j : y < (view b z).2)
    (f : edge w x z) : x ∈ t ∧ z ∈ t := by
  obtain ⟨a1,a2,a3⟩ := cut_edge u j f
  have cnt := p.span_point m k
  have i := cnt.1 b
  have eq : view b ((view b x).1,y) = x := by rw [←a1,Prod.mk.eta,view_view]
  have w1 := (p.crossing b (x:=(view b x).1) e i.1 i.2).mp ⟨a3,by rw [eq]; exact cnt.2⟩
  have w2 := q.cut_marks n g
  have xt : x ∈ t := by
    rw [←l,←r] at w2
    exact eq ▸ (show view b ((view b x).1,y) ∈ t by
      rcases w1 with h|h <;> rw [h]; exact w2.1; exact w2.2)
  have c1 : across w b x = across v b x := by
    apply_fun view b using Function.LeftInverse.injective (view_view b)
    rw [view_across,view_across,same]
  obtain ⟨_,j⟩ := n.1
  exact ⟨xt,j.hc _ xt _ (by rw [a2,c1]; exact across_edge ..)⟩
#print axioms Pair.transfer_crossing
end Corner



end
-- Source module FixedSide
section

open Set
namespace Corner
def chosen (left : Bool) (x y : ℤ) : Prop := if left then x ≤ y else y < x
def fixedLines (b left : Bool) (y : ℤ) :=
  {i : Line | i.1=b ∨ chosen left i.2 y}
variable {w v : Pattern} {d h y : ℤ} {a c A C : Bounds}
  {s t : Finset Site} {o : Site} {b left : Bool}
theorem Pair.fixed_mem (p : Pair w d a c h) (m : Spans w a c s)
    (q : Pair v d A C h) (n : Spans v A C t)
    (e : Peak w d a c h (!b) y) (g : Peak v d A C h (!b) y)
    (l : a b = A b) (r : c b = C b) (same : EqOn w v (fixedLines b left y))
    (k : o ∈ s) (u : chosen left (view b o).2 y) : o ∈ t := by
  obtain ⟨_,L⟩ := m.1
  obtain ⟨_,R⟩ := n.1
  have z := (p.cut_marks m e).1
  have z' := (q.cut_marks n g).1
  rw [←l] at z'
  have ax (i : ℤ) : w (b,i) = v (b,i) := same (Or.inl rfl)
  have local_edge (x : Site) (h : chosen left (view b x).2 y) (j : Site) :
      edge w x j ↔ edge v x j := by
    have s1 : w (!b,(view b x).2) = v (!b,(view b x).2) := same (Or.inr h)
    cases b <;> simp only [edge,vertical,horizontal,view,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false,Prod.snd_swap] at s1 ax ⊢ <;>
      rw [ax,s1]
  have D := L.change_base z
  obtain ⟨j,jr⟩ := (D.mem _).mp k
  clear k
  induction j generalizing o with
  | zero => change o = _ at jr; rwa [jr]
  | succ j ih =>
    rcases jr with v1|⟨x,hx,f⟩
    · exact ih u v1
    by_cases s1 : chosen left (view b x).2 y
    · exact R.hc x (ih s1 hx) o ((local_edge x s1 o).mp f)
    have a1 := (D.mem x).mpr ⟨j,hx⟩
    cases left <;> simp only [chosen,Bool.false_eq_true,ite_true,ite_false,not_lt,not_le] at u s1
    · exact (p.transfer_crossing m q n e g l r ax a1 s1 u f).2
    · exact (p.transfer_crossing m q n e g l r ax (D.hc _ a1 _ f) u s1 (edge_symm w f)).1
#print axioms Pair.fixed_mem
end Corner



end
-- Source module ResampleLeg
section

open Set MeasureTheory
noncomputable section
namespace Corner.Duration
theorem resample (p q : Bias) {D E A B : Set Pattern} {S : Set Line} {c : ℝ}
    (cp : 0 ≤ c) (m : MeasurableSet D) (a : MeasurableSet A) (b : MeasurableSet B)
    (da : depends A Sᶜ) (db : depends B Sᶜ) (sub : D ⊆ A)
    (keep : ∀ w ∈ D, ∀ v ∈ A, EqOn w v S → v ∈ D)
    (push : ∀ w ∈ D, ∀ v ∈ B, EqOn w v S → v ∈ E)
    (h : c*(law p q).real A ≤ (law p q).real B) :
    c*(law p q).real D ≤ (law p q).real E := by
  classical
  by_cases e : D.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp e]; simp [measureReal_nonneg]
  obtain ⟨w0,h0⟩ := e
  let f (w : Pattern) : Pattern := fun i => if i ∈ S then w i else w0 i
  have fm : Measurable f := by
    apply Measurable.of_eval (X:=fun _ : Line => Bool)
    intro i
    by_cases g : i ∈ S
    · simp only [f,g,ite_true]; exact measurable_pi_apply i
    · simp only [f,g,ite_false]; exact measurable_const
  have dep : depends (f ⁻¹' D) S := by
    intro w v k
    have eq : f w = f v := by
      funext i
      unfold f
      split
      · exact k (by assumption)
      · rfl
    simp only [mem_preimage,eq]
  have fix (w : Pattern) : EqOn (f w) w S := fun i hi => by simp [f,hi]
  have inc : D ⊆ (f ⁻¹' D) ∩ A := by
    intro w hw
    have va : f w ∈ A := (da (f w) w0 (fun i hi => by simp [f,show i ∉ S from hi])).mpr (sub h0)
    exact ⟨keep w hw (f w) va (fix w).symm,sub hw⟩
  have out : (f ⁻¹' D) ∩ B ⊆ E := fun w hw => push (f w) hw.1 w hw.2 (fix w)
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_mono inc) cp)
  apply le_trans _ (measureReal_mono out (measure_ne_top (law p q) _))
  rw [disjoint_factor p q (fm m) a dep da disjoint_compl_right,
    disjoint_factor p q (fm m) b dep db disjoint_compl_right,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h measureReal_nonneg
#print axioms resample
end Corner.Duration


end
end
-- Source module FreeLeg
section

open Set MeasureTheory
noncomputable section
namespace Corner.Duration
variable {b l : Bool} {x y d H : ℤ} {w : Pattern}
def leg (b l : Bool) (d H x y : ℤ) :=
  if l then first (!b) (-d) H y (x-y).toNat else first (!b) d H x (y-x).toNat
lemma leg_meas (b l : Bool) (d H x y : ℤ) : MeasurableSet (leg b l d H x y) := by
  unfold leg; split <;> exact first_meas ..
lemma leg_dep (b l : Bool) (d H x y : ℤ) (a : l=false → x ≤ y) :
    depends (leg b l d H x y) (fixedLines b l y)ᶜ := by
  intro w v e
  cases l
  · apply first_dep (!b) d H x (y-x).toNat w v
    rintro i ⟨f,r⟩
    have := a rfl
    apply e; simp [fixedLines,chosen,f]; omega
  · have g (j : ℤ) (k : y ≤ j) := walk_on (w:=w) (v:=v) (b:=!b) k (-d)
      (fun i h _ => e (show (!b,i) ∈ (fixedLines b true y)ᶜ by simp [fixedLines,chosen,h]))
    have u := g (y+↑(x-y).toNat) (by omega)
    simp only [leg,ite_true,first,mem_ofPred_eq]
    refine and_congr (by omega) (forall_congr' fun j =>
      imp_congr_right fun h => imp_congr_right fun r => ?_)
    have := g j h.le; omega
lemma first_long (hd : d=1 ∨ d= -1) (h : 10 ≤ H) {n : ℕ}
    (v : w ∈ first b d H x n) : 2 ≤ n := by
  have := first_pos (by omega : 0 < H) v
  by_contra! e
  have k := v.1
  rw [show x+n=x+1 by omega] at k
  have f := walk_step hd w b (x+1)
  rw [add_sub_cancel_right] at f
  omega
lemma first_compare (p q : Bias) (hd : d=1 ∨ d= -1) (h : 10 ≤ H)
    {n m : ℕ} {K : ℝ} {z : ℤ} (v : w ∈ first b d H x n)
    (a : n ≤ m) (r : (m:ℝ)-n ≤ K*(H:ℝ)^2) (e : n%2=m%2) (i : x%2=z%2) :
    Real.exp (-(256*K)) * (law p q).real (first b d H x n) ≤
      (law p q).real (first b d H z m) := by
  have hn := first_long hd h v
  obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, m=k+2 := ⟨m-2,by omega⟩
  have u : effective p q b d z = effective p q b d x := by unfold effective; rw [i]
  rw [first_mass p q hd (by omega),first_mass p q hd (by omega),u,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (atom_window (effective_ok ..) h (by omega)
    (by push_cast at r ⊢; linarith) (by omega)) (effective_ok ..).1.le
#print axioms first_compare
end Corner.Duration


end
end
-- Source module LegJoin
section

open Set
namespace Corner.Duration
def low (l : Bool) (x z : ℤ) := if l then z else x
def high (l : Bool) (x z : ℤ) := if l then x else z
variable {w v : Pattern} {b l : Bool} {x y z X d H : ℤ}
lemma join_leg (a : low l x z < y) (c : y < high l x z)
    (f : Exc (walk w d (!b)) (low l x z) (high l x z) H)
    (e : walk w d (!b) y = walk w d (!b) (low l x z) + H)
    (g : EqOn w v (fixedLines b l y))
    (j : v ∈ leg b l d H X y)
    (r : if l then y < X else X < y) :
    Exc (walk v d (!b)) (low l X z) (high l X z) H ∧
      walk v d (!b) y = walk v d (!b) (low l X z)+H := by
  have k := f.2.1
  have m := f.2.2.1
  clear f
  cases l
  · simp only [leg,low,high,Bool.false_eq_true,ite_false] at *
    have q (i : ℤ) (hi : y ≤ i) := walk_on (w:=w) (v:=v) (b:=!b) hi d
      (fun t ht _ => g (show (!b,t) ∈ fixedLines b false y by simp [fixedLines,chosen,ht]))
    obtain ⟨s,t⟩ := j
    rw [show X+↑(y-X).toNat=y by omega] at s t
    have := q z c.le
    refine ⟨⟨by omega,by omega,?_,y,r,c,s⟩,s⟩
    intro i h h'
    by_cases p : i<y
    · exact ⟨(t i h p).1,(t i h p).2.le⟩
    have := q i (by omega)
    have := m i (by omega) h'
    omega
  · simp only [leg,low,high,ite_true] at *
    have q (i : ℤ) (hi : z ≤ i) (r : i ≤ y) := walk_on (w:=w) (v:=v) (b:=!b) hi d
      (fun t _ ht => g (show (!b,t) ∈ fixedLines b true y by
        simp [fixedLines,chosen]; omega))
    obtain ⟨s,t⟩ := j
    rw [show y+↑(X-y).toNat=X by omega] at s t
    have neg (i : ℤ) : walk v (-d) (!b) i = -walk v d (!b) i := by simp [walk]
    simp only [neg] at s t
    have := q y a.le le_rfl
    refine ⟨⟨by omega,by omega,?_,y,a,r,by omega⟩,by omega⟩
    intro i h h'
    by_cases p : y < i
    · have := t i p h'; omega
    have := q i h.le (by omega)
    have := m i h (by omega)
    omega
#print axioms join_leg
end Corner.Duration



end
-- Source module CutData
section

open Set MeasureTheory
noncomputable section
namespace Corner.Duration
structure Cut where
  d : ℤ
  H : ℕ
  a : ℤ
  c : ℤ
  z : ℤ
  y : ℤ
  deriving Countable
namespace Cut
def tip (f : Cut) (l : Bool) (n : ℕ) : ℤ := if l then f.z+n+1 else f.z-n-1
def start (f : Cut) (b l : Bool) (n : ℕ) : Bounds :=
  fun i => if i=b then f.a else low l (f.tip l n) f.z
def stop (f : Cut) (b l : Bool) (n : ℕ) : Bounds :=
  fun i => if i=b then f.c else high l (f.tip l n) f.z
def seen (s : Finset Site) (o : Option Site) : Prop := ∀ x, o=some x → x ∈ s
def ticket (f : Cut) (b l : Bool) (n : ℕ) (o : Option Site) :=
  {w : Pattern | Pair w f.d (f.start b l n) (f.stop b l n) f.H ∧
    Peak w f.d (f.start b l n) (f.stop b l n) f.H (!b) f.y ∧
    w ∈ leg b l f.d f.H (f.tip l n) f.y ∧
    ∃ s, Spans w (f.start b l n) (f.stop b l n) s ∧ seen s o}
lemma ticket_meas (f : Cut) (b l : Bool) (n : ℕ) (o : Option Site) :
    MeasurableSet (f.ticket b l n o) := by
  let a := f.start b l n
  let c := f.stop b l n
  have u : MeasurableSet {w : Pattern | Peak w f.d a c f.H (!b) f.y} :=
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_eq_fun (walk_meas ..) ((walk_meas ..).add measurable_const)))
  have g : f.ticket b l n o = (⋃ s, boxEvent f.d f.H a c s ∩ {_w : Pattern | seen s o}) ∩
      {w : Pattern | Peak w f.d a c f.H (!b) f.y} ∩ leg b l f.d f.H (f.tip l n) f.y := by
    ext w
    simp only [ticket,boxEvent,mem_inter_iff,mem_iUnion,mem_ofPred_eq,a,c]
    constructor
    · rintro ⟨p,e,h,s,m,r⟩; exact ⟨⟨⟨s,⟨p,m⟩,r⟩,e⟩,h⟩
    · rintro ⟨⟨⟨s,⟨p,m⟩,r⟩,e⟩,h⟩; exact ⟨p,e,h,s,m,r⟩
  rw [g]
  exact ((MeasurableSet.iUnion fun _ => (box_meas ..).inter (MeasurableSet.const _)).inter u).inter
    (leg_meas ..)
end Cut
end Corner.Duration


end
end
-- Source module CutExtension
section

open Set MeasureTheory
noncomputable section
namespace Corner.Duration.Cut
variable {f : Cut} {w v : Pattern} {b l : Bool} {n m : ℕ} {o : Option Site}
lemma extend (k : w ∈ f.ticket b l n o) (a : n ≤ m) (r : n%2=m%2)
    (pos : ∀ x, o=some x → chosen l (view b x).2 f.y)
    (g : EqOn w v (fixedLines b l f.y))
    (j : v ∈ leg b l f.d f.H (f.tip l m) f.y) : v ∈ f.ticket b l m o := by
  obtain ⟨p,e,_,s,t,seen⟩ := k
  have d := p.2.2.2 (!b)
  simp only [Peak,start,stop,Bool.not_eq_self,ite_false] at e d
  have x : if l then f.y < f.tip l m else f.tip l m < f.y := by
    unfold low high tip at e; unfold tip
    cases l <;> simp only [Bool.false_eq_true,ite_false,ite_true] at e ⊢ <;> omega
  obtain ⟨u,z⟩ := join_leg e.1 e.2.1 d e.2.2 g j x
  have q : Pair v f.d (f.start b l m) (f.stop b l m) f.H := by
    refine ⟨p.1,?_,p.2.2.1,?_⟩
    · have c := p.2.1
      cases b <;> cases l <;> simp [compatible,start,low,tip] at c ⊢ <;> omega
    intro i
    by_cases h : i=b
    · subst i
      have c := p.2.2.2 b
      have eq := walk_band (w:=w) (v:=v) (b:=b) (fun _ h => g (Or.inl h)) f.d
      simpa [eq,start,stop] using c
    · have hi : i=(!b) := by cases b <;> cases i <;> first | rfl | contradiction
      simpa [hi,start,stop] using u
  have y : Peak v f.d (f.start b l m) (f.stop b l m) f.H (!b) f.y := by
    simp only [Peak,start,stop,Bool.not_eq_self,ite_false]
    refine ⟨?_,?_,z⟩ <;> cases l <;> simp only [low,high,ite_true,Bool.false_eq_true,ite_false]
      at e x ⊢ <;> tauto
  obtain ⟨t',s'⟩ := q.exists_spanning
  refine ⟨q,y,j,t',s',?_⟩
  intro i hi
  exact p.fixed_mem t q s' (by simpa [Peak,start,stop] using e) y (by simp [start])
    (by simp [stop]) g (seen i hi) (pos i hi)
#print axioms extend
end Corner.Duration.Cut


end
end
-- Source module CutCompare
section

open Set MeasureTheory
noncomputable section
namespace Corner.Duration.Cut
theorem compare (p q : Bias) (f : Cut) (b l : Bool) (o : Option Site)
    {n m : ℕ} {K : ℝ} (h : 10 ≤ f.H) (a : n ≤ m) (r : n%2=m%2)
    (dif : (m:ℝ)-n ≤ K*(f.H:ℝ)^2)
    (pos : ∀ x, o=some x → chosen l (view b x).2 f.y) :
    Real.exp (-(256*K)) * (law p q).real (f.ticket b l n o) ≤
      (law p q).real (f.ticket b l m o) := by
  by_cases z : (f.ticket b l n o).Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp z]; simp [measureReal_nonneg]
  obtain ⟨w,t⟩ := z
  have u := t.2.1.1
  have v := t.2.1.2.1
  simp only [start,stop,Bool.not_eq_self,ite_false] at u v
  have j (k : ℕ) (ha : n ≤ k) : l=false → f.tip l k ≤ f.y := by
    rintro rfl; simp [low,tip] at u ⊢; omega
  refine resample p q (Real.exp_pos _).le (ticket_meas ..) (leg_meas ..) (leg_meas ..)
    (leg_dep b l f.d f.H _ f.y (j n le_rfl)) (leg_dep b l f.d f.H _ f.y (j m a))
    (fun _ hw => hw.2.2.1) (fun _ hw _ hv e => extend hw le_rfl rfl pos e hv)
    (fun _ hw _ hv e => extend hw a r pos e hv) ?_
  have g := t.2.2.1
  have hp : 10 ≤ (f.H:ℤ) := by omega
  have hd := t.1.1
  have sub (x y : ℕ) (e : (y:ℤ)-x=(m:ℤ)-n) : (y:ℝ)-x ≤ K*((f.H:ℤ):ℝ)^2 := by
    rw [show (y:ℝ)-x=(m:ℝ)-n by exact_mod_cast e]; simpa using dif
  cases l <;> simp only [leg,tip,low,high,ite_true,Bool.false_eq_true,ite_false] at u v g ⊢
  · exact first_compare p q hd hp g (by omega) (sub _ _ (by omega)) (by omega) (by omega)
  · exact first_compare p q (by omega) hp g (by omega) (sub _ _ (by omega)) (by omega) rfl
#print axioms compare
end Corner.Duration.Cut


end
end
-- Source module BoxMark
section

open Set MeasureTheory
noncomputable section
namespace Corner.Duration
abbrev Mark := Option Bounds
def root : Mark → Option Site
  | none => some origin
  | some _ => none
def tag (o : Mark) (a : Bounds) := ∀ t, o=some t → a=t
def marked (o : Mark) (w : Pattern) (a c : Bounds) :=
  tag o a ∧ ∃ s, Spans w a c s ∧ Cut.seen s (root o)
def record (o : Mark) (n h : ℕ) := {w : Pattern |
  ∃ d a c, Pair w d a c h ∧ marked o w a c ∧ diam a c=n}
variable {o : Mark} {w : Pattern} {d e H G : ℤ} {a c A C : Bounds}
theorem mark_unique (p : Pair w d a c H) (q : Pair w e A C G)
    (u : marked o w a c) (v : marked o w A C) :
    a=A ∧ c=C ∧ d=e ∧ H=G := by
  obtain ⟨l,s,m,t⟩ := u
  obtain ⟨r,z,n,h⟩ := v
  suffices a=A ∧ c=C by
    obtain ⟨rfl,rfl⟩ := this
    exact ⟨rfl,rfl,p.unique q⟩
  cases o with
  | none =>
    obtain ⟨⟨x,f⟩,i,rfl,rfl⟩ := m
    obtain ⟨⟨y,g⟩,j,rfl,rfl⟩ := n
    obtain rfl := f.equal g (t origin rfl) (h origin rfl)
    exact frame_unique i j
  | some b =>
    obtain rfl := (l b rfl).trans (r b rfl).symm
    have k := p.2.2.2 true
    have j := q.2.2.2 true
    have m := k.2.2.1 (a true+1) (by omega) k.1
    have n := j.2.2.1 (a true+1) (by omega) j.1
    have de : d=e := by
      unfold walk at m n
      rcases p.1 with rfl|rfl <;> rcases q.1 with rfl|rfl <;> omega
    subst e; exact ⟨rfl,funext fun i => (p.2.2.2 i).finish (q.2.2.2 i)⟩
lemma record_meas (o : Mark) (n h : ℕ) : MeasurableSet (record o n h) := by
  have t : record o n h =
      ⋃ (d : ℤ) (a : Bounds) (c : Bounds) (s : Finset Site), boxEvent d h a c s ∩
        {_w : Pattern | tag o a ∧ Cut.seen s (root o) ∧ diam a c=n} := by
    ext w
    simp only [record,mem_iUnion,mem_inter_iff,boxEvent,mem_ofPred_eq,marked]
    constructor
    · rintro ⟨d,a,c,p,⟨f,s,u,k⟩,r⟩; exact ⟨d,a,c,s,⟨p,u⟩,f,k,r⟩
    · rintro ⟨d,a,c,s,⟨p,u⟩,f,k,r⟩; exact ⟨d,a,c,p,⟨f,s,u,k⟩,r⟩
  rw [t]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => (box_meas ..).inter (MeasurableSet.const _)
#print axioms mark_unique
end Corner.Duration


end
end
-- Source module LastPeak
section

open Set
namespace Corner.Duration
variable {w : Pattern} {b : Bool} {d H a c : ℤ}
lemma last_of_exc (_hh : 0 < H) (e : Exc (walk w d b) a c H) :
    ∃ y, a < y ∧ y < c ∧ walk w d b y = walk w d b a+H ∧
      w ∈ first b (-d) H y (c-y).toNat := by
  classical
  let P (n : ℕ) := a < c-n ∧ c-n < c ∧ walk w d b (c-n) = walk w d b a+H
  have v : ∃ n, P n := by
    obtain ⟨j,l,r,k⟩ := e.2.2.2
    exact ⟨(c-j).toNat,by unfold P; rw [show c-↑(c-j).toNat=j by omega]; exact ⟨l,r,k⟩⟩
  let y := c-↑(Nat.find v)
  obtain ⟨l,r,g⟩ := Nat.find_spec v
  change a < y at l
  change y < c at r
  change walk w d b y = _ at g
  refine ⟨y,l,r,g,?_⟩
  have neg (i : ℤ) : walk w (-d) b i = -walk w d b i := by simp [walk]
  simp only [first,mem_ofPred_eq,neg,show y+↑(c-y).toNat=c by omega]
  refine ⟨by have := e.2.1; omega,?_⟩
  intro i u t
  have z := Nat.find_min v (m:=(c-i).toNat) (by unfold y at u; omega)
  unfold P at z
  rw [show c-↑(c-i).toNat=i by omega] at z
  have := e.2.2.1 i (by omega) t
  omega
lemma free_peak (hh : 0 < H) (e : Exc (walk w d (!b)) a c H) (o : Mark) :
    ∃ (l : Bool) (y : ℤ), a < y ∧ y < c ∧ walk w d (!b) y = walk w d (!b) a+H ∧
      w ∈ leg b l d H (if l then c else a) y ∧
      (∀ x, root o=some x → chosen l (view b x).2 y) ∧ (l=false → o=none) := by
  obtain ⟨y,u,v,k,t⟩ := last_of_exc hh e
  by_cases r : ∀ x, root o=some x → (view b x).2 ≤ y
  · exact ⟨true,y,u,v,k,t,r,by simp⟩
  push Not at r
  obtain ⟨x,h,j⟩ := r
  obtain ⟨n,p,g⟩ := first_of_exc hh e
  have m : a+n ≤ y := by
    by_contra! z
    exact (p.2 y u z).2.ne k
  refine ⟨false,a+n,by have := first_pos hh p; omega,g,p.1,?_,?_,?_⟩
  · simpa [leg] using p
  · intro z e; obtain rfl := Option.some.inj (h.symm.trans e)
    exact (show a+n < (view b x).2 by omega)
  · cases o <;> simp [root] at h ⊢
#print axioms free_peak
end Corner.Duration



end
-- Source module AdmissibleCut
section

open Set MeasureTheory
noncomputable section
namespace Corner.Duration.Cut
def valid (f : Cut) (o : Mark) (b l : Bool) (n h : ℕ) : Prop :=
  f.H=h ∧ f.c-f.a-1 ≤ n ∧ tag o (f.start b l n) ∧
  (∀ x, root o=some x → chosen l (view b x).2 f.y) ∧ (l=false → o=none)
lemma valid.later {f : Cut} {o : Mark} {b l : Bool} {n h : ℕ} (g : f.valid o b l n h)
    {m : ℕ} (e : n ≤ m) : f.valid o b l m h := by
  refine ⟨g.1,by have := g.2.1; omega,?_,g.2.2.2⟩
  intro x r
  have := g.2.2.2.2
  cases l
  · simp [r] at this
  · have u := g.2.2.1 x r
    exact u
lemma diam_eq {f : Cut} {o : Mark} {b l : Bool} {n h : ℕ} (g : f.valid o b l n h) :
    diam (f.start b l n) (f.stop b l n)=n := by
  have := g.2.1
  cases b <;> cases l <;> simp [diam,start,stop,low,high,tip] <;> omega
lemma covered {o : Mark} {n h : ℕ} {w : Pattern} (k : w ∈ record o n h) :
    ∃ (b l : Bool) (f : Cut), f.valid o b l n h ∧ w ∈ f.ticket b l n (root o) := by
  obtain ⟨d,a,c,p,g,rfl⟩ := k
  obtain ⟨b,t,r⟩ : ∃ b, c (!b)-a (!b)=↑(diam a c)+1 ∧ c b-a b-1 ≤ diam a c := by
    have := (p.2.2.2 true).1
    have := (p.2.2.2 false).1
    by_cases e : c true-a true ≤ c false-a false
    · exact ⟨true,by simp only [Bool.not_true,diam]; omega,by unfold diam; omega⟩
    · exact ⟨false,by simp only [Bool.not_false,diam]; omega,by unfold diam; omega⟩
  obtain ⟨l,y,u,v,e,m,j,k⟩ := free_peak p.2.2.1 (p.2.2.2 (!b)) o
  let f : Cut := ⟨d,h,a b,c b,if l then a (!b) else c (!b),y⟩
  have d1 : f.tip l (diam a c) = if l then c (!b) else a (!b) := by
    cases l <;> simp [tip,f] <;> omega
  have d2 : f.start b l (diam a c)=a := by
    funext i; unfold start; rw [d1]
    cases i <;> cases b <;> cases l <;> rfl
  have d3 : f.stop b l (diam a c)=c := by
    funext i; unfold stop; rw [d1]
    cases i <;> cases b <;> cases l <;> rfl
  refine ⟨b,l,f,?_,?_⟩
  · rw [valid,d2]; exact ⟨rfl,r,g.1,j,k⟩
  · simp only [ticket,mem_ofPred_eq,d1,d2,d3]
    exact ⟨p,⟨u,v,e⟩,m,g.2⟩
#print axioms covered
end Corner.Duration.Cut


end
end
-- Source module TicketUnique
section

open Set MeasureTheory
noncomputable section
namespace Corner.Duration.Cut
variable {f g : Cut} {o : Mark} {b l : Bool} {n h : ℕ} {w : Pattern}
lemma ticket_unique (a : f.valid o b l n h) (c : g.valid o b l n h)
    (u : w ∈ f.ticket b l n (root o)) (v : w ∈ g.ticket b l n (root o)) : f=g := by
  obtain ⟨p,e,k,s⟩ := u
  obtain ⟨q,j,t,r⟩ := v
  obtain ⟨A,C,d,H⟩ := mark_unique p q ⟨a.2.2.1,s⟩ ⟨c.2.2.1,r⟩
  have ha : f.a=g.a := by simpa [start] using congrFun A b
  have hc : f.c=g.c := by simpa [stop] using congrFun C b
  have hz : f.z=g.z := by
    cases l
    · simpa [stop,high] using congrFun C (!b)
    · simpa [start,low] using congrFun A (!b)
  have ht : f.tip l n=g.tip l n := by unfold tip; rw [hz]
  have h0 : f.H=g.H := by omega
  rw [d,h0,ht] at k
  have hy : f.y=g.y := by
    simp only [Peak,start,stop,Bool.not_eq_self,ite_false] at e j
    rw [ht,hz,d,h0] at e
    cases l
    · simp only [leg,low,high,ite_false,Bool.false_eq_true] at e j k t
      have := first_unique q.2.2.1 k t
      omega
    · simp only [leg,low,high,ite_true] at e j k t
      have z (x : ℤ) : walk w (-g.d) (!b) x = -walk w g.d (!b) x := by simp [walk]
      rcases lt_trichotomy f.y g.y with h|h|h
      · have m := k.2 g.y h (by omega)
        rw [z,z] at m; omega
      · exact h
      · have m := t.2 f.y h (by omega)
        rw [z,z] at m; omega
  cases f; cases g
  simp only at d h0 ha hc hz hy; congr
#print axioms ticket_unique
end Corner.Duration.Cut


end
end
-- Source module TicketSum
section

open Set MeasureTheory
noncomputable section
namespace Corner.Duration.Cut
def group (o : Mark) (b l : Bool) (n h m : ℕ) :=
  ⋃ f : {f : Cut // f.valid o b l n h}, f.val.ticket b l m (root o)
lemma group_sum (p q : Bias) (o : Mark) (b l : Bool) {n m : ℕ} (h : ℕ) (e : n ≤ m) :
    HasSum (fun f : {f : Cut // f.valid o b l n h} =>
      (law p q).real (f.val.ticket b l m (root o))) ((law p q).real (group o b l n h m)) := by
  apply event_sum p q (E:=fun f : {f : Cut // f.valid o b l n h} => f.val.ticket b l m (root o))
    (fun _ => ticket_meas ..)
  intro i j k
  exact Set.disjoint_left.mpr fun _ u v => k (Subtype.ext
    (ticket_unique (i.property.later e) (j.property.later e) u v))
lemma group_subset (o : Mark) (b l : Bool) {n m : ℕ} (h : ℕ) (e : n ≤ m) :
    group o b l n h m ⊆ record o m h := by
  intro w r
  obtain ⟨⟨f,t⟩,u⟩ := mem_iUnion.mp r
  have d := t.later e
  refine ⟨f.d,f.start b l m,f.stop b l m,?_,⟨d.2.2.1,u.2.2.2⟩,diam_eq d⟩
  rw [←d.1]; exact u.1
theorem forward (p q : Bias) (o : Mark) {n m h : ℕ} {K : ℝ}
    (big : 10 ≤ h) (a : n ≤ m) (r : n%2=m%2) (dif : (m:ℝ)-n ≤ K*(h:ℝ)^2) :
    Real.exp (-(256*K)) * (law p q).real (record o n h) ≤
      4 * (law p q).real (record o m h) := by
  have cover : record o n h ⊆ ⋃ z : Bool × Bool, group o z.1 z.2 n h n := by
    intro w u
    obtain ⟨b,l,f,k,t⟩ := covered u
    exact mem_iUnion.mpr ⟨(b,l),mem_iUnion.mpr ⟨⟨f,k⟩,t⟩⟩
  have u := (measureReal_mono cover (measure_ne_top (law p q) _)).trans
    (measureReal_iUnion_fintype_le _)
  apply le_trans (mul_le_mul_of_nonneg_left u (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply le_trans (b:=∑ _i : Bool × Bool, (law p q).real (record o m h))
  · apply Finset.sum_le_sum
    rintro ⟨b,l⟩ _
    apply le_trans _ (measureReal_mono (group_subset o b l h a) (measure_ne_top (law p q) _))
    apply hasSum_le _ ((group_sum p q o b l h (le_refl n)).mul_left _) (group_sum p q o b l h a)
    rintro ⟨f,k⟩
    exact compare p q f b l _ (k.1.symm ▸ big) a r (by rw [k.1]; exact dif) k.2.2.2.1
  · simp [Fintype.card_prod]
#print axioms forward
end Corner.Duration.Cut


end
end
-- Source module MarkedCells
section

open MeasureTheory Set
noncomputable section
namespace Corner.Duration
variable {o : Mark} {n m h g : ℕ} {w : Pattern}
lemma record_unique (u : w ∈ record o n h) (v : w ∈ record o m g) : n=m ∧ h=g := by
  obtain ⟨d,a,c,p,t,rfl⟩ := u
  obtain ⟨e,b,f,q,s,rfl⟩ := v
  obtain ⟨rfl,rfl,_,z⟩ := mark_unique p q t s
  exact ⟨rfl,by omega⟩
lemma record_valid (u : w ∈ record o n h) : Odd n ∧ 0<h := by
  obtain ⟨d,a,c,p,⟨_,s,⟨⟨x,l⟩,f,rfl,rfl⟩,_⟩,rfl⟩ := u
  exact ⟨l.odd f,by have := p.2.2.1; omega⟩
def cells (o : Mark) (n : ℕ) (S : Set ℕ) := ⋃ h : S, record o n h
def beyond (o : Mark) (n : ℕ) (S : Set ℕ) := {w | ∃ m, n < m ∧ w ∈ cells o m S}
def mass (p q : Bias) (o : Mark) (n : ℕ) := (law p q).real (cells o n univ)
variable {S : Set ℕ}
lemma cell_mem : w ∈ cells o n S ↔ ∃ h ∈ S, w ∈ record o n h := by
  simp [cells]
lemma cells_meas (o : Mark) (n : ℕ) (S : Set ℕ) : MeasurableSet (cells o n S) :=
  MeasurableSet.iUnion fun _ => record_meas ..
lemma cells_sum (p q : Bias) (o : Mark) (n : ℕ) (S : Set ℕ) :
    HasSum (fun h : S => (law p q).real (record o n h)) ((law p q).real (cells o n S)) := by
  apply event_sum p q (E:= fun h : S => record o n h) (fun _ => record_meas ..)
  intro i j e
  exact disjoint_left.mpr fun _ a b => e (Subtype.ext (record_unique a b).2)
lemma cells_forward (p q : Bias) (o : Mark) {K : ℝ} (a : n ≤ m) (r : n%2=m%2)
    (k : 0 ≤ K) (dif : ∀ h ∈ S, n=m ∨ (10≤h ∧ (m:ℝ)-n ≤ K*(h:ℝ)^2)) :
    Real.exp (-(256*K)) * (law p q).real (cells o n S) ≤
      4 * (law p q).real (cells o m S) := by
  apply hasSum_le _ ((cells_sum p q o n S).mul_left _) ((cells_sum p q o m S).mul_left _)
  rintro ⟨h,t⟩
  rcases dif h t with e|⟨u,v⟩
  · subst m
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_one_iff.mpr (by linarith : -(256*K)≤0)).trans
      (by norm_num : (1:ℝ)≤4)) measureReal_nonneg
  · exact Cut.forward p q o u a r v
#print axioms cells_forward
end Corner.Duration


end
end
-- Source module Spread
section

open MeasureTheory Set
noncomputable section
namespace Corner.Duration
def stratum (k j : ℕ) := {h : ℕ | 0 < h ∧ k / h^2 = j}
variable {h k j i n : ℕ}
lemma stratum_step (t : h ∈ stratum k j) (s : i ≤ k / (100*(j+1))) :
    i=0 ∨ 10≤h ∧ i ≤ h^2 := by
  obtain ⟨u,rfl⟩ := t
  have m := (Nat.le_div_iff_mul_le (by positivity)).mp s
  have d : 100*i < h^2 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (k / h^2 + 1))
    have q := Nat.lt_mul_div_succ k (show 0 < h^2 by positivity)
    nlinarith only [m,q]
  by_cases a : i=0
  · exact Or.inl a
  exact Or.inr ⟨by by_contra! e; nlinarith [show 1 ≤ i by omega],by omega⟩
lemma spread (p q : Bias) (o : Mark) (k j n : ℕ) (a : 16*k < n) :
    Real.exp (-512) * (law p q).real (cells o n (stratum k j)) * k ≤
      400 * ((j:ℝ)+1) * (law p q).real (beyond o (16*k) (stratum k j)) := by
  let S := stratum k j
  let r := k / (100*(j+1)) + 1
  let A := fun i : ℕ => cells o (n+2*i) S
  have u : (↑(Finset.range r) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ e
    apply disjoint_left.mpr
    intro w t b
    obtain ⟨_,_,v⟩ := cell_mem.mp t
    obtain ⟨_,_,z⟩ := cell_mem.mp b
    have := (record_unique v z).1
    exact e (by omega)
  have v : (⋃ i ∈ Finset.range r, A i) ⊆ beyond o (16*k) S := by
    intro w b
    obtain ⟨i,_,t⟩ := mem_iUnion₂.mp b
    exact ⟨n+2*i,by omega,t⟩
  have z := measureReal_mono v (measure_ne_top (law p q) _)
  rw [measureReal_biUnion_finset u (fun _ _ => cells_meas ..)] at z
  let L := Real.exp (-512) * (law p q).real (cells o n S)
  have t : (r:ℝ)*L ≤ 4*(law p q).real (beyond o (16*k) S) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 4))
    rw [Finset.mul_sum, ←Finset.card_range r, ←nsmul_eq_mul, ←Finset.sum_const,Finset.card_range]
    apply Finset.sum_le_sum
    intro i e
    have f : i ≤ k / (100*(j+1)) := Nat.lt_succ_iff.mp (Finset.mem_range.mp e)
    unfold L A
    rw [show (-512:ℝ) = -(256*2) by norm_num]
    apply cells_forward p q o (by omega) (by omega) (by norm_num)
    intro h b
    rcases stratum_step b f with rfl | ⟨g,y⟩
    · left; simp
    · right; refine ⟨g,?_⟩
      push_cast
      have m : (i:ℝ) ≤ (h:ℝ)^2 := by exact_mod_cast y
      linarith
  have d : (k:ℝ) ≤ 100*((j:ℝ)+1)*r := by
    exact_mod_cast (Nat.lt_mul_div_succ k (show 0 < 100*(j+1) by positivity)).le
  have pos : 0 ≤ L := mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  exact (mul_le_mul_of_nonneg_left d pos).trans (by
    change L * _ ≤ _ * (law p q).real (beyond o (16*k) S)
    linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ 100*((j:ℝ)+1) by positivity)])
#print axioms spread
end Corner.Duration


end
end
-- Source module Bins
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
def narrow (k M j : ℕ) := {h : ℕ | 0<h ∧ M*h^2*j ≤ k}
def DecayAt (p q : Bias) (o : Mark) (s C : ℝ) (M k : ℕ) :=
  ∀ j : ℕ, (law p q).real (beyond o (16*k) (narrow k M j)) * (k:ℝ)^s ≤ C*(1/2:ℝ)^j
variable {p q : Bias} {o : Mark} {k M n : ℕ} {s C : ℝ}
lemma beyond_mono {i j : ℕ} {S T : Set ℕ} (a : j ≤ i)
    (b : ∀ h ∈ S, 0<h → h ∈ T) : beyond o i S ⊆ beyond o j T := by
  rintro w ⟨m,u,v⟩
  obtain ⟨h,x,y⟩ := cell_mem.mp v
  exact ⟨m,a.trans_lt u,cell_mem.mpr ⟨h,b h x (record_valid y).2,y⟩⟩
lemma DecayAt.total (d : DecayAt p q o s C M k) :
    (law p q).real (beyond o (16*k) univ) * (k:ℝ)^s ≤ C := by
  have v := d 0
  rw [pow_zero,mul_one] at v
  refine le_trans (mul_le_mul_of_nonneg_right (measureReal_mono ?_ (measure_ne_top _ _)) (by positivity)) v
  exact beyond_mono le_rfl fun h _ x => ⟨x,by simp⟩
lemma geom_cost (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j:ℝ)+1)*(1/2:ℝ)^j ≤ 4 := by
  let f := fun j : ℕ => (2*(j:ℝ)+4)*(1/2:ℝ)^j
  have e (j : ℕ) : ((j:ℝ)+1)*(1/2:ℝ)^j = f j - f (j+1) := by
    unfold f
    rw [pow_succ]; push_cast; ring
  simp_rw [e]
  rw [Finset.sum_range_sub']
  have v : 0 ≤ f N := by unfold f; positivity
  exact (sub_le_self _ v).trans (by norm_num [f])
lemma bin_est (d : DecayAt p q o s C M k) (a : 16*k<n)
    {j t : ℕ} (b : t < M) :
    (law p q).real (cells o n (stratum k (M*j+t))) *
      (Real.exp (-512) * k * (k:ℝ)^s) ≤ 400*M*C*(((j:ℝ)+1)*(1/2:ℝ)^j) := by
  have sub : beyond o (16*k) (stratum k (M*j+t)) ⊆ beyond o (16*k) (narrow k M j) := by
    apply beyond_mono le_rfl
    rintro h ⟨u,v⟩ _
    refine ⟨u,?_⟩
    rw [show M*h^2*j=M*j*h^2 by ring]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp (by omega)
  have v := spread p q o k (M*j+t) n a
  have x : ((↑(M*j+t):ℝ)+1) ≤ M*((j:ℝ)+1) := by
    exact_mod_cast (show M*j+t+1 ≤ M*(j+1) by rw [Nat.mul_add]; omega)
  rw [show 400*(M:ℝ)*C*(((j:ℝ)+1)*(1/2:ℝ)^j)=
      400*(M*((j:ℝ)+1))*(C*(1/2:ℝ)^j) by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left (d j) (by positivity))
  have z := mul_le_mul (mul_le_mul_of_nonneg_left x (by norm_num : (0:ℝ)≤400))
    (measureReal_mono sub (measure_ne_top (law p q) _)) measureReal_nonneg (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (v.trans z) (show 0 ≤ (k:ℝ)^s by positivity)]
end Corner.Duration

end
end
-- Source module BinSum
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {o : Mark} {k M n : ℕ} {s C : ℝ}
lemma bin_sum (d : DecayAt p q o s C M k) (a : 16*k<n) (u : 0<M) (v : 0<C) :
    mass p q o n * ((k:ℝ)^s*k) ≤ 1600*M^2*C/Real.exp (-512) := by
  let F := fun j t : ℕ => cells o n (stratum k (M*j+t))
  have sub : cells o n univ ⊆ ⋃ j ∈ Finset.range (k+1), ⋃ t ∈ Finset.range M, F j t := by
    intro w e
    obtain ⟨h,_,x⟩ := cell_mem.mp e
    let i := k/h^2
    exact mem_iUnion₂.mpr ⟨i/M,Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.div_le_self ..).trans (Nat.div_le_self ..))),mem_iUnion₂.mpr
        ⟨i%M,Finset.mem_range.mpr (Nat.mod_lt i u),cell_mem.mpr
          ⟨h,⟨(record_valid x).2,(Nat.div_add_mod i M).symm⟩,x⟩⟩⟩
  let W := Real.exp (-512) * k * (k:ℝ)^s
  have z : mass p q o n ≤ ∑ j ∈ Finset.range (k+1), ∑ t ∈ Finset.range M, (law p q).real (F j t) :=
    (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _))
  have y := mul_le_mul_of_nonneg_right z (show 0 ≤ W by unfold W; positivity)
  rw [Finset.sum_mul] at y
  have r (j : ℕ) : (∑ t ∈ Finset.range M, (law p q).real (F j t))*W ≤
      (M:ℝ)*(400*M*C)*(((j:ℝ)+1)*(1/2:ℝ)^j) := by
    rw [Finset.sum_mul,mul_assoc (M:ℝ),←Finset.card_range M,←nsmul_eq_mul,←Finset.sum_const,Finset.card_range]
    exact Finset.sum_le_sum fun _ b => bin_est d a (Finset.mem_range.mp b)
  have g := y.trans (Finset.sum_le_sum fun j _ => r j)
  rw [←Finset.mul_sum] at g
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  unfold W at g
  linarith only [g,mul_le_mul_of_nonneg_left (geom_cost (k+1))
    (show 0 ≤ (M:ℝ)*(400*M*C) by positivity)]
#print axioms bin_sum
end Corner.Duration

end
end
-- Source module ReverseSum
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
def highSet (k H : ℕ) := {h : ℕ | k < H*h^2}
variable {p q : Bias} {o : Mark} {k H n m : ℕ} {s C : ℝ}
lemma back_cell (a : m ≤ n) (t : Odd n) (b : 100*H ≤ k) {D : ℕ} (u : n ≤ D*k) :
    Real.exp (-(256*((D:ℝ)*H))) * (law p q).real (cells o m (highSet k H)) ≤
      4 * mass p q o n := by
  by_cases e : (cells o m (highSet k H)).Nonempty
  · obtain ⟨w,z⟩ := e
    obtain ⟨h,_,v⟩ := cell_mem.mp z
    have r := (Nat.odd_iff.mp (record_valid v).1).trans (Nat.odd_iff.mp t).symm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (measureReal_mono (show cells o n (highSet k H) ⊆ cells o n univ from ?_) (measure_ne_top _ _))
      (by norm_num : (0:ℝ)≤4))
    · apply cells_forward p q o a r (by positivity)
      intro i x
      change k < H*i^2 at x
      right
      refine ⟨?_,?_⟩
      · by_contra! g
        have : i^2 ≤ 100 := by nlinarith
        nlinarith [Nat.mul_le_mul_left H this]
      · have q : (n:ℝ) ≤ (D:ℝ)*H*i^2 := by
          exact_mod_cast (show n ≤ D*H*i^2 by rw [mul_assoc]; exact u.trans (Nat.mul_le_mul_left D x.le))
        exact (sub_le_self _ (by positivity)).trans q
    · intro w z
      obtain ⟨i,_,v⟩ := cell_mem.mp z
      exact cell_mem.mpr ⟨i,mem_univ _,v⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp e,measureReal_empty,mul_zero]
    exact mul_nonneg (by norm_num) measureReal_nonneg
lemma back_sum (p q : Bias) (o : Mark) (t : Odd n) (b : 100*H ≤ k) {D : ℕ}
    (u : n ≤ D*k) (pk : 0<k) :
    Real.exp (-(256*((D:ℝ)*H))) * (law p q).real
      (⋃ m ∈ Finset.range (n+1), cells o m (highSet k H)) ≤
      4*((D:ℝ)+1)*k*mass p q o n := by
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _)
    (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum fun m e => back_cell (Nat.lt_succ_iff.mp
    (Finset.mem_range.mp e)) t b (p:=p) (q:=q) (o:=o) u)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have h : ((↑(n+1):ℝ)) ≤ ((D:ℝ)+1)*k := by
    exact_mod_cast (show n+1 ≤ (D+1)*k by rw [add_mul,one_mul]; omega)
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ mass p q o n from measureReal_nonneg)]
end Corner.Duration

end
end
-- Source module Bulk
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {o : Mark} {k M n J R : ℕ} {s C c : ℝ}
lemma bulk (d : DecayAt p q o s C M k) (l : c ≤ (law p q).real (beyond o (16*k) univ) * (k:ℝ)^s)
    (a : C*(1/2:ℝ)^J ≤ c/4)
    (e : DecayAt p q o s C M (R^2*k)) (r : C ≤ c/4 * ((R:ℝ)^2)^s)
    (pr : 0<R) (u : 16*(R^2*k) ≤ n) :
    c/2 ≤ (law p q).real (⋃ m ∈ Finset.range (n+1), cells o m (highSet k (M*J))) * (k:ℝ)^s := by
  let S := ⋃ m ∈ Finset.range (n+1), cells o m (highSet k (M*J))
  have sub : beyond o (16*k) univ ⊆ beyond o (16*k) (narrow k M J) ∪
      beyond o (16*(R^2*k)) univ ∪ S := by
    rintro w ⟨m,v,b⟩
    by_cases g : n < m
    · exact Or.inl (Or.inr ⟨m,u.trans_lt g,b⟩)
    obtain ⟨h,_,x⟩ := cell_mem.mp b
    by_cases i : M*h^2*J ≤ k
    · exact Or.inl (Or.inl ⟨m,v,cell_mem.mpr ⟨h,⟨(record_valid x).2,i⟩,x⟩⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr (by omega),cell_mem.mpr
      ⟨h,show k<M*J*h^2 by linarith,x⟩⟩)
  have b := ((measureReal_mono sub (measure_ne_top (law p q) _)).trans
    (measureReal_union_le _ _)).trans (add_le_add_left (measureReal_union_le _ _) _)
  have g := e.total.trans r
  rw [Nat.cast_mul,Nat.cast_pow,Real.mul_rpow (by positivity) (by positivity)] at g
  have y : (law p q).real (beyond o (16*(R^2*k)) univ) * (k:ℝ)^s ≤ c/4 := by
    apply le_of_mul_le_mul_right _ (show 0 < ((R:ℝ)^2)^s by positivity)
    linarith only [g]
  unfold S at b
  linarith only [l,(d J).trans a,y,mul_le_mul_of_nonneg_right b (show 0 ≤ (k:ℝ)^s by positivity)]
lemma square_pick {B n : ℕ} (b : 0<B) (u : B ≤ n) :
    B*(n/B).sqrt^2 ≤ n ∧ n ≤ 4*B*(n/B).sqrt^2 := by
  let L := (n/B).sqrt
  have h : 1 ≤ L := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le b).mpr (by simpa))
  have k : n/B < 4*L^2 := by nlinarith [show n/B < (L+1)*(L+1) from Nat.lt_succ_sqrt _]
  constructor
  · rw [mul_comm,sq]
    exact (Nat.le_div_iff_mul_le b).mp (Nat.sqrt_le _)
  · exact ((Nat.div_lt_iff_lt_mul b).mp k).le.trans_eq (by unfold L; ring)
end Corner.Duration

end
end
-- Source module LocalScale
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
def UpperMass (p q : Bias) (o : Mark) (s : ℝ) :=
  ∃ (M : ℕ) (C : ℝ), 0<M ∧ 0<C ∧ ∀ᶠ L : ℕ in atTop, DecayAt p q o s C M (L^2)
def LowerMass (p q : Bias) (o : Mark) (s : ℝ) :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ L : ℕ in atTop,
    c ≤ (law p q).real (beyond o (16*L^2) univ) * ((↑(L^2):ℝ)^s)
def Up (f : ℕ → ℝ) (s : ℝ) :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, Odd n → f n ≤ C*(n:ℝ)^(-(s+1))
def Down (f : ℕ → ℝ) (s : ℝ) :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, Odd n → c*(n:ℝ)^(-(s+1)) ≤ f n
lemma pick_lim {B : ℕ} (p : 0<B) : Tendsto (fun n : ℕ => (n/B).sqrt) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (m*m*B)] with n h
  exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le p).mpr h)
variable {p q : Bias} {o : Mark} {s : ℝ}
lemma up_of_decay (d : UpperMass p q o s) (hs : 0<s) : Up (mass p q o) s := by
  obtain ⟨M,C,u,v,d⟩ := d
  refine ⟨1600*M^2*C/Real.exp (-512)*(68:ℝ)^(s+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 17,(pick_lim (by decide : 0<17)).eventually d] with n b e _
  let k := (n/17).sqrt^2
  obtain ⟨x,y⟩ := square_pick (by decide : 0<17) b
  have h := bin_sum e (n:=n) (by omega) u v
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have w : (n:ℝ)^(s+1) ≤ (68:ℝ)^(s+1)*((k:ℝ)^s*k) := by
    have a : (n:ℝ) ≤ 68*k := by exact_mod_cast y
    have z : 0 < k := by unfold k; omega
    rw [←Real.rpow_add_one (by positivity),←Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) a (by linarith)
  apply le_trans (mul_le_mul_of_nonneg_left w (show 0 ≤ mass p q o n from measureReal_nonneg))
  rw [mul_comm ((68:ℝ)^_),←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)
lemma choose_window {c C : ℝ} (hc : 0<c) (hs : 0<s) :
    ∃ R J : ℕ, 0<R ∧ C*(1/2:ℝ)^J ≤ c/4 ∧ C ≤ c/4 * ((R:ℝ)^2)^s := by
  have t : Tendsto (fun n : ℕ => ((n:ℝ)^2)^s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨R,x,y⟩ := ((eventually_gt_atTop 0).and (t.eventually (eventually_ge_atTop (C/(c/4))))).exists
  have f := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).const_mul C
  obtain ⟨J,z⟩ := (f.eventually (gt_mem_nhds (by linarith : C*0<c/4))).exists
  exact ⟨R,J,x,z.le,(div_le_iff₀' (by positivity)).mp y⟩
end Corner.Duration

end
end
-- Source module LowerScale
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {o : Mark} {s : ℝ}
lemma down_of_bulk (d : UpperMass p q o s) (l : LowerMass p q o s) (hs : 0<s) :
    Down (mass p q o) s := by
  obtain ⟨M,C,u,v,d⟩ := d
  obtain ⟨c,hc,l⟩ := l
  obtain ⟨R,J,pr,a,r⟩ := choose_window (C:=C) hc hs
  let B := 16*R^2
  let D := 4*B
  let H := M*J
  let E := Real.exp (-(256*((D:ℝ)*H)))
  have ep : 0 < E := Real.exp_pos _
  refine ⟨E*(c/2)/(4*((D:ℝ)+1)),by positivity,?_⟩
  have bp : 0<B := by unfold B; positivity
  have t := pick_lim bp
  have f : Tendsto (fun i : ℕ => R*i) atTop atTop := by
    apply tendsto_atTop.2
    intro i
    filter_upwards [eventually_ge_atTop i] with j w
    exact w.trans (Nat.le_mul_of_pos_left j pr)
  filter_upwards [eventually_ge_atTop B,t.eventually d,t.eventually l,t.eventually (f.eventually d),
    t.eventually (eventually_ge_atTop (100*H+1))] with n b e y z g odd
  let k := (n/B).sqrt^2
  rw [mul_pow] at z
  obtain ⟨x,w⟩ := square_pick bp b
  have pk : 100*H+1 ≤ k := g.trans (Nat.le_self_pow (by decide) _)
  have m := bulk e y a z r pr (n:=n) (by rw [←mul_assoc]; exact x)
  have j := back_sum p q o odd (H:=H) (k:=k) (by omega) w (by omega)
  have i : (k:ℝ)^s*k ≤ (n:ℝ)^(s+1) := by
    have q : 0<k := by omega
    rw [←Real.rpow_add_one (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Nat.le_mul_of_pos_left k bp).trans x) (by linarith)
  have pn : 0<n := bp.trans_le b
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left i (show 0 ≤ mass p q o n from measureReal_nonneg)) (by positivity))
  change E * _ ≤ 4*((D:ℝ)+1)*k*mass p q o n at j
  change c/2 ≤ (law p q).real (⋃ m ∈ Finset.range (n+1), cells o m (highSet k H)) * (k:ℝ)^s at m
  linarith only [mul_le_mul_of_nonneg_left m ep.le,mul_le_mul_of_nonneg_right j (show 0 ≤ (k:ℝ)^s by positivity)]
#print axioms down_of_bulk
end Corner.Duration

end
end
-- Source module OriginMass
section



open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {w : Pattern} {s : Finset Site} {n h : ℕ}
lemma origin_record (l : Loop w s origin) (f : Frame s) :
    w ∈ cells none (diam f.lo f.hi) univ := by
  have t := l.pair f
  have v := t.2.2.1
  refine cell_mem.mpr ⟨(height w s origin f).toNat,mem_univ _,direction w s origin,f.lo,f.hi,?_,⟨?_,s,⟨⟨origin,l⟩,f,rfl,rfl⟩,?_⟩,rfl⟩
  · rw [Int.toNat_of_nonneg v.le]; exact t
  · simp [tag]
  · intro x e
    have : origin=x := Option.some.inj e
    subst x
    exact (l.mem _).mpr ⟨0,rfl⟩
lemma origin_info (e : w ∈ record none n h) :
    w ∈ atHeight origin h ∧ w ∈ exactDiam origin n ∧ ∀ k<n, w ∈ long origin k := by
  obtain ⟨d,a,c,t,⟨_,s,⟨⟨x,l⟩,f,rfl,rfl⟩,b⟩,rfl⟩ := e
  have g := l.change_base (b origin rfl)
  exact ⟨(g.atHeight_iff f h).mpr ((g.pair f).unique t).2,(g.exact_iff f _).mpr rfl,
    fun k v => (g.long_iff f k).mpr v⟩
lemma origin_eq (p q : Bias) : mass p q none = occupied p q := by
  funext n
  have eq : cells none n univ = exactDiam origin n := by
    ext w
    constructor
    · intro b
      obtain ⟨i,_,t⟩ := cell_mem.mp b
      exact (origin_info t).2.1
    · intro b
      have l := loop_of_finite ((finite_iff w origin).mpr ⟨n,b.2⟩)
      obtain ⟨f⟩ := l.frame
      rw [←(l.exact_iff f n).mp b]
      exact origin_record l f
  rw [mass,eq]; rfl
lemma origin_tail (p q : Bias) (k : ℕ) :
    (law p q).real (beyond none k univ) = tailProb p q k := by
  have hf : ∀ᵐ w ∂law p q, w ∈ allFinite :=
    ae_iff.mpr ((prob_compl_eq_zero_iff allFinite_meas).mpr (finite_loops p q))
  apply measureReal_congr
  filter_upwards [hf] with w g
  apply propext
  constructor
  · rintro ⟨n,u,b⟩
    obtain ⟨i,_,t⟩ := cell_mem.mp b
    exact (origin_info t).2.2 k u
  · intro b
    have l := loop_of_finite (g origin)
    obtain ⟨f⟩ := l.frame
    exact ⟨_,(l.long_iff f k).mp b,origin_record l f⟩
end Corner.Duration

end
end
-- Source module OriginDecay
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {M k : ℕ} {B C : ℝ}
lemma origin_bin (v : config p q B M) (pk : 0<k) (j : ℕ) :
    (law p q).real (beyond none (16*k) (narrow k M j)) ≤ 4*tailProb p q k*(1/2:ℝ)^j := by
  have t : 0 ≤ tailProb p q k := measureReal_nonneg
  by_cases a : j=0
  · subst j
    have sub : beyond none (16*k) (narrow k M 0) ⊆ beyond none k univ :=
      beyond_mono (by omega) fun _ _ _ => mem_univ _
    have h := measureReal_mono sub (measure_ne_top (law p q) _)
    rw [origin_tail] at h
    rw [pow_zero]; linarith
  let T := (k/(M*j)).sqrt
  have pm := v.2.1
  have pj : 0<M*j := Nat.mul_pos (by omega) (by omega)
  have ub (h : ℕ) (e : h ∈ narrow k M j) : h ≤ T := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le pj).mpr
    rw [show h*h*(M*j)=M*h^2*j by ring]; exact e.2
  by_cases g : (beyond none (16*k) (narrow k M j)).Nonempty
  · have u : 1 ≤ T := by
      obtain ⟨_,_,_,z⟩ := g
      obtain ⟨h,x,_⟩ := cell_mem.mp z
      exact x.1.trans_le (ub h x)
    have r : M*T^2*j ≤ k := by
      rw [show M*T^2*j=T*T*(M*j) by ring]
      exact (Nat.le_div_iff_mul_le pj).mp (Nat.sqrt_le _)
    have sub : beyond none (16*k) (narrow k M j) ⊆ long origin (16*k) ∩ shallow T := by
      rintro w ⟨n,b,z⟩
      obtain ⟨h,x,y⟩ := cell_mem.mp z
      exact ⟨(origin_info y).2.2 _ b,mem_iUnion₂.mpr
        ⟨h,Finset.mem_range.mpr (Nat.lt_succ_of_le (ub h x)),(origin_info y).1⟩⟩
    exact ((measureReal_mono sub (measure_ne_top _ _)).trans (thin_loop v pk u r)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))
  · rw [Set.not_nonempty_iff_eq_empty.mp g,measureReal_empty]; positivity
lemma origin_upper (p q : Bias) : UpperMass p q none gamma := by
  obtain ⟨B,M,v⟩ := config_exists p q
  obtain ⟨_,C,_,c,g⟩ := sharp_diameter p q
  have := v.2.1
  refine ⟨M,4*C,by omega,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,tendsto_pow_atTop (by decide : (2:ℕ)≠0) |>.eventually g] with L b t
  have x := (t trivial).2
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,le_div_iff₀ (by positivity)] at x
  intro j
  have h := origin_bin v (show 0<L^2 by positivity) j
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (↑(L^2):ℝ)^gamma by positivity),
    mul_le_mul_of_nonneg_right x (show 0 ≤ (1/2:ℝ)^j by positivity)]
end Corner.Duration

end
end
-- Source module OccupiedLaw
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
lemma origin_lower (p q : Bias) : LowerMass p q none gamma := by
  obtain ⟨c,_,hc,_,g⟩ := sharp_diameter p q
  refine ⟨c/(16:ℝ)^gamma,by positivity,?_⟩
  have t : Tendsto (fun L : ℕ => 16*L^2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with L u
    exact (u.trans (Nat.le_self_pow (by decide) _)).trans (Nat.le_mul_of_pos_left _ (by decide))
  filter_upwards [eventually_ge_atTop 1,t.eventually g] with L b z
  have x := (z trivial).1
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,div_le_iff₀ (by positivity),
    Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)] at x
  rw [origin_tail,div_le_iff₀ (by positivity)]
  linarith only [x]
lemma merge_scale {s : ℝ} {f : ℕ → ℝ} (d : Down f s) (u : Up f s) :
    Scale f (-(s+1)) Odd := by
  obtain ⟨c,x,i⟩ := d
  obtain ⟨C,y,j⟩ := u
  refine ⟨c,C,x,y,?_⟩
  filter_upwards [i,j] with n b e a
  exact ⟨b a,e a⟩
theorem occupied_law (p q : Bias) : Scale (occupied p q) (delta-5/2) Odd := by
  have v := origin_upper p q
  have h : 0<gamma := half_pos alpha_bounds.1
  rw [←origin_eq,show delta-5/2 = -(gamma+1) by unfold delta gamma; ring]
  exact merge_scale (down_of_bulk v (origin_lower p q) h) (up_of_decay v h)
#print axioms occupied_law
end Corner.Duration

end
end
-- Source module WindowSize
section


open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
def WideEnough (p q : Bias) (M : ℕ) := 0<M ∧ ∀ b d a, 9 ≤ M*flux (effective p q b d a)
lemma wide_exists (p q : Bias) : ∃ M, WideEnough p q M := by
  obtain ⟨M,t⟩ := exists_nat_gt (max (9/flux p.val) (9/flux q.val))
  have x := flux_pos p.property
  have y := flux_pos q.property
  obtain ⟨i,j⟩ := max_lt_iff.mp t
  have z := (div_lt_iff₀ x).mp i
  have w := (div_lt_iff₀ y).mp j
  refine ⟨M,?_,?_⟩
  · exact_mod_cast (show (0:ℝ)<M from lt_trans (by positivity) i)
  intro b d a
  have h (r : ℝ) : flux (1-r) = flux r := by unfold flux; ring
  unfold effective marginal
  split_ifs <;> first | exact z.le | exact w.le | rw [h]; exact z.le | rw [h]; exact w.le
variable {p q : Bias} {M k j h : ℕ} {H : ℤ}
lemma WideEnough.estimate (v : WideEnough p q M) (b : Bool) (d a : ℤ)
    (u : 0<h) (r : M*h^2*j ≤ k) (x : 0<H) (y : H ≤ h+1) :
    miss (effective p q b d a) H k 1 ≤ (1/2:ℝ)^j * resistance (effective p q b d a) 1 := by
  have hp := effective_ok p q b d a
  apply miss_decay hp x _ r (by omega) (by omega)
  have t : (H:ℝ) ≤ (h:ℝ)+1 := by exact_mod_cast y
  have l : (1:ℝ) ≤ h := by exact_mod_cast u
  have z : resistance (effective p q b d a) H ≤ 3*(h:ℝ) := by
    unfold resistance; split <;> linarith
  push_cast
  have f := pow_le_pow_left₀ (resistance_pos hp x).le z 2
  linarith only [f,mul_le_mul_of_nonneg_right (v.2 b d a) (sq_nonneg (h:ℝ))]
end Corner.Duration

end
end
-- Source module LateUp
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {M k j h : ℕ} {H d a : ℤ} {b : Bool}
lemma early_eq (hd : d=1 ∨ d= -1) (x : 0<H) (b : Bool) (a : ℤ) (t : ℕ) :
    early b d H a t = crest b d H a t := by
  ext w
  constructor
  · intro e
    obtain ⟨n,y⟩ := mem_iUnion.mp e
    exact (before_iff x y t).mpr (by omega)
  intro e
  induction t with
  | zero =>
    obtain ⟨j,l,r,u,_⟩ := (crest_at x 0).mp e
    have v := walk_step hd w b j
    rw [show j-1=a by omega] at v
    rw [show j=a+↑(1:ℕ) by omega] at u v
    exact mem_iUnion.mpr ⟨⟨1,by decide⟩,by change walk w d b (a+↑(1:ℕ)) = _; omega,
      fun i l r => by change i < a+↑(1:ℕ) at r; omega⟩
  | succ t ih =>
    by_cases g : w ∈ crest b d H a t
    · obtain ⟨n,y⟩ := mem_iUnion.mp (ih g)
      exact mem_iUnion.mpr ⟨⟨n.val,by omega⟩,y⟩
    exact mem_iUnion.mpr ⟨⟨t+2,by omega⟩,show w ∈ first b d H a (t+2) by
      rw [first_diff hd x]; exact ⟨e,g⟩⟩
lemma late_up (v : WideEnough p q M) (b : Bool) (a : ℤ) (hd : d=1 ∨ d= -1)
    (u : 0<h) (r : M*h^2*j ≤ k) :
    (law p q).real (slow b d h a k) ≤ (1/2:ℝ)^j * (law p q).real (excursionEvent b d h a) := by
  have x : (0:ℤ)<h := by omega
  have hp := effective_ok p q b d a
  have z := v.estimate b d a u r x (by omega)
  let P := effective p q b d a
  have t : flux P / resistance P h - P * success P h k 1 ≤ (1/2:ℝ)^j * (flux P / resistance P h) := by
    rw [←first_flux]
    have hr : 0 < resistance P h := resistance_pos hp x
    apply le_of_mul_le_mul_right _ hr
    change miss P h k 1 ≤ (1/2:ℝ)^j * resistance P 1 at z
    unfold miss at z
    have nz := (resistance_pos hp x).ne'
    have pn : 0<P := hp.1
    field_simp
    linarith only [mul_le_mul_of_nonneg_left z pn.le,z]
  have l : 0 ≤ ruin P (h+1) h := by
    rw [ruin,sub_nonneg,div_le_iff₀ (resistance_pos hp (by omega : (0:ℤ)<h+1)),one_mul]
    exact (resistance_inc hp (by omega : (h:ℤ)<h+1)).le
  rw [slow_formula p q b a k hd x,early_eq hd x,real_crest p q hd x,excursion_probability p q hd x,
    excursion_fact hp x,←sub_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right t l
end Corner.Duration

end
end
-- Source module LateDown
section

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

end
end
-- Source module LateAxis
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {M k j h : ℕ} {d a c H : ℤ} {b : Bool} {w : Pattern}
def late (b : Bool) (d H a : ℤ) (k : ℕ) :=
  slow b d H a k ∪ ⋃ n : Fin (k+2), first b d H a n ∩ delayed b d H (a+n) k
lemma late_meas (b : Bool) (d H a : ℤ) (k : ℕ) : MeasurableSet (late b d H a k) :=
  (slow_meas ..).union (MeasurableSet.iUnion fun _ =>
    (first_meas ..).inter ((fall_meas ..).diff (advance_meas ..)))
lemma late_dep (x : 0<H) (b : Bool) (d a : ℤ) (k : ℕ) : depends (late b d H a k) (band b) := by
  intro w v e
  rw [late,mem_union,mem_union,slow_dep b d H a k w v e,mem_iUnion,mem_iUnion]
  exact or_congr Iff.rfl (exists_congr fun n => and_congr
    (first_dep b d H a n w v (fun _ z => e z.1))
    (delayed_dep x b d (a+n) k w v (fun _ z => e z.1)))
lemma long_late (x : 0<H) (z : Exc (walk w d b) a c H) (t : a+2*(k:ℤ)+1<c) :
    w ∈ late b d H a k := by
  by_cases y : w ∈ early b d H a k
  · obtain ⟨n,v⟩ := mem_iUnion.mp y
    have e : w ∈ first b d H a n ∩ fall b d (H+1) (a+n) H := by
      rw [←first_fall x]; exact ⟨v,c,z⟩
    refine Or.inr (mem_iUnion.mpr ⟨n,v,e.2,?_⟩)
    intro g
    obtain ⟨i,u,r,l,_⟩ := (adv_desc x).mp g
    have := v.1
    have := first_pos x v
    have := z.2.2.1 i (by omega) (by omega)
    omega
  exact Or.inl ⟨⟨c,z⟩,y⟩
lemma late_bound (v : WideEnough p q M) (b : Bool) (a : ℤ) (hd : d=1 ∨ d= -1)
    (u : 0<h) (r : M*h^2*j ≤ k) :
    (law p q).real (late b d h a k) ≤ 2*(1/2:ℝ)^j * (law p q).real (excursionEvent b d h a) := by
  have x : (0:ℤ)<h := by omega
  let D (n : Fin (k+2)) := first b d h a n
  let E := excursionEvent b d h a
  let A (n : Fin (k+2)) := D n ∩ delayed b d h (a+n) k
  have est (n : Fin (k+2)) : (law p q).real (A n) ≤ (1/2:ℝ)^j*(law p q).real (D n ∩ E) := by
    have dis : Disjoint (pastLines b (a+n)) (futureLines b (a+n)) :=
      Set.disjoint_left.mpr fun _ s t => t.2.not_ge s.2
    unfold A D E
    rw [first_fall x,disjoint_factor p q (first_meas ..) (show MeasurableSet (delayed b d h (a+n) k) from (fall_meas ..).diff (advance_meas ..))
      (first_dep b d h a n) (delayed_dep x b d (a+n) k) dis,
      disjoint_factor p q (first_meas ..) (fall_meas ..) (first_dep b d h a n) (fall_dep b d (h+1) (a+n) h) dis,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (late_down v b _ hd u r) measureReal_nonneg
  have y := (event_sum p q (E:=fun n => D n ∩ E)
    (fun _ => (first_meas ..).inter (excursion_meas ..))
    (fun _ _ ne => disjoint_left.mpr fun _ i l => ne (Fin.ext (first_unique x i.1 l.1)))).tsum_eq
  rw [tsum_fintype,←iUnion_inter] at y
  have g := (measureReal_iUnion_fintype_le (μ:=law p q) A).trans (Finset.sum_le_sum fun n _ => est n)
  rw [←Finset.mul_sum,y] at g
  have t := g.trans (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) (by positivity))
  have z := measureReal_union_le (μ:=law p q) (slow b d h a k) (⋃ n, A n)
  change (law p q).real (late b d h a k) ≤ _ at z
  unfold E at t
  linarith only [z,t,late_up v b a hd u r]
end Corner.Duration

end
end
-- Source module PairTail
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {M k j h : ℕ} {d a : ℤ}
lemma axis_square (p q : Bias) (b : Bool) (a : ℤ) (hd : d=1 ∨ d= -1) (u : 0<h) :
    (law p q).real (excursionEvent b d h a) * (h:ℝ)^2 ≤ 16 := by
  by_cases y : h=1
  · subst h; simpa using (show (law p q).real (excursionEvent b d 1 a) ≤ 1 from measureReal_le_one).trans
      (by norm_num : (1:ℝ)≤16)
  rw [excursion_probability p q hd (by omega : (0:ℤ)<h)]
  let P := effective p q b d a
  have hp : 0<P ∧ P<1 := effective_ok ..
  have e : (2:ℝ) ≤ h := by exact_mod_cast (show 2≤h by omega)
  have r : (h:ℝ)/2 ≤ resistance P h := by
    unfold resistance; push_cast; split <;> linarith
  have x := resistance_pos hp (by omega : (0:ℤ)<h)
  have z := resistance_inc hp (by omega : (h:ℤ)<h+1)
  have t := x.trans z
  have f : flux P ≤ 2 := by unfold flux; nlinarith
  have g : resistance P (h+1)-resistance P h ≤ 2 := by
    rw [(resistance_diff P h).1]; unfold upProb; split <;> linarith
  have w := mul_le_mul f g (sub_nonneg.mpr z.le) (by norm_num)
  have l := mul_le_mul r (r.trans z.le) (by positivity) x.le
  change excursionMass P h * _ ≤ _
  unfold excursionMass
  field_simp
  linarith only [l,mul_le_mul_of_nonneg_right w (sq_nonneg (h:ℝ))]
def stripe (d : ℤ) (a : Bounds) (k h : ℕ) (b : Bool) :=
  late b d h (a b) k ∩ excursionEvent (!b) d h (a (!b))
lemma stripe_bound (v : WideEnough p q M) (b : Bool) (a : Bounds) (hd : d=1 ∨ d= -1)
    (u : 0<h) (r : M*h^2*j ≤ k) :
    (law p q).real (stripe d a k h b) * (h:ℝ)^4 ≤ 512*(1/2:ℝ)^j := by
  have dis : Disjoint (band b) (band (!b)) :=
    Set.disjoint_left.mpr fun i e f => (show b ≠ (!b) by cases b <;> decide) ((show i.1=b from e).symm.trans f)
  rw [stripe,disjoint_factor p q (late_meas ..) (excursion_meas ..)
    (late_dep (by omega : (0:ℤ)<h) b d _ _) (axis_dep (!b) d _ _) dis]
  have g := mul_le_mul_of_nonneg_right (late_bound v b (a b) hd u r) (sq_nonneg (h:ℝ))
  rw [mul_assoc (2*_)] at g
  have t := g.trans (mul_le_mul_of_nonneg_left (axis_square p q b (a b) hd u) (by positivity))
  have f := mul_le_mul t (axis_square p q (!b) (a (!b)) hd u)
    (mul_nonneg measureReal_nonneg (sq_nonneg _)) (by positivity)
  linarith only [f]
end Corner.Duration

end
end
-- Source module OneHeight
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {M k j h : ℕ}
lemma one_height (v : WideEnough p q M) (a : Bounds) (u : 0<h) (r : M*h^2*j ≤ k) :
    (law p q).real (beyond (some a) (16*k) {h}) * (h:ℝ)^4 ≤ 2048*(1/2:ℝ)^j := by
  let F (z : Bool × Bool) := stripe (if z.1 then 1 else -1) a k h z.2
  have sub : beyond (some a) (16*k) {h} ⊆ ⋃ z, F z := by
    rintro w ⟨n,b,t⟩
    obtain ⟨i,e,d,A,c,g,m,rfl⟩ := cell_mem.mp t
    obtain rfl : i=h := e
    obtain rfl := m.1 a rfl
    have s : ∃ l : Bool, d=if l then 1 else -1 := by
      rcases g.1 with f|f
      · exact ⟨true,f⟩
      · exact ⟨false,f⟩
    obtain ⟨l,rfl⟩ := s
    obtain ⟨y,z⟩ : ∃ y, A y+2*(k:ℤ)+1<c y := by
      unfold diam at b
      rcases lt_max_iff.mp b with x|x
      · exact ⟨true,by omega⟩
      · exact ⟨false,by omega⟩
    exact mem_iUnion.mpr ⟨(l,y),long_late (by omega) (g.2.2.2 y) z,_,g.2.2.2 (!y)⟩
  have z := mul_le_mul_of_nonneg_right ((measureReal_mono sub (measure_ne_top (law p q) _)).trans
    (measureReal_iUnion_fintype_le _)) (show 0 ≤ (h:ℝ)^4 by positivity)
  rw [Finset.sum_mul] at z
  apply le_trans z
  apply le_trans (Finset.sum_le_sum (g:=fun _ => 512*(1/2:ℝ)^j)
    (fun i _ => stripe_bound v i.2 a (d:=if i.1 then 1 else -1) (by split <;> simp) u r))
  rw [Finset.sum_const,nsmul_eq_mul]
  norm_num
  linarith
end Corner.Duration

end
end
-- Source module FourthPower
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
lemma square_discount (i : ℕ) : ((i:ℝ)+1)^2*(1/2:ℝ)^i ≤ 4 := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    by_cases t : i<2
    · interval_cases i <;> norm_num
    have u : (2:ℝ) ≤ i := by exact_mod_cast le_of_not_gt t
    have f : ((i:ℝ)+1+1)^2 ≤ 2*((i:ℝ)+1)^2 := by nlinarith
    rw [pow_succ (1/2:ℝ)]; push_cast
    linarith only [ih,mul_le_mul_of_nonneg_right f (show 0 ≤ (1/2:ℝ)^i by positivity)]
lemma quartic_shift {L h M i : ℕ} (v : 0<M) (g : L^2 < 2*M*h^2*(i+1)) :
    ((L:ℝ)+h)^4 ≤ (6*(M:ℝ))^2*(h:ℝ)^4*((i:ℝ)+1)^2 := by
  have a : (1:ℝ) ≤ M := by exact_mod_cast v
  have b : (L:ℝ)^2 ≤ 2*M*(h:ℝ)^2*((i:ℝ)+1) := by exact_mod_cast g.le
  have w : (h:ℝ)^2 ≤ M*(h:ℝ)^2*((i:ℝ)+1) := by
    nlinarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (h:ℝ)),
      show 0 ≤ (M:ℝ)*h^2*i by positivity]
  have y : ((L:ℝ)+h)^2 ≤ 6*M*(h:ℝ)^2*((i:ℝ)+1) := by
    linarith only [sq_nonneg ((L:ℝ)-h),b,w]
  exact (show ((L:ℝ)+h)^4 = (((L:ℝ)+h)^2)^2 by ring).trans_le
    ((pow_le_pow_left₀ (sq_nonneg _) y 2).trans_eq (by ring))
def quarticCost (M : ℕ) := (6*(M:ℝ))^2*2048*4
lemma fourth_bound {p q : Bias} {M j L h : ℕ} (v : WideEnough p q M) (a : Bounds)
    (u : 0<h) (r : 2*M*h^2*j ≤ L^2) :
    (law p q).real (beyond (some a) (16*L^2) {h}) * ((L:ℝ)+h)^4 ≤ quarticCost M * (1/2:ℝ)^j := by
  let i := L^2/(2*M*h^2)
  have m := v.1
  have e : M*h^2*(j+i) ≤ L^2 := by
    have z : 2*M*h^2*i ≤ L^2 := Nat.mul_div_le _ _
    linarith only [r,z]
  have g := one_height v a u e
  rw [pow_add] at g
  apply le_trans (mul_le_mul_of_nonneg_left (quartic_shift m (Nat.lt_mul_div_succ (L^2) (by positivity)))
    measureReal_nonneg)
  change _ * ((6*(M:ℝ))^2*(h:ℝ)^4*((i:ℝ)+1)^2) ≤ _
  unfold quarticCost
  linarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ (6*(M:ℝ))^2*((i:ℝ)+1)^2 by positivity),
    mul_le_mul_of_nonneg_left (square_discount i) (show 0 ≤ (6*(M:ℝ))^2*2048*(1/2:ℝ)^j by positivity)]
end Corner.Duration

end
end
-- Source module QuarticSum
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
lemma quartic_step {x : ℝ} (u : 0<x) :
    1/(x+1)^4 ≤ 1/x^3 - 1/(x+1)^3 := by
  field_simp
  ring_nf
  linarith [sq_nonneg x,show 0 ≤ x^3 by positivity]
lemma quartic_sum {L : ℕ} (u : 0<L) {C : ℝ} (v : 0<C) (p q : Bias)
    (F : ℕ → Set Pattern)
    (h : ∀ i, (law p q).real (F i) * ((L:ℝ)+↑(i+1))^4 ≤ C) :
    (law p q).real (⋃ i, F i) * (L:ℝ)^3 ≤ C := by
  let A (N : ℕ) := ⋃ i ∈ Finset.range N, F i
  have m : Monotone A := by
    intro i j z w g
    obtain ⟨l,b,a⟩ := mem_iUnion₂.mp g
    exact mem_iUnion₂.mpr ⟨l,Finset.range_mono z b,a⟩
  have e : (⋃ i, F i) = ⋃ n, A n := by
    ext w
    simp only [A,mem_iUnion,Finset.mem_range]
    exact ⟨fun ⟨i,t⟩ => ⟨i+1,i,by omega,t⟩,fun ⟨_,i,_,t⟩ => ⟨i,t⟩⟩
  rw [e]
  have t : Tendsto (fun n => (law p q).real (A n)) atTop (nhds ((law p q).real (⋃ n, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop m)
  apply le_of_tendsto (t.mul_const _) (Eventually.of_forall _)
  intro n
  let f (i : ℕ) := C*(1/((L:ℝ)+i)^3)
  have b (i : ℕ) : (law p q).real (F i) ≤ f i - f (i+1) := by
    have y := (le_div_iff₀ (by positivity)).mpr (h i)
    unfold f
    rw [←mul_sub]
    push_cast at y ⊢
    rw [←add_assoc] at y ⊢
    exact y.trans (by simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_left (quartic_step (show 0<(L:ℝ)+i by positivity)) v.le)
  have w := (measureReal_biUnion_finset_le (μ:=law p q) (Finset.range n) F).trans
    (Finset.sum_le_sum fun i _ => b i)
  rw [Finset.sum_range_sub'] at w
  apply (le_div_iff₀ (by positivity)).mp
  exact (w.trans (sub_le_self _ (show 0 ≤ f n by unfold f; positivity))).trans_eq
    (by simp [f,div_eq_mul_inv])
end Corner.Duration

end
end
-- Source module CornerUpper
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
lemma square_cube (L : ℕ) : (↑(L^2):ℝ)^(3/2:ℝ)=(L:ℝ)^3 := by
  rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity),show (↑(2:ℕ):ℝ)*(3/2)=↑(3:ℕ) by norm_num,
    Real.rpow_natCast]
theorem corner_upper (p q : Bias) (a : Bounds) : UpperMass p q (some a) (3/2) := by
  obtain ⟨M,v⟩ := wide_exists p q
  have m := v.1
  have c : 0 < quarticCost M := by unfold quarticCost; positivity
  refine ⟨2*M,quarticCost M,by positivity,c,?_⟩
  filter_upwards [eventually_gt_atTop 0] with L l j
  let S := narrow (L^2) (2*M) j
  let F := fun i : ℕ => beyond (some a) (16*L^2) (S ∩ {i+1})
  have e : beyond (some a) (16*L^2) S ⊆ ⋃ i, F i := by
    rintro w ⟨n,t,b⟩
    obtain ⟨h,g,z⟩ := cell_mem.mp b
    have := g.1
    exact mem_iUnion.mpr ⟨h-1,n,t,cell_mem.mpr ⟨h,⟨g,show h=h-1+1 by omega⟩,z⟩⟩
  rw [square_cube]
  apply le_trans (mul_le_mul_of_nonneg_right (measureReal_mono e (measure_ne_top _ _)) (by positivity))
  apply quartic_sum l (by positivity)
  intro i
  by_cases t : i+1 ∈ S
  · exact le_trans (mul_le_mul_of_nonneg_right (measureReal_mono
      (beyond_mono le_rfl fun _ g _ => g.2) (measure_ne_top _ _)) (by positivity))
      (fourth_bound v a t.1 t.2)
  have y : F i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro w ⟨n,b,g⟩
    obtain ⟨h,⟨x,r⟩,_⟩ := cell_mem.mp g
    exact t ((show h=i+1 from r) ▸ x)
  rw [y,measureReal_empty,zero_mul]; positivity
#print axioms corner_upper
end Corner.Duration

end
end
-- Source module HighChoice
section



open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
def choiceAt (n : ℕ) := slow true 1 (tall n) 0 (spanTime n) ∩
  slow false 1 (tall n) 0 (spanTime n)
lemma choice_price (p q : Bias) {n : ℕ} (u : 0<n) :
    retain p * retain q ≤ (n:ℝ)^4 * (law p q).real (choiceAt n) := by
  let z : Fin (n^2) × Fin (n^2) := (⟨0,by positivity⟩,⟨0,by positivity⟩)
  simpa [selected,z,startAt,choiceAt] using select_lower p q u z
lemma choice_record {w : Pattern} {n : ℕ} (u : 0<n) (e : w ∈ choiceAt n) :
    ∃ m, spanTime n < m ∧ w ∈ record (some 0) m (tall n) := by
  have h : (0:ℤ)<tall n := by unfold tall; positivity
  have v : compatible 1 0 (tall n) := by simp [compatible,tall]; omega
  have g : w ∈ loopAt 1 (tall n) 0 := by
    rw [loopAt_eq (Or.inl rfl) h v]
    exact ⟨e.1.1,e.2.1⟩
  obtain ⟨c,z⟩ := (loopAt_iff ..).mp g
  obtain ⟨s,x⟩ := z.exists_spanning
  refine ⟨diam 0 c,?_,1,0,c,z,⟨by simp [tag],s,x,by simp [Cut.seen,root]⟩,rfl⟩
  have r := slow_length h e.1 (z.2.2.2 true)
  apply lt_of_lt_of_le _ (le_max_left _ _)
  simp only [Pi.zero_apply]; omega
lemma choices_disjoint {i j : ℕ} (u : 0 < i) (v : 0<j) (ne : i≠j) :
    Disjoint (choiceAt i) (choiceAt j) := by
  apply disjoint_left.mpr
  intro w x y
  obtain ⟨_,_,g⟩ := choice_record u x
  obtain ⟨_,_,f⟩ := choice_record v y
  have t := (record_unique g f).2
  unfold tall at t
  omega
end Corner.Duration

end
end
-- Source module CornerLower
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
theorem corner_lower (p q : Bias) : LowerMass p q (some 0) (3/2) := by
  have x := retain_pos p
  have y := retain_pos q
  refine ⟨retain p * retain q/81,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with L l
  let F (i : ℕ) := choiceAt (2*L+i)
  have dis : (↑(Finset.range L) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ ne
    exact choices_disjoint (by omega) (by omega) (by omega)
  have b : (⋃ i ∈ Finset.range L, F i) ⊆ beyond (some 0) (16*L^2) univ := by
    intro w e
    obtain ⟨i,_,t⟩ := mem_iUnion₂.mp e
    obtain ⟨n,g,z⟩ := choice_record (n:=2*L+i) (by omega) t
    exact ⟨n,lt_of_le_of_lt (by unfold spanTime; nlinarith [Nat.zero_le (L*i)]) g,cell_mem.mpr ⟨_,mem_univ _,z⟩⟩
  have a := measureReal_mono b (measure_ne_top (law p q) _)
  rw [measureReal_biUnion_finset dis (fun _ _ => (slow_meas ..).inter (slow_meas ..))] at a
  have g (i : ℕ) (e : i ∈ Finset.range L) :
      retain p * retain q ≤ (3*(L:ℝ))^4 * (law p q).real (F i) := by
    have r : (↑(2*L+i):ℝ) ≤ 3*(L:ℝ) := by
      exact_mod_cast (show 2*L+i ≤ 3*L by have := Finset.mem_range.mp e; omega)
    exact (choice_price p q (n:=2*L+i) (by omega)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r 4) measureReal_nonneg)
  have t := Finset.sum_le_sum g
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,←Finset.mul_sum] at t
  rw [square_cube,div_le_iff₀ (by norm_num : (0:ℝ)<81)]
  apply le_of_mul_le_mul_left _ (show 0<(L:ℝ) by positivity)
  linarith only [t.trans (mul_le_mul_of_nonneg_left a (by positivity))]
#print axioms corner_lower
end Corner.Duration

end
end
-- Source module TrafficBox
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
def baseAt (y : Site) : Bounds := fun b => (view b y).1 - 1
variable {n : ℕ} {w : Pattern} {x y : Site} {s : Finset Site}
lemma base_lower (f : Frame s) : f.lo=baseAt (lower f) := by
  funext b; cases b <;> simp [baseAt,lower,view]
lemma lower_base (f : Frame s) (e : f.lo=baseAt y) : lower f=y := by
  simp [lower,e,baseAt,view]
lemma traffic_pair (e : w ∈ traffic n x y) :
    ∃ (r : Finset Site) (f : Frame r), Loop w r x ∧ f.lo=baseAt y ∧ diam f.lo f.hi=n := by
  have l := loop_of_finite ((finite_iff w x).mpr ⟨n,e.1.2⟩)
  obtain ⟨f⟩ := l.frame
  exact ⟨_,f,l,(base_lower f).trans (congrArg baseAt (anchor_unique (l.anchor f) e.2)),(l.exact_iff f n).mp e.1⟩
lemma base_marked (l : Loop w s x) (f : Frame s) :
    marked (some f.lo) w f.lo f.hi :=
  ⟨by simp [tag],s,⟨⟨x,l⟩,f,rfl,rfl⟩,by simp [Cut.seen,root]⟩
lemma traffic_cell (e : w ∈ traffic n x y) : w ∈ cells (some (baseAt y)) n univ := by
  obtain ⟨r,f,l,g,t⟩ := traffic_pair e
  have u := l.pair f
  have k := u.2.2.1
  rw [←g,←t]
  refine cell_mem.mpr ⟨(height w r x f).toNat,mem_univ _,direction w r x,f.lo,f.hi,?_,base_marked l f,rfl⟩
  rwa [Int.toNat_of_nonneg k.le]
lemma traffic_loop (l : Loop w s x) (f : Frame s) (g : f.lo=baseAt y)
    (t : diam f.lo f.hi=n) (z : Site) : w ∈ traffic n z y ↔ z ∈ s := by
  constructor
  · intro e
    obtain ⟨r,i,u,a,b⟩ := traffic_pair e
    have j := g.trans a.symm
    have k := base_marked u i
    rw [←j] at k
    have h := base_marked l f
    have ii := u.pair i
    rw [←j] at ii
    obtain ⟨_,e,_,_⟩ := mark_unique (l.pair f) ii h k
    have v : Spans w f.lo f.hi r := ⟨⟨z,u⟩,i,j.symm,e.symm⟩
    have eq := (l.pair f).spanning.unique v (show Spans w f.lo f.hi s from ⟨⟨x,l⟩,f,rfl,rfl⟩)
    rw [←eq]
    exact (u.mem _).mpr (self ..)
  · intro e
    have u := l.change_base e
    exact ⟨(u.exact_iff f n).mpr t,by rw [←lower_base f g]; exact u.anchor f⟩
end Corner.Duration

end
end
-- Source module UnitWeight
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
def ticket (n : ℕ) (y r : Site) : Pattern → ℝ :=
  (traffic n (y+r) y).indicator (fun w => ((size w (y+r):ℝ)⁻¹))
lemma ticket_unit (n : ℕ) (y : Site) (w : Pattern) :
    ∑ r ∈ offsets n, ticket n y r w = (cells (some (baseAt y)) n univ).indicator 1 w := by
  classical
  by_cases z : w ∈ cells (some (baseAt y)) n univ
  · rw [indicator_of_mem z,Pi.one_apply]
    obtain ⟨h,_,d,a,c,g,⟨u,s,⟨⟨x,l⟩,f,rfl,rfl⟩,_⟩,t⟩ := cell_mem.mp z
    have v := traffic_loop l f (u _ rfl) t
    have e (r : Site) (k : y+r ∈ s) : ticket n y r w = (s.card:ℝ)⁻¹ := by
      rw [ticket,indicator_of_mem ((v _).mpr k),size,show component w (y+r)=↑s from
        Set.ext fun i => ((l.change_base k).mem i).symm,Set.ncard_coe_finset]
    have a : (∑ r ∈ offsets n, ticket n y r w) =
        ∑ r ∈ (offsets n).filter (fun r => y+r ∈ s), ticket n y r w := by
      symm
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro r b m
      exact indicator_of_notMem (fun h => m (Finset.mem_filter.mpr ⟨b,(v _).mp h⟩)) _
    rw [a]
    have p : 0 < s.card := Finset.card_pos.mpr ⟨x,(l.mem _).mpr (self ..)⟩
    have b : (∑ _i ∈ s, (s.card:ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
    refine Eq.trans ?_ b
    apply Finset.sum_bij (fun r _ => y+r)
    · exact fun _ b => (Finset.mem_filter.mp b).2
    · exact fun _ _ _ _ g => add_left_cancel g
    · intro i hi
      exact ⟨i-y,Finset.mem_filter.mpr ⟨traffic_offset ((v i).mpr hi),by simpa⟩,by simp⟩
    · exact fun _ b => e _ (Finset.mem_filter.mp b).2
  · rw [indicator_of_notMem z]
    exact Finset.sum_eq_zero fun _ _ => indicator_of_notMem (fun t => z (traffic_cell t)) _
end Corner.Duration

end
end
-- Source module MassBalance
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
lemma ticket_integrable (p q : Bias) (n : ℕ) (y r : Site) :
    Integrable (ticket n y r) (law p q) := by
  apply Integrable.indicator _ (traffic_meas ..)
  have m : Measurable (fun w => ((size w (y+r):ℝ)⁻¹)) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ)⁻¹)).comp (size_meas _)
  apply (integrable_const (μ:=law p q) (1:ℝ)).mono' m.aestronglyMeasurable
  apply Eventually.of_forall
  intro w
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases e : size w (y+r)=0
  · simp [e]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ size w (y+r) by omega))
lemma mass_balance (p q : Bias) (n : ℕ) :
    ∑ y ∈ offsets 1, mass p q (some (baseAt y)) n = 4*intensity p q n := by
  rw [←count_intensity,incoming]
  apply Finset.sum_congr rfl
  intro y _
  rw [mass,←integral_indicator_one (cells_meas ..)]
  simp_rw [←ticket_unit]
  rw [integral_finsetSum _ (fun _ _ => ticket_integrable ..)]
  apply Finset.sum_congr rfl
  intro r _
  rw [ticket,integral_indicator (traffic_meas ..)]
  rfl
#print axioms mass_balance
end Corner.Duration

end
end
-- Source module IntensityLaw
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
lemma intensity_lower (p q : Bias) : Down (intensity p q) (3/2) := by
  obtain ⟨c,x,g⟩ := down_of_bulk (corner_upper p q 0) (corner_lower p q) (by norm_num)
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [g] with n h a
  have t : ((1,1):Site) ∈ offsets 1 := by simp [offsets,Prod.le_def]
  have b := Finset.single_le_sum (f:=fun y => mass p q (some (baseAt y)) n)
    (fun _ _ => measureReal_nonneg) t
  rw [mass_balance,show baseAt (1,1)=0 by funext i; cases i <;> simp [baseAt,view]] at b
  linarith only [b,h a]
lemma intensity_upper (p q : Bias) : Up (intensity p q) (3/2) := by
  have v (y : Site) := up_of_decay (corner_upper p q (baseAt y)) (by norm_num)
  unfold Up at v
  choose C u e using v
  have s : 0 < ∑ y ∈ offsets 1, C y :=
    Finset.sum_pos (fun i _ => u i) ⟨(1,1),by simp [offsets,Prod.le_def]⟩
  refine ⟨(∑ y ∈ offsets 1, C y)/4,by positivity,?_⟩
  have g := (eventually_all_finset (offsets 1)).mpr (fun i _ => e i)
  filter_upwards [g] with n h a
  have t := Finset.sum_le_sum fun i b => h i b a
  rw [mass_balance,←Finset.sum_mul] at t
  linarith only [t]
theorem intensity_law (p q : Bias) : Scale (intensity p q) (-5/2) Odd := by
  rw [show (-5:ℝ)/2 = -(3/2+1) by norm_num]
  exact merge_scale (intensity_lower p q) (intensity_upper p q)
#print axioms intensity_law
end Corner.Duration

end
end
-- Source module Full
section


namespace Corner
/-- Both exponents for arbitrary fixed biases in the open unit interval. -/
theorem full (p q : Bias) : Result p q :=
  reduce_to_local (Duration.occupied_law p q) (Duration.intensity_law p q)
#print full
#print axioms full
end Corner


end
-- Source module Explicit
section

open Set MeasureTheory Filter
noncomputable section
namespace Corner
/-- Two-sided bounds with the radicals written out, using the actual infinite product law. -/
theorem exponents (p q : Bias) :
    law p q {w | ∀ x, (component w x).Finite} = 1 ∧
    Scale (fun n => (law p q).real (long origin n)) (-((5-Real.sqrt 17)/4)) (fun _ => True) ∧
    Scale (fun n => (law p q).real (exactDiam origin n) /
      (∫ w in exactDiam origin n, ((↑(component w origin).ncard : ℝ)⁻¹) ∂law p q))
        ((1+Real.sqrt 17)/4) Odd := by
  rw [←gamma_value,←delta_value]
  exact Corner.full p q
#print axioms exponents
end Corner

end
end

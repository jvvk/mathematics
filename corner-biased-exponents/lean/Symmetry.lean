import Target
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


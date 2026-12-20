import Model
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


import Windows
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

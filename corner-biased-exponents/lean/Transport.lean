import Anchor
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

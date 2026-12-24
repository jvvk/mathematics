import SawBound.Strips
open scoped ENNReal
open Finset
noncomputable section
namespace SawBound
variable {l r : Side} {d : ℕ}

def untilCut (s n : ℕ) (P : Block l r d → Prop)
    (Q : Block l r d → ℕ → Prop) (b : Block l r d) :=
  P b ∧ ∀ i, s ≤ i → i < n → ¬ Q b i

def hit (s i : ℕ) (P : Block l r d → Prop)
    (Q : Block l r d → ℕ → Prop) (b : Block l r d) :=
  untilCut s i P Q b ∧ Q b i

theorem indicator_weigh (x : E) (P : Block l r d → Prop) :
    weigh x P = ∑' b, Set.indicator {b | P b} (fun b => x ^ cost b) b :=
  tsum_subtype {b | P b} (fun b => x ^ cost b)

theorem partition_first (x : E) (s n : ℕ) (P : Block l r d → Prop)
    (Q : Block l r d → ℕ → Prop) :
    weigh x P = weigh x (untilCut s n P Q) + ∑ i ∈ Ico s n, weigh x (hit s i P Q) := by
  by_cases h : s ≤ n
  · induction n, h using Nat.le_induction with
    | base =>
      rw [Ico_self, sum_empty, add_zero]
      apply congrArg (weigh x)
      funext b
      exact propext ⟨fun a => ⟨a,fun i hi hi' => by omega⟩,And.left⟩
    | succ n hn ih =>
      have step : weigh x (untilCut s n P Q) =
          weigh x (untilCut s (n+1) P Q) + weigh x (hit s n P Q) := by
        rw [indicator_weigh, indicator_weigh, indicator_weigh, ← tsum_add]
        apply tsum_congr
        intro b
        have e : untilCut s (n+1) P Q b ↔ untilCut s n P Q b ∧ ¬ Q b n := by
          constructor
          · exact fun h => ⟨⟨h.1, fun i a c => h.2 i a (by omega)⟩, h.2 n hn (by omega)⟩
          · rintro ⟨⟨a,c⟩,e⟩
            exact ⟨a,fun i h1 h2 => if h : i = n then h.symm ▸ e else c i h1 (by omega)⟩
        simp only [Set.indicator,Set.mem_ofPred_eq]
        unfold hit
        split_ifs <;> (try simp only [zero_add,add_zero]) <;> tauto
      rw [sum_Ico_succ_top hn, ih, step, add_assoc, add_comm (weigh x (hit s n P Q))]
  · have e : untilCut s n P Q = P := by
      funext b
      exact propext ⟨And.left, fun a => ⟨a, fun i hi hi' => by omega⟩⟩
    rw [e,Ico_eq_empty_of_le (by omega : n ≤ s), sum_empty, add_zero]

-- The remaining geometric obligations are local bijections at one cut.
-- No numerical or series bounds are included in them.
abbrev AcrossOne (l r : Side) (d i : ℕ) :=
  {b : Block l none i // clean b} × {b : Block none r (d-i) // True}

abbrev AcrossThree (l r : Side) (d s i : ℕ) :=
  Σ p : Port, {b : Block l (some p) i // clean b ∧ avoid s i b} ×
    {b : Block (some p) r (d-i) // clean b}

def SingleCuts : Prop := ∀ (l r : Side) (d i : ℕ), 1 ≤ i → i < d →
  ∃ e : {b : Block l r d // hit 1 i (fun _ => True) single b} ≃ AcrossOne l r d i,
    ∀ b, cost b.val = cost (e b).1.val + cost (e b).2.val

def TripleCuts : Prop := ∀ (l r : Side) (d s i : ℕ), 1 ≤ s → s ≤ i → i < d →
  ∃ e : {b : Block l r d // hit s i clean triple b} ≃ AcrossThree l r d s i,
    ∀ b, cost b.val = cost (e b).2.1.val + cost (e b).2.2.val

theorem split_single (g : SingleCuts) (x : E) (l r : Side) (d : ℕ) :
    raw x l r d = free x l r d + ∑ i ∈ Ico 1 d, free x l none i * raw x none r (d-i) := by
  unfold raw
  rw [partition_first x 1 d _ single]
  congr 1
  · apply congrArg (weigh x)
    funext b
    simp [untilCut, clean]
  apply sum_congr rfl
  intro i hi
  obtain ⟨e,he⟩ := g l r d i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
  let f := fun a : AcrossOne l r d i => x ^ cost a.1.val * x ^ cost a.2.val
  calc
    _ = ∑' b, f (e b) := tsum_congr fun b => by rw [he,pow_add]
    _ = ∑' a, f a := e.tsum_eq _
    _ = _ := by
      rw [tsum_prod']
      simp only [f, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, free, weigh]

theorem split_seam (g : TripleCuts) (x : E) (l r : Side) (d s n : ℕ)
    (hs : 1 ≤ s) (hn : n ≤ d) :
    free x l r d = weigh x (fun b : Block l r d => clean b ∧ avoid s n b) +
    ∑ i ∈ Ico s n, ∑ p : Port, first x s l (some p) i * free x (some p) r (d-i) := by
  rw [free, partition_first x s n _ triple]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro i hi
  obtain ⟨e,he⟩ := g l r d s i hs (mem_Ico.mp hi).1 (lt_of_lt_of_le (mem_Ico.mp hi).2 hn)
  let f := fun a : AcrossThree l r d s i => x ^ cost a.2.1.val * x ^ cost a.2.2.val
  calc
    _ = ∑' b, f (e b) := tsum_congr fun b => by rw [he,pow_add]
    _ = ∑' a, f a := e.tsum_eq _
    _ = _ := by
      rw [tsum_sigma',tsum_fintype]
      apply sum_congr rfl
      intro p _
      rw [tsum_prod']
      simp only [f, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, first, free, weigh]

-- (1)-(4) in additive form, also valid with infinite weights.
theorem eq1B (g : SingleCuts) (x : E) (d : ℕ) :
    B x d = I x d + ∑ i ∈ Ico 1 d, I x i * B x (d-i) := split_single g x none none d
theorem eq1C (g : SingleCuts) (x : E) (d : ℕ) (p : Port) :
    C x d p = F x d p + ∑ i ∈ Ico 1 d, I x i * C x (d-i) p := split_single g x none (some p) d
theorem eq2 (g : SingleCuts) (x : E) (d : ℕ) (p q : Port) :
    A x d p q = T x d p q + ∑ i ∈ Ico 1 d, suffixMass x i p * C x (d-i) q :=
  split_single g x (some p) (some q) d
theorem eq3 (g : TripleCuts) (x : E) (d : ℕ) (p q : Port) :
    T x d p q = K x d p q + ∑ i ∈ Ico 1 d, ∑ a, K x i p a * T x (d-i) a q :=
  split_seam g x (some p) (some q) d 1 d le_rfl le_rfl
theorem eq4 (g : TripleCuts) (x : E) (d : ℕ) (p : Port) :
    F x d p = V x d p + ∑ i ∈ Ico 7 d, ∑ a, V x i a * T x (d-i) a p :=
  split_seam g x none (some p) d 7 d (by decide) le_rfl
end SawBound

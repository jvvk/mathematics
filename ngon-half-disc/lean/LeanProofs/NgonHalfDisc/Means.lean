import LeanProofs.NgonHalfDisc.Approx
noncomputable section
open MeasureTheory Real Set Filter Topology Classical
namespace Ngon.Series
def M (k : ℕ) := (k:ℝ)+1
def t (k : ℕ) := 1/M k
lemma M_one (k : ℕ) : 1 ≤ M k := by simp [M]
lemma M_pos (k : ℕ) : 0 < M k := zero_lt_one.trans_le (M_one k)
lemma t_pos (k : ℕ) : 0 < t k := one_div_pos.mpr (M_pos k)
lemma t_zero : Tendsto t atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).const_div_atTop 1

def up : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | j+1 => fun u => up j u * (1+j*u)
def down : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | j+1 => fun u => (1-j*u) * down j u
lemma up_spec (j : ℕ) : AnalyticAt ℝ (up j) 0 ∧ up j 0 = 1 := by
  induction j with
  | zero => simp [up,analyticAt_const]
  | succ j ih =>
    rw [up]
    constructor
    · exact ih.1.fun_mul (by fun_prop)
    · simp [ih.2]
lemma down_spec (j : ℕ) : AnalyticAt ℝ (down j) 0 := by
  induction j with
  | zero => exact analyticAt_const
  | succ j ih => rw [down]; exact AnalyticAt.fun_mul (by fun_prop) ih

lemma up_eval (k j : ℕ) : up j (t k) = den k j / M k^j := by
  induction j with
  | zero => simp [up,den]
  | succ j ih =>
    simp only [up,ih,den,pow_succ]
    unfold t M
    field_simp; ring

lemma down_eval (k j : ℕ) (h : j ≤ k+1) :
    down j (t k) = (↑((k+1).descFactorial j) : ℝ) / M k^j := by
  induction j with
  | zero => simp [down]
  | succ j ih =>
    simp only [down,ih (by omega),Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega : j ≤ k+1),pow_succ]
    unfold t M
    push_cast
    field_simp

def Rep (f : ℕ → ℝ) := ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ k in atTop, f k = g (t k)
def avg (f : Fam) (k : ℕ) := ∫ y, f k y ∂law k
def word {h : ℕ} (e : Fin h → ℕ) : Fam := fun _ y => ∏ i, S (e i+1) y
local instance (h : ℕ) : Fintype (Setoid (Fin h)) := partitions h

lemma word_rep {h : ℕ} (e : Fin h → ℕ) : Rep (avg (word e)) := by
  let d := fun i => e i+1
  let D := ∑ i, d i
  let b := fun s : Setoid (Fin h) => Fintype.card (Quotient s)
  have hb (s) : b s ≤ h := by simpa [b] using Fintype.card_quotient_le s
  have hd : h ≤ D := by simp [D,d,Finset.sum_add_distrib]
  let g := fun (s : Setoid (Fin h)) (x : ℝ) =>
    x^(D-b s)*down (b s) x*blockFactor d s
  refine ⟨fun x => (∑ s, g s x)/up D x,?_,?_⟩
  · apply AnalyticAt.fun_div _ (up_spec D).1 (by rw [(up_spec D).2]; norm_num)
    apply Finset.analyticAt_fun_sum
    intro s _
    exact ((show AnalyticAt ℝ (fun x : ℝ => x^(D-b s)) 0 by fun_prop).fun_mul
      (down_spec _)).fun_mul analyticAt_const
  filter_upwards [eventually_ge_atTop h] with k hk
  have hm := M_pos k
  change (∫ y, ∏ i, S (d i) y ∂law k) = _
  rw [partition_formula,up_eval]
  have he (s) : g s (t k) =
      ((↑((k+1).descFactorial (b s)):ℝ)*blockFactor d s) / M k^D := by
    unfold g
    rw [down_eval _ _ ((hb _).trans (by omega))]
    unfold t
    have hp : M k^D = M k^(D-b s)*M k^(b s) := by
      rw [← pow_add,Nat.sub_add_cancel ((hb s).trans hd)]
    rw [hp,div_pow,one_pow]
    field_simp
  simp_rw [he]
  rw [← Finset.sum_div,div_div_div_cancel_right₀ (pow_ne_zero _ hm.ne')]

lemma Poly.cont {f : Fam} (h : Poly f) (k : ℕ) : Continuous (f k) := by
  induction h with
  | const => exact continuous_const
  | add _ _ ih jh => exact ih.add jh
  | times j _ ih => exact (continuous_S _).mul ih

lemma Poly.integrable {f : Fam} (h : Poly f) (k : ℕ) : Integrable (f k) (law k) := by
  obtain ⟨c,_,hc⟩ := h.bound
  apply (integrable_const c).mono' (h.cont k).aestronglyMeasurable
  filter_upwards [ae_simplex] with y hy
  simpa [Real.norm_eq_abs] using hc k y hy

lemma word_poly {h : ℕ} (e : Fin h → ℕ) : Poly (word e) := by
  induction h with
  | zero =>
    rw [show word e = cn 1 by ext; simp [word,cn]]
    exact .const _
  | succ h ih =>
    rw [show word e = ps (e 0)*word (fun i : Fin h => e i.succ) by
      ext; simp only [word,ps,Pi.mul_apply,Fin.prod_univ_succ (n := h)]]
    exact (ih _).times _

theorem poly_rep {f : Fam} (hf : Poly f) : Rep (avg f) := by
  suffices ∀ h, ∀ e : Fin h → ℕ, Rep (avg (f*word e)) by
    simpa [show word (fun _ : Fin 0 => 0) = 1 by ext; simp [word]] using
      this 0 (fun _ => 0)
  induction hf with
  | const a =>
    intro h e
    obtain ⟨g,hg,he⟩ := word_rep e
    refine ⟨fun x => a*g x, analyticAt_const.fun_mul hg,?_⟩
    filter_upwards [he] with k hk
    simp only [avg,Pi.mul_apply,cn,integral_const_mul]
    rw [← hk]; rfl
  | @add f g hf hg ih jh =>
    intro h e
    obtain ⟨u,hu,he⟩ := ih h e
    obtain ⟨v,hv,hh⟩ := jh h e
    refine ⟨fun x => u x+v x,hu.fun_add hv,?_⟩
    filter_upwards [he,hh] with k hk hl
    rw [add_mul,← hk,← hl]
    exact integral_add ((hf.mul (word_poly e)).integrable k)
      ((hg.mul (word_poly e)).integrable k)
  | @times f j _ ih =>
    intro h e
    have he : word (Fin.cons j e) = ps j*word e := by
      ext; simp [word,ps,Fin.prod_univ_succ]
    rw [mul_comm (ps j),mul_assoc,← he]
    exact ih _ _
end Ngon.Series

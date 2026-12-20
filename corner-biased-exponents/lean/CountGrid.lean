import Nets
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


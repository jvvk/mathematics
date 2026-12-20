import Tangent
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

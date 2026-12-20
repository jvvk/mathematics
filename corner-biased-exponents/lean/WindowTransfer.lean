import TraceWindow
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


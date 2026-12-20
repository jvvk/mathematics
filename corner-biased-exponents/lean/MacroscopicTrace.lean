import ShortTrace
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


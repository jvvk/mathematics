import SawBound.Four
namespace SawBound
variable {k t : ℕ} {y : ℤ} {p : Port} {a b c d : Word}

theorem low_side (h : good k (low k y p a c)) :
    (∀ z ∈ run 0 a, z.1 ≤ (k : ℤ)) ∧ (∀ z ∈ run (k,y+dy p) c, z.1 ≤ (k : ℤ)) := by
  constructor
  · intro z hz
    rw [run_zero,mem_path_iff] at hz
    rcases hz with rfl|hz
    · exact Int.natCast_nonneg _
    exact (h.2 _ (List.mem_append_left _ hz)).2
  · exact fun z hz => (h.2 _ (List.mem_append_right _ hz)).2

theorem high_side (h : RightOK t p b d) (k y : ℤ) :
    (∀ z ∈ run (k+1,y) b, k < z.1) ∧ (∀ z ∈ run (k+1,y+dy p+dz p) d, k < z.1) := by
  rw [← add_start,← add_end,run_add,run_add]
  constructor
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact lt_add_of_pos_left k (h.2.2.2 _ (List.mem_append_left _ hv)).1
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact lt_add_of_pos_left k (h.2.2.2 _ (List.mem_append_right _ hv)).1

theorem make_whole (h : LeftOK k p a c) (g : RightOK t p b d) (ht : 1 ≤ t) :
    Plain (k+t) (alt a b c d) ∧ ordered (alt a b c d) k p := by
  obtain ⟨y,ea,ec,hl⟩ := h
  have f : Frame k y p a b c := ⟨ea,snd_frame.mpr g.1,ec⟩
  have e : endX (alt a b c d) = ((k+t : ℕ) : ℤ) := by rw [f.end_eq,g.2.1];omega
  obtain ⟨ha,hc⟩ := low_side (k := k) hl
  obtain ⟨hb,hd⟩ := high_side (t := t) g k y
  refine ⟨⟨(bridge_good _ e (by omega)).mpr ?_,e⟩,y,?_⟩
  · rw [good_perm (f.path_perm d), Nat.cast_add]
    exact (good_join (Int.natCast_nonneg k) hl g.2.2).resolve_right (by omega)
  · change rows _ _ = _
    rw [rows_eq,f.trace_eq,trace_left ha,trace_left hc,trace_right hb,trace_right hd]
    simp [dy,dz]

theorem dissect (w : Whole k t p) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∃ a b c d, w.val = alt a b c d ∧ LeftOK k p a c ∧ RightOK t p b d := by
  obtain ⟨w,⟨hw,ew⟩,y,hy⟩ := w
  change rows w k = [y,y+dy p,y+dy p+dz p] at hy
  rw [rows_eq] at hy
  obtain ⟨a,u,rfl,ha,ea,hu⟩ := first_east hy (Int.natCast_nonneg _)
  obtain ⟨b,v,rfl,hb,eb,hv⟩ := first_west hu (show (k : ℤ) < k+1 by omega)
  obtain ⟨c,d,rfl,hc,ec,hd⟩ := first_east hv le_rfl
  have f : Frame k y p a b c := ⟨ea,eb,ec⟩
  change endX (alt a b c d) = _ at ew
  have g := (bridge_good _ ew (by omega)).mp hw
  rw [good_perm (f.path_perm d)] at g
  have hn := List.nodup_append.mp g.1
  have gL : good k (low k y p a c) := by
    refine ⟨hn.1,fun z hz => ⟨(g.2 z (List.mem_append_left _ hz)).1,?_⟩⟩
    rcases List.mem_append.mp hz with h|h
    · exact (contained ha z (List.mem_of_mem_tail h)).mp (Int.natCast_nonneg k)
    · exact (contained hc z h).mp le_rfl
  have gR : good t (high p b d) := by
    refine ⟨List.Nodup.of_map _ hn.2.1,?_⟩
    intro z hz
    have hm : z+((k : ℤ),y) ∈ (high p b d).map (· + ((k : ℤ),y)) := List.mem_map_of_mem hz
    have ht' := (g.2 _ (List.mem_append_right _ hm)).2
    have ll : ¬ (z + ((k : ℤ),y)).1 ≤ k := by
      unfold high at hm
      rw [List.map_append,← run_add,← run_add,add_start,add_end] at hm
      rcases List.mem_append.mp hm with h|h
      · exact (contained hb _ h).not.mp (by simp)
      · exact (contained hd _ h).not.mp (by simp)
    simp only [Prod.fst_add] at ht' ll
    omega
  refine ⟨a,b,c,d,rfl,⟨y,ea,ec,gL⟩,snd_frame.mp eb,?_,gR⟩
  rw [f.end_eq] at ew
  omega

theorem alt_unique {a' b' c' d' : Word} (h : LeftOK k p a c) (g : RightOK t p b d)
    (h' : LeftOK k p a' c') (g' : RightOK t p b' d')
    (e : alt a b c d = alt a' b' c' d') :
    a = a' ∧ c = c' ∧ b = b' ∧ d = d' := by
  obtain ⟨y,ea,ec,hl⟩ := h
  obtain ⟨y',ea',ec',hl'⟩ := h'
  obtain ⟨ha,hc⟩ := low_side (k := k) hl
  obtain ⟨ha',hc'⟩ := low_side (k := k) hl'
  unfold alt at e
  obtain ⟨rfl,e₁⟩ := first_unique (trace_left ha) (trace_left ha')
    (by rw [ea];simp [passes,east]) (by rw [ea'];simp [passes,east]) e
  rw [ea] at ea'
  have eq : y = y' := (Prod.mk.inj ea').2
  subst y'
  have hb := (high_side (t := t) g k y).1
  have hb' := (high_side (t := t) g' k y).1
  obtain ⟨rfl,e₂⟩ := first_unique (trace_right hb) (trace_right hb')
    (by rw [snd_frame.mpr g.1];simp [passes,west]) (by rw [snd_frame.mpr g'.1];simp [passes,west]) e₁
  obtain ⟨rfl,rfl⟩ := first_unique (trace_left hc) (trace_left hc')
    (by rw [ec];simp [passes,east]) (by rw [ec'];simp [passes,east]) e₂
  exact ⟨rfl,rfl,rfl,rfl⟩
end SawBound

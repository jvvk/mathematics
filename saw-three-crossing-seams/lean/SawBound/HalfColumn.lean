import SawBound.ColumnPath
noncomputable section
namespace SawBound
def botPort (g : Gap) : Port := (false,g)
abbrev Allowed (g : Gap) := {n : ℤ // 0 < n + (g.1.val+1 : ℤ)}

theorem half_class {g : Gap} {a c : Word} (h : LeftOK 1 (botPort g) a c) :
    ∃ n : Allowed g, a = upright n.val ∧ c = leftWire (botPort g) := by
  obtain ⟨y,ea,ec,⟨hn,hx⟩⟩ := h
  have he : endX a = 1 := by rw [endX_eq_endPt,← dest_zero,ea]
  have hd := List.nodup_append.mp hn
  have hap : Plain 1 a :=
    ⟨(bridge_good a he (by decide)).mpr
      ⟨hd.1,fun z hz => hx z (List.mem_append_left _ hz)⟩,he⟩
  have ha : a = upright y := by
    have h' := plain_upright hap
    rwa [← dest_zero,ea] at h'
  have hg : good 1 (run (1,y+dy (botPort g)) c) :=
    ⟨hd.2.1,fun z hz => hx z (List.mem_append_right _ hz)⟩
  have hc := column_unique hg (dz (botPort g)) ec
  have hw : c = leftWire (botPort g) := by
    rw [hc]
    simp [leftWire,segment,straight,dz,botPort,jump]
    congr 1
  have hgap : 0 < y + (g.1.val+1 : ℤ) := by
    by_contra! h'
    refine hd.2.2 _ ?_ _ (start_mem _ _) rfl
    rw [ha,upright,east_path,segment_mem]
    simp [dy,botPort,jump]
    omega
  exact ⟨⟨y,hgap⟩,ha,hw⟩

def halfData (g : Gap) (n : Allowed g) : WestData 1 (botPort g) := by
  let p := botPort g
  refine ⟨(upright n.val,leftWire p),n.val,upright_end _,?_,?_⟩
  · exact line_end false (g.2.val+1) 1 (n.val+dy p)
  · change good 1 ((path (upright n.val)).tail ++ run (1,n.val+dy p) (leftWire p))
    rw [upright,east_path]
    have h₁ := (line_good (decide (n.val<0)) n.val.natAbs 0).1
    obtain ⟨h₂,hup⟩ := line_good false (g.2.val+1) (n.val+dy p)
    refine ⟨List.nodup_append.mpr ⟨h₁.1,h₂.1,?_⟩,?_⟩
    · rintro z hz v hz' rfl
      have h := hup z hz'
      have hzero := h₁.2 _ hz
      have he : z = (1,z.2) := Prod.ext (by omega) rfl
      rw [he,segment_mem] at hz
      have := n.property
      simp [p,botPort,dy,jump] at h
      omega
    · intro z hz
      exact (List.mem_append.mp hz).elim (h₁.2 _) (h₂.2 _)

theorem halfData_bij (g : Gap) : Function.Bijective (halfData g) := by
  constructor
  · intro n m h
    have e : upright n.val = upright m.val := congrArg (fun z => z.val.1) h
    have ee := congrArg (dest 0) e
    rw [upright_end,upright_end] at ee
    exact Subtype.ext (Prod.mk.inj ee).2
  · rintro ⟨⟨a,c⟩,h⟩
    obtain ⟨n,rfl,rfl⟩ := half_class (a := a) (c := c) h
    exact ⟨n,rfl⟩

def halfBlock (g : Gap) (n : Allowed g) : Block none (some (botPort g)) 1 :=
  let u := westMap (halfData g n)
  ⟨u.val,u.property.1.1,u.property.1.2,by simp,by rintro p e;cases e;exact u.property.2⟩

theorem halfBlock_bij (g : Gap) : Function.Bijective (halfBlock g) := by
  have h := (west_bij (le_refl 1) (botPort g)).comp (halfData_bij g)
  constructor
  · intro a b he
    apply h.1
    exact Subtype.ext (congrArg (fun z : Block none (some (botPort g)) 1 => z.val) he)
  · intro b
    obtain ⟨n,e⟩ := h.2 ⟨b.val,⟨b.property.1,b.property.2.1⟩,b.property.2.2.2 _ rfl⟩
    exact ⟨n,Subtype.ext (congrArg (fun z : LeftHalf 1 (botPort g) => z.val) e)⟩

theorem half_cost (g : Gap) (n : Allowed g) :
    cost (halfBlock g n) = (g.2.val+2) + (n.val.natAbs+1) := by
  rw [cost_columns]
  change (∑ j ∈ Finset.range 1, occupancy
    (alt (upright n.val) (rightWire (botPort g)) (leftWire (botPort g)) []) (0+j+1)) = _
  have h : LeftOK 1 (botPort g) (upright n.val) (leftWire (botPort g)) := (halfData g n).property
  rw [Finset.sum_range_one,show (0+0+1 : ℕ) = 1 from rfl, length_low (t := 1) h (right_wire (botPort g))]
  simp [leftWire,botPort,straight,lineSteps,upright]
  omega
end SawBound

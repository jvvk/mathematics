import Flow
namespace Genus.Rotation
open Module LinearMap
noncomputable section
variable {ι X E : Type} (G : Rotation ι X E) (s : Finset ι)

/-- A vertex corner is a cut just before position k. An empty position
leaves the corner unchanged. At an occupied position one follows either
side of a band, exchanging before and after at the other end. -/
inductive Link : X × ℕ → X × ℕ → Prop
  | skip (v : X) (k : ℕ)
      (free : ∀ a : E × Bool, G.vertex a = v → G.pos a = k → ¬G.live s a.1) :
      Link (v,k) (v,k+1)
  | wrap (v : X) (k : ℕ) (bound : ∀ a, G.pos a < k) : Link (v,k) (v,0)
  | left (e : E) (h : G.live s e) :
      Link (G.tail e,G.pos (e,false)+1) (G.head e,G.pos (e,true))
  | right (e : E) (h : G.live s e) :
      Link (G.tail e,G.pos (e,false)) (G.head e,G.pos (e,true)+1)

abbrev Face := Quot (G.Link s)
def corner (v : X) (k : ℕ) : G.Face s := Quot.mk _ (v,k)
abbrev Dye := G.Face s → ℚ

variable [Fintype E]

def height := Finset.univ.sup G.pos + 1
theorem below (a : E × Bool) : G.pos a < G.height :=
  Nat.lt_succ_of_le (Finset.le_sup (f := G.pos) (Finset.mem_univ a))

instance finiteFace [Fintype X] : Finite (G.Face s) := by
  let f (p : X × Fin (G.height+1)) := G.corner s p.1 p.2
  apply Finite.of_surjective f
  intro q
  induction q using Quot.ind with
  | _ p =>
    obtain ⟨v,k⟩ := p
    by_cases h : k ≤ G.height
    · exact ⟨(v,⟨k,by omega⟩),rfl⟩
    · exact ⟨(v,0), (Quot.sound (Link.wrap (G:=G) (s:=s) v k
        (fun a => lt_trans (G.below a) (by omega)))).symm⟩

omit [Fintype E] in
def traceMap : G.Dye s →ₗ[ℚ] (E → ℚ) := by
  let atSlot (v : X) (k : ℕ) : Dual ℚ (G.Dye s) := LinearMap.proj (G.corner s v k)
  exact LinearMap.pi fun e =>
    atSlot (G.tail e) (G.pos (e,false)+1) - atSlot (G.tail e) (G.pos (e,false))

omit [Fintype E] in
theorem increase (f : G.Dye s) (a : E × Bool) :
    f (G.corner s (G.vertex a) (G.pos a+1)) - f (G.corner s (G.vertex a) (G.pos a)) =
      germ a (G.traceMap s f) := by
  obtain ⟨e,b⟩ := a
  have jump0 (d : E × Bool) (h : ¬G.live s d.1) :
      G.corner s (G.vertex d) (G.pos d) = G.corner s (G.vertex d) (G.pos d+1) :=
    Quot.sound (.skip _ _ (fun a _ eq => by rw [G.unique eq]; exact h))
  cases b with
  | false => rfl
  | true =>
    change f (G.corner s (G.head e) (G.pos (e,true)+1)) -
      f (G.corner s (G.head e) (G.pos (e,true))) =
      -(f (G.corner s (G.tail e) (G.pos (e,false)+1)) -
        f (G.corner s (G.tail e) (G.pos (e,false))))
    unfold corner
    by_cases h : G.live s e
    · rw [Quot.sound (Link.left (G:=G) (s:=s) e h), Quot.sound (Link.right (G:=G) (s:=s) e h)]
      abel
    · have a := jump0 (e,false) h
      have b := jump0 (e,true) h
      simp only [vertex,corner,Bool.false_eq_true,ite_false,ite_true] at a b
      rw [a,b,sub_self,sub_self,neg_zero]

variable [DecidableEq X] [DecidableEq E]
omit [DecidableEq E] in
theorem pre_step (x : E → ℚ) (v : X) (k : ℕ) :
    G.pre x v (k+1) = G.pre x v k +
      ∑ a, if G.vertex a = v ∧ G.pos a = k then germ a x else 0 := by
  unfold pre
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rcases lt_trichotomy (G.pos a) k with h|h|h
  · simp [h,h.ne, Nat.lt_succ_of_lt h]
  · simp [h]
  · simp [not_lt.mpr h.le, h.ne',not_le.mpr h]

omit [DecidableEq E] in
theorem pre_inc (x : E → ℚ) (a : E × Bool) :
    G.pre x (G.vertex a) (G.pos a+1) =
    G.pre x (G.vertex a) (G.pos a) + germ a x := by
  rw [G.pre_step]
  congr 1
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ ne; simp [G.unique.ne ne]
  · simp

omit [DecidableEq E] in
theorem pre_end (x : E → ℚ) (v : X) (k : ℕ) (hk : ∀ a, G.pos a < k) :
    G.pre x v k = G.total x v := by simp [pre,total,hk]

omit [DecidableEq E] in
theorem pre_gap (x : E → ℚ) (hx : ∀ e, ¬G.live s e → x e = 0) (v : X) (k : ℕ)
    (free : ∀ a : E × Bool, G.vertex a = v → G.pos a = k → ¬G.live s a.1) :
    G.pre x v (k+1) = G.pre x v k := by
  rw [G.pre_step,add_eq_left]
  apply Finset.sum_eq_zero
  intro a _
  split
  · next h => unfold germ; split <;> simp [hx _ (free a h.1 h.2)]
  · rfl

omit [Fintype E] [DecidableEq E] [DecidableEq X] in
theorem trace_off (f : G.Dye s) (e : E) (h : ¬G.live s e) : G.traceMap s f e = 0 := by
  change f (G.corner s (G.tail e) (G.pos (e,false)+1)) -
    f (G.corner s (G.tail e) (G.pos (e,false))) = 0
  have a : G.corner s (G.tail e) (G.pos (e,false)) =
      G.corner s (G.tail e) (G.pos (e,false)+1) :=
    Quot.sound (.skip _ _ (fun d _ eq => by rw [G.unique eq]; exact h))
  rw [a,sub_self]

omit [DecidableEq E] in
theorem recover (f : G.Dye s) (v : X) (k : ℕ) :
    f (G.corner s v k) = f (G.corner s v 0) + G.pre (G.traceMap s f) v k := by
  induction k with
  | zero => simp [pre]
  | succ k ih =>
    by_cases hit : ∃ a, G.vertex a = v ∧ G.pos a = k
    · obtain ⟨a,rfl,rfl⟩ := hit
      rw [G.pre_inc]
      linarith [G.increase s f a]
    · have free : ∀ a : E × Bool, G.vertex a = v → G.pos a = k → ¬G.live s a.1 :=
        fun a e d _ => hit ⟨a,e,d⟩
      have e : G.corner s v k = G.corner s v (k+1) := Quot.sound (.skip v k free)
      rw [G.pre_gap s _ (G.trace_off s f) _ _ free, ← e, ih]

end
end Genus.Rotation

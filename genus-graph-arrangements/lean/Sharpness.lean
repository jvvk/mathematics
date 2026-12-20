import Tensor
import Mathlib.Data.Nat.Log

namespace Ribbon

variable {A : Type}
/-- A boundary certificate cannot introduce a crossing outside the input. -/
theorem Trace.valid {l : List A} {p : Word A} {f : Faces A} (t : Trace l p f) :
    ∀ a ∈ p, a.1 ∈ l ∧ a.2 ∈ l := by
  induction t with
  | start => simp
  | parallel _ _ a b =>
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact ⟨List.mem_append_left _ (a e h).1,List.mem_append_left _ (a e h).2⟩
    · exact ⟨List.mem_append_right _ (b e h).1,List.mem_append_right _ (b e h).2⟩
  | rotate _ _ _ a | perm _ _ a => exact a
  | join x y _ _ _ _ t a | cut x y _ _ _ t a =>
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact a e h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨t.ports.subset (by simp),t.ports.subset (by simp)⟩

/-- A signed crossing word describes simple oriented arcs with distinct
free ends. Its order along any arc is the subsequence containing its name.
Signs are encoded by the order of the two names at each crossing. -/
def Once (l : List Wire) (p : Word Wire) : Prop :=
  l.Nodup ∧ (∀ a ∈ p, a.1 ∈ l ∧ a.2 ∈ l ∧ a.1 ≠ a.2) ∧
  ∀ x ∈ l, ∀ y ∈ l, x ≠ y → (pick (fun z => decide (z = x ∨ z = y)) p).length = 1

theorem good (n : ℕ) : Once (labels n) (diagram n) := by
  obtain ⟨f,tr,_⟩ : Realizes (labels n) (diagram n) n := by
    simpa [full,pick] using genus n (fun _ => true)
  refine ⟨distinct n,?_,fun x hx y hy => once n x y hx hy⟩
  intro e he
  obtain ⟨a,b⟩ := tr.valid e he
  refine ⟨a,b,?_⟩
  intro h
  let k := fun z => decide (z = e.1)
  have bound : ((labels n).filter k).length ≤ [e.1].length := by
    apply ((distinct n).filter k).length_le_of_subset
    intro x hx
    simpa [k] using (List.mem_filter.mp hx).2
  have hlen := pairs n k
  have hit : e ∈ pick k (diagram n) := List.mem_filter.mpr ⟨he,by simp [k,h]⟩
  have pos := List.length_pos_of_mem hit
  simp only [List.length_singleton] at bound
  have alt : ((labels n).filter k).length = 0 ∨ ((labels n).filter k).length = 1 := by omega
  rcases alt with m|m <;> rw [m] at hlen <;> omega

/-- Euler genus evaluated from the input alone for connected nonempty
arc arrangements, with the empty arrangement assigned genus zero.
There are n^2 segments for an n-arc complete arrangement, two free
endpoints per arc, and one vertex per crossing. -/
def wordGenus (l : List Wire) (p : Word Wire) : ℕ :=
  ((if l = [] then 0 else 2) + p.length - (l.length + (binary l p).log2)) / 2

theorem from_trace {l : List Wire} {p : Word Wire} {g : ℕ} (nd : l.Nodup)
    (h : Realizes l p g) : wordGenus l p = g := by
  obtain ⟨f,t,e⟩ := h
  unfold wordGenus
  rw [t.binary_count nd,Nat.log2_two_pow]
  omega

theorem all_restrictions (n : ℕ) (k : Wire → Bool) :
    wordGenus ((labels n).filter k) (pick k (diagram n)) = handles k n :=
  from_trace ((distinct n).filter k) (genus n k)

/-- Sharp even for simple arcs crossing once per pair. There are no
premises concerning the blocks, gluing, or the genus of a subarrangement. -/
theorem sharp_witness (g : ℕ) :
    ∃ l : List Wire, ∃ p : Word Wire, Once l p ∧ l.length = 4*g + 4 ∧
      wordGenus l p = g+1 ∧
      ∀ k : Wire → Bool, (l.filter k).length < l.length →
        wordGenus (l.filter k) (pick k p) ≤ g := by
  refine ⟨labels (g+1),diagram (g+1),good _,by rw [size]; omega,?_,?_⟩
  · simpa [full,pick] using all_restrictions (g+1) (fun _ => true)
  · intro k small
    rw [all_restrictions]
    have h := support (g+1) k
    rw [size] at small
    omega

end Ribbon
#print axioms Ribbon.sharp_witness

namespace Ribbon
/-- Completion for an empty or connected crossing diagram. In the
nonempty case all circles belong to one connected ribbon, so any
surjective assignment to complementary regions gives a connected gluing.
For n arcs and m crossings, V = 2n+m and E = n+2m. -/
def Completes (l : List Wire) (p : Word Wire) (g : ℕ) : Prop :=
  if l = [] then p = [] else
  ∃ f, Trace l p f ∧ ∃ (R : Type) (_ : Fintype R) (a : Fin f.length → R) (h : R → ℕ),
    Function.Surjective a ∧
    2*g + (2*l.length+p.length) + 2*Fintype.card R =
    2 + (l.length+2*p.length) + f.length + 2 * ∑ r, h r

theorem fills {l : List Wire} {p : Word Wire} {d : ℕ} (nd : l.Nodup)
    (t : Realizes l p d) (g : ℕ) : Completes l p g ↔ d ≤ g := by
  classical
  obtain ⟨f,b,eq⟩ := t
  unfold Completes
  split
  · next e =>
      have z : p = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        simpa [e] using (b.valid x hx).1
      simp [e,z] at eq
      exact iff_of_true z (by omega)
  · next e =>
      rw [ite_eq_right e] at eq
      constructor
      · rintro ⟨u,c,R,fr,a,h,sur,amb⟩
        have same := b.unique c nd
        have bound := Fintype.card_le_of_surjective a sur
        rw [Fintype.card_fin] at bound
        omega
      intro hd
      have pos : 0 < f.length := by
        by_contra! no
        have emp := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero no)
        have per := b.ports.length_eq
        simp [emp] at per
        exact e (List.length_eq_zero_iff.mp per.symm)
      let i : Fin f.length := ⟨0,pos⟩
      refine ⟨f,b,Fin f.length,inferInstance,id,fun r => if i = r then g-d else 0,
        Function.surjective_id,?_⟩
      rw [Fintype.sum_ite_eq,Fintype.card_fin]
      omega

theorem completion_count (n : ℕ) (k : Wire → Bool) (g : ℕ) :
    Completes ((labels n).filter k) (pick k (diagram n)) g ↔ handles k n ≤ g :=
  fills ((distinct n).filter k) (genus n k) g

theorem sharp_completion (g : ℕ) :
    ∃ l : List Wire, ∃ p : Word Wire, Once l p ∧ l.length = 4*g + 4 ∧
      Completes l p (g+1) ∧ ¬ Completes l p g ∧
      ∀ k : Wire → Bool, (l.filter k).length < l.length →
        Completes (l.filter k) (pick k p) g := by
  have H (j : ℕ) : Completes (labels (g+1)) (diagram (g+1)) j ↔ g+1 ≤ j := by
    simpa [full,pick] using completion_count (g+1) (fun _ => true) j
  refine ⟨_,_,good (g+1),by rw [size]; omega,(H _).mpr le_rfl,
    fun h => (Nat.not_succ_le_self g) ((H _).mp h),?_⟩
  intro k small
  rw [completion_count]
  have h := support (g+1) k
  rw [size] at small
  omega
end Ribbon
#print axioms Ribbon.sharp_completion

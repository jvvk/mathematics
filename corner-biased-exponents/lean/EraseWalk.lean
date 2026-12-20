import ErasureLaw
namespace Corner
variable {w : Pattern} {d e m : ℤ} {r t : Bounds}
lemma walk_diff (w : Pattern) (d : ℤ) (b : Bool) (x : ℤ) :
    walk w d b x - walk w d b (x-1) = d*dx w b x := by
  unfold walk; rw [←mul_sub,alt_step]
lemma difference_induction {f g : ℤ → ℤ} {a j : ℤ} (l : a ≤ j)
    (e : ∀ i, a < i → i ≤ j → f i - f (i-1) = g i - g (i-1)) :
    f j - f a = g j - g a := by
  obtain ⟨n,eq⟩ : ∃ n : ℕ, j = a+n := ⟨(j-a).toNat,by omega⟩
  subst j
  induction n with
  | zero => simp
  | succ n ih =>
    have z := ih (by omega) (fun i hi hj => e i hi (by omega))
    have k := e _ (by omega) le_rfl
    rw [show a+((n+1:ℕ):ℤ)-1=a+n by omega] at k
    omega
lemma local_walk {v : Pattern} (E : Set.EqOn w v (linesOf r t)) (d : ℤ) (b : Bool)
    {j : ℤ} (l : r b ≤ j) (u : j ≤ t b) :
    walk w d b j - walk w d b (r b) = walk v d b j - walk v d b (r b) := by
  apply difference_induction l
  intro i hi hj
  have e : w (b,i) = v (b,i) := E (show (b,i) ∈ linesOf r t from ⟨hi,hj.trans u⟩)
  rw [walk_diff,walk_diff]
  simp [dx,e]
lemma Pair.period (k : Pair w e r t m) (b : Bool) :
    t b % 2 = r b % 2 := by
  have a := walk_parity k.1 w b (r b)
  have z := walk_parity k.1 w b (t b)
  rw [(k.2.2.2 b).2.1,a] at z; exact z.symm
lemma Pair.reset (k : Pair w e r t m) (d : ℤ) (b : Bool) :
    walk w d b (t b) = walk w d b (r b) := by
  have j := (k.2.2.2 b).2.1
  unfold walk at *
  have E : altitude w b (t b) = altitude w b (r b) := by
    rcases k.1 with rfl|rfl <;> omega
  rw [E]
lemma Pair.erase_walk (k : Pair w e r t m) (d : ℤ) (b : Bool) {a j : ℤ}
    (l : a ≤ r b) (h : a ≤ j) :
    walk (eraseLines r t w) d b j - walk (eraseLines r t w) d b a =
      walk w d b (leap (r b) (t b) j) - walk w d b a := by
  let g := fun i => walk w d b (leap (r b) (t b) i)
  have ga : g a = walk w d b a := by simp [g,leap,l]
  conv_rhs => rhs; rw [←ga]
  apply difference_induction (g:=g) h
  intro i _ _
  have e : walk w d b (leap (r b) (t b) (i-1)) =
      walk w d b (leap (r b) (t b) i - 1) := by
    by_cases u : i = r b+1
    · rw [u,show leap (r b) (t b) (r b+1-1) = r b by unfold leap; split <;> omega,
        show leap (r b) (t b) (r b+1) - 1 = t b by unfold leap; split <;> omega,k.reset]
    · congr 1; unfold leap; split_ifs <;> omega
  have y : leap (r b) (t b) i % 2 = i % 2 := by
    have := k.period b; unfold leap; split <;> omega
  unfold g
  rw [e,walk_diff,walk_diff]
  unfold dx
  rw [y]; rfl
#print axioms Pair.erase_walk
end Corner

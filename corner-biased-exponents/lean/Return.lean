import Unbounded
import Climb
namespace Corner
open Set MeasureTheory
variable {w : Pattern} {b : Bool} {d H a : ℤ}
def excursionEvent (b : Bool) (d H a : ℤ) :=
  {w : Pattern | ∃ c, Exc (walk w d b) a c H}
lemma excursion_subset (hh : 0 < H) (h : w ∈ excursionEvent b d H a) :
    w ∈ summit b d H a \ summit b d (H+1) a := by
  obtain ⟨c,_,u,m,j,l,r,e⟩ := h
  constructor
  · exact (summit_iff hh).mpr ⟨j,l,e.ge,fun k kl kr => (m k kl (by omega)).1⟩
  · intro g
    obtain ⟨k,kl,z,f⟩ := (summit_iff (by omega : 0 < H+1)).mp g
    rcases lt_trichotomy k c with t|rfl|t
    · have := m k kl t; omega
    · omega
    · have := f c (by omega) t; omega
lemma returned (hd : d = 1 ∨ d = -1) (hh : 0 < H)
    (unb : ∀ M : ℤ, ∃ j : ℤ, a < j ∧ M < altitude w b j)
    (v : w ∈ summit b d H a \ summit b d (H+1) a) : w ∈ excursionEvent b d H a := by
  classical
  obtain ⟨j,jl,je,jh⟩ := (summit_iff hh).mp v.1
  have cap (x : ℤ) (xl : a < x)
      (e : ∀ k, a < k → k < x → walk w d b a < walk w d b k) :
      walk w d b x ≤ walk w d b a + H := by
    by_contra! t
    exact v.2 ((summit_iff (by omega : 0 < H+1)).mpr ⟨x,xl,by omega,e⟩)
  have ret : ∃ n : ℕ, walk w d b (a+↑n+1) ≤ walk w d b a := by
    by_contra! h
    have high (k : ℤ) (hk : a < k) : walk w d b a < walk w d b k := by
      simpa only [show a+↑(k-a-1).toNat+1=k by omega] using h (k-a-1).toNat
    obtain ⟨u,ul,e⟩ := unb (altitude w b a + H)
    have t := high u ul
    have g := cap u ul (fun k kl _ => high k kl)
    unfold walk at t g
    rcases hd with rfl|rfl <;> omega
  let c := a + ↑(Nat.find ret) + 1
  have l : a < c := by unfold c; omega
  have low : walk w d b c ≤ walk w d b a := Nat.find_spec ret
  have m (k : ℤ) (kl : a < k) (kr : k < c) : walk w d b a < walk w d b k := by
    have ne := Nat.find_min ret (m:=(k-a-1).toNat) (by unfold c at kr; omega)
    rw [show a+↑(k-a-1).toNat+1=k by omega] at ne
    exact lt_of_not_ge ne
  have jr : j < c := by
    by_contra! e
    rcases e.eq_or_lt with rfl|t
    · omega
    · have := jh c l t; omega
  have before := m (c-1) (by omega) (by omega)
  have unit := walk_step hd w b c
  refine ⟨c,by omega,by omega,?_,j,jl,jr,le_antisymm (cap _ jl jh) je⟩
  intro i il ir
  exact ⟨m i il ir,cap i il fun k kl kr => m k kl (by omega)⟩
#print axioms returned
end Corner

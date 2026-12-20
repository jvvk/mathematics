import Nested
import EraseWalk
namespace Corner
set_option maxHeartbeats 900000
variable {w : Pattern} {d e h m : ℤ} {a r t : Bounds}
lemma splice_iff {X Y : ℤ → ℤ} {a c r t : ℤ} (ar : a < r) (rt : r < t) (tc : t < c)
    (jump : ∀ j, a ≤ j → Y j - Y a = X (leap r t j) - X a)
    (safe : ∀ j, r < j → j ≤ t → X a < X j ∧ X j ≤ X a+h ∧ (X j = X a+h → X r = X a+h)) :
    Exc X a c h ↔ Exc Y a (c-(t-r)) h := by
  have z := jump (c-(t-r)) (by omega)
  rw [show leap r t (c-(t-r))=c by unfold leap; split <;> omega] at z
  have go (j : ℤ) (l : a < j) (u : j < c-(t-r)) :
      a < leap r t j ∧ leap r t j < c := by unfold leap; split <;> omega
  have back (j : ℤ) (l : a < j) (u : j < c) (v : j ≤ r ∨ t < j) :
      ∃ i, a < i ∧ i < c-(t-r) ∧ leap r t i = j := by
    rcases v with v|v
    · exact ⟨j,l,by omega,by simp [leap,v]⟩
    · exact ⟨j-(t-r),by omega,by omega,by unfold leap; split <;> omega⟩
  constructor
  · rintro ⟨_,k,b,j,l,u,e⟩
    refine ⟨by omega,by omega,?_,?_⟩
    · intro i il iu
      have y := go i il iu
      have := b _ y.1 y.2
      have := jump i il.le
      omega
    · by_cases g : j ≤ r ∨ t < j
      · obtain ⟨i,il,iu,v⟩ := back j l u g
        have m := jump i il.le; rw [v] at m
        exact ⟨i,il,iu,by omega⟩
      · have p := (safe j (by omega) (by omega)).2.2 e
        have q := jump r ar.le; rw [show leap r t r = r by simp [leap]] at q
        exact ⟨r,ar,by omega,by omega⟩
  · rintro ⟨_,k,b,j,l,u,e⟩
    have y := go j l u
    have v := jump j l.le
    refine ⟨by omega,by omega,?_,_,y.1,y.2,by omega⟩
    intro i il iu
    by_cases g : i ≤ r ∨ t < i
    · obtain ⟨o,ol,ou,F⟩ := back i il iu g
      have M := jump o ol.le; rw [F] at M
      have := b o ol ou; omega
    · have := safe i (by omega) (by omega); omega

lemma Pair.safe (k : Pair w e r t m) (g : Child w d a h e r m) (b : Bool)
    (j : ℤ) (l : r b < j) (u : j ≤ t b) :
    walk w d b (a b) < walk w d b j ∧ walk w d b j ≤ walk w d b (a b)+h ∧
    (walk w d b j = walk w d b (a b)+h → walk w d b (r b) = walk w d b (a b)+h) := by
  obtain ⟨_,k0,k1,_⟩ := k.2.2.2 b
  have range : walk w e b (r b) ≤ walk w e b j ∧ walk w e b j ≤ walk w e b (r b)+m := by
    rcases u.eq_or_lt with rfl|z
    · have := k.2.2.1; omega
    · have := k1 j l z; omega
  have mh := k.2.2.1
  rcases g.2 with ⟨v,c,F⟩|⟨v,c,F⟩
  · have i := c b
    have s := c (!b)
    subst e
    unfold baseRise at *
    cases b <;> simp only [Bool.not_false,Bool.not_true] at * <;> omega
  · have i := c b
    subst e
    unfold baseRise at i
    simp only [walk,neg_mul] at range i ⊢
    omega
#print axioms splice_iff
#print axioms Pair.safe
end Corner

import Binom
open Finset
namespace OrderedCuts
noncomputable section
set_option maxHeartbeats 1300000
variable {a b d e : ℕ}

lemma pair_drop (ha : 1 ≤ a) (hab : a ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) :
    r a b + dropR a b d + dropR b a e ≤ 5/6 ∧
    (2 ≤ a ∨ b ≤ 2 → dropR a b d + dropR b a e ≤ 1/3) := by
  have h1 := drop_max ha b hd
  have h2 := drop_max (ha.trans hab) a he
  rw [add_comm (b:ℝ) (a:ℝ)] at h2
  have k := rhalf ha (ha.trans hab)
  suffices z : (r a b + (1/((a:ℝ)+1)-1/(a+b+1:ℝ)) +
      (1/((b:ℝ)+1)-1/(a+b+1:ℝ)) ≤ 5/6) ∧
      (2 ≤ a ∨ b ≤ 2 → (1/((a:ℝ)+1)-1/(a+b+1:ℝ)) +
      (1/((b:ℝ)+1)-1/(a+b+1:ℝ)) ≤ 1/3) by
    exact ⟨by linarith [z.1],fun h => by linarith [z.2 h]⟩
  by_cases h : 2 ≤ a
  · have t : (2:ℝ) ≤ a := by exact_mod_cast h
    have u : (a:ℝ) ≤ b := by exact_mod_cast hab
    have e₁ : 1/((a:ℝ)+1) ≤ 1/3 := by gcongr; linarith
    have e₂ : 1/((b:ℝ)+1) ≤ 2/(a+b+1:ℝ) := by field_simp; linarith
    have e₃ : 2/(a+b+1:ℝ) = 1/(a+b+1:ℝ)+1/(a+b+1:ℝ) := by ring
    constructor
    · linarith
    · intro; linarith
  · have e : a=1 := by omega
    subst a
    rw [rsym 1,rone]
    constructor
    · have h : (1:ℝ) ≤ b := by exact_mod_cast hab
      push_cast
      field_simp
      nlinarith
    · intro z
      have u : b ≤ 2 := by omega
      interval_cases b <;> norm_num

lemma pair_reverse (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) :
    r (a+b) d * (r a b-r (a+d) b) + r (a+b) e * (r a b-r a (b+e)) ≤ 2/9*r a b := by
  have k := reverse_bound hb ha he
  rw [add_comm b a,rsym b a,rsym (b+e) a,add_comm (b:ℝ) (a:ℝ)] at k
  apply (add_le_add (reverse_bound ha hb hd) k).trans
  have h : (2:ℝ) ≤ (a:ℝ)+b := by exact_mod_cast (show 2 ≤ a+b by omega)
  have := rp a b
  rw [← add_div, ← mul_add, add_comm (b:ℝ) (a:ℝ)]
  field_simp
  nlinarith

def costSide (l s : ℝ) (a b d : ℕ) := dropR a b d / (l+s*r a d)
lemma tangent (a b d : ℕ) : costSide 0.9 0.8 a b d ≤
    (0.9*dropR a b d + 0.8/36)/(0.9+0.8/6)^2 := by
  let x := dropR a b d
  have hx := drop_nn a b d
  have h : x ≤ r a d := sub_le_self _ (rp _ _).le
  unfold costSide
  apply le_trans (div_le_div_of_nonneg_left hx (show 0 < 0.9+0.8*dropR a b d by positivity)
    (show 0.9+0.8*dropR a b d ≤ 0.9+0.8*r a d by gcongr))
  field_simp
  nlinarith [sq_nonneg (dropR a b d - 1/6)]

lemma large_ordered (ha : 1 ≤ a) (hab : a ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) :
    costSide 0.9 0.8 a b d + costSide 0.9 0.8 b a e ≤ 5/13 := by
  by_cases H : 2 ≤ a ∨ b ≤ 2
  · have g := (pair_drop ha hab hd he).2 H
    refine (add_le_add (tangent a b d) (tangent b a e)).trans ?_
    rw [← add_div]
    field_simp
    linarith
  have h : a=1 := by omega
  subst a
  have hb : (3:ℝ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
  have l : costSide 0.9 0.8 b 1 e ≤ 1/(0.9*((b:ℝ)+1)*(b+2)) := by
    have p := rp b e
    refine le_trans (div_le_div_of_nonneg_left (drop_nn b 1 e) (by norm_num : (0:ℝ) < 0.9)
      (by linarith : 0.9 ≤ 0.9+0.8*r b e)) ?_
    apply le_trans (div_le_div_of_nonneg_right (drop_max hab 1 he) (by norm_num : (0:ℝ) ≤ 0.9))
    push_cast
    rw [add_assoc (b:ℝ),show (1:ℝ)+1=2 by norm_num]
    field_simp
    linarith
  by_cases h : d=1
  · subst d
    apply le_trans (add_le_add le_rfl l)
    unfold costSide dropR
    rw [rone,rone]
    push_cast
    rw [add_comm (1:ℝ) (b:ℝ),add_assoc (b:ℝ),show (1:ℝ)+1=2 by norm_num]
    field_simp
    linarith
  · have r₁ : r 1 d ≤ 1/3 := by
      rw [rsym 1,rone]
      have h' : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
      gcongr;linarith
    have p := rp 1 d
    have u : costSide 0.9 0.8 1 b d ≤ 2/7 := by
      unfold costSide dropR
      rw [div_le_iff₀ (by positivity)]
      linarith [rp (1+b) d]
    have v : 1/(0.9*((b:ℝ)+1)*(b+2)) ≤ 1/18 := by field_simp; nlinarith
    linarith

theorem large (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) :
    costSide 0.9 0.8 a b d + costSide 0.9 0.8 b a e ≤ 5/13 := by
  rcases le_total a b with h|h
  · exact large_ordered ha h hd he
  · rw [add_comm]; exact large_ordered hb h he hd

#print axioms large
end
end OrderedCuts

import LeanProofs.UnevenGraph.Arith

/-! # The bound in all ranges

`a` zeros, `b` ones, `N = a + b`, `k = ⌊(N+2)/5⌋`. The orientation is `b B ≤ a A`. -/

namespace UnevenGraph

/-- The second form of the bound, with `Y = a h`. -/
lemma bd_form (a b h : ℝ) :
    bd a b (a*h) = a*(g (a+b+1) b + a^3*h*(5*b-(a+b+1)) - a*(4*a^2-b*(4*a+b+1))*h^2 - 4*a^2*h^3) := by
  unfold bd wA wB g; ring

/-- The polynomial inequality of the range `4b ≤ N`, in the variables `u, v ≥ 0`. -/
lemma near_poly (r : ℕ) (hr : r < 5) (u v l k n b a : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : l = u + (if r = 4 then 2 else 1)) (hk : k = 4*l+2-r+v) (hn : n = 5*k+r-1) (hb : b = k+l)
    (ha : a = n-1-b) :
    a^5*(5*b-n)^2 < 4*(4*a^2-b*(4*a+b+1))*(g n k-g n b) := by
  rw [← sub_pos]
  interval_cases r <;> norm_num at hl hk hn <;> subst hl <;> subst hk <;> subst hn <;> subst hb <;>
    subst ha <;> unfold g <;> ring_nf <;> positivity

lemma g_big (e : ℕ) (he : e < 5) (u k N : ℝ) (hu : 0 ≤ u) (hk : k = 6+u) (hN : N = 5*k+e-2) :
    163/2000*N^5+27/256*N^4 < g (N+1) k := by
  rw [← sub_pos]
  interval_cases e <;> norm_num at hN <;> subst hk <;> subst hN <;> unfold g <;> ring_nf <;> positivity

lemma quartic (x : ℝ) : x*(1-x)^3 ≤ 27/256 := by
  nlinarith [mul_nonneg (sq_nonneg (4*x-1)) (by nlinarith [sq_nonneg (4*x-5)] : 0 ≤ (16*x^2-40*x+27))]

/-- The range `N/4 ≤ b`, for `N ≥ 28`. -/
lemma mid {N x y k : ℝ} (hN : 0 < N) (h1 : 1/4 ≤ x) (h2 : x ≤ 7/10) (h3 : 0 ≤ y) (h4 : y ≤ 1)
    (hg : 163/2000*N^5+27/256*N^4 < g (N+1) k) :
    bd (N*(1-x)) (N*x) (N*(1-x)*(y*(N*x))) < N*(1-x)*g (N+1) k := by
  have e : bd (N*(1-x)) (N*x) (N*(1-x)*(y*(N*x)))
      = N*(1-x)*(N^5*pp x y + N^4*((1-x)^3*x*(1-y)+(1-x)*x^3*y^2)) := by
    unfold bd wA wB pp; ring
  have q : (1-x)^3*x*(1-y)+(1-x)*x^3*y^2 ≤ 27/256 := by
    have a1 := quartic x
    have a2 := quartic (1-x)
    have a3 : (1-x)*x^3*y^2 ≤ (1-x)*x^3*y :=
      mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (by linarith) (by positivity))
    have a4 := mul_le_mul_of_nonneg_right a1 (by linarith : 0 ≤ 1-y)
    have a5 := mul_le_mul_of_nonneg_right a2 h3
    nlinarith
  rw [e]
  have p := pp_le h1 h2 h3 h4
  apply mul_lt_mul_of_pos_left _ (mul_pos hN (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ N^5),
    mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ N^4)]

/-- The arithmetic statement needed for the theorem. -/
def Good (a b Y : ℕ) : Prop :=
  bd (a:ℝ) b Y - (a*wA (a:ℝ) b Y-b*wB (a:ℝ) b Y)*max 0 ((Y:ℝ)*(a-Y))
      < a*g (((a+b+1:ℕ)):ℝ) (((a+b+2)/5:ℕ):ℝ) ∨ (Y = 0 ∧ b = (a+b+2)/5)

lemma good_small {a b Y : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h3 : 3 ≤ a+b) (h28 : a+b < 28) (hY : Y ≤ a*b)
    (ho : b*wB (a:ℝ) b Y ≤ a*wA (a:ℝ) b Y) : Good a b Y := by
  have t := small_table (a+b) h28 h3 b (by omega) hb Y (by rw [Nat.add_sub_cancel]; omega)
  rw [Nat.add_sub_cancel] at t
  simp only [okTriple, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
  rcases t with (t | t) | t
  · exfalso
    have t' : ((a*wA (a:ℤ) b Y : ℤ):ℝ) < ((b*wB (a:ℤ) b Y : ℤ):ℝ) := by exact_mod_cast t
    simp only [wA, wB] at t' ho
    push_cast at t'
    linarith
  · left
    have t' := (Int.cast_lt (R := ℝ)).2 t
    have m : (if Y ≤ a then ((Y:ℝ)*(a-Y)) else 0) = max 0 ((Y:ℝ)*(a-Y)) := by
      split_ifs with h
      · have : (Y:ℝ) ≤ a := by exact_mod_cast h
        rw [max_eq_right (mul_nonneg (by positivity) (by linarith))]
      · have : (a:ℝ) < Y := by exact_mod_cast not_le.1 h
        rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))]
    rw [← m]
    clear t
    generalize (a+b+2)/5 = k at t' ⊢
    simp only [bd, wA, wB, g] at t' ⊢
    split_ifs at t' ⊢ with h <;> push_cast at t' ⊢ <;> linarith
  · exact Or.inr t

/-- The excess `E` of `U(h)` over `g(b)`, with `m = 5b-n`. -/
def ex (a K m h : ℝ) : ℝ := a^3*h*m - a*K*h^2 - 4*a^2*h^3

lemma ex_neg {a K m h : ℝ} (ha : 0 < a) (hh : 0 < h) (hK : 2*a^2 < K) (hm : m ≤ 2)
    (h1 : m ≤ 0 ∨ 1 ≤ h) : ex a K m h < 0 := by
  have hKh : a*h^2*(2*a^2) < a*h^2*K := mul_lt_mul_of_pos_left hK (by positivity)
  have h33 : 0 < 4*a^2*h^3 := by positivity
  have h3 : 0 < a^3*h := by positivity
  unfold ex
  rcases h1 with h1 | h1
  · have := mul_nonpos_of_nonneg_of_nonpos h3.le h1
    have : 0 < a^3*h^2 := by positivity
    linarith
  · have := mul_le_mul_of_nonneg_left hm h3.le
    have := mul_le_mul_of_nonneg_left h1 h3.le
    linarith

lemma gap_large {a b h : ℝ} (ha : 21 ≤ a) (hb : 1 ≤ b) (hab : 3*b ≤ a) (hh : 0 ≤ h) :
    a^3/2 ≤ a*wA a b (a*h)-b*wB a b (a*h) := by
  have e : a*wA a b (a*h)-b*wB a b (a*h) = a^3+a^2+4*a^2*h+4*a*b*h - b^2*(4*a+b+1) := by
    unfold wA wB; ring
  have b2 : b^2 ≤ a^2/9 := by nlinarith
  have b3 : b^2*(4*a+b+1) ≤ a^2/9*(4*a+a/3+1) :=
    mul_le_mul b2 (by linarith) (by positivity) (by positivity)
  have : 0 ≤ 4*a^2*h+4*a*b*h := by positivity
  have : 0 < a^3 := by positivity
  have : 0 < a^2 := by positivity
  rw [e]; linarith

lemma ex_corr {a K m h D : ℝ} (ha : 21 ≤ a) (hh : 0 < h) (h1 : h < 1) (hK : 2*a^2 < K) (hm : m ≤ 2)
    (hD : a^3/2 ≤ D) : a*ex a K m h < D*(a*h*(a-a*h)) := by
  have s0 : 0 < h*(1-h) := mul_pos hh (by linarith)
  have hKh : a*h^2*(2*a^2) < a*h^2*K := mul_lt_mul_of_pos_left hK (by positivity)
  have h33 : 0 < 4*a^2*h^3 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ a^3*h)
  have s3 : ex a K m h < 2*a^3*(h*(1-h)) := by unfold ex; linarith
  have s4 := mul_lt_mul_of_pos_left s3 (by linarith : 0 < a)
  have s1 := mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ a^2*(h*(1-h)))
  have s2 := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ a^4*(h*(1-h)))
  have : 0 < a^4*(h*(1-h)) := by positivity
  linarith

lemma ex_square {a K m h G : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (hK : 0 < K) (hP : a^5*m^2 < 4*K*G) :
    ex a K m h < G := by
  have sq : 0 ≤ a*(a^2*m-2*K*h)^2 := by positivity
  have h33 : 0 ≤ 4*a^2*h^3 := by positivity
  have : 4*K*(a^3*h*m - a*K*h^2) < 4*K*G := by linarith
  have := lt_of_mul_lt_mul_left this (by positivity)
  unfold ex; linarith

/-- The orientation forces `10 b ≤ 7 N`. -/
lemma oriented {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh0 : 0 ≤ h) (hhb : h ≤ b)
    (ho : b*wB a b (a*h) ≤ a*wA a b (a*h)) : 10*b ≤ 7*(a+b) := by
  by_contra hcon
  have hab : a < 3/7*b := by linarith
  have e : a*wA a b (a*h)-b*wB a b (a*h) = a^3+a^2+4*a*(a+b)*h - b^2*(4*a+b+1) := by
    unfold wA wB; ring
  have x1 := mul_le_mul_of_nonneg_left hhb (by positivity : 0 ≤ 4*a*(a+b))
  have y1 : a^2 ≤ 9/49*b^2 := by nlinarith
  have y2 : a^2*a ≤ 9/49*b^2*(3/7*b) := mul_le_mul y1 hab.le ha.le (by positivity)
  have y3 := mul_le_mul_of_nonneg_right y1 hb.le
  have : 0 < b^3 := by positivity
  have : 0 < b^2 := by positivity
  linarith

lemma good_near {a b Y : ℕ} (hb : 1 ≤ b) (h28 : 28 ≤ a+b) (h4 : 4*b ≤ a+b)
    (ho : b*wB (a:ℝ) b Y ≤ a*wA (a:ℝ) b Y) : Good a b Y := by
  unfold Good
  set k := (a+b+2)/5 with hk
  have hb0 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hc : 0 ≤ (a*wA (a:ℝ) b Y-b*wB (a:ℝ) b Y)*max 0 ((Y:ℝ)*(a-Y)) :=
    mul_nonneg (by linarith) (le_max_left _ _)
  have h3b : 3*(b:ℝ) ≤ a := by exact_mod_cast (by omega : 3*b ≤ a)
  have ha21 : (21:ℝ) ≤ a := by exact_mod_cast (by omega : 21 ≤ a)
  have ha0 : (0:ℝ) < a := by linarith
  obtain ⟨h, hh⟩ : ∃ h : ℝ, (Y:ℝ) = a*h := ⟨Y/a, by field_simp⟩
  have cast1 : (((a+b+1:ℕ)):ℝ) = a+b+1 := by push_cast; ring
  rw [cast1]
  have key : b ≠ k → g ((a:ℝ)+b+1) b < g ((a:ℝ)+b+1) k := by
    intro hne
    have := g_lt (n := a+b+1) (k := k) (t := b) (by omega) (by omega) (by omega) hne
    have t := (Int.cast_lt (R := ℝ)).2 this
    clear_value k
    simp only [g] at t ⊢
    push_cast at t
    linarith
  have hle : g ((a:ℝ)+b+1) b ≤ g ((a:ℝ)+b+1) k := by
    by_cases e : b = k
    · rw [e]
    · exact (key e).le
  have hK2 : 2*(a:ℝ)^2 < 4*(a:ℝ)^2-b*(4*a+b+1) := by nlinarith
  have form : bd (a:ℝ) b Y = a*(g ((a:ℝ)+b+1) b + ex a (4*(a:ℝ)^2-b*(4*a+b+1)) (5*b-(a+b+1)) h) := by
    rw [hh, bd_form]; unfold ex; ring
  rw [form]
  generalize hKd : 4*(a:ℝ)^2-b*(4*a+b+1) = K at hK2 ⊢
  have hg := mul_le_mul_of_nonneg_left hle ha0.le
  rcases Nat.eq_zero_or_pos Y with hY0 | hYpos
  · by_cases e : b = k
    · exact Or.inr ⟨hY0, e⟩
    · left
      have hz : h = 0 := by
        rw [hY0, Nat.cast_zero] at hh
        exact (mul_eq_zero.1 hh.symm).resolve_left ha0.ne'
      have := mul_lt_mul_of_pos_left (key e) ha0
      have e0 : ex a K (5*b-(a+b+1)) h = 0 := by rw [hz]; unfold ex; ring
      rw [e0]; linarith
  left
  have hpos : 0 < h := by
    have : (0:ℝ) < a*h := hh ▸ (by exact_mod_cast hYpos)
    exact (mul_pos_iff_of_pos_left ha0).1 this
  rcases le_or_gt (5*b) (a+b+3) with hm2 | hm2
  · have hm' : 5*(b:ℝ)-(a+b+1) ≤ 2 := by
      have : (5*b:ℝ) ≤ a+b+3 := by exact_mod_cast hm2
      linarith
    rcases le_or_gt a Y with hYa | hYa
    · have h1' : 1 ≤ h := by
        have : (a:ℝ)*1 ≤ a*h := by rw [← hh, mul_one]; exact_mod_cast hYa
        exact le_of_mul_le_mul_left this ha0
      have := mul_neg_of_pos_of_neg ha0 (ex_neg ha0 hpos hK2 hm' (Or.inr h1'))
      linarith
    · have h1' : h < 1 := by
        have : a*h < (a:ℝ)*1 := by rw [← hh, mul_one]; exact_mod_cast hYa
        exact lt_of_mul_lt_mul_left this ha0.le
      have hD := gap_large ha21 hb0 h3b hpos.le
      have hmax : max 0 ((Y:ℝ)*(a-Y)) = a*h*(a-a*h) := by
        rw [hh, max_eq_right]
        exact mul_nonneg (by positivity) (by nlinarith)
      rw [hmax, hh]
      have := ex_corr ha21 hpos h1' hK2 hm' hD
      linarith
  · have hkb : k < b := by omega
    have P : (a:ℝ)^5*(5*b-(a+b+1))^2 < 4*K*(g ((a:ℝ)+b+1) k-g ((a:ℝ)+b+1) b) := by
      obtain ⟨r, hr⟩ : ∃ r, a+b+2 = 5*k+r := ⟨a+b+2-5*k, by omega⟩
      have hr5 : r < 5 := by omega
      have hrr : (a:ℝ)+b+2 = 5*k+r := by exact_mod_cast hr
      have hl : (if r = 4 then 2 else 1) ≤ b-k := by split_ifs <;> omega
      have hv : 4*(b-k)+2 ≤ k+r := by omega
      have hu' : ((if r = 4 then 2 else 1 : ℕ):ℝ) ≤ (b:ℝ)-k := by
        rw [← Nat.cast_sub hkb.le]; exact_mod_cast hl
      have hv' : 4*((b:ℝ)-k)+2 ≤ k+r := by
        rw [← Nat.cast_sub hkb.le]; exact_mod_cast hv
      push_cast at hu'
      rw [← hKd]
      exact near_poly r hr5 ((b:ℝ)-k-(if r = 4 then 2 else 1)) (k-(4*((b:ℝ)-k)+2-r)) (b-k) k
        (a+b+1) b a (by linarith) (by linarith) (by ring) (by ring) (by linarith) (by ring) (by ring)
    have := mul_lt_mul_of_pos_left (ex_square ha0 hpos.le (by nlinarith) P) ha0
    linarith

lemma good_mid {a b Y : ℕ} (ha : 1 ≤ a) (h28 : 28 ≤ a+b) (hY : Y ≤ a*b) (h4 : a+b < 4*b)
    (ho : b*wB (a:ℝ) b Y ≤ a*wA (a:ℝ) b Y) : Good a b Y := by
  unfold Good
  set k := (a+b+2)/5 with hk
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hc : 0 ≤ (a*wA (a:ℝ) b Y-b*wB (a:ℝ) b Y)*max 0 ((Y:ℝ)*(a-Y)) :=
    mul_nonneg (by linarith) (le_max_left _ _)
  have hYr : (Y:ℝ) ≤ a*b := by exact_mod_cast hY
  obtain ⟨h, hh⟩ : ∃ h : ℝ, (Y:ℝ) = a*h := ⟨Y/a, by field_simp⟩
  have h0 : 0 ≤ h := by
    have : (a:ℝ)*0 ≤ a*h := by rw [← hh, mul_zero]; positivity
    exact le_of_mul_le_mul_left this ha0
  have hhb : h ≤ b := by rw [hh] at hYr; exact le_of_mul_le_mul_left hYr ha0
  have cast1 : (((a+b+1:ℕ)):ℝ) = a+b+1 := by push_cast; ring
  rw [cast1]
  left
  have hN0 : (0:ℝ) < a+b := by linarith
  have o : 10*(b:ℝ) ≤ 7*(a+b) := oriented ha0 hb0 h0 hhb (hh ▸ ho)
  have hg : 163/2000*((a:ℝ)+b)^5+27/256*((a:ℝ)+b)^4 < g ((a:ℝ)+b+1) k := by
    obtain ⟨e, he⟩ : ∃ e, a+b+2 = 5*k+e := ⟨a+b+2-5*k, by omega⟩
    have hee : (a:ℝ)+b+2 = 5*k+e := by exact_mod_cast he
    have k6 : (6:ℝ) ≤ k := by exact_mod_cast (by omega : 6 ≤ k)
    exact g_big e (by omega) (k-6) k (a+b) (by linarith) (by ring) (by linarith)
  have m := mid (N := (a:ℝ)+b) (x := b/(a+b)) (y := h/b) (k := k) hN0
    (by rw [le_div_iff₀ hN0]
        have : (a:ℝ)+b < 4*b := by exact_mod_cast h4
        linarith)
    (by rw [div_le_iff₀ hN0]; linarith) (by positivity)
    (by rw [div_le_one hb0]; exact hhb) hg
  have e1 : ((a:ℝ)+b)*(1-b/(a+b)) = a := by field_simp; ring
  have e2 : ((a:ℝ)+b)*(b/(a+b)) = b := by field_simp
  have e3 : h/b*(b:ℝ) = h := by field_simp
  rw [e1, e2, e3, ← hh] at m
  linarith

theorem good {a b Y : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h3 : 3 ≤ a+b) (hY : Y ≤ a*b)
    (ho : b*wB (a:ℝ) b Y ≤ a*wA (a:ℝ) b Y) : Good a b Y := by
  rcases lt_or_ge (a+b) 28 with h | h
  · exact good_small ha hb h3 h hY ho
  rcases le_or_gt (4*b) (a+b) with h4 | h4
  · exact good_near hb h h4 ho
  · exact good_mid ha h hY h4 ho

end UnevenGraph

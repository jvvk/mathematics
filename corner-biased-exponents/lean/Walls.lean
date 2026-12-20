import Landscape
open Set
namespace Corner
def high (w : Pattern) (r : Ray) (K : ℤ) :=
  ∃ n : ℕ, 0 < n ∧ K+4 ≤ trail w r n ∧ ∀ i ≤ n, -K ≤ trail w r i
lemma high_axis {w : Pattern} {b : Bool} {K : ℤ}
    (p : high w (b,true) K) (m : high w (b,false) K) :
    ∃ l u : ℤ, l < 0 ∧ 0 < u ∧ K+4 ≤ altitude w b l ∧ K+4 ≤ altitude w b u ∧
      ∀ i, l ≤ i → i ≤ u → -K ≤ altitude w b i := by
  obtain ⟨p,hp,ep,bp⟩ := p
  obtain ⟨m,hm,em,bm⟩ := m
  refine ⟨-m,p,by omega,by omega,by rwa [alt_neg],by rwa [alt_pos],?_⟩
  intro i hi hj
  rw [altitude]; split
  · exact bp _ (by omega)
  · exact bm _ (by omega)

lemma nearby {w : Pattern} {x y : Site} (h : edge w x y) :
    x.1-1 ≤ y.1 ∧ y.1 ≤ x.1+1 ∧ x.2-1 ≤ y.2 ∧ y.2 ≤ x.2+1 := by
  rcases h with rfl|rfl <;> simp only [vertical,horizontal,partner] <;> split_ifs <;> omega

lemma closed_walls {w : Pattern} {K : ℤ} (hw : ∀ r, high w r K) :
    (component w origin).Finite := by
  obtain ⟨l,u,hl,hu,el,eu,bl⟩ := high_axis (hw (true,true)) (hw (true,false))
  obtain ⟨s,t,hs,ht,es,et,bs⟩ := high_axis (hw (false,true)) (hw (false,false))
  have base := (level_close w origin).2
  simp [score,origin] at base
  change level w origin ≤ 1 at base
  have bound (y : Site) (n : ℕ) (h : reach w origin n y) :
      l < y.1 ∧ y.1 < u ∧ s < y.2 ∧ y.2 < t := by
    induction n generalizing y with
    | zero => change y=origin at h; subst y; exact ⟨hl,hu,hs,ht⟩
    | succ n ih =>
      rcases h with a|⟨x,hx,e⟩
      · exact ih _ a
      have a := ih x hx
      have d := nearby e
      have low := bl y.1 (by omega) (by omega)
      have bot := bs y.2 (by omega) (by omega)
      have le := (level_close w y).1
      rw [←level_edge w x y e,level_component (x:=origin) (y:=x) ⟨n,hx⟩,score] at le
      have x1 : y.1 ≠ l := by intro h; rw [h] at le; omega
      have x2 : y.1 ≠ u := by intro h; rw [h] at le; omega
      have y1 : y.2 ≠ s := by intro h; rw [h] at le; omega
      have y2 : y.2 ≠ t := by intro h; rw [h] at le; omega
      omega
  refine ((finite_Ioo l u).prod (finite_Ioo s t)).subset ?_
  rintro y ⟨n,h⟩
  obtain ⟨a,b,c,d⟩ := bound y n h
  exact ⟨⟨a,b⟩,c,d⟩

def rise (w : Pattern) (r : Ray) (n : ℕ) : ℤ :=
  if w (line r (2*n)) then if w (line r (2*n+1)) then 0 else 1
  else if w (line r (2*n+1)) then -1 else 0
lemma split_step (w : Pattern) (r : Ray) (n : ℕ) :
    trail w r (2*(n+1)) = trail w r (2*n)+2*rise w r n := by
  rw [pair_step]; unfold rise sign; split_ifs <;> omega

-- A two-step walk tested for exit from the interval (0,H).
def hit (w : Pattern) (r : Ray) (H : ℤ) (n : ℕ) (i : ℤ) : ℕ → Prop
  | 0 => H ≤ i
  | t+1 => H ≤ i ∨ (0 < i ∧ hit w r H (n+1) (i+rise w r n) t)
lemma hit_bound {w : Pattern} {r : Ray} {H i : ℤ} {n t : ℕ}
    (h : hit w r H n i t) (hh : 0 < H) :
    ∃ m : ℕ, n ≤ m ∧ trail w r (2*n)+2*(H-i) ≤ trail w r (2*m) ∧
      ∀ j, 2*n ≤ j → j ≤ 2*m → trail w r (2*n)-2*i-1 ≤ trail w r j := by
  induction t generalizing n i with
  | zero =>
    rw [hit] at h
    have : H ≤ i := by simpa using h
    exact ⟨n,le_rfl,by omega,fun j hj hj' => by rw [show j=2*n by omega]; omega⟩
  | succ t ih =>
    rw [hit] at h
    rcases h with a|⟨a,g⟩
    · exact ⟨n,le_rfl,by omega,fun j hj hj' => by rw [show j=2*n by omega]; omega⟩
    have eq := split_step w r n
    obtain ⟨m,hm,he,k⟩ := ih (n:=n+1) (i:=i+rise w r n) g
    refine ⟨m,by omega,by omega,?_⟩
    intro j hj hj'
    by_cases b : 2*(n+1) ≤ j
    · have := k j b hj'; omega
    rcases (show j=2*n ∨ j=2*n+1 by omega) with e|e
    · rw [e]; omega
    · rw [e,trail_step]; have := step_size w r (2*n); omega

def goalHeight (n : ℕ) := 6*((n:ℤ)+1)
def startHeight (n : ℕ) := (n:ℤ)+1
def succeed (w : Pattern) (r : Ray) (n t : ℕ) :=
  hit w r (goalHeight n) n (startHeight n) t
lemma high_of_success {w : Pattern} {r : Ray} {n t : ℕ} (h : succeed w r n t) :
    high w r (4*(n:ℤ)+3) := by
  obtain ⟨m,hm,he,hb⟩ := hit_bound h (by unfold goalHeight; omega)
  unfold goalHeight startHeight at *
  have := trail_le w r (2*n)
  refine ⟨2*m,?_,by omega,?_⟩
  · by_contra! hh
    rw [show 2*m=0 by omega,trail_zero] at he; omega
  intro j hj
  by_cases a : 2*n ≤ j
  · have := hb j a hj; omega
  · have := trail_le w r j; omega
#print axioms closed_walls
end Corner


import LeanProofs.SymplecticBPD.Block

/-!
# The trajectory `B → ∇B → ∇²B → …` and its pops

* `Normal`: the grid is blank outside the `n × n` box (so a BPD is the same thing as its array of tiles); kept by
  every shift.
* Locality: a step started in row `x0` changes no cell in a row or column `< x0` (`nabla_spec`).
* `Pops n B L`: `L` is the list of pops `(a_i, r_i)` of the successive steps, ending at a grid with no off-diagonal
  blank. It exists and is unique (`pops_exists`, `pops_unique`).
* `pops_spec`: the involution of `B` is `s_{a_1} ⋯ s_{a_m} 1FPF s_{a_m} ⋯ s_{a_1}` (`conjW` of the reversed pop
  columns), the inversion count is `inv(1FPF) + 2m`, `n` is even, and the pops satisfy **O3** (`2 r ≤ a`) and
  **O1** (`r` weakly increasing).
-/

open Finset Relation

namespace SymplecticBPD

/-! ## Locality and normal grids -/

/-- A grid is blank outside the box `[1, n] × [1, n]`. -/
def Normal (n : ℕ) (g : Grid) : Prop := ∀ i j, ¬ (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n) → g i j = .blank

namespace ShiftCtx
variable {n : ℕ} {g : Grid} {x y x1 : ℕ} (c : ShiftCtx n g x y x1)
include c

theorem out {i k : ℕ} (h1 : ¬ inR x y x1 i k) (h2 : ¬ inR x y x1 k i) : symShift g x y x1 i k = g i k := by
  rw [c.symShift_eq]; exact c.h_out h1 h2

theorem normal (hN : Normal n g) : Normal n (symShift g x y x1) := by
  intro i j hij
  have := c.hs.hx; have := c.hs.hx1n; have := c.hs.hy; have := c.hs.hyn; have := c.hs.hxx1
  rw [c.out (by unfold inR; omega) (by unfold inR; omega)]
  exact hN i j hij

/-- A shift at a mark in rows `≥ x0` and columns `≥ x0 + 1` changes nothing in rows or columns `< x0`. -/
theorem low {x0 : ℕ} (hx : x0 ≤ x) (hy : x0 + 1 ≤ y) {i k : ℕ} (h : i < x0 ∨ k < x0) :
    symShift g x y x1 i k = g i k :=
  c.out (by unfold inR; omega) (by unfold inR; omega)

end ShiftCtx

section
variable {n : ℕ}

theorem Micro.props {x0 : ℕ} {s t : St} (I : MarkInv n x0 s) (h : Micro n s t) :
    (Normal n s.1 → Normal n t.1) ∧ ∀ i k, (i < x0 ∨ k < x0) → t.1 i k = s.1 i k := by
  cases h with
  | slide => exact ⟨id, fun _ _ _ => rfl⟩
  | hop => exact ⟨id, fun _ _ _ => rfl⟩
  | @move g x y x1 hnb hs hj =>
    have c := I.ctx hnb hs
    exact ⟨c.normal, fun i k h => c.low I.hx I.hy h⟩

theorem Final.props {x0 : ℕ} {s : St} {g' : Grid} {a : ℕ} (I : MarkInv n x0 s) (h : Final n s g' a) :
    (Normal n s.1 → Normal n g') ∧ ∀ i k, (i < x0 ∨ k < x0) → g' i k = s.1 i k := by
  cases h with
  | fin hnb hs hc =>
    have c := I.ctx hnb hs
    exact ⟨c.normal, fun i k h => c.low I.hx I.hy h⟩

theorem star_props {x0 : ℕ} {s t : St} (I : MarkInv n x0 s) (h : ReflTransGen (Micro n) s t) :
    (Normal n s.1 → Normal n t.1) ∧ ∀ i k, (i < x0 ∨ k < x0) → t.1 i k = s.1 i k := by
  induction h with
  | refl => exact ⟨id, fun _ _ _ => rfl⟩
  | tail hst hbc ih =>
    obtain ⟨p1, p2⟩ := Micro.props (I.star hst) hbc
    exact ⟨fun hN => p1 (ih.1 hN), fun i k h => by rw [p2 i k h, ih.2 i k h]⟩

/-- Everything one step does. -/
theorem nabla_spec {g g' : Grid} {a x0 : ℕ} (fb : FBPD n g) (hN : Normal n g) (h : Nabla n g g' a x0) :
    FBPD n g' ∧ Normal n g' ∧ x0 % 2 = 1 ∧ 1 ≤ x0 ∧ x0 + 1 ≤ a ∧ a < n ∧
      (∀ i k, (i < x0 ∨ k < x0) → g' i k = g i k) ∧
      (∀ i, 1 ≤ i → i ≤ n → w n g i = Equiv.swap a (a + 1) (w n g' (Equiv.swap a (a + 1) i))) ∧
      inv n g' + 2 = inv n g := by
  obtain ⟨y0, s, hst, hr, hf⟩ := h
  have I0 := hst.inv fb
  have I := I0.star hr
  obtain ⟨N1, U1⟩ := star_props I0 hr
  obtain ⟨N2, U2⟩ := hf.props I
  obtain ⟨fb', ha, ha1, han, hw, -, hinv⟩ := final_spec I hf
  have hy := I.hy
  obtain ⟨gs, xs, ys⟩ := s
  dsimp only at *
  subst ha
  refine ⟨fb', N2 (N1 hN), hst.odd fb, hst.hx0, hy, han, fun i k h => by rw [U2 i k h, U1 i k h], ?_, ?_⟩
  · intro i hi hin
    have hsi : 1 ≤ Equiv.swap a (a + 1) i ∧ Equiv.swap a (a + 1) i ≤ n := by
      rw [Equiv.swap_apply_def]; split_ifs <;> omega
    rw [hw _ hsi.1 hsi.2, Equiv.swap_apply_self, Equiv.swap_apply_self]
    -- the grid before the final shift has the same involution as `g`
    have key : ∀ t : St, ReflTransGen (Micro n) (g, x0, y0) t → ∀ j, 1 ≤ j → j ≤ n → w n t.1 j = w n g j := by
      intro t ht
      induction ht with
      | refl => intro j _ _; rfl
      | @tail b c' hb hbc ih =>
        intro j hj hjn
        rw [← ih j hj hjn]
        have Ib := I0.star hb
        cases hbc with
        | slide => rfl
        | hop => rfl
        | move hnb hs hj' => exact ((Ib.ctx hnb hs).nonfinal hj').2 j hj hjn
    exact (key _ hr i hi hin).symm
  · have key : ∀ t : St, ReflTransGen (Micro n) (g, x0, y0) t → inv n t.1 = inv n g := by
      intro t ht
      induction ht with
      | refl => rfl
      | @tail b c' hb hbc ih =>
        rw [← ih]
        have Ib := I0.star hb
        cases hbc with
        | slide => rfl
        | hop => rfl
        | @move gb xb yb x1 hnb hs hj' =>
          have c := Ib.ctx hnb hs
          obtain ⟨hr', hw'⟩ := c.nonfinal hj'
          -- same involution, both symmetric: same `π`, so the same inversion count
          unfold inv
          refine sum_congr rfl (fun u hu => sum_congr rfl (fun v hv => ?_))
          simp only [mem_Icc] at hu hv
          dsimp only
          rw [c.symm.pi_eq_w, c.symm.pi_eq_w, Ib.fb.hsym.pi_eq_w, Ib.fb.hsym.pi_eq_w, hw' u hu.1 hu.2,
            hw' v hv.1 hv.2]
    rw [← key _ hr]; exact hinv

end

/-! ## Words -/

/-- `s_b` as a function. -/
def sw (b : ℕ) (c : ℕ) : ℕ := Equiv.swap b (b + 1) c

/-- `conjW [b_1, …, b_l] f = s_{b_l} ⋯ s_{b_1} f s_{b_1} ⋯ s_{b_l}`. -/
def conjW : List ℕ → (ℕ → ℕ) → ℕ → ℕ
  | [], f => f
  | b :: L, f => conjW L (fun c => sw b (f (sw b c)))

theorem conjW_append (L : List ℕ) (b : ℕ) (f : ℕ → ℕ) :
    conjW (L ++ [b]) f = fun c => sw b (conjW L f (sw b c)) := by
  induction L generalizing f with
  | nil => rfl
  | cons b' L ih => exact ih _

theorem sw_range {n b c : ℕ} (hb : 1 ≤ b) (hbn : b < n) (hc : 1 ≤ c) (hcn : c ≤ n) :
    1 ≤ sw b c ∧ sw b c ≤ n := by
  unfold sw; rw [Equiv.swap_apply_def]; split_ifs <;> omega

theorem sw_sw (b c : ℕ) : sw b (sw b c) = c := Equiv.swap_apply_self _ _ _

/-- The inversion count of a function on `[1, n]`. -/
def invF (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if c < d ∧ f d < f c then 1 else 0

theorem inv_eq_invF (n : ℕ) (g : Grid) : inv n g = invF n (π n g) := rfl

theorem invF_congr {n : ℕ} {f f' : ℕ → ℕ} (h : ∀ c, 1 ≤ c → c ≤ n → f c = f' c) : invF n f = invF n f' := by
  unfold invF
  refine sum_congr rfl (fun c hc => sum_congr rfl (fun d hd => ?_))
  simp only [mem_Icc] at hc hd
  rw [h c hc.1 hc.2, h d hd.1 hd.2]

theorem sw_lt {b u v : ℕ} (h : sw b u < sw b v) : u < v ∨ (u = b + 1 ∧ v = b) := by
  unfold sw at h; rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at h
  split_ifs at h <;> omega

/-- Conjugating by `s_b` adds at most two inversions. -/
theorem invF_conj_le {n b : ℕ} {f : ℕ → ℕ} (hb : 1 ≤ b) (hbn : b < n)
    (hinj : ∀ c d, 1 ≤ c → c ≤ n → 1 ≤ d → d ≤ n → f c = f d → c = d) :
    invF n (fun c => sw b (f (sw b c))) ≤ invF n f + 2 := by
  have hre : invF n (fun c => sw b (f (sw b c))) = ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n,
      if sw b c < sw b d ∧ sw b (f d) < sw b (f c) then 1 else 0 := by
    unfold invF
    rw [← sum_swap (n := n) hb hbn]
    refine sum_congr rfl (fun c _ => ?_)
    rw [← sum_swap (n := n) hb hbn]
    refine sum_congr rfl (fun d _ => ?_)
    simp only [sw, Equiv.swap_apply_self]
    rfl
  have hpt : ∀ c d, (if sw b c < sw b d ∧ sw b (f d) < sw b (f c) then 1 else 0 : ℕ) ≤
      (if c < d ∧ f d < f c then 1 else 0) + (if c = b + 1 ∧ d = b then 1 else 0) +
        (if f c = b ∧ f d = b + 1 then 1 else 0) := by
    intro c d
    by_cases h : sw b c < sw b d ∧ sw b (f d) < sw b (f c)
    · rcases sw_lt h.1 with h1 | h1 <;> rcases sw_lt h.2 with h2 | h2 <;> split_ifs <;> omega
    · simp [h]
  have h2 : ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, (if c = b + 1 ∧ d = b then 1 else 0 : ℕ) ≤ 1 := by
    rw [sum_eq_single (b + 1), sum_eq_single b]
    · simp
    · intro d _ hd; simp [hd]
    · intro h; simp at h; omega
    · intro c _ hc; simp [hc]
    · intro h; simp at h; omega
  have h3 : ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, (if f c = b ∧ f d = b + 1 then 1 else 0 : ℕ) ≤ 1 := by
    have hc1 : ∀ v, ∑ c ∈ Icc 1 n, (if f c = v then 1 else 0 : ℕ) ≤ 1 := by
      intro v
      rw [sum_boole]
      refine card_le_one.mpr (fun c hc d hd => ?_)
      simp only [mem_filter, mem_Icc] at hc hd
      exact hinj c d hc.1.1 hc.1.2 hd.1.1 hd.1.2 (hc.2.trans hd.2.symm)
    refine le_trans (sum_le_sum (fun c _ => (?_ : ∑ d ∈ Icc 1 n, (if f c = b ∧ f d = b + 1 then 1 else 0 : ℕ) ≤
      if f c = b then 1 else 0))) (hc1 b)
    by_cases hcb : f c = b
    · simp only [hcb, true_and, ↓reduceIte]; exact hc1 (b + 1)
    · simp [hcb]
  rw [hre]
  calc _ ≤ ∑ c ∈ Icc 1 n, ∑ d ∈ Icc 1 n, ((if c < d ∧ f d < f c then 1 else 0) +
        (if c = b + 1 ∧ d = b then 1 else 0) + (if f c = b ∧ f d = b + 1 then 1 else 0) : ℕ) :=
        sum_le_sum (fun c _ => sum_le_sum (fun d _ => hpt c d))
    _ = _ := by simp only [sum_add_distrib]; rfl
    _ ≤ invF n f + 1 + 1 := by unfold invF; omega
    _ = invF n f + 2 := by ring

/-- A word of length `l` changes the inversion count by at most `2 l`. -/
theorem invF_conjW_le {n : ℕ} : ∀ (L : List ℕ) (f : ℕ → ℕ), (∀ b ∈ L, 1 ≤ b ∧ b < n) →
    (∀ c, 1 ≤ c → c ≤ n → 1 ≤ f c ∧ f c ≤ n) →
    (∀ c d, 1 ≤ c → c ≤ n → 1 ≤ d → d ≤ n → f c = f d → c = d) →
    invF n (conjW L f) ≤ invF n f + 2 * L.length := by
  intro L
  induction L with
  | nil => intro f _ _ _; simp [conjW]
  | cons b L ih =>
    intro f hL hr hinj
    have hb := hL b (List.mem_cons_self ..)
    have hr' : ∀ c, 1 ≤ c → c ≤ n → 1 ≤ sw b (f (sw b c)) ∧ sw b (f (sw b c)) ≤ n := by
      intro c h1 h2
      obtain ⟨a1, a2⟩ := sw_range hb.1 hb.2 h1 h2
      obtain ⟨a3, a4⟩ := hr _ a1 a2
      exact sw_range hb.1 hb.2 a3 a4
    have hinj' : ∀ c d, 1 ≤ c → c ≤ n → 1 ≤ d → d ≤ n → sw b (f (sw b c)) = sw b (f (sw b d)) → c = d := by
      intro c d h1 h2 h3 h4 he
      have e1 := congrArg (sw b) he
      rw [sw_sw, sw_sw] at e1
      obtain ⟨a1, a2⟩ := sw_range hb.1 hb.2 h1 h2
      obtain ⟨a3, a4⟩ := sw_range hb.1 hb.2 h3 h4
      have e2 := hinj _ _ a1 a2 a3 a4 e1
      have e3 := congrArg (sw b) e2
      rwa [sw_sw, sw_sw] at e3
    have h1 := ih _ (fun b' hb' => hL b' (List.mem_cons_of_mem _ hb')) hr' hinj'
    have h2 := invF_conj_le (f := f) hb.1 hb.2 hinj
    simp only [conjW, List.length_cons]
    omega

/-! ## The trajectory -/

/-- Pang's `r` for a step started in row `x0`. -/
def rOf (x0 : ℕ) : ℕ := 1 + (x0 - 1) / 2

/-- `L` is the list of pops of the successive steps of `∇^fpf`, ending at a grid with no off-diagonal blank. -/
inductive Pops (n : ℕ) : Grid → List (ℕ × ℕ) → Prop
  | done {g : Grid} : (∀ i, 1 ≤ i → i ≤ n → ¬ RowBlank n g i) → Pops n g []
  | step {g g' : Grid} {a x0 : ℕ} {L : List (ℕ × ℕ)} : Nabla n g g' a x0 → Pops n g' L →
      Pops n g ((a, rOf x0) :: L)

section
variable {n : ℕ}

theorem pops_exists : ∀ m (g : Grid), inv n g = m → FBPD n g → Normal n g → ∃ L, Pops n g L := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro g hm fb hN
  classical
  by_cases hex : ∃ i, 1 ≤ i ∧ i ≤ n ∧ RowBlank n g i
  · obtain ⟨x0, y0, hst⟩ := exists_start hex
    obtain ⟨t, g', a, ht, hf⟩ := exists_final (n - y0) (g, x0, y0) rfl (hst.inv fb)
    have hN' : Nabla n g g' a x0 := ⟨y0, t, hst, ht, hf⟩
    obtain ⟨fb', N', -, -, -, -, -, -, hinv⟩ := nabla_spec fb hN hN'
    obtain ⟨L, hL⟩ := ih (inv n g') (by omega) g' rfl fb' N'
    exact ⟨_, Pops.step hN' hL⟩
  · push Not at hex
    exact ⟨[], Pops.done (fun i h1 h2 => hex i h1 h2)⟩

theorem pops_unique {g : Grid} {L L' : List (ℕ × ℕ)} (h : Pops n g L) (h' : Pops n g L') : L = L' := by
  induction h generalizing L' with
  | done hno =>
    cases h' with
    | done => rfl
    | step hN _ =>
      obtain ⟨y0, _, hst, _, _⟩ := hN
      exact (hno _ hst.hx0 hst.hx0n ⟨y0, hst.hy0, hst.hy0n, hst.offd, hst.blank⟩).elim
  | step hN _ ih =>
    cases h' with
    | done hno =>
      obtain ⟨y0, _, hst, _, _⟩ := hN
      exact (hno _ hst.hx0 hst.hx0n ⟨y0, hst.hy0, hst.hy0n, hst.offd, hst.blank⟩).elim
    | step hN' hL' =>
      obtain ⟨rfl, rfl, rfl⟩ := nabla_unique hN hN'
      rw [ih hL']

/-- What the list of pops records. -/
theorem pops_spec {g : Grid} {L : List (ℕ × ℕ)} (h : Pops n g L) (fb : FBPD n g) (hN : Normal n g) :
    (∀ c, 1 ≤ c → c ≤ n → w n g c = conjW (L.map Prod.fst).reverse fpf1 c) ∧
      inv n g = invF n fpf1 + 2 * L.length ∧ n % 2 = 0 ∧
      (∀ p ∈ L, 2 * p.2 ≤ p.1 ∧ 1 ≤ p.1 ∧ p.1 < n) ∧ L.IsChain (fun p q => p.2 ≤ q.2) := by
  induction h with
  | @done g hno =>
    have hw := w_block fb hno
    have hev : n % 2 = 0 := by
      by_contra ho
      have hn1 : 1 ≤ n := by omega
      have := w_range fb.hg hn1 le_rfl
      rw [hw n hn1 le_rfl] at this
      simp [fpf1, show n % 2 = 1 by omega] at this
    refine ⟨hw, ?_, hev, by simp, by simp⟩
    rw [inv_eq_invF, List.length_nil, Nat.mul_zero, Nat.add_zero]
    refine invF_congr (fun c h1 h2 => ?_)
    rw [fb.hsym.pi_eq_w, hw c h1 h2]
  | @step g g' a x0 L hNab hL ih =>
    obtain ⟨fb', N', hodd, hx0, hax, han, -, hw, hinv⟩ := nabla_spec fb hN hNab
    obtain ⟨ihw, ihinv, hev, ihp, ihc⟩ := ih fb' N'
    refine ⟨?_, ?_, hev, ?_, ?_⟩
    · intro c hc hcn
      have hr := sw_range (b := a) (by omega) han hc hcn
      rw [hw c hc hcn, show Equiv.swap a (a + 1) (w n g' (Equiv.swap a (a + 1) c)) =
        sw a (w n g' (sw a c)) from rfl, ihw _ hr.1 hr.2]
      simp only [List.map_cons, List.reverse_cons, conjW_append]
    · simp only [List.length_cons]; omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp only [rOf]; omega
      · exact ihp p hp
    · refine List.IsChain.cons ihc ?_
      intro q hq
      cases hL with
      | done => simp at hq
      | @step _ g'' a' x0' L' hNab' _ =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
        subst hq
        -- O1: the next step starts in a row `≥ x0`
        obtain ⟨y0', _, hst', _, _⟩ := hNab'
        obtain ⟨-, -, -, -, -, -, hU, -, -⟩ := nabla_spec fb hN hNab
        obtain ⟨y0, _, hst, _, _⟩ := hNab
        have : x0 ≤ x0' := by
          by_contra hlt
          refine hst.first x0' hst'.hx0 (by omega) ⟨y0', hst'.hy0, hst'.hy0n, hst'.offd, ?_⟩
          rw [← hU x0' y0' (Or.inl (by omega))]; exact hst'.blank
        simp only [rOf]; omega

end

end SymplecticBPD

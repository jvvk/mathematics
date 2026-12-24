-- Copyright (c) 2026 Vít Plánočka. MIT license, see NOTICE.md.
import SawBound.Factorization
namespace SawBound.Growth

open List

/-! ## 1. The step function, the endpoint, and translation equivariance -/

/-- The one-step update used by `SawBound.path`.  By definition
`path w = w.scanl stepFn 0`. -/
def stepFn (p : ℤ × ℤ) (s : Step) : ℤ × ℤ := (p.1 + s.delta.1, p.2 + s.delta.2)

theorem path_eq_scanl (w : List Step) : path w = w.scanl stepFn 0 := rfl

/-- The endpoint of a walk, as a `foldl`.  `endX w = (endpt w).1` (`endX_eq_endpt`). -/
def endpt (w : List Step) : ℤ × ℤ := w.foldl stepFn 0

@[simp] theorem path_ne_nil (w : List Step) : path w ≠ [] := by
  rw [path_eq_scanl]; exact List.scanl_ne_nil

theorem getLast_path (w : List Step) (h : path w ≠ []) : (path w).getLast h = endpt w :=
  List.getLast_scanl h

theorem endX_eq_endpt (w : List Step) : endX w = (endpt w).1 :=
  congrArg Prod.fst (getLast_path w (path_ne_nil w))

theorem stepFn_add (q p : ℤ × ℤ) (s : Step) : stepFn (q + p) s = q + stepFn p s := by
  simp [stepFn, Prod.ext_iff, add_assoc]

@[simp] theorem stepFn_zero (s : Step) : stepFn 0 s = s.delta := by
  simp [stepFn]

theorem scanl_stepFn_translate (q : ℤ × ℤ) (p : ℤ × ℤ) (w : List Step) :
    w.scanl stepFn (q + p) = (w.scanl stepFn p).map (q + ·) := by
  induction w generalizing p with
  | nil => simp
  | cons s w ih => simp [List.scanl_cons, stepFn_add, ih]

/-- Starting the scan at `q` translates the whole path by `q`. -/
theorem scanl_stepFn_base (q : ℤ × ℤ) (w : List Step) :
    w.scanl stepFn q = (path w).map (q + ·) := by
  have h := scanl_stepFn_translate q 0 w
  rw [add_zero] at h
  rw [h, path_eq_scanl]

theorem foldl_stepFn_translate (q : ℤ × ℤ) (p : ℤ × ℤ) (w : List Step) :
    w.foldl stepFn (q + p) = q + w.foldl stepFn p := by
  induction w generalizing p with
  | nil => simp
  | cons s w ih => simp [List.foldl_cons, stepFn_add, ih]

theorem foldl_stepFn_base (q : ℤ × ℤ) (w : List Step) :
    w.foldl stepFn q = q + endpt w := by
  have h := foldl_stepFn_translate q 0 w
  rwa [add_zero] at h

@[simp] theorem endpt_nil : endpt [] = 0 := rfl

theorem endpt_cons (s : Step) (w : List Step) : endpt (s :: w) = s.delta + endpt w := by
  unfold endpt
  rw [List.foldl_cons, stepFn_zero]
  exact foldl_stepFn_base _ _

theorem endpt_append (u v : List Step) : endpt (u ++ v) = endpt u + endpt v := by
  unfold endpt
  rw [List.foldl_append]
  exact foldl_stepFn_base _ _

theorem endX_append (u v : List Step) : endX (u ++ v) = endX u + endX v := by
  simp [endX_eq_endpt, endpt_append]

/-! ## 2. `path` under `cons` and `append` -/

theorem path_cons (s : Step) (w : List Step) :
    path (s :: w) = 0 :: (path w).map (s.delta + ·) := by
  rw [path_eq_scanl, List.scanl_cons, stepFn_zero, scanl_stepFn_base]

theorem path_eq_cons (w : List Step) : path w = 0 :: (path w).tail := by
  cases w with
  | nil => rfl
  | cons s w => rw [path_cons]; simp

/-- **The translation lemma.**  Concatenating walks concatenates their paths, the second
one translated by the endpoint of the first (and with its duplicated origin dropped). -/
theorem path_append (u v : List Step) :
    path (u ++ v) = path u ++ (path v).tail.map (endpt u + ·) := by
  rw [path_eq_scanl (u ++ v), List.scanl_append]
  congr 1
  rw [show List.foldl stepFn 0 u = endpt u from rfl, scanl_stepFn_base, List.map_tail]

/-- The tail of the concatenated path. -/
theorem tail_path_append (u v : List Step) :
    (path (u ++ v)).tail = (path u).tail ++ (path v).tail.map (endpt u + ·) := by
  rw [path_append]
  conv_lhs => rw [path_eq_cons u]
  simp

theorem drop_path (w : List Step) : (path w).drop w.length = [endpt w] := by
  induction w with
  | nil => rfl
  | cons s w ih =>
      rw [path_cons, List.length_cons, List.drop_succ_cons, ← List.map_drop, ih, endpt_cons]
      simp

/-- **The translation lemma, second factor.**  Dropping the first walk's steps from the
concatenated path recovers the second walk's path, translated. -/
theorem drop_path_append (u v : List Step) :
    (path (u ++ v)).drop u.length = (path v).map (endpt u + ·) := by
  have h1 : u.length ≤ (path u).length := by rw [path_length]; omega
  have h2 : (path v).map (endpt u + ·) = endpt u :: (path v).tail.map (endpt u + ·) := by
    conv_lhs => rw [path_eq_cons v]
    simp
  rw [path_append, List.drop_append_of_le_length h1, drop_path, h2]
  rfl

/-- The same statement, phrased at a cut index — the form Layer 2 will use. -/
theorem path_split (w : List Step) (i : ℕ) :
    path w = path (w.take i)
             ++ (path (w.drop i)).tail.map (endpt (w.take i) + ·) := by
  conv_lhs => rw [← List.take_append_drop i w]
  exact path_append _ _

/-! ## 3. Self-avoidance under concatenation -/

theorem IsSAW.of_append_left {u v : List Step} (h : IsSAW (u ++ v)) : IsSAW u := by
  unfold IsSAW at h ⊢
  rw [path_append] at h
  exact h.of_append_left

theorem IsSAW.of_append_right {u v : List Step} (h : IsSAW (u ++ v)) : IsSAW v := by
  unfold IsSAW at h ⊢
  have h2 : ((path (u ++ v)).drop u.length).Nodup :=
    List.Nodup.sublist (List.drop_sublist _ _) h
  rw [drop_path_append] at h2
  exact List.Nodup.of_map _ h2

def eWalk (n : ℕ) : Walk n := fun _ => Step.E

theorem toList_eWalk (n : ℕ) : toList (eWalk n) = List.replicate n Step.E :=
  List.ofFn_const n Step.E

theorem isBridge_replicate_E (n : ℕ) : IsBridge (List.replicate (n + 1) Step.E) := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [List.replicate_succ']
      exact isBridge_append ih (by decide)

theorem isSAW_replicate_E (n : ℕ) : IsSAW (List.replicate n Step.E) := by
  cases n with
  | zero => simp [IsSAW, path]
  | succ m => exact (isBridge_replicate_E m).2.1

theorem c_pos (n : ℕ) : 0 < c n := by
  unfold c
  rw [Fintype.card_pos_iff]
  exact ⟨⟨eWalk n, by rw [toList_eWalk]; exact isSAW_replicate_E n⟩⟩

/-- `b 0 = 0` (the empty walk is not a bridge), so positivity of `b` needs `n ≠ 0`. -/
theorem b_pos {n : ℕ} (hn : n ≠ 0) : 0 < b n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold b
  rw [Fintype.card_pos_iff]
  exact ⟨⟨eWalk (m + 1), by rw [toList_eWalk]; exact isBridge_replicate_E m⟩⟩

/-! ### Submultiplicativity of `c` -/

theorem toList_split {m n : ℕ} (f : Walk (m + n)) :
    toList f = toList (fun i : Fin m => f (i.castLE (Nat.le_add_right m n)))
             ++ toList (fun i : Fin n => f (i.natAdd m)) :=
  List.ofFn_add

theorem c_add_le (m n : ℕ) : c (m + n) ≤ c m * c n := by
  classical
  have key : ∀ x : {f : Walk (m + n) // IsSAW (toList f)},
      IsSAW (toList (fun i : Fin m => x.1 (i.castLE (Nat.le_add_right m n)))) ∧
      IsSAW (toList (fun i : Fin n => x.1 (i.natAdd m))) := by
    intro x
    have h := x.2
    rw [toList_split] at h
    exact ⟨IsSAW.of_append_left h, IsSAW.of_append_right h⟩
  unfold c
  rw [← Fintype.card_prod]
  refine Fintype.card_le_of_injective
    (fun x => (⟨_, (key x).1⟩, ⟨_, (key x).2⟩)) ?_
  intro x y hxy
  have h1 : (fun i : Fin m => x.1 (i.castLE (Nat.le_add_right m n)))
          = (fun i : Fin m => y.1 (i.castLE (Nat.le_add_right m n))) :=
    congrArg Subtype.val (congrArg Prod.fst hxy)
  have h2 : (fun i : Fin n => x.1 (i.natAdd m))
          = (fun i : Fin n => y.1 (i.natAdd m)) :=
    congrArg Subtype.val (congrArg Prod.snd hxy)
  apply Subtype.ext
  apply List.ofFn_injective
  show toList x.1 = toList y.1
  rw [toList_split, toList_split, h1, h2]

/-! ## 7. Fekete: `mu` is a genuine limit -/

open Filter Topology

theorem subadditive_log_c : Subadditive (fun n : ℕ => Real.log (c n)) := by
  intro m n
  have h1 : (0 : ℝ) < (c m : ℝ) := by exact_mod_cast c_pos m
  have h2 : (0 : ℝ) < (c n : ℝ) := by exact_mod_cast c_pos n
  have h3 : ((c (m + n) : ℕ) : ℝ) ≤ (c m : ℝ) * (c n : ℝ) := by
    exact_mod_cast c_add_le m n
  calc Real.log (c (m + n)) ≤ Real.log ((c m : ℝ) * (c n : ℝ)) :=
        Real.log_le_log (by exact_mod_cast c_pos (m + n)) h3
    _ = Real.log (c m) + Real.log (c n) := Real.log_mul (ne_of_gt h1) (ne_of_gt h2)

theorem log_c_nonneg (n : ℕ) : 0 ≤ Real.log (c n) := by
  apply Real.log_nonneg
  exact_mod_cast c_pos n

theorem bddBelow_log_c : BddBelow (Set.range fun n : ℕ => Real.log (c n) / n) := by
  refine ⟨0, ?_⟩
  rintro x ⟨n, rfl⟩
  positivity

/-- `(c n)^(1/n)` is the exponential of `log (c n) / n`, for every `n` (including `n = 0`,
where both sides are `1`). -/
theorem rpow_eq_exp (n : ℕ) :
    (c n : ℝ) ^ ((1 : ℝ) / n) = Real.exp (Real.log (c n) / n) := by
  have hpos : (0 : ℝ) < (c n : ℝ) := by exact_mod_cast c_pos n
  rw [Real.rpow_def_of_pos hpos]
  ring_nf

theorem tendsto_rpow_c :
    Filter.Tendsto (fun n : ℕ => (c n : ℝ) ^ ((1 : ℝ) / n)) Filter.atTop
      (nhds (Real.exp subadditive_log_c.lim)) := by
  have h := subadditive_log_c.tendsto_lim bddBelow_log_c
  have h2 := (Real.continuous_exp.tendsto _).comp h
  have hfun : (fun n : ℕ => (c n : ℝ) ^ ((1 : ℝ) / n))
      = fun n : ℕ => Real.exp (Real.log (c n) / n) := funext rpow_eq_exp
  rw [hfun]
  simpa [Function.comp_def] using h2

theorem mu_eq_exp_lim : mu = Real.exp subadditive_log_c.lim :=
  tendsto_rpow_c.limsup_eq

theorem tendsto_mu :
    Filter.Tendsto (fun n : ℕ => (c n : ℝ) ^ ((1 : ℝ) / n)) Filter.atTop (nhds mu) := by
  rw [mu_eq_exp_lim]; exact tendsto_rpow_c

theorem mu_pos : 0 < mu := by
  rw [mu_eq_exp_lim]; exact Real.exp_pos _

/-- `mu` is a lower bound for every `(c n)^(1/n)`, `n ≥ 1`. -/
theorem mu_le {n : ℕ} (hn : n ≠ 0) : mu ≤ (c n : ℝ) ^ ((1 : ℝ) / n) := by
  rw [mu_eq_exp_lim, rpow_eq_exp]
  exact Real.exp_le_exp.2 (subadditive_log_c.lim_le_div bddBelow_log_c hn)

/-- Fekete in infimum form. -/
theorem mu_eq_sInf :
    mu = sInf ((fun n : ℕ => (c n : ℝ) ^ ((1 : ℝ) / n)) '' Set.Ici 1) := by
  apply le_antisymm
  · apply le_csInf
    · exact ⟨(c 1 : ℝ) ^ ((1 : ℝ) / (1 : ℕ)), ⟨1, le_refl 1, rfl⟩⟩
    · rintro x ⟨n, hn, rfl⟩
      have hn' : 1 ≤ n := Set.mem_Ici.1 hn
      exact mu_le (by omega)
  · have hbdd : BddBelow ((fun n : ℕ => (c n : ℝ) ^ ((1 : ℝ) / n)) '' Set.Ici 1) := by
      refine ⟨mu, ?_⟩
      rintro x ⟨n, hn, rfl⟩
      have hn' : 1 ≤ n := Set.mem_Ici.1 hn
      exact mu_le (by omega)
    refine ge_of_tendsto tendsto_mu ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact csInf_le hbdd ⟨n, hn, rfl⟩

/-- The classical consequence `mu ^ n ≤ c n`. -/
theorem mu_pow_le_c {n : ℕ} (hn : n ≠ 0) : mu ^ n ≤ (c n : ℝ) := by
  have h1 : mu ^ n ≤ ((c n : ℝ) ^ ((1 : ℝ) / n)) ^ n :=
    pow_le_pow_left₀ mu_pos.le (mu_le hn) n
  have hpos : (0 : ℝ) < (c n : ℝ) := by exact_mod_cast c_pos n
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h2 : ((c n : ℝ) ^ ((1 : ℝ) / n)) ^ n = (c n : ℝ) := by
    rw [← Real.rpow_natCast ((c n : ℝ) ^ ((1 : ℝ) / n)) n, ← Real.rpow_mul hpos.le,
      one_div, inv_mul_cancel₀ hn', Real.rpow_one]
  rwa [h2] at h1

end SawBound.Growth

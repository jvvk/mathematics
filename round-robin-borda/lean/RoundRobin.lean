module
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.Group.Fin.Basic


@[expose] public section

/-!
# Optimal fixed picking orders under independent uniform Borda preferences

The main theorem is Draft.optimal_iff_roundRobin. Its left hand side is an
inequality of finite averages over all profiles. Its right hand side uses a
queue containing every agent once. The algorithm always moves the head to
the back. No divisibility assumption is imposed on the word length.

1. Coefficients, the two exchanges, and optimality of the greedy rule.
2. The state gap and the equivalence with queue rotation.
3. The uniform profile bijection and the list of ranks actually awarded.
4. Borda expectations and the main theorem.
-/

/-! Expected Borda welfare in a sincere draft. All quantities are rational.
    The factor index is the number of turns AFTER the current one. -/
namespace Draft
open Finset
variable {ι : Type} [DecidableEq ι]

def f (k : ℕ) : ℚ := ((k : ℚ) + 1) / (k + 2)
lemma fp (k : ℕ) : 0 < f k := by unfold f; positivity
lemma fl (k : ℕ) : f k < 1 := by
  unfold f
  rw [div_lt_iff₀ (by positivity)]
  linarith
lemma fi (k : ℕ) : f k < f (k+1) := by
  unfold f
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

def step (s : ι → ℚ) (i : ι) (k : ℕ) (j : ι) :=
  if j = i then f k * s i else s j

def coeff : List ι → ι → ℚ
  | [], _ => 0
  | i :: w, j => if j = i then f w.length * (1 + coeff w j) else coeff w j

lemma cnn (w : List ι) (j : ι) : 0 ≤ coeff w j := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    rw [coeff]
    split
    · exact mul_nonneg (fp _).le (by linarith)
    · exact ih

variable [Fintype ι]
def val (s : ι → ℚ) (w : List ι) := ∑ j, s j * coeff w j
def Best (s : ι → ℚ) (w : List ι) :=
  ∀ v : List ι, v.length = w.length → val s v ≤ val s w
def Top (s : ι → ℚ) (i : ι) := ∀ j, s j ≤ s i

lemma bell (s : ι → ℚ) (i : ι) (w : List ι) :
    val s (i::w) = s i * f w.length + val (step s i w.length) w := by
  unfold val
  conv_rhs => lhs; rw [← show (∑ j : ι, if j = i then s i * f w.length else 0) =
    s i * f w.length by simp]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : j = i
  · subst j; simp [coeff, step]; ring
  · simp [coeff, step, e]

omit [Fintype ι] in
lemma renameCoeff (e : ι ≃ ι) (w : List ι) (i : ι) :
    coeff (w.map e) (e i) = coeff w i := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [coeff, ih]

lemma swapGain (s : ι → ℚ) (w : List ι) (a b : ι) (h : a ≠ b) :
    val s (w.map (Equiv.swap a b)) - val s w =
    (s a - s b) * (coeff w b - coeff w a) := by
  unfold val
  rw [← Equiv.sum_comp (Equiv.swap a b) (fun j => s j * coeff (w.map (Equiv.swap a b)) j),
      ← sum_sub_distrib]
  let d := fun j => if j = a then (s b - s a) * coeff w a else (0:ℚ)
  let g := fun j => if j = b then (s a - s b) * coeff w b else (0:ℚ)
  trans ∑ j, (d j + g j)
  · apply sum_congr rfl
    intro j _
    rw [renameCoeff]
    by_cases ha : j = a
    · subst j; simp [d,g,h]; ring
    by_cases hb : j = b
    · subst j; simp [d,g,h.symm]; ring
    simp [d,g,Equiv.swap_apply_def,ha,hb]
  · rw [sum_add_distrib]; simp [d,g]; ring

lemma adjacent (s : ι → ℚ) (w : List ι) (a b : ι) (h : a ≠ b) :
    val s (a::b::w) - val s (b::a::w) =
    (f (w.length+1) - f w.length) *
    (s a * (1 + coeff w a) - s b * (1 + coeff w b)) := by
  unfold val
  rw [← sum_sub_distrib]
  let d := fun j => if j = a then (f (w.length+1) - f w.length) * s a * (1 + coeff w a) else 0
  let g := fun j => if j = b then (f w.length - f (w.length+1)) * s b * (1 + coeff w b) else 0
  trans ∑ j, (d j + g j)
  · apply sum_congr rfl
    intro j _
    by_cases ha : j = a
    · subst j; simp [d,g,h,coeff]; ring
    by_cases hb : j = b
    · subst j; simp [d,g,h.symm,coeff]; ring
    simp [d,g,ha,hb,coeff]
  · rw [sum_add_distrib]; simp [d,g]; ring

/-- If the second picker had a higher state, either exchange the first
two slots or exchange both names throughout the word. -/
lemma exchange {s : ι → ℚ} {a b : ι} (pos : ∀ i, 0 < s i)
    (lt : s b < s a) (w : List ι) : ¬Best s (b::a::w) := by
  intro opt
  have h : a ≠ b := by intro e; subst a; exact lt_irrefl _ lt
  rcases le_total (coeff w b) (coeff w a) with H | H
  · have d := adjacent s w a b h
    have q : s b * (1 + coeff w b) < s a * (1 + coeff w a) :=
      mul_lt_mul_of_pos_right lt (by linarith [cnn w b] : 0 < 1 + coeff w b) |>.trans_le
        (mul_le_mul_of_nonneg_left (by linarith) (pos a).le)
    have r := mul_pos (sub_pos.mpr (fi w.length)) (sub_pos.mpr q)
    linarith [opt (a::b::w) rfl]
  · have d := swapGain s (b::a::w) a b h
    have q : coeff (b::a::w) a < coeff (b::a::w) b := by
      simp only [coeff, ite_false, ite_true, h, h.symm, List.length_cons]
      exact (mul_lt_mul_of_pos_right (fi w.length) (by linarith [cnn w a] : 0 < 1 + coeff w a)).trans_le
        (mul_le_mul_of_nonneg_left (by linarith) (fp _).le)
    have r := mul_pos (sub_pos.mpr lt) (sub_pos.mpr q)
    linarith [opt ((b::a::w).map (Equiv.swap a b)) (List.length_map ..)]

lemma tailBest {s : ι → ℚ} {b : ι} {w : List ι} (hw : Best s (b::w)) :
    Best (step s b w.length) w := by
  intro v hv
  have d := hw (b::v) (by simp [hv])
  rw [bell,bell,hv] at d
  exact le_of_add_le_add_left d

lemma tie {s : ι → ℚ} {a b : ι} {w : List ι} (hw : Best s (b::w))
    (eq : s a = s b) : ∃ u : List ι, u.length = w.length ∧ Best s (a::u) := by
  by_cases e : a = b
  · subst a; exact ⟨w,rfl,hw⟩
  have g := swapGain s (b::w) a b e
  simp [eq] at g
  refine ⟨w.map (Equiv.swap a b), List.length_map .., ?_⟩
  intro v hv
  rw [sub_eq_zero.mp g]
  exact hw v (by simpa using hv)

omit [Fintype ι] in
lemma stepPos {s : ι → ℚ} (pos : ∀ i, 0 < s i) (a : ι) (k : ℕ) :
    ∀ i, 0 < step s a k i := by
  intro i; unfold step; split
  · exact mul_pos (fp _) (pos a)
  · exact pos i

/-- An optimal word cannot bypass a maximum. Ties in an optimal
continuation are resolved by a permutation of the two names. -/
lemma first {s : ι → ℚ} {b : ι} {w : List ι} (pos : ∀ i, 0 < s i)
    (hw : Best s (b::w)) : Top s b := by
  induction w generalizing b s with
  | nil =>
    intro i
    have h := hw [i] rfl
    simp [val, coeff] at h
    exact le_of_mul_le_mul_right h (fp _)
  | cons c w ih =>
    intro i
    by_contra! hi
    have : Nonempty ι := ⟨i⟩
    obtain ⟨a,_,ha⟩ := exists_max_image univ s univ_nonempty
    have lt := hi.trans_le (ha i (mem_univ i))
    have ne : a ≠ b := by intro e; subst a; exact lt_irrefl _ lt
    let t := step s b (c::w).length
    have ta : t a = s a := by simp [t,step,ne]
    have top : Top t a := by
      intro j
      rw [ta]
      by_cases e : j = b
      · subst j; simp only [t,step,↓reduceIte]
        exact ((mul_lt_of_lt_one_left (pos b) (fl _)).trans lt).le
      · simpa [t,step,e] using ha j (mem_univ j)
    have hc : Top t c := ih (stepPos pos b _) (tailBest hw)
    obtain ⟨u,hu,ou⟩ := tie (a:=a) (tailBest hw) (le_antisymm (hc a) (top c))
    apply exchange pos lt u
    intro v hv
    have p := hw v (by simp [hv,hu])
    have q := ou (c::w) (by simp [hu])
    rw [bell] at p
    rw [bell, show (a::u).length = (c::w).length by simp [hu]]
    exact p.trans (add_le_add_right q _)

def Greedy (s : ι → ℚ) : List ι → Prop
  | [] => True
  | a::w => Top s a ∧ Greedy (step s a w.length) w

lemma existsBest (s : ι → ℚ) (w : List ι) :
    ∃ v : List ι, v.length = w.length ∧ Best s v := by
  have : Nonempty (List.Vector ι w.length) := ⟨⟨w,rfl⟩⟩
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun v : List.Vector ι w.length => val s v.val)
    univ_nonempty
  exact ⟨v.val,v.property,fun u hu => hv ⟨u,hu.trans v.property⟩ (mem_univ _)⟩

theorem best_iff_greedy {s : ι → ℚ} (pos : ∀ i, 0 < s i) (w : List ι) :
    Best s w ↔ Greedy s w := by
  induction w generalizing s with
  | nil =>
    simp only [Greedy, iff_true]
    intro v hv
    rw [List.eq_nil_of_length_eq_zero hv]
  | cons a w ih =>
    rw [Greedy, ← ih (stepPos pos _ _)]
    refine ⟨fun h => ⟨first pos h,tailBest h⟩, ?_⟩
    rintro ⟨ha,hw⟩
    obtain ⟨v,hv,ov⟩ := existsBest s (a::w)
    cases v with
    | nil => simp at hv
    | cons b v =>
      have hb := first pos ov
      obtain ⟨u,hu,ou⟩ := tie (a:=a) ov (le_antisymm (hb a) (ha b))
      have l : u.length = w.length := hu.trans (Nat.succ.inj hv)
      intro z hz
      apply (ou z (by simp [hz,l])).trans
      rw [bell,bell,l]
      exact add_le_add_right (hw u l) _
end Draft

namespace Draft
variable {ι : Type} [DecidableEq ι]

/-- Read a queue, moving its head to the end after each pick. -/
inductive Runs : List ι → List ι → Prop
  | done (q) : Runs q []
  | next {a q w} : Runs (q ++ [a]) w → Runs (a::q) (a::w)

def RoundRobin (w : List ι) := ∃ q, q.Nodup ∧ (∀ i, i ∈ q) ∧ Runs q w

/-- The next factor sends even the largest state strictly below every old state. -/
def Gap (s : ι → ℚ) (k : ℕ) := ∀ n, n < k → ∀ i j, f n * s i < s j

lemma gapStep {s : ι → ℚ} {a : ι} {k : ℕ} (pos : ∀ i, 0 < s i)
    (g : Gap s (k+1)) (ha : Top s a) : Gap (step s a k) k := by
  intro n hn i j
  have h : step s a k i ≤ s a := by
    unfold step; split
    · exact (mul_lt_of_lt_one_left (pos _) (fl _)).le
    · exact ha i
  have e := (mul_le_mul_of_nonneg_left h (fp n).le).trans_lt
    (mul_lt_mul_of_pos_right (strictMono_nat_of_lt_succ fi hn) (pos a))
  by_cases eq : j = a
  · subst j; simpa [step] using e
  · simpa [step,eq] using e.trans (g k (by omega) a j)

def SortedQ (s : ι → ℚ) (q : List ι) :=
  q.Nodup ∧ (∀ i, i ∈ q) ∧ q.Pairwise (fun i j => s j ≤ s i)

omit [DecidableEq ι] in
lemma top_of_sorted {s : ι → ℚ} {a : ι} {q : List ι} (d : SortedQ s (a::q)) :
    Top s a := by
  intro i
  rcases List.mem_cons.mp (d.2.1 i) with rfl | hi
  · exact le_rfl
  · exact (List.pairwise_cons.mp d.2.2).1 i hi

lemma rotate {s : ι → ℚ} {a : ι} {q : List ι} {k : ℕ}
    (g : ∀ i j, f k * s i < s j) (d : SortedQ s (a::q)) : SortedQ (step s a k) (q++[a]) := by
  obtain ⟨nd,all,ord⟩ := d
  obtain ⟨na,nq⟩ := List.nodup_cons.mp nd
  have ne : ∀ i ∈ q, i ≠ a := fun i hi e => na (e ▸ hi)
  refine ⟨List.nodup_append.mpr ⟨nq, by simp, by simpa using ne⟩,
    fun i => by simpa [or_comm] using all i, List.pairwise_append.mpr ⟨?_,by simp,?_⟩⟩
  · exact (List.pairwise_cons.mp ord).2.imp_of_mem
      (fun {i j} hi hj h => by simpa [step,ne i hi,ne j hj] using h)
  · intro i hi j hj
    have eq : j = a := by simpa using hj
    subst j
    simpa [step,ne i hi] using (g a i).le

lemma greedy_of_runs {s : ι → ℚ} {q w : List ι} (pos : ∀ i, 0 < s i)
    (g : Gap s w.length) (d : SortedQ s q) (r : Runs q w) : Greedy s w := by
  induction r generalizing s with
  | done => trivial
  | @next a q w _ ih =>
    have ha := top_of_sorted d
    exact ⟨ha, ih (stepPos pos _ _) (gapStep pos g ha)
      (rotate (g w.length (Nat.lt_succ_self _) ) d)⟩

variable [Fintype ι]

omit [DecidableEq ι] in
lemma sortedExists (s : ι → ℚ) : ∃ q, SortedQ s q := by
  let r := fun i j => s j ≤ s i
  have : DecidableRel r := fun i j => inferInstanceAs (Decidable (s j ≤ s i))
  let l := (Finset.univ : Finset ι).toList
  have p := List.mergeSort_perm l (fun a b => decide (r a b))
  refine ⟨_,p.nodup_iff.mpr (Finset.nodup_toList _), fun i => p.mem_iff.mpr (by simp [l]),?_⟩
  simpa [r] using List.pairwise_mergeSort (le := fun a b => decide (r a b))
    (by simp [r]; exact fun a b c h t => t.trans h)
    (by simp [r]; exact fun a b => le_total _ _) l

lemma runs_of_greedy {s : ι → ℚ} {w : List ι} (pos : ∀ i, 0 < s i)
    (g : Gap s w.length) (h : Greedy s w) : ∃ q, SortedQ s q ∧ Runs q w := by
  induction w generalizing s with
  | nil =>
    obtain ⟨q,hq⟩ := sortedExists s
    exact ⟨q,hq,.done q⟩
  | cons a w ih =>
    rw [Greedy] at h
    obtain ⟨q,⟨nd,all,ord⟩,r⟩ := ih (stepPos pos _ _) (gapStep pos g h.1) h.2
    cases q using List.reverseRecOn with
    | nil => simp at all; exact (all a).elim
    | append_singleton l b =>
      obtain ⟨nl,_,nb⟩ := List.nodup_append.mp nd
      obtain ⟨ol,_,ob⟩ := List.pairwise_append.mp ord
      have e : b = a := by
        by_contra ne
        have ma : a ∈ l := by simpa [Ne.symm ne] using all a
        have d := ob a ma b (by simp)
        simp [step,ne] at d
        exact (not_le.mpr (g w.length (Nat.lt_succ_self _) a b)) d
      subst b
      have ne : ∀ i ∈ l, i ≠ a := fun i hi => nb i hi a (by simp)
      exact ⟨a::l, ⟨List.nodup_cons.mpr ⟨fun m => ne a m rfl,nl⟩,
        fun i => by simpa [or_comm] using all i,
        List.pairwise_cons.mpr ⟨fun i _ => h.1 i, ol.imp_of_mem
          (fun {i j} hi hj t => by simpa [step,ne i hi,ne j hj] using t)⟩⟩,.next r⟩

theorem roundRobin (w : List ι) : Best (fun _ => 1) w ↔ RoundRobin w := by
  have p : ∀ _ : ι, (0:ℚ) < 1 := fun _ => zero_lt_one
  have g : Gap (fun _ : ι => 1) w.length := fun n _ _ _ => by simpa using fl n
  rw [best_iff_greedy p]
  constructor
  · intro h
    obtain ⟨q,⟨nd,all,_⟩,r⟩ := runs_of_greedy p g h
    exact ⟨q,nd,all,r⟩
  · rintro ⟨q,nd,all,r⟩
    exact greedy_of_runs p g ⟨nd,all,nd.pairwise_of_forall_ne (by intros; exact le_rfl)⟩ r
end Draft

namespace Draft
open Finset
noncomputable section

def avg {X : Type} [Fintype X] (g : X → ℚ) := (∑ x, g x) / (Fintype.card X : ℚ)
variable {X Y : Type} [Fintype X] [Fintype Y]
lemma avg_const [Nonempty X] (c : ℚ) : avg (fun _ : X => c) = c := by
  have p : 0 < (Fintype.card X : ℚ) := by exact_mod_cast Fintype.card_pos
  simp [avg]
lemma avg_add (g h : X → ℚ) :
    avg (fun x => g x + h x) = avg g + avg h := by simp [avg,sum_add_distrib,add_div]
lemma avg_mul (c : ℚ) (g : X → ℚ) :
    avg (fun x => c * g x) = c * avg g := by simp [avg,← mul_sum,mul_div_assoc]
lemma avg_prod (e : X × Y ≃ Z) [Fintype Z] (g : Z → ℚ) :
    avg g = avg (fun x => avg (fun y => g (e (x,y)))) := by
  unfold avg
  rw [← e.sum_comp g, ← Fintype.card_congr e, Fintype.card_prod, Fintype.sum_prod_type]
  push_cast
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [mul_inv_rev, mul_assoc]
lemma avg_comm (g : X → Y → ℚ) :
    avg (fun x => avg (g x)) = avg (fun y => avg (fun x => g x y)) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]; ring

abbrev Profile (ι : Type) (m : ℕ) := ι → Equiv.Perm (Fin m)
variable {ι : Type} [DecidableEq ι] {m : ℕ}

/-- The coordinate at a stores the chosen item. All other coordinates
    store its rank in the respective agent's ordering, counting from zero. -/
def slot (a : ι) (p : ι → Fin (m+1)) (i : ι) := if i = a then Fin.last m else p i

def insertItem (a : ι) (z : Profile ι m × (ι → Fin (m+1))) : Profile ι (m+1) :=
  fun i => (finSuccEquiv' (z.2 a)).trans
    ((Equiv.optionCongr (z.1 i)).trans (finSuccEquiv' (slot a z.2 i)).symm)

lemma chosen (a i : ι) (P : Profile ι m) (p : ι → Fin (m+1)) :
    insertItem a (P,p) i (p a) = slot a p i := by
  simp [insertItem,finSuccEquiv'_at,finSuccEquiv'_symm_none]

lemma survivor (a i : ι) (P : Profile ι m) (p : ι → Fin (m+1)) (x : Fin m) :
    insertItem a (P,p) i ((p a).succAbove x) = (slot a p i).succAbove (P i x) := by
  simp [insertItem,finSuccEquiv'_succAbove,finSuccEquiv'_symm_some]

lemma injInsert (a : ι) : Function.Injective (insertItem (m:=m) a) := by
  rintro ⟨P,p⟩ ⟨Q,q⟩ h
  have e : p a = q a := by
    apply (insertItem a (Q,q) a).injective
    rw [chosen,← h,chosen]
    simp [slot]
  have ep : p = q := by
    funext i
    by_cases eq : i = a
    · exact eq.symm ▸ e
    have t := chosen a i P p
    rw [h,e,chosen] at t
    simpa [slot,eq] using t.symm
  subst q
  suffices P = Q by rw [this]
  funext i
  ext x : 1
  have t := survivor a i P p x
  rw [h,survivor] at t
  exact Fin.succAbove_right_injective t.symm

variable [Fintype ι]
def splitProfile (a : ι) : Profile ι m × (ι → Fin (m+1)) ≃ Profile ι (m+1) :=
  Equiv.ofBijective (insertItem a) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨injInsert a,?_⟩
    simp [Profile,Fintype.card_perm,Nat.factorial_succ,mul_pow,mul_comm])

/-- Ranks of all goods picked by i, measured in the original profile.
    Each recursive step removes the current picker's top item. -/
def ranks : (w : List ι) → Profile ι w.length → ι → List (Fin w.length)
  | [], _, _ => []
  | a::w, P, i =>
    let z := (splitProfile (m:=w.length) a).symm P
    (if i = a then [Fin.last w.length] else []) ++
      (ranks w z.1 i).map (slot a z.2 i).succAbove

lemma ranks_step (a i : ι) (w : List ι) (P : Profile ι w.length) (p : ι → Fin (w.length+1)) :
    ranks (a::w) (splitProfile a (P,p)) i =
    (if i = a then [Fin.last w.length] else []) ++
      (ranks w P i).map (slot a p i).succAbove := by
  rw [ranks]; simp

/-- Translating every coordinate by a common uniform random offset
shows that a single coordinate of a uniform vector is uniform. -/
lemma coord (i : ι) (g : Fin (m+1) → ℚ) :
    avg (fun p : ι → Fin (m+1) => g (p i)) = avg g := by
  let T := fun x : Fin (m+1) => Equiv.piCongrRight (fun _ : ι => Equiv.addRight x)
  have e (x : Fin (m+1)) : avg (fun p : ι → Fin (m+1) => g (p i + x)) =
      avg (fun p : ι → Fin (m+1) => g (p i)) := by
    unfold avg
    rw [← (T x).sum_comp (fun p => g (p i))]
    rfl
  have d (p : ι → Fin (m+1)) : avg (fun x => g (p i + x)) = avg g := by
    unfold avg
    rw [← Equiv.sum_comp (Equiv.addLeft (p i)) g]
    rfl
  have r := avg_comm (fun (p : ι → Fin (m+1)) x => g (p i + x))
  simpa only [e,d,avg_const] using r.symm
end
end Draft

namespace Draft
open Finset
noncomputable section
variable {m : ℕ}

def score (j : Fin m) : ℚ := j.val + (1:ℚ)
def total (l : List (Fin m)) := (l.map score).sum

lemma oneRank (j : Fin m) :
    avg (fun r : Fin (m+1) => score (r.succAbove j)) =
    (((m:ℚ)+2)/(m+1)) * score j := by
  have e (r : Fin (m+1)) :
      score (r.succAbove j) = score j + if r ≤ j.castSucc then 1 else 0 := by
    rcases le_or_gt r j.castSucc with h|h
    · rw [Fin.succAbove_of_le_castSucc _ _ h]
      simp [score,h]
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      simp [score,not_le.mpr h]
  have d : (univ.filter (fun r => r ≤ j.castSucc)) = Iic j.castSucc := by ext; simp
  simp only [e,avg_add,avg_const]
  rw [avg,sum_boole,d,Fin.card_Iic,Fintype.card_fin]
  simp only [Fin.val_castSucc,score]
  push_cast
  field_simp
  ring

lemma rankList (l : List (Fin m)) :
    avg (fun r : Fin (m+1) => total (l.map r.succAbove)) =
    (((m:ℚ)+2)/(m+1)) * total l := by
  induction l with
  | nil => simp [total,avg_const]
  | cons j l ih =>
    have a {n : ℕ} (x : Fin n) (t : List (Fin n)) : total (x::t) = score x + total t := by
      simp [total]
    simp only [List.map_cons,a,avg_add,oneRank,ih,mul_add]

variable {ι : Type} [DecidableEq ι] [Fintype ι]
def utility (w : List ι) (P : Profile ι w.length) (i : ι) := total (ranks w P i)

lemma own (a : ι) (w : List ι) (P : Profile ι w.length) (p : ι → Fin (w.length+1)) :
    utility (a::w) (splitProfile a (P,p)) a =
      ((w.length:ℚ)+1) + utility w P a := by
  unfold utility
  rw [ranks_step]
  simp [slot,Fin.succAbove_last,total,Function.comp_def,show @score w.length = fun i => (i.val:ℚ) + 1 from rfl,score]

lemma other {a i : ι} (h : i ≠ a) (w : List ι) (P : Profile ι w.length) :
    avg (fun p : ι → Fin (w.length+1) => utility (a::w) (splitProfile a (P,p)) i) =
      (((w.length:ℚ)+2)/(w.length+1)) * utility w P i := by
  simp only [utility,ranks_step,slot,h,↓reduceIte,List.nil_append]
  exact (coord i (fun r : Fin (w.length+1) => total ((ranks w P i).map r.succAbove))).trans
    (rankList _)

/-- The individual expected Borda score under independent uniform preferences. -/
theorem expected (w : List ι) (i : ι) :
    avg (fun P => utility w P i) = ((w.length:ℚ)+1) * coeff w i := by
  induction w with
  | nil => simp [utility,ranks,total,avg_const,coeff]
  | cons a w ih =>
    rw [avg_prod (splitProfile (m:=w.length) a),coeff]
    by_cases h : i = a
    · subst i
      simp only [own,avg_const,avg_add,ih,↓reduceIte,f,List.length_cons,Nat.cast_add,Nat.cast_one]
      field_simp
      ring
    · simp only [other h,avg_mul,ih,h,↓reduceIte,List.length_cons,Nat.cast_add,Nat.cast_one]
      field_simp
      ring

/-- A uniform average over every tuple of permutations. -/
def welfare (w : List ι) := avg (fun P => ∑ i, utility w P i)

theorem formula (w : List ι) :
    welfare w = ((w.length:ℚ)+1) * val (fun _ => 1) w := by
  have e : welfare w = ∑ i, avg (fun P => utility w P i) := by
    simp only [welfare,avg,div_eq_mul_inv,← sum_mul]
    rw [sum_comm]
  rw [e]
  simp [expected,val,mul_sum]

/-- Main theorem. A policy is optimal among all fixed words of its length
    iff it runs a queue initially containing each agent exactly once. -/
theorem optimal_iff_roundRobin (w : List ι) :
    (∀ v : List ι, v.length = w.length → welfare v ≤ welfare w) ↔ RoundRobin w := by
  rw [← roundRobin]
  unfold Best
  apply forall_congr'
  intro v
  apply forall_congr'
  intro h
  rw [formula,formula,h]
  exact mul_le_mul_iff_right₀ (by positivity)

end
end Draft

import Mathlib

/-!
# Wilf's identity, Section 5: degree-two graphs and the side assignment

The colourless picture of Section 3 has every vertex of degree two, so each component is a cycle. Section 5 assigns a
side to every vertex by walking once round the cycle and flipping at each mark; the assignment closes up exactly
when the cycle carries an even number of marks.

Here the graph is given by its darts (half-edges): `ι` pairs the two darts of an edge, `τ` pairs the two darts at a
vertex, both fixed-point free. A mark is a weight `w` on darts with `w (ι a) = w a`; `w'` picks one dart of each marked
edge. The double cover `Cov` joins `(a, b)` to `(ι a, b xor w a)` and to `(τ a, b)`. The theorem `cover_split_iff`:
the two lifts of a dart lie in different components of the cover iff the component of the dart carries an even
number of marked edges.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WilfInvolution
namespace Darts

variable {α : Type*} (ι τ : α → α)

/-- Dart adjacency: the other dart of the edge, and the other dart at the vertex. -/
def D (a b : α) : Prop := b = ι a ∨ b = τ a

/-- The double cover, flipping the sheet across marked edges. -/
def Cov (w : α → Bool) (p q : α × Bool) : Prop :=
  (q.1 = ι p.1 ∧ q.2 = xor p.2 (w p.1)) ∨ (q.1 = τ p.1 ∧ q.2 = p.2)

/-- Walking along the cycle: cross the edge, then turn at the vertex. -/
def σ (a : α) : α := τ (ι a)

/-- The reverse walk. -/
def σi (a : α) : α := ι (τ a)

variable {ι τ}
variable (hι : Function.Involutive ι) (hτ : Function.Involutive τ)

include hι hτ

lemma σi_σ (a : α) : σi ι τ (σ ι τ a) = a := by simp [σ, σi, hι a, hτ (ι a)]

lemma σi_iter_σ_iter (k : ℕ) (a : α) : (σi ι τ)^[k] ((σ ι τ)^[k] a) = a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' (σ ι τ), Function.iterate_succ_apply (σi ι τ), σi_σ hι hτ]
    exact ih a

lemma ι_σ_iter (k : ℕ) (a : α) : ι ((σ ι τ)^[k] a) = (σi ι τ)^[k] (ι a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp [σ, σi, hι _]

lemma τ_eq (a : α) : τ a = σ ι τ (ι a) := by simp [σ, hι a]

lemma σ_injective : Function.Injective (σ ι τ) := fun a b h => by
  have := congrArg (σi ι τ) h; rwa [σi_σ hι hτ, σi_σ hι hτ] at this

variable [Fintype α] [DecidableEq α]

/-- The period of the walk through `a`. -/
noncomputable def per (a : α) : ℕ := Function.minimalPeriod (σ ι τ) a

lemma per_pos (a : α) : 0 < per (ι := ι) (τ := τ) a :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((σ_injective hι hτ).mem_periodicPts a)

lemma iter_per (a : α) : (σ ι τ)^[per (ι := ι) (τ := τ) a] a = a := Function.iterate_minimalPeriod

lemma iter_mul_per (a : α) (j : ℕ) : (σ ι τ)^[per (ι := ι) (τ := τ) a * j] a = a := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ, Function.iterate_add_apply, iter_per hι hτ, ih]

/-- **No dart of the forward walk is the partner of another.** Otherwise `ι` or `τ` would have a fixed point. -/
theorem walk_ne_ι (fι : ∀ a, ι a ≠ a) (fτ : ∀ a, τ a ≠ a) (a : α) (i j : ℕ) :
    (σ ι τ)^[i] a ≠ ι ((σ ι τ)^[j] a) := by
  intro heq
  set p := per (ι := ι) (τ := τ) a
  have hp := per_pos hι hτ a
  set c := (σ ι τ)^[j] a
  set k := i + p * j - j
  have hk : (σ ι τ)^[k] c = ι c := by
    rw [← heq, ← Function.iterate_add_apply]
    have : k + j = i + p * j := by have : j ≤ p * j := Nat.le_mul_of_pos_left j hp; omega
    rw [this, Function.iterate_add_apply, iter_mul_per hι hτ]
  rcases Nat.even_or_odd' k with ⟨q, hq | hq⟩
  · apply fι ((σ ι τ)^[q] c)
    rw [ι_σ_iter hι hτ, ← hk, hq, two_mul, Function.iterate_add_apply (σ ι τ) q q c, σi_iter_σ_iter hι hτ]
  · apply fτ ((σ ι τ)^[q + 1] c)
    rw [τ_eq hι hτ, ι_σ_iter hι hτ, ← hk, hq, show 2 * q + 1 = (q + 1) + q by ring,
      Function.iterate_add_apply (σ ι τ) (q + 1) q c, σi_iter_σ_iter hι hτ, ← Function.iterate_succ_apply' (σ ι τ)]

/-- The darts reachable from `a` are the forward walk and its partners. -/
theorem eqvGen_D_iff (a x : α) :
    Relation.EqvGen (D ι τ) a x ↔ ∃ i, x = (σ ι τ)^[i] a ∨ x = ι ((σ ι τ)^[i] a) := by
  set p := per (ι := ι) (τ := τ) a
  have hp := per_pos hι hτ a
  constructor
  · intro h
    -- the set S is closed under both involutions
    let S : α → Prop := fun x => ∃ i, x = (σ ι τ)^[i] a ∨ x = ι ((σ ι τ)^[i] a)
    have hcl : ∀ y z, D ι τ y z → (S y ↔ S z) := by
      have step : ∀ y, S y → S (ι y) ∧ S (τ y) := by
        rintro y ⟨i, rfl | rfl⟩
        · refine ⟨⟨i, Or.inr rfl⟩, ?_⟩
          rcases i with _ | i
          · refine ⟨p - 1, Or.inr ?_⟩
            rw [τ_eq hι hτ]; apply hι.injective; rw [hι]
            apply σ_injective hι hτ
            rw [← Function.iterate_succ_apply' (σ ι τ), show (p - 1).succ = p by omega, iter_per hι hτ]
            simp [σ, hι _, hτ _]
          · refine ⟨i, Or.inr ?_⟩
            rw [Function.iterate_succ_apply', τ_eq hι hτ]
            simp [σ, hι _, hτ _]
        · refine ⟨⟨i, Or.inl (hι _)⟩, ⟨i + 1, Or.inl ?_⟩⟩
          rw [Function.iterate_succ_apply']; simp [σ, hι _]
      have back : ∀ y z, D ι τ y z → S z → S y := by
        rintro y z (rfl | rfl) hz
        · have := (step _ hz).1; rwa [hι] at this
        · have := (step _ hz).2; rwa [hτ] at this
      exact fun y z hyz => ⟨fun hy => by rcases hyz with rfl | rfl; exacts [(step y hy).1, (step y hy).2],
        back y z hyz⟩
    have key : ∀ y z, Relation.EqvGen (D ι τ) y z → (S y ↔ S z) := by
      intro y z hyz
      induction hyz with
      | rel y z h => exact hcl y z h
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (key a x h).1 ⟨0, Or.inl rfl⟩
  · rintro ⟨i, hx⟩
    have hw : ∀ i, Relation.EqvGen (D ι τ) a ((σ ι τ)^[i] a) := by
      intro i
      induction i with
      | zero => exact Relation.EqvGen.refl _
      | succ i ih =>
        refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.trans _ (ι ((σ ι τ)^[i] a)) _
          (Relation.EqvGen.rel _ _ (Or.inl rfl)) (Relation.EqvGen.rel _ _ (Or.inr ?_)))
        rw [Function.iterate_succ_apply']; rfl
    rcases hx with rfl | rfl
    · exact hw i
    · exact Relation.EqvGen.trans _ _ _ (hw i) (Relation.EqvGen.rel _ _ (Or.inl rfl))

/-! ## Marks along the walk -/

variable (w : α → Bool)

/-- Number of marked darts among the first `i` darts of the walk. -/
def marksTo (a : α) (i : ℕ) : ℕ := ((Finset.range i).filter fun j => w ((σ ι τ)^[j] a) = true).card

omit hι hτ in
lemma marksTo_succ (a : α) (i : ℕ) :
    marksTo (ι := ι) (τ := τ) w a (i + 1) = marksTo (ι := ι) (τ := τ) w a i +
      if w ((σ ι τ)^[i] a) = true then 1 else 0 := by
  unfold marksTo; rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma marksTo_add_per (a : α) (i : ℕ) :
    marksTo (ι := ι) (τ := τ) w a (i + per (ι := ι) (τ := τ) a) =
      marksTo (ι := ι) (τ := τ) w a i + marksTo (ι := ι) (τ := τ) w a (per (ι := ι) (τ := τ) a) := by
  induction i with
  | zero => simp [marksTo]
  | succ i ih =>
    rw [show i + 1 + per (ι := ι) (τ := τ) a = (i + per (ι := ι) (τ := τ) a) + 1 by omega, marksTo_succ,
      marksTo_succ, ih, Function.iterate_add_apply, iter_per hι hτ]; omega

/-- Parity of the marks passed after `i` steps. -/
def par (a : α) (i : ℕ) : Bool := marksTo (ι := ι) (τ := τ) w a i % 2 == 1

omit hι hτ in
lemma par_succ (a : α) (i : ℕ) :
    par (ι := ι) (τ := τ) w a (i + 1) = xor (par (ι := ι) (τ := τ) w a i) (w ((σ ι τ)^[i] a)) := by
  unfold par; rw [marksTo_succ]
  rcases Nat.mod_two_eq_zero_or_one (marksTo (ι := ι) (τ := τ) w a i) with h | h <;>
    cases w ((σ ι τ)^[i] a) <;> simp [h, Nat.add_mod]

lemma par_add_per (a : α) (hM : Even (marksTo (ι := ι) (τ := τ) w a (per (ι := ι) (τ := τ) a))) (i : ℕ) :
    par (ι := ι) (τ := τ) w a (i + per (ι := ι) (τ := τ) a) = par (ι := ι) (τ := τ) w a i := by
  unfold par; rw [marksTo_add_per hι hτ]; obtain ⟨r, hr⟩ := hM; rw [hr]
  rw [show (marksTo (ι := ι) (τ := τ) w a i + (r + r)) % 2 = marksTo (ι := ι) (τ := τ) w a i % 2 by omega]

lemma par_mul_per (a : α) (hM : Even (marksTo (ι := ι) (τ := τ) w a (per (ι := ι) (τ := τ) a))) (j : ℕ) :
    par (ι := ι) (τ := τ) w a (per (ι := ι) (τ := τ) a * j) = false := by
  induction j with
  | zero => simp [par, marksTo]
  | succ j ih => rw [Nat.mul_succ, par_add_per hι hτ w a hM, ih]

/-- The cover relation is symmetric. -/
lemma cov_symm (hw : ∀ x, w (ι x) = w x) {p q : α × Bool} (h : Cov ι τ w p q) : Cov ι τ w q p := by
  obtain ⟨x, b⟩ := p; obtain ⟨y, c⟩ := q
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 h2 <;> subst h1 h2
  · left; simp [hι x, hw]
  · right; simp [hτ x]

/-- The sheet function along the walk. -/
def Fs (a : α) (q : α × Bool) : Prop :=
  ∃ i, (q.1 = (σ ι τ)^[i] a ∧ q.2 = par (ι := ι) (τ := τ) w a i) ∨
    (q.1 = ι ((σ ι τ)^[i] a) ∧ q.2 = par (ι := ι) (τ := τ) w a (i + 1))

lemma Fs_step (hw : ∀ x, w (ι x) = w x) (a : α)
    (hM : Even (marksTo (ι := ι) (τ := τ) w a (per (ι := ι) (τ := τ) a)))
    {p q : α × Bool} (h : Cov ι τ w p q) (hp : Fs (ι := ι) (τ := τ) w a p) : Fs (ι := ι) (τ := τ) w a q := by
  obtain ⟨x, b⟩ := p; obtain ⟨y, c⟩ := q
  obtain ⟨i, ⟨hx, hb⟩ | ⟨hx, hb⟩⟩ := hp <;> simp only at hx hb <;> subst hx hb
  · rcases h with ⟨hy, hc⟩ | ⟨hy, hc⟩ <;> simp only at hy hc <;> subst hy hc
    · exact ⟨i, Or.inr ⟨rfl, by rw [par_succ]⟩⟩
    · rcases i with _ | i
      · refine ⟨per (ι := ι) (τ := τ) a - 1, Or.inr ⟨?_, ?_⟩⟩
        · simp only [Function.iterate_zero, id]
          rw [τ_eq hι hτ]; apply hι.injective; rw [hι]
          apply σ_injective hι hτ
          rw [← Function.iterate_succ_apply' (σ ι τ),
            show (per (ι := ι) (τ := τ) a - 1).succ = per (ι := ι) (τ := τ) a by have := per_pos hι hτ a; omega,
            iter_per hι hτ]
          simp [σ, hι _, hτ _]
        · simp only
          rw [show per (ι := ι) (τ := τ) a - 1 + 1 = 0 + per (ι := ι) (τ := τ) a by
            have := per_pos hι hτ a; omega, par_add_per hι hτ w a hM]
      · refine ⟨i, Or.inr ⟨?_, rfl⟩⟩
        simp only; rw [Function.iterate_succ_apply', τ_eq hι hτ]; simp [σ, hι _, hτ _]
  · rcases h with ⟨hy, hc⟩ | ⟨hy, hc⟩ <;> simp only at hy hc <;> subst hy hc
    · refine ⟨i, Or.inl ⟨hι _, ?_⟩⟩
      rw [par_succ, hw]; cases par (ι := ι) (τ := τ) w a i <;> cases w ((σ ι τ)^[i] a) <;> rfl
    · refine ⟨i + 1, Or.inl ⟨?_, rfl⟩⟩
      rw [Function.iterate_succ_apply']; simp [σ, hι _]

/-- **The cover splits** over a component with an even number of marked edges. -/
theorem cover_split (fι : ∀ a, ι a ≠ a) (fτ : ∀ a, τ a ≠ a) (hw : ∀ x, w (ι x) = w x) (a : α)
    (hM : Even (marksTo (ι := ι) (τ := τ) w a (per (ι := ι) (τ := τ) a))) :
    ¬ Relation.EqvGen (Cov ι τ w) (a, false) (a, true) := by
  intro h
  have key : ∀ p q, Relation.EqvGen (Cov ι τ w) p q →
      (Fs (ι := ι) (τ := τ) w a p ↔ Fs (ι := ι) (τ := τ) w a q) := by
    intro p q hpq
    induction hpq with
    | rel p q h => exact ⟨Fs_step hι hτ w hw a hM h, Fs_step hι hτ w hw a hM (cov_symm hι hτ w hw h)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨i, ⟨hx, hb⟩ | ⟨hx, _⟩⟩ := (key _ _ h).1 ⟨0, Or.inl ⟨rfl, by simp [par, marksTo]⟩⟩
  · simp only at hx hb
    have hdvd : per (ι := ι) (τ := τ) a ∣ i := Function.IsPeriodicPt.minimalPeriod_dvd hx.symm
    obtain ⟨j, rfl⟩ := hdvd
    rw [par_mul_per hι hτ w a hM] at hb; exact absurd hb (by simp)
  · exact walk_ne_ι hι hτ fι fτ a 0 i hx

/-- **The cover joins** over a component with an odd number of marked edges. -/
theorem cover_join (a : α) (hM : ¬ Even (marksTo (ι := ι) (τ := τ) w a (per (ι := ι) (τ := τ) a))) :
    Relation.EqvGen (Cov ι τ w) (a, false) (a, true) := by
  have hw : ∀ i, Relation.EqvGen (Cov ι τ w) (a, false) ((σ ι τ)^[i] a, par (ι := ι) (τ := τ) w a i) := by
    intro i
    induction i with
    | zero => simpa [par, marksTo] using Relation.EqvGen.refl _
    | succ i ih =>
      refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.trans _
        (ι ((σ ι τ)^[i] a), xor (par (ι := ι) (τ := τ) w a i) (w ((σ ι τ)^[i] a))) _
        (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩)) (Relation.EqvGen.rel _ _ (Or.inr ⟨?_, ?_⟩)))
      · simp only; rw [Function.iterate_succ_apply']; rfl
      · simp only; rw [par_succ]
  have := hw (per (ι := ι) (τ := τ) a)
  rw [iter_per hι hτ] at this
  have hp : par (ι := ι) (τ := τ) w a (per (ι := ι) (τ := τ) a) = true := by
    unfold par; rw [Nat.not_even_iff_odd] at hM; obtain ⟨r, hr⟩ := hM; rw [hr]; simp
  rwa [hp] at this

/-- The darts of the component of `a`. -/
noncomputable def cls (a : α) : Finset α := by
  classical exact Finset.univ.filter fun x => Relation.EqvGen (D ι τ) a x

lemma mem_cls (a x : α) : x ∈ cls (ι := ι) (τ := τ) a ↔
    ∃ i < per (ι := ι) (τ := τ) a, x = (σ ι τ)^[i] a ∨ x = ι ((σ ι τ)^[i] a) := by
  classical
  simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, eqvGen_D_iff hι hτ]
  constructor
  · rintro ⟨i, hx⟩
    refine ⟨i % per (ι := ι) (τ := τ) a, Nat.mod_lt _ (per_pos hι hτ a), ?_⟩
    have := (Function.iterate_mod_minimalPeriod_eq (f := σ ι τ) (x := a) (n := i))
    unfold per; rw [this]; exact hx
  · rintro ⟨i, -, hx⟩; exact ⟨i, hx⟩

/-- **Marks on the walk = marked edges of the component**, when `w'` picks one dart of each marked edge. -/
theorem marksTo_per_eq (fι : ∀ a, ι a ≠ a) (fτ : ∀ a, τ a ≠ a) (w' : α → Bool)
    (hw' : ∀ x, w x = (w' x || w' (ι x))) (hex : ∀ x, ¬ (w' x = true ∧ w' (ι x) = true)) (a : α) :
    marksTo (ι := ι) (τ := τ) w a (per (ι := ι) (τ := τ) a) =
      ((cls (ι := ι) (τ := τ) a).filter fun x => w' x = true).card := by
  classical
  set p := per (ι := ι) (τ := τ) a
  have hinj : Set.InjOn (fun i => (σ ι τ)^[i] a) (Finset.range p : Set ℕ) := fun i hi j hj h =>
    Function.iterate_injOn_Iio_minimalPeriod (by simpa [p, per] using hi) (by simpa [p, per] using hj) h
  have hinj' : Set.InjOn (fun i => ι ((σ ι τ)^[i] a)) (Finset.range p : Set ℕ) := fun i hi j hj h =>
    hinj hi hj (hι.injective h)
  have hcls : cls (ι := ι) (τ := τ) a =
      (Finset.range p).image (fun i => (σ ι τ)^[i] a) ∪ (Finset.range p).image (fun i => ι ((σ ι τ)^[i] a)) := by
    ext x; rw [mem_cls hι hτ]; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl | rfl⟩
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨i, hi, Or.inl rfl⟩
      · exact ⟨i, hi, Or.inr rfl⟩
  have hdisj : Disjoint ((Finset.range p).image (fun i => (σ ι τ)^[i] a))
      ((Finset.range p).image (fun i => ι ((σ ι τ)^[i] a))) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_image, Finset.mem_range]
    rintro x ⟨i, -, rfl⟩ ⟨j, -, hj⟩; exact walk_ne_ι hι hτ fι fτ a i j hj.symm
  rw [hcls, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    Finset.filter_image, Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (by intro i; simp; omega)),
    Finset.card_image_of_injOn (hinj'.mono (by intro i; simp; omega))]
  unfold marksTo
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Function.comp, hw']
    constructor
    · rintro ⟨hi, h⟩; rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, h⟩
    · rintro (⟨hi, h⟩ | ⟨hi, h⟩) <;> exact ⟨hi, by simp [h]⟩
  · rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Function.comp] at h1 h2
    exact hex _ ⟨h1.2, h2.2⟩

end Darts
end WilfInvolution

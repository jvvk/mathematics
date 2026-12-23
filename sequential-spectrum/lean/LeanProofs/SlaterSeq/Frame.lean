/-
Section 2: the graph, its intended labellings, and what an arbitrary sequential labelling says about
`X ∪ Y`.
-/
import LeanProofs.SlaterSeq.Layout
import LeanProofs.SlaterSeq.SeqGraph
import LeanProofs.SlaterSeq.Connect

namespace SlaterSeq

open Finset Classical

/-- The data of the graph apart from the random edges. A base is `(c, false)` or `(c, true)`; its path
runs upwards or downwards. A base is a vertex in `X` or the length of an edge `e₁ b, e₂ b` in `Y`. -/
structure Frame (n : ℕ) (s : ℕ → ℤ) (X Y : Finset ℤ) (N : ℤ) (C : Type) where
  val : C × Bool → ℤ
  K : C → ℤ
  e₁ : C × Bool → ℤ
  e₂ : C × Bool → ℤ
  subX : X ⊆ Icc 1 (N - 1)
  subY : Y ⊆ Icc N (2 * N - 1)
  mem : ∀ x ∈ X, ∃ b, val b = x
  mem₁ : ∀ b, val b ∉ X → e₁ b ∈ Y
  mem₂ : ∀ b, val b ∉ X → e₂ b ∈ Y
  diff : ∀ b, val b ∉ X → |e₂ b - e₁ b| = val b
  hubX : ∀ c (p : Fin n × Fin 4), hub s (K c) p ∈ X
  inj : Function.Injective fun x : (C × Bool) × Pos n ↦ val x.1 + off s (K x.1.1) x.1.2 x.2
  range : ∀ x : (C × Bool) × Pos n, 2 ≤ val x.1 + off s (K x.1.1) x.1.2 x.2 ∧
    val x.1 + off s (K x.1.1) x.1.2 x.2 ≤ N - 1

namespace Frame

variable {n : ℕ} {s : ℕ → ℤ} {X Y : Finset ℤ} {N : ℤ} {C : Type} (F : Frame n s X Y N C)

/-- The slot of a position. -/
def slot (x : (C × Bool) × Pos n) : ℤ := F.val x.1 + off s (F.K x.1.1) x.1.2 x.2

variable [Fintype C]

/-- The withheld slots. -/
noncomputable def H : Finset ℤ := Y ∪ univ.image F.slot

/-- The vertices: `X ∪ Y` and the ends of pendant edges. -/
abbrev Vert (_ : Frame n s X Y N C) : Type := ↥(X ∪ Y) ⊕ (C × Fin n × Fin 4)

/-- The edges: random edges, edges inside `Y`, pendant edges. -/
abbrev Edge : Type := slots F.H N ⊕ ({b : C × Bool // F.val b ∉ X} ⊕ (C × Fin n × Fin 4))

lemma row_fst {d : ℤ} (z : row X Y d) : (z : ℤ × ℤ).1 ∈ X :=
  (mem_product.1 (mem_filter.1 z.2).1).1

lemma row_snd {d : ℤ} (z : row X Y d) : (z : ℤ × ℤ).2 ∈ Y :=
  (mem_product.1 (mem_filter.1 z.2).1).2

lemma row_sub {d : ℤ} (z : row X Y d) : (z : ℤ × ℤ).2 - (z : ℤ × ℤ).1 = d := (mem_filter.1 z.2).2

/-- First end. -/
def end₁ (ω : Outcome X Y F.H N) : F.Edge → F.Vert
  | .inl d => .inl ⟨(ω d : ℤ × ℤ).1, mem_union_left _ (row_fst (ω d))⟩
  | .inr (.inl b) => .inl ⟨F.e₁ b, mem_union_right _ (F.mem₁ b b.2)⟩
  | .inr (.inr p) => .inl ⟨hub s (F.K p.1) p.2, mem_union_left _ (F.hubX p.1 p.2)⟩

/-- Second end. -/
def end₂ (ω : Outcome X Y F.H N) : F.Edge → F.Vert
  | .inl d => .inl ⟨(ω d : ℤ × ℤ).2, mem_union_right _ (row_snd (ω d))⟩
  | .inr (.inl b) => .inl ⟨F.e₂ b, mem_union_right _ (F.mem₂ b b.2)⟩
  | .inr (.inr p) => .inr p

/-- The graph `G`. -/
def G (ω : Outcome X Y F.H N) : SimpleGraph F.Vert := graph (F.end₁ ω) (F.end₂ ω)

include F in
lemma XY {z : ℤ} (hx : z ∈ X) (hy : z ∈ Y) : False := by
  have h1 := mem_Icc.1 (F.subX hx)
  have h2 := mem_Icc.1 (F.subY hy)
  omega

lemma H_sub : F.H ⊆ Icc 1 (2 * N - 1) := by
  intro m hm
  rcases mem_union.1 hm with h | h
  · have := mem_Icc.1 (F.subY h)
    by_cases hN : 1 ≤ N
    · exact mem_Icc.2 (by omega)
    · exact mem_Icc.2 (by omega)
  · obtain ⟨x, -, rfl⟩ := mem_image.1 h
    have := F.range x
    exact mem_Icc.2 (by unfold slot; omega)

lemma one_notMem (hN : 2 ≤ N) : (1 : ℤ) ∉ F.H := by
  intro h
  rcases mem_union.1 h with h | h
  · have := mem_Icc.1 (F.subY h); omega
  · obtain ⟨x, -, hx⟩ := mem_image.1 h
    have := (F.range x).1
    unfold slot at hx; omega

/-- The slots filled by vertices and edges in the intended labelling for `s j`. -/
noncomputable def lab (j : Fin (n + 1)) : F.Vert ⊕ F.Edge → ℤ
  | .inl (.inl z) => if (z : ℤ) ∈ X then z + (1 - s j) else z
  | .inl (.inr p) => F.slot (place j (.inr (.inr p)))
  | .inr (.inl d) => d
  | .inr (.inr (.inl b)) => F.slot (place j (.inl b))
  | .inr (.inr (.inr p)) => F.slot (place j (.inr (.inl p)))

/-- Where a vertex or an edge sits: on a path, or directly at a slot. -/
noncomputable def pre : F.Vert ⊕ F.Edge →
    ((C × Bool) ⊕ ((C × Fin n × Fin 4) ⊕ (C × Fin n × Fin 4))) ⊕ ℤ
  | .inl (.inl z) => if h : (z : ℤ) ∈ X then .inl (.inl (F.mem z h).choose) else .inr z
  | .inl (.inr p) => .inl (.inr (.inr p))
  | .inr (.inl d) => .inr d
  | .inr (.inr (.inl b)) => .inl (.inl b)
  | .inr (.inr (.inr p)) => .inl (.inr (.inl p))

lemma val_choose {z : ℤ} (h : z ∈ X) : F.val (F.mem z h).choose = z := (F.mem z h).choose_spec

lemma mem_H_of_Y {z : ℤ} (h : z ∈ Y) : z ∈ F.H := mem_union_left _ h

lemma pre_injective : Function.Injective F.pre := by
  have hYD : ∀ z : ↥(X ∪ Y), (z : ℤ) ∉ X → ∀ d : slots F.H N, (z : ℤ) ≠ d := fun z hz d h ↦ by
    have h1 : (z : ℤ) ∈ F.H := F.mem_H_of_Y ((mem_union.1 z.2).resolve_left hz)
    exact (mem_sdiff.1 d.2).2 (h ▸ h1)
  have hXb : ∀ (z : ℤ) (hz : z ∈ X) (b : {b : C × Bool // F.val b ∉ X}),
      (F.mem z hz).choose ≠ b := fun z hz b h ↦ b.2 (by rw [← h, F.val_choose hz]; exact hz)
  rintro ((z | p) | (d | (b | p))) ((z' | p') | (d' | (b' | p'))) h <;> simp only [pre] at h
  · split_ifs at h with h1 h2 h2
    · have h3 := Sum.inl_injective (Sum.inl_injective h)
      have h4 := F.val_choose h1
      rw [h3, F.val_choose h2] at h4
      rw [Subtype.ext h4]
    · have h3 := Sum.inr_injective h
      rw [Subtype.ext h3]
  · split_ifs at h; simp at h
  · split_ifs at h with h1
    exact absurd (Sum.inr_injective h) (hYD z h1 d')
  · split_ifs at h with h1
    exact absurd (Sum.inl_injective (Sum.inl_injective h)) (hXb z h1 b')
  · split_ifs at h; simp at h
  · split_ifs at h; simp at h
  · simpa using h
  · simp at h
  · simp at h
  · simp at h
  · split_ifs at h with h1
    exact absurd (Sum.inr_injective h).symm (hYD z' h1 d)
  · simp at h
  · rw [Subtype.ext (Sum.inr_injective h)]
  · simp at h
  · simp at h
  · split_ifs at h with h1
    exact absurd (Sum.inl_injective (Sum.inl_injective h)).symm (hXb z' h1 b)
  · simp at h
  · simp at h
  · rw [Subtype.ext (Sum.inl_injective (Sum.inl_injective h))]
  · simp at h
  · split_ifs at h; simp at h
  · simp at h
  · simp at h
  · simp at h
  · simpa using h

lemma lab_eq (j : Fin (n + 1)) (a : F.Vert ⊕ F.Edge) :
    F.lab j a = Sum.elim (fun w ↦ F.slot (place j w)) id (F.pre a) := by
  rcases a with (z | p) | (d | (b | p)) <;> simp only [lab, pre, Sum.elim_inl]
  · split_ifs with h
    · rw [Sum.elim_inl]
      simp only [place, slot, off, F.val_choose h]
    · rfl
  · rfl

lemma pre_inr (a : F.Vert ⊕ F.Edge) (m : ℤ) (h : F.pre a = .inr m) (w : (C × Bool) × Pos n) :
    F.slot w ≠ m := by
  intro hw
  have h2 := (F.range w).2
  rcases a with (z | p) | (d | (b | p)) <;> simp only [pre] at h
  · split_ifs at h with h1
    have h3 := mem_Icc.1 (F.subY ((mem_union.1 z.2).resolve_left h1))
    have h4 := Sum.inr_injective h
    unfold slot at hw; omega
  · simp at h
  · have h4 : (d : ℤ) = m := Sum.inr_injective h
    exact (mem_sdiff.1 d.2).2 (mem_union_right _ (mem_image.2 ⟨w, mem_univ _, hw.trans h4.symm⟩))
  · simp at h
  · simp at h

lemma lab_injective (j : Fin (n + 1)) : Function.Injective (F.lab j) := by
  intro a a' h
  rw [lab_eq, lab_eq] at h
  refine F.pre_injective ?_
  rcases h1 : F.pre a with w | m <;> rcases h2 : F.pre a' with w' | m' <;> rw [h1, h2] at h
  · simp only [Sum.elim_inl] at h
    rw [(place_bijective j).1 (F.inj h)]
  · exact absurd h (F.pre_inr a' m' h2 _)
  · exact absurd h.symm (F.pre_inr a m h1 _)
  · simp only [Sum.elim_inr, id] at h
    rw [h]

lemma lab_range (hN : 1 ≤ N) (j : Fin (n + 1)) : Set.range (F.lab j) = Set.Icc 1 (2 * N - 1) := by
  ext m
  constructor
  · rintro ⟨a, rfl⟩
    have key : ∀ w, F.slot w ∈ Set.Icc 1 (2 * N - 1) := fun w ↦ by
      have := F.range w
      unfold slot; exact ⟨by omega, by omega⟩
    rcases a with (z | p) | (d | (b | p))
    · rw [lab_eq]
      simp only [pre]
      split_ifs with h
      · exact key _
      · have h3 := mem_Icc.1 (F.subY ((mem_union.1 z.2).resolve_left h))
        exact ⟨by simp only [Sum.elim_inr, id]; omega, h3.2⟩
    · exact key _
    · exact mem_Icc.1 (mem_sdiff.1 d.2).1
    · exact key _
    · exact key _
  · intro hm
    by_cases h1 : m ∈ Y
    · refine ⟨.inl (.inl ⟨m, mem_union_right _ h1⟩), ?_⟩
      simp only [lab]
      exact if_neg fun h ↦ F.XY h h1
    by_cases h2 : m ∈ univ.image F.slot
    · obtain ⟨w, -, rfl⟩ := mem_image.1 h2
      obtain ⟨a, rfl⟩ := place_surjective j w
      rcases a with b | (p | p)
      · by_cases h3 : F.val b ∈ X
        · refine ⟨.inl (.inl ⟨F.val b, mem_union_left _ h3⟩), ?_⟩
          simp only [lab, h3, if_true, slot, place, off]
        · exact ⟨.inr (.inr (.inl ⟨b, h3⟩)), rfl⟩
      · exact ⟨.inr (.inr (.inr p)), rfl⟩
      · exact ⟨.inl (.inr p), rfl⟩
    · exact ⟨.inr (.inl ⟨m, mem_sdiff.2 ⟨mem_Icc.2 hm, fun h ↦ (mem_union.1 h).elim h1 h2⟩⟩), rfl⟩

/-- **The positive half**: `G` is `s j`-sequential for every `j`, and has `2 N - 1` vertices and edges. -/
theorem positive (hN : 1 ≤ N) (ω : Outcome X Y F.H N) (j : Fin (n + 1)) {k : ℕ} (hk : 0 < k)
    (hs : s j = k) : IsSequential (F.G ω) k ∧ (size (F.G ω) : ℤ) = 2 * N - 1 := by
  refine isSequential_of hk (by omega) (F.lab j) (F.lab_injective j) (F.lab_range hN j) ?_
  have hX : ∀ z (h : z ∈ X), F.lab j (.inl (.inl ⟨z, mem_union_left _ h⟩)) = z + 1 - k := fun z h ↦ by
    simp only [lab, h, if_true, hs]; ring
  have hY : ∀ z (h : z ∈ Y), F.lab j (.inl (.inl ⟨z, mem_union_right _ h⟩)) = z := fun z h ↦ by
    simp only [lab]; exact if_neg fun h' ↦ F.XY h' h
  rintro (d | (b | p))
  · simp only [end₁, end₂]
    rw [hX _ (row_fst _), hY _ (row_snd _)]
    have h1 := row_sub (ω d)
    have h2 := mem_Icc.1 (mem_sdiff.1 d.2).1
    simp only [lab]
    rw [abs_of_neg (by omega)]
    omega
  · simp only [end₁, end₂]
    rw [hY _ (F.mem₁ b b.2), hY _ (F.mem₂ b b.2), abs_sub_comm, F.diff b b.2]
    simp only [lab, slot, place, off, hs]
    ring
  · simp only [end₁, end₂]
    rw [hX _ (F.hubX _ _)]
    have h1 := off_hiP s (F.K p.1) j p.2
    have h2 := (F.range (place j (.inr (.inl p)))).1
    have h3 : F.slot (place j (.inr (.inr p))) =
        F.slot (place j (.inr (.inl p))) + hub s (F.K p.1) p.2 := by
      simp only [slot, place, h1.1]
      have h4 := h1.2
      rw [h1.1] at h4
      rw [h4]; ring
    change F.slot (place j (.inr (.inl p))) + k - 1 = |_ - F.slot (place j (.inr (.inr p)))|
    rw [h3]
    change 2 ≤ F.slot (place j (.inr (.inl p))) at h2
    rw [abs_of_neg (by omega)]
    ring

lemma adj_random (hN : 1 ≤ N) (ω : Outcome X Y F.H N) (d : slots F.H N) :
    (F.G ω).Adj (.inl ⟨(ω d : ℤ × ℤ).1, mem_union_left _ (row_fst (ω d))⟩)
      (.inl ⟨(ω d : ℤ × ℤ).2, mem_union_right _ (row_snd (ω d))⟩) := by
  refine graph_adj (e₁ := F.end₁ ω) (e₂ := F.end₂ ω) (.inl d) fun h ↦ ?_
  have h1 : (ω d : ℤ × ℤ).1 = (ω d : ℤ × ℤ).2 := congrArg Subtype.val (Sum.inl_injective h)
  exact F.XY (row_fst (ω d)) (h1 ▸ row_snd (ω d))

lemma adj_inner (ω : Outcome X Y F.H N) (b : C × Bool) (hb : F.val b ∉ X) (h0 : 0 < F.val b) :
    (F.G ω).Adj (.inl ⟨F.e₁ b, mem_union_right _ (F.mem₁ b hb)⟩)
      (.inl ⟨F.e₂ b, mem_union_right _ (F.mem₂ b hb)⟩) := by
  refine graph_adj (e₁ := F.end₁ ω) (e₂ := F.end₂ ω) (.inr (.inl ⟨b, hb⟩)) fun h ↦ ?_
  have h1 : F.e₁ b = F.e₂ b := congrArg Subtype.val (Sum.inl_injective h)
  have h2 := F.diff b hb
  rw [h1, sub_self, abs_zero] at h2
  omega

/-- If the random edges connect `X ∪ Y` then `G` is connected. -/
theorem connected (hN : 1 ≤ N) (hNY : N ∈ Y) (ω : Outcome X Y F.H N) (h : Conn ω) :
    (F.G ω).Connected := by
  let r : F.Vert := .inl ⟨N, mem_union_right _ hNY⟩
  let S : Finset ℤ := (X ∪ Y).filter fun z ↦ ∃ hz : z ∈ X ∪ Y, (F.G ω).Reachable r (.inl ⟨z, hz⟩)
  have hS : S = X ∪ Y := by
    refine h S (filter_subset _ _) ⟨N, mem_filter.2 ⟨mem_union_right _ hNY, _, .rfl⟩⟩ fun d ↦ ?_
    have h1 := F.adj_random hN ω d
    constructor
    · intro hd
      obtain ⟨-, hz, hr⟩ := mem_filter.1 hd
      exact mem_filter.2 ⟨mem_union_right _ (row_snd (ω d)), _, hr.trans h1.reachable⟩
    · intro hd
      obtain ⟨-, hz, hr⟩ := mem_filter.1 hd
      exact mem_filter.2 ⟨mem_union_left _ (row_fst (ω d)), _, hr.trans h1.symm.reachable⟩
  have hXY : ∀ z : ↥(X ∪ Y), (F.G ω).Reachable r (.inl z) := fun z ↦ by
    have : (z : ℤ) ∈ S := by rw [hS]; exact z.2
    exact (mem_filter.1 this).2.2
  have hall : ∀ v, (F.G ω).Reachable r v := by
    rintro (z | p)
    · exact hXY z
    · have h1 : (F.G ω).Adj (.inl ⟨hub s (F.K p.1) p.2, mem_union_left _ (F.hubX p.1 p.2)⟩) (.inr p) :=
        graph_adj (e₁ := F.end₁ ω) (e₂ := F.end₂ ω) (.inr (.inr p)) (by simp [end₁, end₂])
      exact (hXY _).trans h1.reachable
  haveI : Nonempty F.Vert := ⟨r⟩
  exact ⟨fun u v ↦ (hall u).symm.trans (hall v)⟩

/-- **Restriction.** A sequential labelling of `G` gives a successful labelling of `X ∪ Y`, for which
moreover no edge inside `Y` carries the number of a vertex in `X ∪ Y`. -/
theorem restrict (hN : 2 ≤ N) (ω : Outcome X Y F.H N) {k : ℕ} (hk : 0 < k)
    (hsize : (size (F.G ω) : ℤ) = 2 * N - 1) (h : IsSequential (F.G ω) k) :
    ∃ f : ℤ → ℤ, Success X Y F.H N f k ω ∧
      ∀ b, F.val b ∉ X → 0 < F.val b → ∀ z ∈ X ∪ Y, |f (F.e₁ b) - f (F.e₂ b)| ≠ f z := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h.vertices
  rw [hsize] at h2 h3
  let f : ℤ → ℤ := fun z ↦ if hz : z ∈ X ∪ Y then l (.inl ⟨z, hz⟩) else 0
  have hf : ∀ z (hz : z ∈ X ∪ Y), f z = l (.inl ⟨z, hz⟩) := fun z hz ↦ dif_pos hz
  have hlen : ∀ d, len f (ω d) =
      |l (.inl ⟨(ω d : ℤ × ℤ).1, mem_union_left _ (row_fst (ω d))⟩) -
        l (.inl ⟨(ω d : ℤ × ℤ).2, mem_union_right _ (row_snd (ω d))⟩)| := fun d ↦ by
    rw [len, hf _ (mem_union_right _ (row_snd (ω d))), hf _ (mem_union_left _ (row_fst (ω d))),
      abs_sub_comm]
  have hadj := F.adj_random (by omega) ω
  refine ⟨f, ⟨by exact_mod_cast hk, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h5 := h3 _ _ (hadj ⟨1, mem_sdiff.2 ⟨mem_Icc.2 (by omega), F.one_notMem hN⟩⟩)
    omega
  · intro z hz z' hz' he
    rw [hf z hz, hf z' hz'] at he
    exact congrArg Subtype.val (Sum.inl_injective (h1 he))
  · intro z hz
    rw [hf z hz]
    have := h2 (.inl ⟨z, hz⟩)
    omega
  · intro d d' he
    dsimp only at he
    rw [hlen, hlen] at he
    have h5 := h4 _ _ _ _ (hadj d) (hadj d') he
    have h6 := row_sub (ω d)
    have h7 := row_sub (ω d')
    apply Subtype.ext
    rcases Sym2.eq_iff.1 h5 with ⟨h8, h9⟩ | ⟨h8, h9⟩
    · have h8' := congrArg Subtype.val (Sum.inl_injective h8)
      have h9' := congrArg Subtype.val (Sum.inl_injective h9)
      dsimp only at h8' h9'
      omega
    · have h8' := congrArg Subtype.val (Sum.inl_injective h8)
      dsimp only at h8'
      exact (F.XY (row_fst (ω d)) (h8' ▸ row_snd (ω d'))).elim
  · intro d
    rw [hlen]
    have := h3 _ _ (hadj d)
    omega
  · intro d z hz
    rw [hlen, hf z hz]
    exact (h3 _ _ (hadj d)).2.2.2 _
  · intro b hb h0 z hz
    rw [hf _ (mem_union_right _ (F.mem₁ b hb)), hf _ (mem_union_right _ (F.mem₂ b hb)), hf z hz]
    exact (h3 _ _ (F.adj_inner ω b hb h0)).2.2.2 _

end Frame

end SlaterSeq

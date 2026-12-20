/-
Zhang's Problem 3.1 (Graph Theory: Favorite Conjectures and Open Problems 1, ch. 2):
if a Hamiltonian graph G is k-path Hamiltonian (every path of order k lies on a Hamiltonian cycle), is G
(k-1)-path Hamiltonian?  Answer: yes for 3 ≤ k ≤ n - 1 (`zhang31`).

Proof (informal, as formalised here).
* Extension Lemma (`extension`): if the first vertex of every path of order m+1 has a neighbour off the path
  (`FrontOpen`), and some path of order m+1 meets a path P of order m, then P extends at one end.
  - Slide (`slide`): prepend an off-path neighbour of the first vertex, drop the last vertex.  A stretch σ of
    the path is kept and can be moved to the back.
  - Grow (`grow`): with σ at the back and b the next vertex of P after σ, either append b and drop the first
    vertex, or (b already on the path) rotate at the last vertex of σ.  σ grows by one.
  - Grow forwards from a common vertex to the end of P, then backwards (by reversing everything) to its start.
* Lemma 1: in a k-path Hamiltonian graph with k < n, every k-path is open at its first vertex (its Hamiltonian
  cycle leaves it through a vertex off the path).  A window of a Hamiltonian cycle through a vertex of P gives
  a k-path meeting P.  So every (k-1)-path extends to a k-path, which lies on a Hamiltonian cycle.

Encoding.  A path is a list of distinct vertices with consecutive ones adjacent.  A Hamiltonian cycle is such a
list containing every vertex, of length ≥ 3, whose last vertex is adjacent to its first.  A path p *lies on a
Hamiltonian cycle* iff p ++ r is a Hamiltonian cycle for some list r (rotate and orient the cycle so that it
starts with p).  The order of a path is its number of vertices (list length).
-/
import Mathlib

namespace Zhang31

open List

variable {V : Type*} (G : SimpleGraph V)

/-- A path: distinct vertices, consecutive ones adjacent. -/
def IsPath (p : List V) : Prop := p.Nodup ∧ p.IsChain G.Adj

/-- The first vertex of every path of order `L` has a neighbour off the path. -/
def FrontOpen (L : ℕ) : Prop :=
  ∀ q : List V, IsPath G q → q.length = L → ∀ a ∈ q.head?, ∃ w, w ∉ q ∧ G.Adj a w

variable {G}

lemma isChain_reverse_adj {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [isChain_reverse]
  exact h.imp fun _ _ hab => hab.symm

lemma IsPath.reverse {p : List V} (h : IsPath G p) : IsPath G p.reverse :=
  ⟨nodup_reverse.2 h.1, isChain_reverse_adj h.2⟩

lemma IsPath.infix {p q : List V} (h : IsPath G q) (hpq : p <:+: q) : IsPath G p :=
  ⟨h.1.sublist hpq.sublist, h.2.infix hpq⟩

/-- Slide: a stretch `σ` of a path of order `L` can be moved to the back. -/
lemma slide {L : ℕ} (hE : FrontOpen G L) (σ : List V) (hσ : σ ≠ []) :
    ∀ (Y X : List V), IsPath G (X ++ σ ++ Y) → (X ++ σ ++ Y).length = L →
      ∃ X', IsPath G (X' ++ σ) ∧ (X' ++ σ).length = L := by
  intro Y
  induction Y using List.reverseRecOn with
  | nil => intro X h hl; exact ⟨X, by simpa using h, by simpa using hl⟩
  | append_singleton Y y ih =>
    intro X h hl
    set M := X ++ σ ++ Y with hM
    have hQ : X ++ σ ++ (Y ++ [y]) = M ++ [y] := by simp [hM]
    rw [hQ] at h hl
    have hMne : M ≠ [] := by simp [hM, hσ]
    obtain ⟨a, ha⟩ : ∃ a, M.head? = some a := by
      cases hM' : M with
      | nil => exact absurd hM' hMne
      | cons a t => exact ⟨a, rfl⟩
    have ha' : a ∈ (M ++ [y]).head? := by simp [head?_append, ha]
    obtain ⟨w, hw, haw⟩ := hE _ h hl a ha'
    have hMp : IsPath G M := h.infix (prefix_append M [y]).isInfix
    have hwM : w ∉ M := fun hm => hw (mem_append_left _ hm)
    refine ih (w :: X) ⟨?_, ?_⟩ ?_
    · have : w :: X ++ σ ++ Y = w :: M := by simp [hM]
      rw [this]
      exact nodup_cons.2 ⟨hwM, hMp.1⟩
    · have : w :: X ++ σ ++ Y = w :: M := by simp [hM]
      rw [this]
      exact isChain_cons.2 ⟨by intro b hb; rw [ha] at hb; cases hb; exact haw.symm, hMp.2⟩
    · have h1 : (w :: X ++ σ ++ Y).length = M.length + 1 := by simp [hM]
      rw [h1]; simpa using hl

/-- Grow: if `σ ++ [x]` is at the back of a path of order `L` and `b ∉ σ ++ [x]` is adjacent to `x`, some path
of order `L` contains `σ ++ [x, b]` consecutively. -/
lemma grow (σ X : List V) (x b : V) (hP : IsPath G (X ++ (σ ++ [x])))
    (hX : X ≠ []) (hb : b ∉ σ ++ [x]) (hxb : G.Adj x b) :
    ∃ Q, IsPath G Q ∧ Q.length = (X ++ (σ ++ [x])).length ∧ (σ ++ [x] ++ [b]) <:+: Q := by
  by_cases hbX : b ∈ X
  · -- rotation at x
    obtain ⟨X1, X2, rfl⟩ := mem_iff_append.1 hbX
    set R := X2 ++ (σ ++ [x]) with hR
    have hshape : X1 ++ b :: X2 ++ (σ ++ [x]) = X1 ++ b :: R := by simp [hR]
    rw [hshape] at hP
    refine ⟨(X1 ++ b :: R.reverse).reverse, ⟨?_, ?_⟩, ?_, ?_⟩
    · refine nodup_reverse.2 ?_
      have hperm : (X1 ++ b :: R.reverse).Perm (X1 ++ b :: R) :=
        (Perm.cons b (reverse_perm R)).append_left X1
      exact hperm.nodup_iff.2 hP.1
    · refine isChain_reverse_adj ?_
      have hc := hP.2
      rw [isChain_split] at hc ⊢
      refine ⟨hc.1, isChain_cons.2 ⟨?_, isChain_reverse_adj (isChain_cons.1 hc.2).2⟩⟩
      intro y hy
      have : R.reverse.head? = some x := by simp [hR]
      rw [this] at hy; cases hy; exact hxb.symm
    · simp [hR]; omega
    · rw [← reverse_infix, reverse_reverse]
      refine ⟨X1, X2.reverse, ?_⟩
      simp [hR]
  · -- append b, drop the first vertex of X
    obtain ⟨c, X', rfl⟩ := exists_cons_of_ne_nil hX
    have hP' : IsPath G (X' ++ (σ ++ [x])) := hP.infix (suffix_cons c _).isInfix
    refine ⟨X' ++ (σ ++ [x]) ++ [b], ⟨?_, ?_⟩, ?_, ?_⟩
    · refine nodup_append.2 ⟨hP'.1, nodup_singleton b, ?_⟩
      intro u hu v hv; rw [mem_singleton] at hv; subst hv
      rcases mem_append.1 hu with h | h
      · rintro rfl; exact hbX (mem_cons_of_mem c h)
      · rintro rfl; exact hb h
    · refine hP'.2.append (isChain_singleton b) ?_
      intro u hu v hv
      simp at hu hv; subst hu; subst hv; exact hxb
    · simp; omega
    · exact ⟨X', [], by simp⟩

/-- One growth step in the invariant form: a stretch `σ ++ [x]` of some path of order `L`, extended by a
neighbour `b ∉ σ ++ [x]` of `x`, is a stretch of some path of order `L`, provided `σ ++ [x]` is shorter than
`L - 1`. -/
lemma grow_step {L : ℕ} (hE : FrontOpen G L) (σ : List V) (x b : V) (Q : List V) (hQ : IsPath G Q)
    (hQL : Q.length = L) (hσQ : σ ++ [x] <:+: Q) (hshort : (σ ++ [x]).length + 1 < L)
    (hb : b ∉ σ ++ [x]) (hxb : G.Adj x b) :
    ∃ Q', IsPath G Q' ∧ Q'.length = L ∧ (σ ++ [x] ++ [b]) <:+: Q' := by
  obtain ⟨X, Y, rfl⟩ := hσQ
  obtain ⟨X', hX', hX'L⟩ := slide hE (σ ++ [x]) (by simp) Y X hQ hQL
  have hXne : X' ≠ [] := by
    rintro rfl; simp at hX'L hshort; omega
  obtain ⟨Q', h1, h2, h3⟩ := grow σ X' x b hX' hXne hb hxb
  exact ⟨Q', h1, h2.trans hX'L, h3⟩

/-- Grow a stretch forwards along `P` until it reaches the end of `P`. -/
lemma grow_forward {L : ℕ} (hE : FrontOpen G L) (P : List V) (hP : IsPath G P) (hPL : P.length + 1 = L) :
    ∀ (τ σ : List V), σ ≠ [] → σ ++ τ <:+: P →
      (∃ Q, IsPath G Q ∧ Q.length = L ∧ σ <:+: Q) →
      ∃ Q, IsPath G Q ∧ Q.length = L ∧ σ ++ τ <:+: Q := by
  intro τ
  induction τ with
  | nil => intro σ _ _ h; simpa using h
  | cons b τ ih =>
    intro σ hσ hστ ⟨Q, hQ, hQL, hσQ⟩
    obtain ⟨σ', x, rfl⟩ : ∃ σ' x, σ = σ' ++ [x] := ⟨σ.dropLast, σ.getLast hσ, (dropLast_append_getLast hσ).symm⟩
    have hsub : σ' ++ [x] ++ [b] <:+: P :=
      (IsPrefix.isInfix ⟨τ, by simp⟩).trans hστ
    have hPsub := hP.infix hsub
    have hb : b ∉ σ' ++ [x] := by
      have := hPsub.1; rw [nodup_append] at this
      intro hm; exact this.2.2 b hm b (mem_singleton_self b) rfl
    have hxb : G.Adj x b := by
      have := hPsub.2; simp [isChain_append] at this; exact this.2.1
    have hlen : (σ' ++ [x]).length + 1 < L := by
      have := hsub.length_le; simp at this ⊢; omega
    obtain ⟨Q', h1, h2, h3⟩ := grow_step hE σ' x b Q hQ hQL hσQ hlen hb hxb
    have := ih (σ' ++ [x] ++ [b]) (by simp) (by simpa using hστ) ⟨Q', h1, h2, h3⟩
    simpa using this

/-- **Extension Lemma.**  If the first vertex of every path of order `m+1` has a neighbour off it, and some
path of order `m+1` meets the path `P` of order `m`, then `P` extends at one end to a path of order `m+1`. -/
theorem extension {m : ℕ} (hE : FrontOpen G (m + 1)) (P : List V) (hP : IsPath G P) (hPm : P.length = m)
    (Q₀ : List V) (hQ₀ : IsPath G Q₀) (hQ₀L : Q₀.length = m + 1) (v : V) (hvP : v ∈ P) (hvQ : v ∈ Q₀) :
    ∃ w, IsPath G (w :: P) ∨ IsPath G (P ++ [w]) := by
  obtain ⟨A, B, rfl⟩ := mem_iff_append.1 hvP
  -- forwards: [v] grows to v :: B
  obtain ⟨Q₁, hQ₁, hQ₁L, h₁⟩ := grow_forward hE (A ++ v :: B) hP (by rw [hPm]) B [v] (by simp)
    ⟨A, [], by simp⟩ ⟨Q₀, hQ₀, hQ₀L, (singleton_infix_iff _ _).2 hvQ⟩
  -- backwards: reverse everything, (v :: B).reverse grows to the whole reversed path
  obtain ⟨Q₂, hQ₂, hQ₂L, h₂⟩ := grow_forward hE (A ++ v :: B).reverse hP.reverse (by rw [length_reverse, hPm])
    A.reverse ([v] ++ B).reverse (by simp) ⟨[], [], by simp⟩
    ⟨Q₁.reverse, hQ₁.reverse, by simpa using hQ₁L, reverse_infix.2 h₁⟩
  have hfull : A ++ v :: B <:+: Q₂.reverse := by
    have := reverse_infix.2 h₂; simpa using this
  obtain ⟨s, t, hst⟩ := hfull
  have hlen : s.length + t.length = 1 := by
    have h1 := congrArg length hst
    simp only [length_append, length_cons, length_reverse, hQ₂L] at h1
    simp only [length_append, length_cons] at hPm
    omega
  have hQ := hQ₂.reverse
  rw [← hst] at hQ
  rcases s with _ | ⟨w, s⟩
  · rcases t with _ | ⟨w, t⟩
    · simp at hlen
    · simp only [length_cons, length_nil] at hlen
      obtain rfl : t = [] := length_eq_zero_iff.1 (by omega)
      exact ⟨w, Or.inr (by simpa using hQ)⟩
  · simp only [length_cons] at hlen
    obtain rfl : s = [] := length_eq_zero_iff.1 (by omega)
    obtain rfl : t = [] := length_eq_zero_iff.1 (by omega)
    exact ⟨w, Or.inl (by simpa using hQ)⟩

/-! ### Hamiltonian cycles and Problem 3.1 -/

variable (G)

/-- A Hamiltonian cycle, listed from some vertex: a path through every vertex, of length at least 3, whose
last vertex is adjacent to its first. -/
def IsHamCycle (c : List V) : Prop :=
  IsPath G c ∧ (∀ v, v ∈ c) ∧ 3 ≤ c.length ∧ ∀ a ∈ c.head?, ∀ b ∈ c.getLast?, G.Adj b a

/-- `p` lies on a Hamiltonian cycle: some Hamiltonian cycle, rotated and oriented, starts with `p`. -/
def OnHamCycle (p : List V) : Prop := ∃ r, IsHamCycle G (p ++ r)

/-- `G` is `k`-path Hamiltonian: Hamiltonian, and every path of order `k` lies on a Hamiltonian cycle. -/
def PathHamiltonian (k : ℕ) : Prop :=
  (∃ c, IsHamCycle G c) ∧ ∀ p, IsPath G p → p.length = k → OnHamCycle G p

variable {G}

lemma IsHamCycle.rotate {A B : List V} (h : IsHamCycle G (A ++ B)) : IsHamCycle G (B ++ A) := by
  by_cases hA : A = []
  · subst hA; simpa using h
  by_cases hB : B = []
  · subst hB; simpa using h
  obtain ⟨⟨hnd, hch⟩, hall, h3, hcl⟩ := h
  rw [isChain_append] at hch
  refine ⟨⟨perm_append_comm.nodup_iff.1 hnd, hch.2.1.append hch.1 ?_⟩, fun v => ?_, by simpa [add_comm] using h3, ?_⟩
  · intro x hx y hy
    exact hcl y (by simpa [head?_append, hA] using hy) x (by simpa [getLast?_append, hB] using hx)
  · have := hall v; simp at this ⊢; tauto
  · intro a ha b hb
    exact hch.2.2 b (by simpa [getLast?_append, hA] using hb) a (by simpa [head?_append, hB] using ha)

lemma IsHamCycle.length_eq [Fintype V] {c : List V} (h : IsHamCycle G c) : c.length = Fintype.card V := by
  classical
  rw [← toFinset_card_of_nodup h.1.1]
  congr 1
  ext v; simp [h.2.1 v]

/-- Lemma 1: in a `k`-path Hamiltonian graph with `k < n`, every path of order `k` is open at its first
vertex. -/
lemma frontOpen_of_pathHamiltonian [Fintype V] {k : ℕ} (h : PathHamiltonian G k)
    (hkn : k < Fintype.card V) : FrontOpen G k := by
  intro q hq hqk a ha
  obtain ⟨r, hr⟩ := h.2 q hq hqk
  have hlen := hr.length_eq
  rw [length_append, hqk] at hlen
  have hr0 : r ≠ [] := by rintro rfl; simp at hlen; omega
  refine ⟨r.getLast hr0, ?_, ?_⟩
  · intro hm
    have hnd := hr.1.1
    rw [nodup_append] at hnd
    exact hnd.2.2 _ hm _ (getLast_mem hr0) rfl
  · have := hr.2.2.2 a (by
        obtain ⟨t, rfl⟩ : ∃ t, q = a :: t := by
          cases q with
          | nil => simp at ha
          | cons x t => simp at ha; exact ⟨t, by rw [ha]⟩
        simp) (r.getLast hr0) (by simp [getLast?_append, getLast?_eq_some_getLast hr0])
    exact this.symm

/-- **Zhang's Problem 3.1.**  If `G` is `k`-path Hamiltonian and `3 ≤ k ≤ n - 1`, then `G` is
`(k-1)`-path Hamiltonian. -/
theorem zhang31 [Fintype V] (k : ℕ) (hk : 3 ≤ k) (hkn : k + 1 ≤ Fintype.card V)
    (h : PathHamiltonian G k) : PathHamiltonian G (k - 1) := by
  refine ⟨h.1, fun P hP hPk => ?_⟩
  obtain ⟨c, hc⟩ := h.1
  have hE : FrontOpen G (k - 1 + 1) := by
    rw [Nat.sub_add_cancel (by omega)]; exact frontOpen_of_pathHamiltonian h (by omega)
  -- a k-path meeting P: a window of the Hamiltonian cycle starting at a vertex of P
  obtain ⟨v, hvP⟩ : ∃ v, v ∈ P := exists_mem_of_length_pos (by omega)
  obtain ⟨A, B, hAB⟩ := mem_iff_append.1 (hc.2.1 v)
  have hc' : IsHamCycle G (v :: B ++ A) := by rw [hAB] at hc; simpa using hc.rotate
  have hcl := hc'.length_eq
  set Q₀ := (v :: B ++ A).take k with hQ₀
  have hQ₀p : IsPath G Q₀ := hc'.1.infix (take_prefix _ _).isInfix
  have hQ₀L : Q₀.length = k - 1 + 1 := by
    rw [hQ₀, length_take, hcl]; omega
  have hvQ : v ∈ Q₀ := by rw [hQ₀]; cases k with | zero => omega | succ k => simp
  obtain ⟨w, hw⟩ := extension hE P hP (by omega) Q₀ hQ₀p hQ₀L v hvP hvQ
  rcases hw with hw | hw
  · obtain ⟨r, hr⟩ := h.2 (w :: P) hw (by simp; omega)
    refine ⟨r ++ [w], ?_⟩
    have := (show IsHamCycle G ([w] ++ (P ++ r)) by simpa using hr).rotate
    simpa using this
  · obtain ⟨r, hr⟩ := h.2 (P ++ [w]) hw (by simp; omega)
    exact ⟨w :: r, by simpa using hr⟩

end Zhang31

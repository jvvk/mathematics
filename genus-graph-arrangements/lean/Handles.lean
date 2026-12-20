import Euler

/-! Tightness in exactly the rotation model of the upper bound. At the
hub the four edges of each handle occur in alternating order. Edges
0 and 2 go to one vertex, and 1 and 3 to the other. -/
namespace Genus.Handle
open Rotation Module
abbrev Edge (h : ℕ) := Fin h × Fin 4
abbrev Vertex (h : ℕ) := Option (Fin h × Bool)
variable {h : ℕ}

def number (e : Edge h) := 4*e.1.val + e.2.val

theorem inj : Function.Injective (number (h:=h)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  simp only [number] at e
  exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega))

def tip (e : Edge h) : Vertex h := some (e.1,decide (e.2.val%2 = 1))

def graph (h : ℕ) : Rotation (Edge h) (Vertex h) (Edge h) where
  tail _ := none
  head := tip
  member i e := i = e
  pos a := number a.1 + if a.2 then 4*h else 0
  unique := by
    rintro ⟨a,i⟩ ⟨b,j⟩ e
    have bound (d : Edge h) : number d < 4*h := by unfold number; omega
    have := bound a
    have := bound b
    cases i <;> cases j <;> simp at e ⊢ <;> try omega
    all_goals exact inj (by omega)

theorem live_all (e : Edge h) : (graph h).live Finset.univ e := ⟨e,Finset.mem_univ _,rfl⟩

theorem tips (v : Vertex h) (hv : v ≠ none) : ∃ e : Edge h, tip e = v := by
  cases v with
  | none => contradiction
  | some p =>
    rcases p with ⟨i,_|_⟩
    · exact ⟨(i,0),rfl⟩
    · exact ⟨(i,1),rfl⟩

def cover (h : ℕ) [NeZero h] : Cover (graph h).arcs where
  b _ := none
  covers v := by
    by_cases hv : v = none
    · subst v; exact ⟨(0,0),0,.nil _⟩
    obtain ⟨e,rfl⟩ := tips v hv
    exact ⟨e,unit e,.edge (by simp) ⟨e,rfl,rfl,rfl,rfl⟩⟩
  connected i u v x a := by
    obtain ⟨_,_,rfl,_,_⟩ := a
    exact ⟨0,.nil _⟩
  meet _ _ := ⟨none,0,0,.nil _,.nil _⟩

theorem component (h : ℕ) : Nat.card ((graph h).Component Finset.univ) = 1 := by
  let x := (graph h).compOf Finset.univ none
  have eq (v : (graph h).Component Finset.univ) : v = x := by
    induction v using Quot.ind with
    | _ a =>
      by_cases ha : a = none
      · subst a; rfl
      obtain ⟨e,rfl⟩ := tips a ha
      exact ((graph h).same _ e (live_all e)).symm
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => (eq a).trans (eq b).symm⟩,⟨x⟩⟩

abbrev slot (v : Vertex h) := (graph h).corner Finset.univ v
abbrev hub (h : ℕ) := (graph h).corner Finset.univ none

theorem gap (v : Vertex h) (l k : ℕ) (le : l ≤ k)
    (miss : ∀ d, (graph h).vertex d = v → (graph h).pos d < l ∨ k ≤ (graph h).pos d) :
    slot v l = slot v k := by
  induction k,le using Nat.le_induction with
  | base => rfl
  | succ n le ih =>
    refine (ih (by intro a e; specialize miss a e; omega)).trans (Quot.sound (.skip v n ?_))
    intro d hd e _
    specialize miss d hd
    omega

theorem headGap (i : Fin h) (j : Fin 4) (p : j.val < 2) :
    let v := tip (i,j)
    let k := number (i,j) + 4*h
    slot v (k+1) = slot v (k+2) ∧ slot v (k+3) = slot v k := by
  intro v k
  have two (d : Edge h × Bool) (hd : (graph h).vertex d = v) :
      (graph h).pos d = k ∨ (graph h).pos d = k+2 := by
    rcases d with ⟨⟨a,b⟩,_|_⟩
    · simp [v,vertex,graph,tip] at hd
    · simp [v,vertex,graph,tip] at hd
      obtain ⟨rfl,hb⟩ := hd
      simp only [graph,k,number,ite_true]
      omega
  constructor
  · apply gap _ _ _ (by omega)
    intro d hd; specialize two d hd; omega
  · let endSlot := (graph h).height + k + 3
    have wrap : slot v endSlot = slot v 0 :=
      Quot.sound (.wrap v endSlot (fun a => by have := (graph h).below a; unfold endSlot; omega))
    refine Eq.trans (gap v (k+3) endSlot (by unfold endSlot; omega) ?_) (wrap.trans ?_)
    · intro d hd; specialize two d hd; omega
    · apply gap _ _ _ (by omega)
      intro d hd; specialize two d hd; omega

theorem enter (e : Edge h) : hub h (number e + 1) = slot (tip e) (number e + 4*h) := by
  exact Quot.sound (.left e (live_all e))

theorem leave (e : Edge h) : hub h (number e) = slot (tip e) (number e + 4*h + 1) := by
  exact Quot.sound (.right e (live_all e))

theorem across (i : Fin h) (j l : Fin 4) (hl : l.val = j.val + 2) :
    hub h (number (i,j)) = hub h (number (i,l)+1) ∧
    hub h (number (i,j)+1) = hub h (number (i,l)) := by
  have p : j.val < 2 := by omega
  have a := headGap i j p
  have te : tip (i,l) = tip (i,j) := by simp [tip,hl]
  have ne : number (i,l)+4*h = number (i,j)+4*h+2 := by unfold number; simp; omega
  rw [leave (i,j),enter (i,l),enter (i,j),leave (i,l),te,ne]
  exact ⟨a.1,a.2.symm⟩

theorem group (i : Fin h) (k : ℕ) (lo : 4*i.val ≤ k) (hi : k < 4*i.val+4) :
    hub h k = hub h (k+1) := by
  have p := across i 0 2 rfl
  have q := across i 1 3 rfl
  change hub h (4*i.val) = hub h (4*i.val+3) ∧
    hub h (4*i.val+1) = hub h (4*i.val+2) at p
  change hub h (4*i.val+1) = hub h (4*i.val+4) ∧
    hub h (4*i.val+2) = hub h (4*i.val+3) at q
  have c : k = 4*i.val ∨ k = 4*i.val+1 ∨ k = 4*i.val+2 ∨ k = 4*i.val+3 := by omega
  rcases c with rfl|rfl|rfl|rfl
  · exact p.1.trans (p.2.trans q.2).symm
  · exact p.2
  · exact q.2
  · exact (p.2.trans q.2).symm.trans q.1

theorem hub_eq (h k : ℕ) : hub h k = hub h 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases less : k < 4*h
    · exact (group (⟨k/4, by omega⟩ : Fin h) k (by simp;omega) (by simp;omega)).symm.trans ih
    · refine Eq.trans (gap (h:=h) none k (k+1) (by omega) ?_).symm ih
      rintro ⟨⟨i,j⟩,_|_⟩ hd
      · simp [graph,number]; omega
      · simp [graph,vertex,tip] at hd

theorem oneFace (h : ℕ) : Nat.card ((graph h).Face Finset.univ) = 1 := by
  have eq (a : (graph h).Face Finset.univ) : a = hub h 0 := by
    induction a using Quot.ind with
    | _ q =>
      obtain ⟨v,k⟩ := q
      change slot v k = _
      by_cases hv : v = none
      · subst v; exact hub_eq h k
      obtain ⟨⟨i,j⟩,rfl⟩ := tips v hv
      let b : Fin 4 := ⟨j.val % 2,by omega⟩
      have te : tip (i,j) = tip (i,b) := by simp [tip,b]
      rw [te]
      have base : slot (tip (i,b)) 0 = hub h 0 := by
        refine (gap _ 0 (number (i,b)+4*h) (by omega) ?_).trans
          ((enter (i,b)).symm.trans (hub_eq _ _))
        rintro ⟨⟨u,v⟩,_|_⟩ hd
        · simp [vertex,graph,tip] at hd
        · simp [vertex,graph,tip,b] at hd
          simp [graph,number,b]; omega
      induction k with
      | zero => exact base
      | succ k ih =>
        by_cases hit : ∃ d, (graph h).vertex d = tip (i,b) ∧ (graph h).pos d = k
        · obtain ⟨⟨e,_|_⟩,e1,rfl⟩ := hit
          · simp [graph,vertex,tip] at e1
          · rw [← e1]
            exact (leave e).symm.trans (hub_eq _ _)
        · refine Eq.trans (Quot.sound (.skip _ _ ?_)).symm ih
          exact fun a e f _ => hit ⟨a,e,f⟩
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b => (eq a).trans (eq b).symm⟩,⟨hub h 0⟩⟩

theorem edge_count (h : ℕ) : (graph h).edges Finset.univ = 4*h := by
  have emp : IsEmpty ((graph h).Off Finset.univ) :=
    ⟨fun e => e.property (live_all e.val)⟩
  simp [edges,Edge,Nat.mul_comm]

theorem full (h : ℕ) : (graph h).ribbonGenus Finset.univ = h := by
  unfold ribbonGenus
  rw [edge_count,component,oneFace]
  simp [Vertex]; omega

theorem proper (s : Finset (Edge h)) (e : Edge h) (miss : e ∉ s) :
    (graph h).ribbonGenus s < h := by
  let d : Edge h := (e.1,⟨(e.2.val+2)%4,by omega⟩)
  have eq : tip e = tip d := by simp [tip,d]
  have ne : e ≠ d := by
    intro hd
    have z := congrArg (fun a : Edge h => a.2.val) hd
    simp [d] at z; omega
  have walk (a : Edge h) : Walk (graph h).arcs Finset.univ none (tip a) (unit a) :=
    .edge (Finset.mem_univ a) ⟨a,rfl,rfl,rfl,rfl⟩
  have ed := walk e
  rw [eq] at ed
  have lt : (graph h).Z s < (graph h).Z Finset.univ := by
    apply lt_of_le_not_ge (cycles_mono _ (Finset.subset_univ _))
    intro le
    have z := (graph h).supported s (le (ed.join (walk d).rev).closed) e (by
      rintro ⟨i,hi,rfl⟩; contradiction)
    simp [unit,ne] at z
  have r := Submodule.finrank_lt_finrank_of_lt lt
  have dim := (graph h).dimension Finset.univ
  rw [(graph h).component_count,component,edge_count] at dim
  simp only [Vertex,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at dim
  rw [← bridge,algebraicGenus]
  have := LinearMap.finrank_range_le ((graph h).skew.restrict ((graph h).Z s))
  unfold Z at *
  omega

theorem tight (g : ℕ) :
    ∃ G : Rotation (Edge (g+1)) (Vertex (g+1)) (Edge (g+1)),
      Nonempty (Cover G.arcs) ∧ Fintype.card (Edge (g+1)) = 4*g+4 ∧
      G.ribbonGenus Finset.univ = g+1 ∧
      ∀ s : Finset (Edge (g+1)), s.card < 4*g+4 → G.ribbonGenus s ≤ g := by
  have size : Fintype.card (Edge (g+1)) = 4*g+4 := by simp [Edge]; omega
  refine ⟨graph _,⟨cover _⟩,size,full _,?_⟩
  intro s small
  obtain ⟨e,_,he⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.univ : Finset (Edge (g+1))).card by rwa [Finset.card_univ,size])
  exact Nat.le_of_lt_succ (proper s e he)
end Genus.Handle
#print axioms Genus.Handle.tight

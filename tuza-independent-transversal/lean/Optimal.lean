import Core
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
variable [Fintype E] [Fintype C]

theorem best_exists (G : Net V E C) : ∃ p, Best G p := by
  classical
  let S : Finset (Paint E C) := univ.filter (fun q => OK G q)
  have hne : S.Nonempty := by
    refine ⟨fun _ => none, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact ⟨(by intro e i h; cases h), (by intro e f i h; cases h)⟩
  obtain ⟨p0, hp0, hmax⟩ := Finset.exists_max_image S (fun q => num (On q)) hne
  let T : Finset (Paint E C) := S.filter (fun q => num (On q) = num (On p0))
  have hT : T.Nonempty := ⟨p0, mem_filter.mpr ⟨hp0, rfl⟩⟩
  obtain ⟨p, hp, hmaxD⟩ := Finset.exists_max_image T (fun q => num (D G q)) hT
  have hpT := mem_filter.mp hp
  have hok : OK G p := (mem_filter.mp hpT.1).2
  have heq : num (On p) = num (On p0) := hpT.2
  refine ⟨p, ⟨hok, ?_, ?_⟩⟩
  · intro q hq
    have := hmax q (mem_filter.mpr ⟨mem_univ _, hq⟩)
    exact this.trans_eq heq.symm
  · intro q hq hOn
    have hf : (univ.filter (On q)) = univ.filter (On p) := by
      ext e; simp [hOn e]
    have hnum : num (On q) = num (On p) := by
      unfold num; rw [hf]
    have hqS : q ∈ S := mem_filter.mpr ⟨mem_univ _, hq⟩
    have hqT : q ∈ T := mem_filter.mpr ⟨hqS, hnum.trans heq⟩
    exact hmaxD q hqT

theorem slots_num (hp : OK G p) (x : V) (W : C → Prop) :
    num (fun i => Used G p x i ∧ W i) =
    num (fun e => Inc G x e ∧ ∃ i, p e = some i ∧ W i) := by
  classical
  have nc {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] : num P = (univ.filter P).card := by
    unfold num
    congr 1
    ext; simp
  rw [nc (fun i => Used G p x i ∧ W i), nc (fun e => Inc G x e ∧ ∃ i, p e = some i ∧ W i)]
  symm
  refine Finset.card_bij
    (fun e he => Classical.choose (mem_filter.mp he).2.2) ?_ ?_ ?_
  · intro e he
    have h := Classical.choose_spec (mem_filter.mp he).2.2
    exact mem_filter.mpr ⟨mem_univ _, ⟨e, (mem_filter.mp he).2.1, h.1⟩, h.2⟩
  · intro e he f hf h
    have h1 := Classical.choose_spec (mem_filter.mp he).2.2
    have h2 := Classical.choose_spec (mem_filter.mp hf).2.2
    have h3 : p f = some (Classical.choose (mem_filter.mp he).2.2) := by
      rw [h]; exact h2.1
    exact hp.inj e f _ h1.1 h3 ⟨x, (mem_filter.mp he).2.1, (mem_filter.mp hf).2.1⟩
  · intro i hi
    obtain ⟨_, ⟨e, he, hpe⟩, hW⟩ := mem_filter.mp hi
    have hmem : e ∈ univ.filter (fun e => Inc G x e ∧ ∃ i, p e = some i ∧ W i) :=
      mem_filter.mpr ⟨mem_univ _, he, i, hpe, hW⟩
    refine ⟨e, hmem, ?_⟩
    have h := Classical.choose_spec (mem_filter.mp hmem).2.2
    exact Option.some.inj (h.1.symm.trans hpe)

end TC

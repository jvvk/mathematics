import SawBound.HalfColumn
open scoped ENNReal
noncomputable section
namespace SawBound

def unitBridge (n : ℤ) : Block none none 1 :=
  ⟨upright n, (upright_plain n).1,(upright_plain n).2, by simp, by simp⟩

theorem unitBridge_bij : Function.Bijective unitBridge := by
  constructor
  · intro a b e
    have h : upright a = upright b := congrArg Subtype.val e
    have he := congrArg (dest 0) h
    rw [upright_end,upright_end] at he
    exact (Prod.mk.inj he).2
  · intro w
    exact ⟨_,Subtype.ext (plain_upright (w := w.val) ⟨w.property.1,w.property.2.1⟩).symm⟩

theorem raw_sum (x : E) (l r : Side) (d : ℕ) :
    raw x l r d = ∑' b : Block l r d, x ^ cost b := by
  let e : {b : Block l r d // True} ≃ Block l r d := Equiv.subtypeUnivEquiv (fun _ => trivial)
  exact e.tsum_eq (fun b => x ^ cost b)

theorem B_series (x : E) : B x 1 = ∑' n : ℤ, x ^ (n.natAbs+1) := by
  rw [B,raw_sum,← (Equiv.ofBijective _ unitBridge_bij).tsum_eq]
  apply tsum_congr
  intro n
  change x ^ cost (unitBridge n) = _
  simp [unitBridge,cost,upright]

theorem B_one (x : E) : B x 1 = x * (1+x) / (1-x) := by
  rw [B_series,tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable]
  have e (n : ℕ) : (-(↑n+1 : ℤ)).natAbs = n+1 := by omega
  simp only [e,Int.natAbs_natCast]
  rw [ENNReal.tsum_geometric_add_one]
  simp only [pow_succ', ENNReal.tsum_mul_left,ENNReal.tsum_geometric,div_eq_mul_inv]
  ring

abbrev Excluded (g : Gap) := {n : ℤ // ¬ 0 < n + (g.1.val+1 : ℤ)}
def missing (g : Gap) : ℕ ≃ Excluded g where
  toFun n := ⟨-((n : ℤ)+g.1.val+1), by omega⟩
  invFun n := (-(n.val+g.1.val+1)).toNat
  left_inv := by intro n; dsimp;omega
  right_inv := by rintro ⟨n,hn⟩;apply Subtype.ext;dsimp;omega

theorem allowed_sum (g : Gap) (x : E) (hx : x < 1) :
    (∑' n : Allowed g, x ^ (n.val.natAbs+1)) =
    B x 1 - x ^ (g.1.val+2) / (1-x) := by
  have part : B x 1 = (∑' n : Allowed g, x ^ (n.val.natAbs+1)) +
      ∑' n : Excluded g, x ^ (n.val.natAbs+1) := by
    let f := fun n : ℤ => x ^ (n.natAbs+1)
    let U : Set ℤ := {n | 0 < n + (g.1.val+1 : ℤ)}
    rw [B_series]
    change (∑' n, f n) = (∑' n : U, f n) + ∑' n : (Uᶜ : Set ℤ), f n
    rw [tsum_subtype,tsum_subtype,← tsum_add]
    apply tsum_congr
    intro n
    by_cases h : n ∈ U <;> simp [h]
  have tailEq : (∑' n : Excluded g, x ^ (n.val.natAbs+1)) =
      x ^ (g.1.val+2) / (1-x) := by
    rw [← (missing g).tsum_eq,div_eq_mul_inv,← ENNReal.tsum_geometric,← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro n
    rw [← pow_add,show (missing g n).val.natAbs+1 = g.1.val+2+n by simp only [missing,Equiv.coe_fn_mk];omega]
  rw [part,tailEq,ENNReal.add_sub_cancel_right]
  exact ENNReal.div_ne_top (ENNReal.pow_ne_top (hx.trans ENNReal.one_lt_top).ne) (tsub_pos_of_lt hx).ne'

theorem C_one (g : Gap) (x : E) (hx : x < 1) :
    C x 1 (botPort g) = x ^ (g.2.val+2) * (B x 1 - x ^ (g.1.val+2) / (1-x)) := by
  rw [C,raw_sum,← (Equiv.ofBijective _ (halfBlock_bij g)).tsum_eq,← allowed_sum g x hx,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  change x ^ cost (halfBlock g n) = _
  rw [half_cost,pow_add]
end SawBound

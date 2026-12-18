import LeanProofs.WilfInvolution.Diamond
import LeanProofs.WilfInvolution.Wall
import LeanProofs.WilfInvolution.Recolour
import LeanProofs.WilfInvolution.Involution
import LeanProofs.WilfInvolution.Sort
import LeanProofs.WilfInvolution.Signed
import LeanProofs.WilfInvolution.Wilf
import LeanProofs.WilfInvolution.WilfPerms

/-! Axiom report: every result uses only the standard axioms. -/

#print axioms WilfInvolution.card_DU_eq_card_UD
#print axioms WilfInvolution.removable_iff_addable
#print axioms WilfInvolution.legal_swap
#print axioms WilfInvolution.vert_step
#print axioms WilfInvolution.edge10
#print axioms WilfInvolution.edge21
#print axioms WilfInvolution.edge11
#print axioms WilfInvolution.edge20
#print axioms WilfInvolution.phi_step
#print axioms WilfInvolution.phi_hedge
#print axioms WilfInvolution.wall_lemma
#print axioms WilfInvolution.recolour_step
#print axioms WilfInvolution.recolour_hist
#print axioms WilfInvolution.hedge_recolour
#print axioms WilfInvolution.redLoops_even
#print axioms WilfInvolution.redLoops_recolour
#print axioms WilfInvolution.recolourHist_twice
#print axioms WilfInvolution.toggle_props
#print axioms WilfInvolution.invol_spec
#print axioms WilfInvolution.redEvents_parity
#print axioms WilfInvolution.cnt_swap
#print axioms WilfInvolution.cnt_sorted
#print axioms WilfInvolution.card_words_count
#print axioms WilfInvolution.closed_walks_sorted
#print axioms WilfInvolution.Darts.cover_split
#print axioms WilfInvolution.Darts.cover_join
#print axioms WilfInvolution.ιH_spec
#print axioms WilfInvolution.even_cls
#print axioms WilfInvolution.oddMarks_of_potential
#print axioms WilfInvolution.U_step
#print axioms WilfInvolution.H0_step
#print axioms WilfInvolution.Fu_fixed
#print axioms WilfInvolution.U_Fu
#print axioms WilfInvolution.Fu_Uh
#print axioms WilfInvolution.card_FixSet
#print axioms WilfInvolution.count_walks
#print axioms WilfInvolution.card_FixSet_eq
#print axioms WilfInvolution.signed_sum
#print axioms WilfInvolution.signed_sum_eq
#print axioms WilfInvolution.RS.ins_WF
#print axioms WilfInvolution.RS.unins_ins
#print axioms WilfInvolution.RS.ins_unins
#print axioms WilfInvolution.RS.schensted
#print axioms WilfInvolution.RS.P_erase_max
#print axioms WilfInvolution.RS.del_row
#print axioms WilfInvolution.RS.addAt_spec
#print axioms WilfInvolution.Enc.T_step
#print axioms WilfInvolution.Enc.DS_iff
#print axioms WilfInvolution.Enc.noDS_iff
#print axioms WilfInvolution.Enc.red_inj
#print axioms WilfInvolution.Enc.card_inv_eq
#print axioms WilfInvolution.HS_split
#print axioms WilfInvolution.wilf_even
#print axioms WilfInvolution.Perms.sum_corners
#print axioms WilfInvolution.Perms.cnt_append_sum
#print axioms WilfInvolution.Perms.card_fib
#print axioms WilfInvolution.Perms.cntT_eq
#print axioms WilfInvolution.Perms.card_perms_eq_cnt
#print axioms WilfInvolution.wilf_even_perms

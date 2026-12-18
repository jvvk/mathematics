import LeanProofs.InvolutionGrothendieck.IGTransition
import LeanProofs.InvolutionGrothendieck.IGTailEq
open IGF
namespace IG

def FixTail (B N : ℕ) (x : Inv) : Prop := ∀ a, B < a → a ≤ N → ev x a = a

def Agrees (B : ℕ) (x y : Inv) : Prop := ∀ a, 1 ≤ a → a ≤ B → ev x a = ev y a

def Pad (B N : ℕ) (x : Inv) : Inv :=
  (List.range N).map fun r => if r+1 ≤ B then ev x (r+1) else r+1

theorem ev_pad {B N i : ℕ} {x : Inv} (hi : 1 ≤ i) (hn : i ≤ N) :
    ev (Pad B N x) i = if i ≤ B then ev x i else i := by
  have hl : i-1 < (Pad B N x).length := by simp [Pad]; omega
  rw [ev_getElem hl]
  simp [Pad,Nat.sub_add_cancel hi]; split_ifs <;> omega

def GenMatch (B N : ℕ) (G H : List Inv) : Prop :=
  (∀ g ∈ G, ∃ h ∈ H, Agrees B g h) ∧
  (∀ h ∈ H, ∃ g ∈ G, Agrees B g h) ∧
  (∀ h ∈ H, h ∈ allInvs N ∧ FixTail B N h)

def Gens (pos : Bool) (N : ℕ) (v : Inv) (j k : ℕ) :=
  if pos then phiPlus N v k else phiMinus N v j

end IG

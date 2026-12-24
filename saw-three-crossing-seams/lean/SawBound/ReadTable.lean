import SawBound.Packed

namespace SawBound.Pack
open Lean Elab Term

-- Pure literal syntax. The kernel sees one Nat numeral per table.
private partial def joinDigits (xs : Array Nat) (start len : Nat) : Nat :=
  if len ≤ 1 then xs[start]!
  else
    let k := len / 2
    joinDigits xs start k + (joinDigits xs (start+k) (len-k) <<< (144*k))

elab "table48% " s:str : term => do
  let some xs := (s.getString.splitToList (·.isWhitespace) |>.filter (· != "")).mapM String.toNat?
    | throwError "expected decimal digits"
  unless xs.length == 2304 && xs.all (· < 2^64) do throwError "invalid 48 by 48 table"
  return mkRawNatLit (joinDigits xs.toArray 0 2304)
end SawBound.Pack

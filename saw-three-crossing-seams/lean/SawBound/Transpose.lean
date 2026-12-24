import SawBound.Tables
import SawBound.Convolution
open Finset
namespace SawBound.Pack
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem reversedF : ∀ i ∈ Ico 1 18,
    Reversed (revF i).lo (freeF i).lo ∧ Reversed (revF i).hi (freeF i).hi := by
  unfold Reversed
  decide +kernel
end SawBound.Pack

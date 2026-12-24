import SawBound.RawImages
import SawBound.CleanImages
import SawBound.Convolution
open Finset
namespace SawBound.Pack

def ok (b : Box) := fits cap64 b.lo && fits cap64 b.hi
def scal (b : Box) := b.lo < cap64 ∧ b.hi < cap64
def constant (k : ℕ) : Box := ⟨k,k⟩
def widthI (i : ℕ) : Box := ⟨Ilo i,Ihi i⟩
def coeff (j k : ℕ) : Box :=
  ⟨inner (vec j).lo (revF k).lo / S, (inner (vec j).hi (revF k).hi + (S-1)) / S⟩
def lin (s : Finset ℕ) (c b : ℕ → Box) : Box :=
  ⟨∑ i ∈ s, (c i).lo * (b i).lo, ∑ i ∈ s, (c i).hi * (b i).hi⟩

-- t contains a 1 only where the lower endpoint vanishes.
def cutTest (a r z : Box) (t : ℕ) : Bool :=
  fits 2 t && ((z.lo &&& ((cap64-1)*t)) == 0) &&
  leTest (S*z.lo+r.hi) (S*a.lo+2^135*t) &&
  leTest (S*a.hi) (S*z.hi+r.lo)

def fRest (i : ℕ) := lin (Ico 1 i) widthI (fun k => halfC (i-k))
def tRest (j d : ℕ) := lin (Ico 1 d) (coeff j) (fun k => halfC (d-k))
def kRest (d : ℕ) := lin (Ico 1 d) (fun _ => constant S) (fun k => imageT k (d-k))
def vRest (d : ℕ) := lin (Ico 7 d) (fun _ => constant S) (fun k => imageT (k+4) (d-k))

def payLo (j d : ℕ) := ∑ n ∈ range d, inner (vec j).lo (revF (n+18-d)).lo
def payHi (j d : ℕ) := ∑ n ∈ range d, inner (vec j).hi (revF (n+18-d)).hi

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem widths_ok : ∀ i ∈ Ico 1 18,
    2*Blo i ≤ (rawB i).lo ∧ (rawB i).hi ≤ 2*Bhi i ∧
    ok (rawC i) ∧ ok (halfC i) ∧ ok (freeF i) ∧ ok (revF i) ∧
    leTest (2*(halfC i).lo) (rawC i).lo ∧ leTest (rawC i).hi (2*(halfC i).hi) ∧
    (widthI i).lo < cap64 ∧ (widthI i).hi < cap64 ∧
    cutTest (halfC i) (fRest i) (freeF i) (zerosF i) := by decide +kernel

theorem vec_ok : ∀ j ∈ range 22, ok (vec j) := by decide +kernel

theorem transport_ok : ∀ j ∈ range 22, ∀ d ∈ Ico 1 (stop j+1),
    ok (imageA j d) ∧ ok (imageT j d) ∧
    (∀ k ∈ Ico 1 d, (coeff j k).lo < cap64 ∧ (coeff j k).hi < cap64) ∧
    cutTest (imageA j d) (tRest j d) (imageT j d) 0 := by decide +kernel

theorem starts_ok : ∀ d ∈ Ico 7 18, cutTest (freeF d) (vRest d) (vec (d+4)) 0 ∧
    startLo d * S ≤ payLo (d+4) d ∧ payHi (d+4) d ≤ startHi d * S := by decide +kernel

theorem distances_ok : ∀ d ∈ Ico 1 11, cutTest (imageT 0 d) (kRest d) (vec d) 0 ∧
    gainLo d * S ≤ payLo d d ∧ payHi d d ≤ gainHi d * S := by decide +kernel

theorem sums_ok :
    vSum = (∑ i ∈ Ico 7 18, (vec (i+4)).lo) ∧
    ySum = (∑ i ∈ Ico 1 11, (vec i).lo) ∧
    fits cap64 vSum ∧ fits cap64 ySum ∧ leTest ones U ∧ leTest ones vSum ∧
    leTest (factor*U+39981395150000*ones) (S*vSum+factor*ySum) := by decide +kernel

theorem tight :
    let g : Gap := (42,18)
    S*v g + factor*y g = factor*u g + 39981395150000 ∧
    S*v g + (factor+1)*y g ≤ (factor+1)*u g := by decide +kernel
end SawBound.Pack

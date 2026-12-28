import LeanProofs.ThinRings.Cover
import LeanProofs.ThinRings.Annuli
import LeanProofs.ThinRings.Report

/-!
# Thin rings (MathOverflow 398390)

Covering the plane by translates of a thin annulus of radii `1 - ε` and `1`. The asker's best
construction has limiting density `π √(51√17 - 107) / 16 ≈ 1.99542` and asks whether it is optimal.
It is not:

* `ThinRings.covers`: the paired-gap segment system (horizontal unit half-length segments in staggered
  columns at spacing `X = 2 + √(1 - b²) + √(2b - b²)`, plus one short vertical segment of half-length
  `b` serving two gaps) has every point of the plane at distance exactly 1 from it, for `0 ≤ b ≤ 1/2`.
* `ThinRings.annuli_cover`, `ThinRings.centres_periodic`, `ThinRings.density_bound`: sampled at
  spacing `ε` and scaled by `1 - ε/2`, it gives a periodic covering by thin annuli of density at most
  `2π(1 + b)/X + 4πε/(Xλ)`.
* `ThinRings.headline`: at `b = 1/22` the leading term is `46π/(44 + √483 + √43) ≈ 1.99233`, below
  the conjectured value.
-/

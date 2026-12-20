#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -z "${MATHLIB_CACHE_PATH:-}" ]; then
    lake exe cache get
    MATHLIB_CACHE_PATH="$(lake env printenv LEAN_PATH)"
fi
build="$(mktemp -d)"
export LEAN_PATH="$build:$MATHLIB_CACHE_PATH"
lean --version
for mod in Model Target Symmetry Conclusions Landscape Walls Pins Exit FiniteLoops \
           Decay Alternatives Modes Mixture Sums System Bootstrap Exponent \
           Parity Orientation Boundary Frame Slices Excursion Strata Trapped PeakCut \
           Spanning Diameter Nested Subloops Lengths Edges Counting Tail Reduction Anchor Transport Average HeightLaw Population \
           Conductance Passage WalkLaw Trial Summit Unbounded Climb Return ExcursionMass Families LoopMass Tangent Windows CompactPaths FiniteWindow \
           Quadrature Truncation UniformMesh ParitySum GreenProfile KernelBounds PhaseWeights Deletion PhaseError Scalar GreenValues RawCounts GreenRecurrence \
           ErasureLaw EraseWalk Splice LocalBox Marked Descent DescentMass Reversed Bridges VisitFormula Tonelli VisitTimes Incidence Traversal \
           Expected MeanBox TotalMean OuterLength WeightedErase Shifting Starts Credits AnchorBudget Split \
           Grid CellPhase InverseGrid MarkedMass ExpectedRemoval Owner Allocation BiasedRecurrence \
           HeightMass FaceShift HeightShift Charges VertexLaw \
           FastClimb FirstPeak FirstLaw SlowLeg SlowBound Separated Selection ShortMacroscopic \
           ShortTrace MacroscopicTrace TraceExtension TraceWindow WindowTransfer SmallBall Smoothing Pairs \
           Concentration Oscillation Shake BlockCosts LoadCost Swing RandomCenter BandPrice \
           Tiles TileMatch Resolution Rings Carry RingCharge Multiscale Repeated \
           ParityLoss Rounded Landings Nets CountGrid FineScale Nonvanishing ExitBox Strips ConfinedLoop ThinLoop TailStep DiameterUpper ShellWalk ShellCost OverflowBound TallLoop HeightBand SquareLower DiameterLaw PassageAtom PassageOrder BarrierSquare PassageRatio AtomCompare AtomSums CrestAtom MissBlocks PassageBounds CutEdges FixedSide ResampleLeg FreeLeg LegJoin CutData CutExtension CutCompare BoxMark LastPeak AdmissibleCut TicketUnique TicketSum MarkedCells Spread Bins BinSum ReverseSum Bulk LocalScale LowerScale OriginMass OriginDecay OccupiedLaw WindowSize LateUp LateDown LateAxis PairTail OneHeight FourthPower QuarticSum CornerUpper HighChoice CornerLower TrafficBox UnitWeight MassBalance IntensityLaw Full Explicit
do
    echo "Checking $mod"
    lean -o "$build/$mod.olean" "$mod.lean" > "$build/$mod.log" 2>&1 || { cat "$build/$mod.log"; exit 1; }
    cat "$build/$mod.log"
    if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$build/$mod.log"; then exit 1; fi
done
echo "Finished checking the listed modules."

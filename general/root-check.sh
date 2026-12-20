#!/usr/bin/env bash
# The default checks the transitive local edits and audits all public roots.
# Use --full to recompile and replay the entire local dependency closure.
set -euo pipefail
lib="$(cd "${1:?Pass the path to the CSLib Frontier checkout}" && pwd)"
cd "$(dirname "$0")/.."
rev=6fa12e2982992a98e498fef689b7612a2416ff01
[[ "$(git -C "$lib" rev-parse HEAD)" == "$rev" ]] || { echo "Expected CSLib Frontier $rev" >&2; exit 1; }
echo "CSLib Frontier $rev"
(cd "$lib" && lake build CslibFrontier.Computability.PCP.Approximation.LabelCover \
  CslibFrontier.Foundations.Data.MvPolynomial.Substitution \
  CslibFrontier.Foundations.Data.Code.LowDegreeExtension \
  CslibFrontier.Foundations.Data.MvPolynomial.Shift \
  Mathlib.LinearAlgebra.Lagrange Mathlib.Algebra.BigOperators.Fin \
  Mathlib.Algebra.MvPolynomial.CommRing Mathlib.Algebra.MvPolynomial.SchwartzZippel \
  Mathlib.Algebra.MvPolynomial.NoZeroDivisors Mathlib.Combinatorics.Nullstellensatz \
  CslibFrontier.Computability.PCP.Approximation.LabelCover.Repetition \
  CslibFrontier.Computability.Complexity.Problems.ThreeSAT \
  CslibFrontier.Computability.Complexity.Classes.Promise.Reduction \
  CslibFrontier.Computability.Complexity.Classes.P.Finite \
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary \
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum \
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi \
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat \
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership \
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration \
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.{Lex,List.Sort,EraseDupsBy} \
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.{Div,Log,Unpair} \
  CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits \
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.{FoldBounds,Nat.Prime} \
  CslibFrontier.Foundations.Combinatorics.Expander.{Mixing,Reindex,Power,Loops} \
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family \
  Mathlib.Data.List.Nodup \
  Mathlib.Algebra.Field.ZMod Mathlib.Algebra.Polynomial.Roots \
  Mathlib.Logic.Equiv.Fin.Basic Mathlib.Data.List.OfFn Mathlib.Data.Set.Finite.List \
  CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup \
  Mathlib.Data.Finset.Sort Mathlib.Data.List.Lex Mathlib.Data.Nat.Find \
  Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Analysis.Real.Sqrt Mathlib.Analysis.SpecificLimits.Normed)
dest="$PWD/.lake/general"
mkdir -p "$dest"
export LEAN_PATH="$dest:$(cd "$lib" && lake env printenv LEAN_PATH)"
lean +v4.37.0 --version
core=(Graph Certificate Sound Yes Sparse Decode Runtime Game Size)
growing=(Packing Fold Descent LocalTests Bounds Envelope Cascade Tree Lists Queries
         Construction Parameters Arithmetic Output Growing TransferRoot Numbering
         RealGap MainRoot Realization TreeRun OrderedRun RunTables RunGraph
         SourceScale Dynamic Resolve FrontEnd RunRoot PadGame RepeatedSource
         ProjectionRun Assemble PowerRun Canon SlotsRun LegalRun QueryRun
         ProductGame ProductSource TreeMachine TreeBatch DirectRun CascadeTime
         Layers StageBound LiftRun ShiftRun Advance
         Pairing Collision Reindex SeedRound SeedPurify SeedBound Signal Tensor SmallValue
         Uniform ApproxRoot SourcePadding SingleCopy
         ViewTest ViewGap ViewRepair ViewTime ViewReject LocalVerifier ViewSource
         Coordinate CoordinateSum Aggregate FiberBound AlphabetBound ModRun
         Fingerprint EmbedCode AlphabetRun Alphabet
         Decoder DecoderCharge DecoderRoute DecoderYes DecoderTape
         DecoderRun RowSound DecoderBound ComposeVerifier MixLabels
         Wire WireRoute WireBound WireTime WireNumber PowerWire WireLookup
         WalkLength PowerSpec ArithmeticWire PowerTime Wiring Regularize
         ShortSlice PackSpec PackTime Inner FixedDepth StageFit LastStage
         OuterTest ListRate ListFinish FieldBits FieldTime
         PadMachine PadLower FieldWidth OnePassPlan PadFit
         FieldOuter PickPlan Prepare DecoderFilter BlockGuard Ingredients OnePass
         Projection ProjectYes ProjectData ProjectionSplit Shared SplitExample
         EdgeAverage SampleRows HeavyLabels Separated NandTime NandPad LocalCircuit CircuitDecoder
         Flip FlipBound Star StarBound
         StarGame StarInner StarPack StarInstall StarProof StarSound
         StarMachine StarPrimitives StarData StarSource
         SampleDouble CoinBound StarShape ShapeMachine SampledData
         Visible VisibleBound WitnessData NandBlock NandChecks NandOutput NandMachine
         RepeatCheck FirstCircuit CircuitAverage CircuitSource
         NandShift FirstPairs ViewPrefix FirstSpec FirstMachine FirstCost FirstBudget ViewProgram
         LineMask AnchorMass LineAgreement LineGrid LineSound LineCode LineRate
         LinePatch LineRestriction ClauseField ClauseResidual LineSAT LineVerifier
         GridIdeal
         TagBundle GridExtend NodeCurve GridTable GridProof GridSize GridNodes
         GridPower
         LineFiber LineGeometry GridRate
         ScalarIndex ScalarBits BitTable ScalarView LineJohnson
         LinePencil
         ResidueFold ResidueFit ScalarCheck LineIncidence LineAnchors GridEval
         TableInput TableEquation ScalarAccept
         PointNumber QueryNodes QueryCurve QueryPoint ScalarQuery
         LineCorrect LineRecovery LineRepair ScalarRepair
         NandSelect NandLookup NandBank NandBankTime AnswerBank AnswerSpec AnswerCost ScalarProgram
         LinePredict LineConsensus LineSurface LineTensor LineTruncate LineNoise LineLowError
         LinePlane LinePlaneLoss LinePlanar LineSampler LineLocal PlaneBudget ScalarRows
         PlaneParam PlaneResolve PlaneList PlaneTail PlaneShift PlaneMatch PlaneOracle PlaneFinish
         PlaneSize ScalarBi NandDot NandColumn NandColumnTime NandLayer NandLayerTime
         NandScan NandScanTime NandSum NandSumTime PlaneLift PlaneBranch PlaneFan PlaneCoverage PlaneSurvive PlaneCertificate PlaneBox PlaneIndex
         PlaneJets PlaneDrop PlaneExponent PlaneTarget PlaneSubst PlaneDeriv PlanePolynomial PlaneLeading PlaneSound
         NandSentinel NandSentinelTime ScalarScan
         ScanPhase ScanAll ScanResidual ScanDegree ScanLayout ScanSpec ScanInstance
         ScanTime ScanConfigTime ScanProgram DecodeList DecodeMass DecodeAssignment DecodeNodes
         DecodeSound DecodeComplete DecodeRate DecodeCNF DecodeCNFTime DecodeSize DecodeBudget
         DecodePad DecodeGuard DecodeSchedule DecodePorts DecodeProject
         BlockInput BlockLabels BlockCheck BlockNodes BlockQuery BlockMass BlockTransfer BlockHonest
         BlockUniform BlockQueryTime BlockCheckTime BlockInstance BlockMachine
         BlockYes BlockNo BlockInstall GrowingHard VertexObjective MinMax
         MinMaxPromise)
changed=()
inputs=()
for mod in "${core[@]}" "${growing[@]}"; do inputs+=("general/$mod.lean"); done
local_hashes() {
  shasum -a 256 "${inputs[@]}" general/CheckRoot.lean general/ReplayRoot.lean general/root-check.sh
}
initial_hashes=$(local_hashes)
seen=" "
for mod in "${core[@]}" "${growing[@]}"; do
  [[ "$seen" != *" $mod "* ]] || { echo "Duplicate module $mod" >&2; exit 1; }
  src="general/$mod.lean"
  obj="$dest/$mod.olean"
  stale=no
  if [[ ! -s "$obj" || "$src" -nt "$obj" || "${2:-}" == --full ]]; then stale=yes; fi
  while read -r dep; do
    if [[ -f "general/$dep.lean" ]]; then
      [[ "$seen" == *" $dep "* ]] || { echo "Missing or out-of-order import $dep in $mod" >&2; exit 1; }
      if [[ "$dest/$dep.olean" -nt "$obj" ]]; then stale=yes; fi
    fi
  done < <(awk '$1 == "import" {print $2}' "$src")
  if [[ "$stale" == yes ]]; then
    echo "Checking $mod"
    lean +v4.37.0 -DwarningAsError=true -o "$obj" "$src"
  fi
  # Include manually compiled objects and retry any interrupted replay.
  if [[ ! -f "$dest/$mod.replayed" || "$obj" -nt "$dest/$mod.replayed" ||
        "${2:-}" == --replay || "$stale" == yes ]]; then changed+=("$mod"); fi
  seen+="$mod "
done
lean +v4.37.0 -DwarningAsError=true general/CheckRoot.lean
echo "Executed $(grep -c '^#guard ' general/CheckRoot.lean) guard examples."
for ((i=0; i<${#changed[@]}; i+=5)); do
  batch=("${changed[@]:i:5}")
  echo "Checking batch ${batch[*]}"
  CC_REPLAY_MODULES="${batch[*]}" lean +v4.37.0 -DwarningAsError=true general/ReplayRoot.lean
done
# A failed later batch must not hide earlier modules from the next replay log.
final_hashes=$(local_hashes)
if [[ "$initial_hashes" != "$final_hashes" ]]; then
  echo 'Local inputs changed during verification. Rerun the check.' >&2
  exit 1
fi
# Bash 3.2 with nounset rejects expansion of an empty array.
for ((i=0; i<${#changed[@]}; i++)); do
  mod="${changed[i]}"
  touch -r "$dest/$mod.olean" "$dest/$mod.replayed"
done
echo "Verified ${#inputs[@]} local modules. Replayed ${#changed[@]} in this run."
echo 'SHA-256 of local inputs'
printf '%s\n' "$final_hashes"
echo 'Growing gap checks passed.'

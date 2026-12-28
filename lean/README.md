# Formal statements and proofs

Each file is a standalone Lean 4 program. The 33 files contain 70 checked statement bindings. Some files reuse definitions and proofs. They should be compiled individually. A binding counts a statement, including auxiliary results and alternative formulations, rather than a distinct discovery.

## Reproduce the checks

Use [Lean with elan](https://lean-lang.org/install/). In this folder run the following commands. The first two obtain Mathlib and its dependencies at the pinned revision.

```sh
lake update
lake exe cache get
lake env lean Normal.lean
```

To check the entire collection sequentially, run `sh check.sh` in this directory after setup. For a single file use `sh check.sh Contact.lean`. The large numerical certificates can take many minutes each. The toolchain is Lean 4.28.0, with Mathlib at [bb467361](https://github.com/leanprover-community/mathlib4/tree/bb4673611f3fc40318e250422015a5cf122c9ca4).

## Read the statements first

The definitions in `AgohLock` near the start of a file specify its exact targets. The final theorems bind the proofs to them and print their axioms. Look for the prefix `locked_` followed by the names below. Definitions such as `NoFullTarget` state propositions. A declaration of such a proposition does not prove it. The universal extension implication and the Agoh–Giuga conjecture remain open.

The release checks report only standard Lean axioms from `propext`, `Classical.choice` and `Quot.sound`. For six large certificates we matched the exact public Lean source bytes to the previously compiled inputs and verified the original source, statement and log digests. All other listed files were compiled during release preparation. Raw local run logs are excluded.

| File and subject | Checked bindings | Release check |
|---|---|---|
| [Normal.lean](Normal.lean) · Short products and the exceptional reciprocal sum | `NormalCount`, `NormalTail`, `NormalMass` | Compiled |
| [Contact.lean](Contact.lean) · Cyclotomic divisibility, the two classical congruences and the open implication | `ContactRows`, `ContactOne`, `ContactTwoSum`, `ContactTwoAgoh`, `ContactThree`, `ExtensionCriteria` | Compiled |
| [Rounded.lean](Rounded.lean) · The quadratic representation criterion, coordinates and positivity | `RoundedRows`, `RoundedAxes`, `RoundedGiuga`, `RoundedAgoh`, `RoundedPositive` | Compiled |
| [Count8146.lean](Count8146.lean) · At least 8,146 prime factors in a composite solution | `Final8146`, `Agoh8146` | Verified source hash |
| [Largest.lean](Largest.lean) · At least 8,154 factors if none exceeds 10^4800 | `Final8154`, `Agoh8154` | Verified source hash |
| [Second.lean](Second.lean) · At least 8,154 factors if at most one exceeds 10^2200 | `FinalSecond`, `AgohSecond` | Verified source hash |
| [Third.lean](Third.lean) · At least 8,154 factors if at most two exceed 10^750 | `FinalThird`, `AgohThird` | Verified source hash |
| [Fourth.lean](Fourth.lean) · At least 8,154 factors if at most three exceed 10^220 | `FinalFourth`, `AgohFourth` | Verified source hash |
| [Height.lean](Height.lean) · A size restriction when there are fewer than 8,154 factors | `FinalHeight`, `AgohHeight` | Verified source hash |
| [Pairs.lean](Pairs.lean) · Pair bounds from two cofactor conditions | `EndpointBound`, `GiugaPair`, `AgohPair` | Compiled |
| [Transitive.lean](Transitive.lean) · Rigidity under equality of column multisets | `TransitiveRigidity`, `TransitiveRank` | Compiled |
| [Orbit.lean](Orbit.lean) · Orthogonality, dimension and the small-orbit criterion | `OrbitOrthogonal`, `OrbitDimension`, `SmallOrbitIffPrime` | Compiled |
| [Moments.lean](Moments.lean) · Integer consequences under the MomentData assumptions | `MomentBalance`, `MomentRigid` | Compiled |
| [Shell.lean](Shell.lean) · Representation of one and two in the specified integral form | `ShellUnit`, `ShellAxes`, `ShellTwo` | Compiled |
| [Trace.lean](Trace.lean) · Matrix trace obstruction under explicit row and column assumptions | `TraceGap`, `TraceNoPeriod`, `LinearTracePeriod` | Compiled |
| [Gluing.lean](Gluing.lean) · Kernel and defect of the gluing map | `GluingKernel`, `GluingDefect` | Compiled |
| [Completions.lean](Completions.lean) · Separation of candidate two-prime products | `ProductGap`, `TwoPossibleProducts` | Compiled |
| [Charge.lean](Charge.lean) · Exact valuation and avoidance statements for deletion charges | `CarryAvoid`, `CarryOutside`, `CarryCharge` | Compiled |
| [Outside.lean](Outside.lean) · Lower bounds for primes outside the selected support | `OutsidePower`, `Outside8146` | Compiled |
| [ChargeTransfer.lean](ChargeTransfer.lean) · Transferring divisibility in the square-class test | `ChargeTransfer` | Compiled |
| [LocalSquares.lean](LocalSquares.lean) · A local quadratic-residue test under specified Pell conditions | `LocalSquares` | Compiled |
| [PeriodCut.lean](PeriodCut.lean) · Estimates for a common multiple of the specified periods | `PeriodCut`, `PeriodRate` | Compiled |
| [Compression.lean](Compression.lean) · Compression of simultaneous integer images | `Compression` | Compiled |
| [Separation.lean](Separation.lean) · An auxiliary separation inequality | `SeparationBound` | Compiled |
| [Grid.lean](Grid.lean) · Divisor grid and weighted version | `Grid`, `GridWeighted` | Compiled |
| [SupportCauchy.lean](SupportCauchy.lean) · Cauchy estimates on the full support | `SupportCauchyFactorial`, `SupportCauchyPower`, `SupportCauchyCompressed` | Compiled |
| [JointCauchy.lean](JointCauchy.lean) · Cauchy comparison for the joint data | `JointCauchy` | Compiled |
| [Cauchy.lean](Cauchy.lean) · Cauchy products and nonsingularity | `CauchyProduct`, `CauchyNonsingular` | Compiled |
| [WeightedSigns.lean](WeightedSigns.lean) · Weighted sign bound | `WeightedSigns` | Compiled |
| [SignBound.lean](SignBound.lean) · Sign bound | `SignBound` | Compiled |
| [Winding.lean](Winding.lean) · Odd winding obstruction | `OddWindingGap` | Compiled |
| [Dual.lean](Dual.lean) · Binary dual detection | `DualDetection` | Compiled |
| [GapSum.lean](GapSum.lean) · Correlation sum identity | `GapSum` | Compiled |

## Limits

The primary formal results accompany the normal-set, contact, factor-bound, and rigidity papers. Several other files are auxiliary lemmas from investigations of the same equations. Standard identities and classical reductions within the proofs are included for reproducibility. The declarations can have substantial hypotheses. In particular `Moments.lean` checks the integer implications, and `Orbit.lean` does not construct the required orbit on every composite input.

No claim of Lean verification is made for the other PDF results unless a matching formal statement is identified here. All files were developed with extensive AI assistance.

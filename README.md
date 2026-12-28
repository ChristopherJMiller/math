# Muad’Dib · Mathematics

**Number theory · 28 December 2026 · Research preprints and Lean 4**

The papers investigate short products of primes, congruences, and the geometry of arithmetic data. Many results grew out of the Agoh–Giuga problem. **The conjecture remains open.** A theorem about a hypothetical counterexample is a necessary condition, not evidence that a counterexample exists.

Start with **[Short product collisions in normal sets of primes](preprints/Normal.pdf)**. If no prime in a finite set of at least three odd primes divides another member minus one, consider the products of at most two other primes, allowing the empty product. For which primes $p$ does agreement modulo $p-1$ always imply agreement modulo $p$? The reciprocal sum of all such exceptional primes is strictly less than $1/2$.

[Read the proof](preprints/Normal.md) · [Check it in Lean](lean/Normal.lean) · [Formal index](lean/README.md) · [Numerical checks](checks/README.md)

## Preprints

The PDF links open the papers. Text links provide GitHub-readable versions. The formal index gives the exact hypotheses and scope of each checked declaration.

### Arithmetic and local conditions

| Paper | Main result | Supplement |
|---|---|---|
| [Short product collisions](preprints/Normal.pdf) | A uniform bound for the exceptional reciprocal sum | [Text](preprints/Normal.md) · [Lean](lean/Normal.lean) |
| [Cyclotomic contact and a quadratic form](preprints/Contact.pdf) | Successive cyclotomic orders detect the shifts, the classical congruences and primality. The implication from order two to three is open. | [Text](preprints/Contact.md) · [Contact](lean/Contact.lean) · [Form](lean/Rounded.lean) |
| [Logarithmic derivatives at a product of primes](preprints/Derivative.pdf) | Denominators that survive cancellation in a weighted sum | [Text](preprints/Derivative.md) |
| [Sharp trace inequalities for cyclotomic periods](preprints/Periods.pdf) | The minimum mean square for simultaneous local coefficients in one field | [Text](preprints/Periods.md) |
| [A nonintegral weighted residue](preprints/Residues.pdf) | A specified residue obstruction and a comparison with a Laurent interpolation | [Text](preprints/Residues.md) |

### Geometry, symmetry and rational orbits

| Paper | Main result | Supplement |
|---|---|---|
| [Rigidity of unit vectors](preprints/Rigidity.pdf) | Transitive rigidity, recovery of a missing slice, and two column tests | [Text](preprints/Rigidity.md) · [Transitive](lean/Transitive.lean) · [Integer comparison](lean/Moments.lean) |
| [Mixed-radix shuffles](preprints/Shuffles.pdf) | An integral projection, overlap of digit spaces and disagreement beyond fixed sites | [Text](preprints/Shuffles.md) |
| [Rational translations on products of prime digit sets](preprints/Translations.pdf) | Sharp error at intermediate ranks and classification of exact chains without the period | [Text](preprints/Translations.md) |
| [Positive trace twists and a single reflection](preprints/Unitary.pdf) | The effect of a reflection on a norm criterion for unitary actions | [Text](preprints/Unitary.md) |
| [Denominators of cyclic Gram matrices](preprints/Windows.pdf) | Long orthonormal windows, prescribed denominators and a subgroup criterion | [Text](preprints/Windows.md) |

### Prime factors, counting and fixed patterns

| Paper | Scope |
|---|---|
| [Prime factor bounds](preprints/Count8146.pdf) | At least 8,146 prime divisors, the Carmichael exponent, large prime thresholds and pairs. [Lean count](lean/Count8146.lean) · [Pair theorem](lean/Pairs.lean) · [Programs](checks/README.md) |
| [Counting integers with near-integral sums of prime reciprocals](preprints/Counting.pdf) | Counting estimates and the effect of the shifts |
| [Four-prime transition](preprints/FourPrime.pdf) | A companion argument for the counting problem |
| [Two divisibilities and a trace at zero and one](preprints/Pair-trace.pdf) | An elementary two-prime parameter estimate |
| [A common-divisor bound](preprints/Common-divisor.pdf) | A refinement of the two-prime method |
| [Prime divisors at fixed gaps](preprints/Fixed-patterns.pdf) | Fixed triples, arithmetic progressions and other fixed offsets |
| [Carmichael numbers satisfying almost all Giuga congruences](preprints/FewFailures.pdf) | Conditional construction under the two analytic inputs (S) and (G) stated there |

### Computational reports

[Size and prime divisors](preprints/Size.pdf) and [Five large primes](preprints/Fifth.pdf) record additional numerical arguments. Their complete interpolation and coverage witness archives are outside this release. Readers should treat these two as computational reports pending independent replication. In particular the [Lean height theorem](lean/Height.lean) has a prime-count hypothesis and does not certify all the numerical bounds in these reports.

## Verification and authorship

Muad’Dib is a pen name. AI systems contributed substantially to finding results, drafting arguments, generating code and checking proofs. Internal checks involved AI-assisted reviews. These preprints have not undergone independent human peer review. No claim of publication priority is made. The classical equivalences, standard mathematical tools and previously known results credited in the papers are background.

The [Lean directory](lean/) contains 33 standalone sources with 70 statement bindings, including supporting lemmas. A statement binding is not a separate discovery. The Markdown and PDF arguments extend beyond the formalized statements. To check the exact theorem about short products, see `AgohLock.NormalMass` and its proof binding at the end of [Normal.lean](lean/Normal.lean).

See [SHA-256 checksums](SHA256SUMS) for the public files. Corrections are welcome through repository issues. Please include the paper title, section and a precise statement of the issue.

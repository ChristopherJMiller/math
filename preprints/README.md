# Manuscripts

The titles link to PDFs. Each LaTeX link opens the complete source for that PDF. The [formal index](../lean/STATEMENTS.md) gives the exact hypotheses and proofs of selected statements. The [numerical checks](../checks/README.md) cover selected factor bounds and finite calculations for the manuscripts.

## Congruences and prime products

| Manuscript | Result | Source and checks |
|---|---|---|
| [Smith forms and Frobenius lifts for cyclotomic jets](Jets.pdf) | For squarefree $N$, the limiting distribution of the positive Smith exponents determines the asymptotic thickness needed to lift Frobenius. Section 8 gives a tangent bundle interpretation, a perfect pairing and a cyclotomic zeta factorization on the free lattice. | [LaTeX](Jets.tex) · [Checks](../checks/jets.py) · [Lean, Proposition 7.2](../lean/STATEMENTS.md#rows) |
| [Frobenius lifting between unequal cyclotomic thickenings](UnequalJets.pdf) | At each odd prime the signed difference between the lift threshold and the logarithm of the additive exponent takes every integer value. Its positive extremes grow logarithmically and its negative extremes doubly logarithmically. | [LaTeX](UnequalJets.tex) · [Checks](../checks/unequal_jets.py) |
| [Unique pair products of primes and Giuga numbers](Products.pdf) | The arithmetic derivative of a pair product recovers the sum of the factors. Uniqueness fails for triples. | [LaTeX](Products.tex) · [Examples](../checks/giuga.py) |
| [Reflection and cyclotomic contact for Giuga numbers](Carries.pdf) | A reflection test detects failed congruences under the largest shift. For Giuga numbers the first nonzero coefficient of each branch at a root of odd order generates an explicit field. | [LaTeX](Carries.tex) · [Reflection](../lean/STATEMENTS.md#reflection) · [Heights](../lean/STATEMENTS.md#pairheights) · [Examples](../checks/giuga.py) |
| [Independent square classes in shifted sums of prime cofactors](Parity.pdf) | For $k$ distinct prime divisors, exponential rank modulo two **assuming a uniform quintic height bound**. Section 2 also derives the height input conditionally from the moving binary forms estimate. An unconditional identity submatrix when $\log N=o(k^{3/2})$ gives a rank bound over every field. | [LaTeX](Parity.tex) · [Checks](../checks/parity.py) |
| [Multiplicative rank of subset sums from the Giuga congruences](Rank.pdf) | For an odd Giuga number with $k\ge128$ prime factors forming a normal set, the rank exceeds $(6/25)2^{\lfloor k/2\rfloor}$ even after removing the specified primes. | [LaTeX](Rank.tex) · [Prefix calculation](../checks/giuga.py) |
| [Square classes from one and two prime divisors of a Giuga number](SquareClasses.pdf) | For $t>0$ prime factors congruent to three modulo four, singletons and pairs with one fixed prime give at least $\lfloor t/2\rfloor-1$ independent square classes outside the support. | [LaTeX](SquareClasses.tex) |
| [Short product collisions](Normal.pdf) | In a normal set of at least three odd primes, the exceptional primes have reciprocal sum below $1/2$. | [LaTeX](Normal.tex) · [Lean](../lean/STATEMENTS.md#normal) |
| [Cyclotomic contact and a quadratic form](Contact.pdf) | Order two characterizes the Agoh–Giuga congruences. Order three characterizes primality. The implication from two to three remains open. | [LaTeX](Contact.tex) · [Contact](../lean/STATEMENTS.md#contact) · [Form](../lean/STATEMENTS.md#rounded) |
| [Logarithmic derivatives at a product of primes](Derivative.pdf) | Lower bounds for reduced denominators of weighted sums. | [LaTeX](Derivative.tex) |
| [Trace inequalities for cyclotomic periods](Periods.pdf) | Minimum mean square for simultaneous local coefficients in one field. | [LaTeX](Periods.tex) |
| [A nonintegral weighted residue](Residues.pdf) | Nonintegrality of a specified weighted sum and comparison with Laurent interpolation. | [LaTeX](Residues.tex) |

## $p$-adic differential equations

| Manuscript | Result | Source |
|---|---|---|
| [A curvature criterion for extremal denominators of logarithmic jets](Curvature.pdf) | For integral logarithmic connections with nilpotent residue of index at least two, a coefficient of a power of $p$-curvature detects the smallest possible convergence radius and the fastest growth of projector denominators. Two sharp bounds describe the improvement when the induced map is nilpotent. | [LaTeX](Curvature.tex) |

## Lattices and symmetries

| Manuscript | Result | Source and checks |
|---|---|---|
| [Rigidity of unit vectors](Rigidity.pdf) | Rank constraints under transitivity or specified column conditions. | [LaTeX](Rigidity.tex) · [Transitivity](../lean/STATEMENTS.md#transitive) · [Integer comparison](../lean/STATEMENTS.md#moments) |
| [Mixed-radix shuffles](Shuffles.pdf) | Integral projection and overlap of digit spaces. | [LaTeX](Shuffles.tex) |
| [Rational translations on products of prime digit sets](Translations.pdf) | Minimum squared error for specified symmetries and exact chains without the period constraint. | [LaTeX](Translations.tex) |
| [Positive trace twists and a single reflection](Unitary.pdf) | Effect of a reflection on the norm criterion for a unitary action. | [LaTeX](Unitary.tex) |
| [Denominators of cyclic Gram matrices](Windows.pdf) | Denominator constraints for orthonormal windows and a sufficient condition for full rank. | [LaTeX](Windows.tex) |

## Prime factors and counting

| Manuscript | Result | Source and checks |
|---|---|---|
| [Prime factor bounds](Count8146.pdf) | The 8,146-factor bound also appears in [Lin, Theorem 1](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/7609002dd0505fc751a9494bf814c2c54ba03d9c/paper/README.md). Further results concern the Carmichael exponent, four large primes and pair products. | [LaTeX](Count8146.tex) · [Count](../lean/STATEMENTS.md#count8146) · [Pairs](../lean/STATEMENTS.md#pairs) · [Programs](../checks/README.md) |
| [Near-integral sums of prime reciprocals](Counting.pdf) | Counting estimates with and without the shift conditions. | [LaTeX](Counting.tex) |
| [Four-prime transition](FourPrime.pdf) | An alternative method for the reciprocal-sum estimate. The full-congruence theorem and proof are shared with [Counting](Counting.pdf). | [LaTeX](FourPrime.tex) |
| [Two divisibilities and a trace at zero and one](Pair-trace.pdf) | The two-fiber argument for the pair estimate, refined in [A common-divisor bound](Common-divisor.pdf). | [LaTeX](Pair-trace.tex) |
| [A common-divisor bound](Common-divisor.pdf) | A refinement of the two-prime estimate. | [LaTeX](Common-divisor.tex) |
| [Prime divisors at fixed gaps](Fixed-patterns.pdf) | Restrictions on triples, arithmetic progressions and fixed offsets. | [LaTeX](Fixed-patterns.tex) |
| [Carmichael numbers satisfying almost all Giuga congruences](FewFailures.pdf) | **Conditional** construction sketch assuming both analytic inputs (S) and (G). | [LaTeX](FewFailures.tex) |

## Computational reports

The full interpolation and coverage witnesses are absent from the archive. The [Lean height bound](../lean/STATEMENTS.md#height) has a prime-count hypothesis. Independent replication of the full reports remains pending.

| Report | Source |
|---|---|
| [Size and prime divisors of an Agoh–Giuga counterexample](Size.pdf) | [LaTeX](Size.tex) |
| [Five large primes in the first remaining case of Agoh–Giuga](Fifth.pdf) | [LaTeX](Fifth.tex) |

## Building the preprints

Each source is a standalone AMS `amsart` document with Latin Modern fonts. The diagrams in [Fifth.tex](Fifth.tex) and [UnequalJets.tex](UnequalJets.tex) use TikZ. All references and figures are included in the corresponding source file.

With TeX Live and `latexmk` installed, run the following from this directory for one manuscript or for the full collection.

```sh
latexmk -pdf -halt-on-error Normal.tex
latexmk -pdf -halt-on-error *.tex
```

The Markdown and Typst manuscripts and the earlier SVG figure are retained for comparison. The LaTeX builds have no dependencies on those files.

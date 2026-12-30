# [Smith spectra of ramified jets and the cyclotomic Chinese remainder theorem](paper.pdf)

[M0041](../../CONTENTS.md#m0041) · Preprint · 30 December 2026

**Cyclotomic rings and Frobenius** · Compare Smith exponents with the thickness required to lift Frobenius for common and independent multiplicities.

## Abstract

For each fixed $N>1$, the paper gives the limiting distribution of the positive Smith exponents at each prime dividing $N$ for the integral Chinese remainder map on the cyclotomic factors of $X^N-1$, all raised to the same growing power $n$. The exponents are divided by $n$.

At odd primes the law is a mixture of uniform distributions. When $4\mid N$, two components at the prime two interact and contribute a piecewise linear quantile function.

The more general estimate for a single block assumes a fixed positive gap between weights. A counterexample shows why the gap matters. ChatGPT generated the arguments, manuscript and checks. Internal AI review only. No priority claim.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [ramified_jets.py](../../checks/ramified_jets.py)

## Related work

- [M0002 · Smith forms and Frobenius lifts for cyclotomic jets](../../preprints/smith-forms-and-frobenius-lifts-for-cyclotomic-jets-2026-12-28/README.md)
- [M0003 · Frobenius lifting between unequal cyclotomic thickenings](../../preprints/frobenius-lifting-between-unequal-cyclotomic-thickenings-2026-12-29/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

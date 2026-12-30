# [Frobenius shifts and dyadic rigidity in an Apéry-like recurrence](paper.pdf)

[M0040](../../CONTENTS.md#m0040) · Preprint · 30 December 2026

**Logarithmic connections** · Curvature controls convergence and the growth of denominators.

## Abstract

For the recurrence of Beukers and Zagier at odd primes with simple residue spectrum, deleting the first spectral symbol relates coefficients at $mp^{s+1}$ and $mp^s$ modulo $p^{s+1}$ after Frobenius. This precision is sharp in general.

The paper classifies the integral locus in $\mathbb Z_2^3$. Over the ordinary integers it classifies the case of odd $A,B$ and determines the accessory parameter at each of Zagier’s seven fixed sporadic pairs.

The continuous extension outside the spectrum depends on choices. The full global classification and the general rational parameter problem remain open here. ChatGPT generated the arguments, manuscript and checks. Internal AI review only. No priority claim.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [dyadic_checks.py](../../checks/dyadic_checks.py), [recurrence_roots.py](../../checks/recurrence_roots.py), [shift_checks.py](../../checks/shift_checks.py), [exp_checks.py](../../checks/exp_checks.py), [height_check.py](../../checks/height_check.py)

## Related work

- [M0001 · A curvature criterion for extremal denominators of logarithmic jets](../../preprints/a-curvature-criterion-for-extremal-denominators-of-logarithmic-jets-2026-12-29/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

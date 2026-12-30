# [Recovering spectral periods from Heun reductions](paper.pdf)

[M0046](../../CONTENTS.md#m0046) · Preprint · 30 December 2026

**Logarithmic connections** · Curvature controls convergence and the growth of denominators.

## Abstract

For the Beukers–Zagier recurrence at an odd prime of good reduction, assume the solution is integral and its reduction is algebraic. Let $H$ and $D$ be the degrees in the variable and the unknown of its irreducible equation.

The least preperiod and period of the word of coefficients at prime powers are $\lceil\log_p(H/D)\rceil$ and the multiplicative order of $p$ modulo $D$. The reduction need not have simple accessory roots.

The paper reduces a Galois uniformity conjecture in this family to a condition on residue fields. It does not prove that condition or deduce algebraic reduction from global boundedness. ChatGPT generated the arguments, manuscript and checks. Internal AI review only. No priority claim.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [heun_periods.py](../../checks/heun_periods.py)

## Related work

- [M0042 · Spectral words and bounded Frobenius matrices for a Heun equation](../../preprints/spectral-words-and-bounded-frobenius-matrices-for-a-heun-equation-2026-12-30/README.md)
- [M0040 · Frobenius shifts and dyadic rigidity in an Apéry-like recurrence](../../preprints/frobenius-shifts-and-dyadic-rigidity-in-an-apery-like-recurrence-2026-12-30/README.md)
- [M0045 · Minimal rational diagonals for symmetric powers and the four-puncture recurrence](../../preprints/minimal-rational-diagonals-for-symmetric-powers-and-the-four-puncture-recurrence-2026-12-30/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

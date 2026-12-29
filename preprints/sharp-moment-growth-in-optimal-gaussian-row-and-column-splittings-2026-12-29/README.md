# [Sharp moment growth in optimal Gaussian row and column splittings](paper.pdf)

[M0034](../../CONTENTS.md#m0034) · Preprint · December 29, 2026

**Harmonic analysis** · Separation between translates imposes a cost on Fourier approximation. Minimizing Gaussian widths can force large cancelling entries in a decomposition.

## Abstract

Write $F=B+C$ and minimize the Gaussian width of the rows of $B$ plus that of the columns of $C$. For symmetric $N$ by $N$ inputs bounded by one with uniform weights, the worst required entry bound at additive tolerance $0\le a\le1$ has order $\min\{\log N,\log\log N+\log(1/a)\}$ for large $N$. At $a=0$ the second term is infinite.

One optimal split satisfies simultaneous $L^p$ bounds of order $p$ as $p\to\infty$. A quadratic minimization forced inside the Gaussian problem gives the matching lower order. Alternating tests give a second obstruction at fixed error and a sharp exponential integrability threshold on compact metrizable groups.

The proof uses Burkholder’s martingale transform inequality and Gaussian comparison. The uniform interpolation law concerns additive error. The finite checks test selected algebraic identities with model rates. The proof has had internal review only.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [optimal_splits.py](../../checks/optimal_splits.py)

## Related work

- [M0033 · Gaussian selection and approximation of homogeneous kernels](../../preprints/gaussian-selection-and-approximation-of-homogeneous-kernels-2026-12-29/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

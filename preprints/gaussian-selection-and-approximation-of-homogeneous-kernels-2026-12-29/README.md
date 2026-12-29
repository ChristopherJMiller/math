# [Gaussian selection and approximation of homogeneous kernels](paper.pdf)

[M0033](../../CONTENTS.md#m0033) · Preprint · December 29, 2026

**Harmonic analysis** · Separation between translates imposes a cost on Fourier approximation. Minimizing Gaussian widths can force large cancelling entries in a decomposition.

## Abstract

Let $L=\log P$ for $P$ translates of a function of modulus at most one on a compact abelian group, separated by a fixed positive distance in $L^2$. For each fixed $0<\delta<1$ and $1\le k\le L^{2-\delta}$, approximation by a function of Fourier algebra norm at most $\sqrt{k}$ incurs mean square error at least $\exp[-C(1+k/L)]$, with $C$ depending on the separation and $\delta$.

The proof bounds the trace norm and rank required to approximate an invariant kernel under a condition on its polar factor. Low cost forces a large block between invariant subspaces. Symmetric examples on nonabelian groups attain exact rank $O(\log N)$ with all $N$ rows separated.

A logarithmic gap remains at zero error. The integer-cycle application uses the rotation estimate in M0032. The finite checks concern a 128-row matrix and selected polynomial identities.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [gaussian_kernels.py](../../checks/gaussian_kernels.py)

## Related work

- [M0032 · Separated translates and the cost of Fourier approximation](../../preprints/separated-translates-and-the-cost-of-fourier-approximation-2026-12-29/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

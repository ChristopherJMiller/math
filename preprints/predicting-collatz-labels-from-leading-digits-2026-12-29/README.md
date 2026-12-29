# [Predicting Collatz labels from leading digits](paper.pdf)

[M0029](../../CONTENTS.md#m0029) · Preprint · December 29, 2026

**Collatz dynamics** · Edit distance constrains pairs of trajectories. Short intervals give a test for universal convergence. A count of confined trajectories bounds the number of starts in a fixed logarithmic strip.

## Abstract

The successive leading-digit predictions of a finite orbit label converge in law to a Gaussian average of the continuous-space voter model. The label may have finitely many defects.

For windows of length $2^m$ with origins below $4^m$, the fraction reaching one by a specified shortcut deadline has a uniform limiting law exactly when the Collatz conjecture holds. A single median inequality suffices.

The median inequality remains open. The proof uses Tao’s Syracuse offset estimate and results on coalescing Brownian motions. The numerical illustration is finite.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [collatz_windows.py](../../checks/collatz_windows.py), [collatz_windows.csv](../../checks/collatz_windows.csv)

## Related work

- [M0028 · Edit distance between Collatz trajectories](../../preprints/edit-distance-between-collatz-trajectories-2026-12-29/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory (TikZ required)

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

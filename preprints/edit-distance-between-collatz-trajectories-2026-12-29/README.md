# [Edit distance between Collatz trajectories](paper.pdf)

[M0028](../../CONTENTS.md#m0028) · Preprint · December 29, 2026

**Collatz dynamics** · Edit distance constrains pairs of trajectories. Short intervals give a test for universal convergence. A count of confined trajectories bounds the number of starts in a fixed logarithmic strip.

## Abstract

For the shortcut $3x+q$ map with $q$ prime to six, an alignment whose free columns compare distinct integers costs at least $c\log L\log\log L$ for large $L$, the column count divided by one plus the initial binary log-height.

On a sufficiently long positive cycle for fixed $q$, every nonidentity rotation of the parity word has at least this order of separation in the period. At small cyclic distance $r$ the minimum edit cost is exactly $2r$.

The proof uses the quantitative Subspace Theorem. The Lean file checks two dimension inequalities. No particular cycle is excluded by the asymptotic bound.

## Verification

- **Lean** · Selected statements · [Reproduction](../../lean/README.md)
- Compiled and replayed · [OrbitCuts](../../lean/STATEMENTS.md#orbitcuts)

## Related work

- [M0029 · Predicting Collatz labels from leading digits](../../preprints/predicting-collatz-labels-from-leading-digits-2026-12-29/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

# [A Sub-Square-Root Counting Theorem for Confined Collatz Trajectories](paper.pdf)

[M0030](../../CONTENTS.md#m0030) · Preprint · December 29, 2026

**Collatz dynamics** · Edit distance constrains pairs of trajectories. Short intervals give a test for universal convergence. A count of confined trajectories bounds the number of starts in a fixed logarithmic strip.

## Abstract

In every interval of $Y$ consecutive integers, at most $O(Y^{0.4986})$ positive odd starts have cumulative halving counts in a strip of slope $\log_2 3$ and width $\log_2(11/2)$ through $\lceil\log_2 Y\rceil$ odd returns. Each start may use its own fixed intercept.

At most $O(M^{0.4986})$ odd starts stay in $[M,11M/2]$ through $\lceil\log_2(6M)\rceil$ odd returns. The proof uses the Subspace Theorem and a third moment of difference multiplicities.

The constants are ineffective. The exact calculation covers seventeen intervals of phases. The paper makes no claim of cycle finiteness or universal convergence.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [confined_collatz.py](../../checks/confined_collatz.py), [confined_collatz.csv](../../checks/confined_collatz.csv)

## Related work

- [M0028 · Edit distance between Collatz trajectories](../../preprints/edit-distance-between-collatz-trajectories-2026-12-29/README.md)
- [M0029 · Predicting Collatz labels from leading digits](../../preprints/predicting-collatz-labels-from-leading-digits-2026-12-29/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

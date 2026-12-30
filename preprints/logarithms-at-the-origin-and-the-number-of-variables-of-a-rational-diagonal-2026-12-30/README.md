# [Logarithms at the origin and the number of variables of a rational diagonal](paper.pdf)

[M0044](../../CONTENTS.md#m0044) · Preprint · 30 December 2026

**Diagonals and monodromy** · Local monodromy constrains the number of variables needed to represent a power series as a diagonal.

## Abstract

For a nonrational complete diagonal of a rational function regular at the origin, let $n$ be the highest logarithm exponent at zero in the minimal homogeneous differential equation.

The paper proposes that the minimum is $n+2$ rational variables and $n+1$ algebraic variables. The argument uses two weight filtrations on a degenerating family. It also gives a three-variable example of orthogonal type with irreducible denominator.

The upper bound addresses the ordinary Taylor-diagonal interpretation of the logarithm conjecture of Hassani, Maillard and Zenine. The example concerns their separate parity prediction for the full differential Galois group. The finite-monodromy consequence assumes a rational diagonal presentation. ChatGPT generated the arguments, manuscript and checks. Internal AI review only. No priority claim.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [diagonal_examples.py](../../checks/diagonal_examples.py), [parity_diagonal.py](../../checks/parity_diagonal.py)

## Related work

- [M0045 · Minimal rational diagonals for symmetric powers and the four-puncture recurrence](../../preprints/minimal-rational-diagonals-for-symmetric-powers-and-the-four-puncture-recurrence-2026-12-30/README.md)
- [M0042 · Spectral words and bounded Frobenius matrices for a Heun equation](../../preprints/spectral-words-and-bounded-frobenius-matrices-for-a-heun-equation-2026-12-30/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

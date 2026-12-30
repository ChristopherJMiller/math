# [A single matrix size for the free Grothendieck theorem](paper.pdf)

[M0039](../../CONTENTS.md#m0039) · Preprint · December 30, 2026

**Free algebra** · Finite matrix evaluations test when a polynomial map in noncommuting variables has a polynomial inverse.

## Abstract

For a tuple of g noncommutative polynomials of degree at most d over an algebraically closed field, the paper proposes a sufficient matrix size for testing injectivity. When d is at least two this size is floor(g(d−1)/2) + 2.

The proof uses polynomial matrices over tensor products of free algebras and an estimate for the degree of the compositional inverse. Failure of inversion forces fibers containing affine spaces of quadratically growing dimension.

ChatGPT generated the arguments and manuscript. Internal AI review only. The degree comparison in Section 5 concerns arXiv:1712.03929v3 specifically and leaves the qualitative free Grothendieck theorem intact. There is no claim that the test size is optimal.

## Verification

- No associated Lean proof.

## Related work

- [M0038 · Exact projection entropy at incommensurable scales](../../preprints/exact-projection-entropy-at-incommensurable-scales-2026-12-30/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

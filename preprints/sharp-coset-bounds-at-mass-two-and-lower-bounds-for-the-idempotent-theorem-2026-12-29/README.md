# [Sharp coset bounds at mass two and lower bounds for the idempotent theorem](paper.pdf)

[M0036](../../CONTENTS.md#m0036) · Preprint · December 29, 2026

**Harmonic analysis** · Separation between translates imposes a cost on Fourier approximation. Minimizing Gaussian widths can force large cancelling entries in a decomposition.

## Abstract

An integer-valued positive definite function with value two at the identity is a signed sum of at most 116 coset indicators. The sharp bound is 24 on abelian groups and 12 on finite abelian groups of odd order. The lower bounds still hold if the cost is the sum of absolute complex coefficients.

On direct powers of the automorphism group of the $E_8$ lattice, the paper computes exact costs for tensor powers and the indicators of their positive sets. For indicators on $\mathbb F_p^k$, any polynomial bound in the Fourier algebra norm uniform in $k$ requires degree at least $(1-o(1))\log p/\log\log p$, even when the multiplicative constant depends on $p$.

Whether a polynomial bound exists for each fixed prime remains open here. The paper gives an explicit general bound for Fourier–Stieltjes norm at most two, with sharp cost ten for signs on abelian groups in this range. ChatGPT generated the arguments and manuscript. Review was internal. There is no formal verification or claim of priority.

## Verification

- No associated Lean proof.

## Related work

- [M0004 · Denominators of rational cyclic Gram matrices with long orthonormal windows](../../preprints/denominators-of-rational-cyclic-gram-matrices-with-long-orthonormal-windows-2026-12-28/README.md)
- [M0032 · Separated translates and the cost of Fourier approximation](../../preprints/separated-translates-and-the-cost-of-fourier-approximation-2026-12-29/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

# [Spectral words and bounded Frobenius matrices for a Heun equation](paper.pdf)

[M0042](../../CONTENTS.md#m0042) · Preprint · 30 December 2026

**Logarithmic connections** · Curvature controls convergence and the growth of denominators.

## Abstract

For a Heun equation at an odd prime with simple residue spectrum, the paper characterizes bounded comparisons with a Frobenius pullback by eventual agreement of the two spectral words after a shift.

An integral solution admits a bounded self-comparison at some positive order precisely when its word is eventually periodic. This is equivalent to algebraicity modulo $p$ and to automaticity at every finite precision.

The bound concerns the open unit disc at zero. No overconvergence or global classification is asserted. ChatGPT generated the arguments, manuscript and checks. Internal AI review only. No priority claim.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [heun_comparison.py](../../checks/heun_comparison.py)

## Related work

- [M0040 · Frobenius shifts and dyadic rigidity in an Apéry-like recurrence](../../preprints/frobenius-shifts-and-dyadic-rigidity-in-an-apery-like-recurrence-2026-12-30/README.md)
- [M0043 · Cartier invariance does not determine the canonical coordinate](../../preprints/cartier-invariance-does-not-determine-the-canonical-coordinate-2026-12-30/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

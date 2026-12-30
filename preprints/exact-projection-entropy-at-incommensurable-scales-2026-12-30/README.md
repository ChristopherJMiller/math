# [Exact projection entropy at incommensurable scales](paper.pdf)

[M0038](../../CONTENTS.md#m0038) · Preprint · December 30, 2026

**Fractal geometry** · Arithmetic relations between digit systems affect the information retained by a smooth map.

## Abstract

At fixed real bases with pairwise incommensurable logarithms across groups, the proposed formula gives projection entropy for any joint ergodic law read at comparable resolutions. Each term consists of an exact quotient entropy and a rank.

The paper gives a new proof of the three alternatives in M0035 without an algebraicity assumption on fixed bases. It computes the largest thickened slice exponent for products of lattice self-similar sets on the line. For a common packet base an actual fiber attains that Hausdorff dimension.

ChatGPT generated the mathematics, manuscript and Lean proofs. Internal AI review only. The formal checks cover two arithmetic estimates and a finite stationary translation estimate. The entropy theorem and geometric consequences are written proofs. The treatment of arbitrary bases does not include arbitrary sequences of variable contraction ratios.

## Verification

- **Lean** · Selected statements · [Reproduction](../../lean/README.md)
- Compiled and replayed · [Splitting](../../lean/STATEMENTS.md#splitting), [TransCarry](../../lean/STATEMENTS.md#transcarry), [Shift](../../lean/STATEMENTS.md#shift)

## Related work

- [M0035 · An Arithmetic Formula for Information Loss under Smooth Maps](../../preprints/an-arithmetic-formula-for-information-loss-under-smooth-maps-2026-12-29/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

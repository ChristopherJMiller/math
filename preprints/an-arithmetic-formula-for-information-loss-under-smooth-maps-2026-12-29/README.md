# [An Arithmetic Formula for Information Loss under Smooth Maps](paper.pdf)

[M0035](../../CONTENTS.md#m0035) · Preprint · December 29, 2026

**Fractal geometry** · Arithmetic relations between digit systems affect the information retained by a smooth map.

## Abstract

Read digit streams at comparable spatial resolutions under a joint ergodic law. For the arithmetic classes specified in the paper, the information retained by a smooth map is the minimum, over arithmetic subspaces, of the sum of a quotient entropy rate and a derivative rank. For a pair of linear maps the conditional rate equals the maximal growth exponent of distinguishable geometric cells in a shrinking tube.

For greedy digit expansions, the analytic image formula also holds for points generic for an invariant mixture. A criterion specifies which families of analytic maps can share one compactly supported probability attaining all image dimensions. In the ergodic case one probability works for all real analytic maps, with the almost-sure set allowed to depend on the map.

Commensurable greedy coordinates in a group of size greater than one require algebraic bases. The paper uses Shmerkin’s inverse theorem, a quantitative Morse–Sard estimate for the finite-regularity result, and classical ergodic theory. ChatGPT generated the arguments, manuscript and Lean source. Review has been internal. Lean checks the lattice optimization and the linear rank identity under explicit premises. The analytic arguments are outside the formal proof.

## Verification

- **Lean** · Selected statements · [Reproduction](../../lean/README.md)
- Compiled and replayed · [InformationLoss](../../lean/STATEMENTS.md#informationloss)

## Related work

- [M0031 · Erasing a block of a bounded Collatz trajectory](../../preprints/erasing-a-block-of-a-bounded-collatz-trajectory-2026-12-29/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

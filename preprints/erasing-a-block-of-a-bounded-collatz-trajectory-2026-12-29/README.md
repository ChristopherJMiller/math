# [Erasing a block of a bounded Collatz trajectory](paper.pdf)

[M0031](../../CONTENTS.md#m0031) · Preprint · December 29, 2026

**Collatz dynamics** · Edit distance constrains pairs of trajectories. Short intervals give a test for universal convergence. A count of confined trajectories bounds the number of starts in a fixed logarithmic strip.

## Abstract

For every fixed strip width, consider positive odd starts in an interval of $Y$ consecutive integers whose halving counts satisfy the strip constraint through $\lceil\log_2 Y\rceil$ odd returns. Under any distribution on these starts, split the binary digits of the source offset into consecutive blocks of maximum length $o(\log Y)$. The sum of the conditional entropies of the individual blocks given their respective complements is $o(\log Y)$.

The same erasure estimate holds for a specified initial segment of the halving sequence. The proof combines the Subspace Theorem with an entropy inequality for maps into cyclic groups of order a power of two. It yields a power saving relative to large Cartesian products of sufficiently many blocks.

Lean 4.36.0 verifies Theorem 1 for both records by a direct additive argument. The onset is ineffective. The unrestricted sub-square-root count at arbitrary fixed width remains open. ChatGPT generated the arguments, manuscript and formalization. Checks were internal.

## Verification

- **Lean** · Selected statements · [Reproduction](../../lean/README.md)
- Compiled in Lean 4.36.0 · [Erasure](../../lean/STATEMENTS.md#erasure)

## Related work

- [M0030 · A Sub-Square-Root Counting Theorem for Confined Collatz Trajectories](../../preprints/a-sub-square-root-counting-theorem-for-confined-collatz-trajectories-2026-12-29/README.md)
- [M0029 · Predicting Collatz labels from leading digits](../../preprints/predicting-collatz-labels-from-leading-digits-2026-12-29/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

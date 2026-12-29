# [Size and prime divisors of an Agoh–Giuga counterexample](paper.pdf)

[M0026](../../CONTENTS.md#m0026) · Computational report · December 28, 2026. Revised December 29, 2026

**Computational reports** · The stronger numerical bounds depend on missing interpolation and coverage witnesses.

## Abstract

Combining companion factor bounds with finite computations, the report gives $N>2\cdot10^{67550}$ for a composite Agoh–Giuga solution and $N>10^{93000}$ below 8,154 prime factors. Full interpolation and coverage witnesses are missing.

The Lean height result gives only $N>10^{90200}$ under the hypothesis of fewer than 8,154 prime factors. Independent replication of the full report remains pending.

## Verification

- **Lean** · Earlier inputs only · [Reproduction](../../lean/README.md)
- Prior compilation, hash matched · [Count8146](../../lean/STATEMENTS.md#count8146), [Largest](../../lean/STATEMENTS.md#largest), [Second](../../lean/STATEMENTS.md#second), [Third](../../lean/STATEMENTS.md#third), [Fourth](../../lean/STATEMENTS.md#fourth), [Height](../../lean/STATEMENTS.md#height)
- Compiled · [Pairs](../../lean/STATEMENTS.md#pairs)
- Full certificate unavailable.

## Related work

- [M0021 · Prime factor bounds for the Agoh–Giuga conjecture](../../preprints/prime-factor-bounds-for-the-agoh-giuga-conjecture-2026-12-28/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

## Archived files

PDF snapshots include presentation changes. Only revisions stated above count as manuscript revisions.

[Earlier .typ source](archive/source.typ) · [174215ff](https://github.com/muaddiberrant/math/blob/174215ff5089899d0a6d42620ab4e9b0d1914ee0/preprints/Size.pdf) · [6c213a2a](https://github.com/muaddiberrant/math/blob/6c213a2a555e4b1001737fe5a2ce21797b99577d/preprints/Size.pdf) · [91e4f608](https://github.com/muaddiberrant/math/blob/91e4f608c79ba0cce2e7277a0201f3060827974e/preprints/Size.pdf) · [1ca5c82a](https://github.com/muaddiberrant/math/blob/1ca5c82a8967553f2d6f3f6bcde4ce25fbb152ea/preprints/Size.pdf)

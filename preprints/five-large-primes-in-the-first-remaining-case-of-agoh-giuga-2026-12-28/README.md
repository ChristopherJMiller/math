# [Five large primes in the first remaining case of Agoh–Giuga](paper.pdf)

[M0027](../../CONTENTS.md#m0027) · Computational report · December 28, 2026

**Computational reports** · The stronger numerical bounds depend on missing interpolation and coverage witnesses.

## Abstract

For a composite Agoh–Giuga solution with exactly 8,146 prime factors, this computational report gives a minimum of 93,108 decimal digits and a fifth largest prime exceeding $10^{71.05}$. Full interpolation and coverage witnesses are missing.

The reported separation between distinct such solutions exceeds $10^{91751}$. Independent replication remains pending.

The stronger size input comes from the companion computational report.

## Verification

- **Lean** · Earlier inputs only · [Reproduction](../../lean/README.md)
- Prior compilation, hash matched · [Count8146](../../lean/STATEMENTS.md#count8146), [Largest](../../lean/STATEMENTS.md#largest), [Second](../../lean/STATEMENTS.md#second), [Third](../../lean/STATEMENTS.md#third), [Fourth](../../lean/STATEMENTS.md#fourth), [Height](../../lean/STATEMENTS.md#height)
- Full certificate unavailable.

## Related work

- [M0026 · Size and prime divisors of an Agoh–Giuga counterexample](../../preprints/size-and-prime-divisors-of-an-agoh-giuga-counterexample-2026-12-28/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory (TikZ required)

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

## Archived files

PDF snapshots include presentation changes. Only revisions stated above count as manuscript revisions.

[Earlier .typ source](archive/source.typ) · [Earlier figure](archive/cover.svg) · [6c213a2a](https://github.com/muaddiberrant/math/blob/6c213a2a555e4b1001737fe5a2ce21797b99577d/preprints/Fifth.pdf) · [91e4f608](https://github.com/muaddiberrant/math/blob/91e4f608c79ba0cce2e7277a0201f3060827974e/preprints/Fifth.pdf) · [1ca5c82a](https://github.com/muaddiberrant/math/blob/1ca5c82a8967553f2d6f3f6bcde4ce25fbb152ea/preprints/Fifth.pdf)

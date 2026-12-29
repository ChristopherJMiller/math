# [Reflection and cyclotomic contact for Giuga numbers](paper.pdf)

[M0017](../../CONTENTS.md#m0017) · Preprint · December 28, 2026

**Cyclotomic contact and trace** · These tests express prime-divisor conditions through interpolation, reflection, traces and denominators.

## Abstract

For squarefree $N$, the mean reflection defect of the Chinese remainder height has reduced denominator equal to the product of primes where the Giuga congruence fails.

If the largest prime factor $q$ satisfies $q-1\mid N-1$, one equally spaced sample detects every failure.

## Verification

- **Lean** · Selected statements · [Reproduction](../../lean/README.md)
- Compiled · [Reflection](../../lean/STATEMENTS.md#reflection), [PairHeights](../../lean/STATEMENTS.md#pairheights)
- [Finite checks and commands](../../checks/README.md) · [giuga.py](../../checks/giuga.py)

## Related work

- [M0016 · Cyclotomic contact and a quadratic form for the Agoh–Giuga congruences](../../preprints/cyclotomic-contact-and-a-quadratic-form-for-the-agoh-giuga-congruences-2026-12-28/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

## Archived files

PDF snapshots include presentation changes. Only revisions stated above count as manuscript revisions.

[6c213a2a](https://github.com/muaddiberrant/math/blob/6c213a2a555e4b1001737fe5a2ce21797b99577d/preprints/Carries.pdf) · [2b68abd5](https://github.com/muaddiberrant/math/blob/2b68abd539d6606824c1210a462e02753aa4e0d6/preprints/Carries.pdf)

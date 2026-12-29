# [Multiplicative rank of subset sums from the Giuga congruences](paper.pdf)

[M0014](../../CONTENTS.md#m0014) · Preprint · December 28, 2026

**Square classes and multiplicative rank** · Valuations and quadratic characters detect independence among sums of prime cofactors.

## Abstract

For an odd Giuga number $N$ with $k\ge128$ prime factors, no one dividing another minus one, the shifted nonempty cofactor sums have multiplicative rank greater than $(6/25)2^{\lfloor k/2\rfloor}$.

The bound survives deletion of all prime powers supported on $NM$ for any fixed integer $1\le M\le N^{2^{40}}$.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [giuga.py](../../checks/giuga.py)

## Related work

- [M0013 · Independent square classes in shifted sums of prime cofactors](../../preprints/independent-square-classes-in-shifted-sums-of-prime-cofactors-2026-12-28/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

## Archived files

PDF snapshots include presentation changes. Only revisions stated above count as manuscript revisions.

[6c213a2a](https://github.com/muaddiberrant/math/blob/6c213a2a555e4b1001737fe5a2ce21797b99577d/preprints/Rank.pdf) · [2b68abd5](https://github.com/muaddiberrant/math/blob/2b68abd539d6606824c1210a462e02753aa4e0d6/preprints/Rank.pdf)

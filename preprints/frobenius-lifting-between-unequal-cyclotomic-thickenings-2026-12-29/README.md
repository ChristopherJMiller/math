# [Frobenius lifting between unequal cyclotomic thickenings](paper.pdf)

[M0003](../../CONTENTS.md#m0003) · Preprint · December 29, 2026

**Cyclotomic rings and Frobenius** · Compare Smith exponents with the thickness required to lift Frobenius for common and independent multiplicities.

## Abstract

For two cyclotomic components of independent multiplicities at an odd prime, the lift threshold minus the base-$p$ logarithm of the additive exponent takes every integer value. Positive extremes grow logarithmically and negative extremes doubly logarithmically in magnitude.

At most $p^{6p-3}$ substitutions suffice for odd $p$, independent of the multiplicities. Three quadratic tests suffice at two.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [unequal_jets.py](../../checks/unequal_jets.py)

## Related work

- [M0002 · Smith forms and Frobenius lifts for cyclotomic jets](../../preprints/smith-forms-and-frobenius-lifts-for-cyclotomic-jets-2026-12-28/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory (TikZ required)

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

## Archived files

PDF snapshots include presentation changes. Only revisions stated above count as manuscript revisions.

[cc4c7103](https://github.com/muaddiberrant/math/blob/cc4c7103bbd0a96ac4142f00fcdf5d5aa2315175/preprints/UnequalJets.pdf)

# [Smith forms and Frobenius lifts for cyclotomic jets](paper.pdf)

[M0002](../../CONTENTS.md#m0002) · Preprint · December 28, 2026. Revised December 29, 2026 (second revision)

**Cyclotomic rings and Frobenius** · Compare Smith exponents with the thickness required to lift Frobenius for common and independent multiplicities.

## Abstract

For squarefree $N$, binomial minors determine the Smith forms of Chinese remainder maps for independently chosen powers of the cyclotomic factors of $X^N-1$.

For common power $n$ and $p\mid N$, positive Smith exponents divided by $n$ converge in distribution to the uniform law on $[1-1/(p-1),1+1/(p-1)]$. The limiting Frobenius lift thickness ratio is its upper endpoint.

Only Proposition 7.2 has Lean bindings. The Agoh–Giuga application assumes Frobenius order at most five. The zero-location discussion invokes the extended Riemann hypothesis.

## Verification

- **Lean** · Selected statements · [Reproduction](../../lean/README.md)
- Compiled and replayed · [Rows](../../lean/STATEMENTS.md#rows)
- [Finite checks and commands](../../checks/README.md) · [jets.py](../../checks/jets.py)

## Related work

- [M0003 · Frobenius lifting between unequal cyclotomic thickenings](../../preprints/frobenius-lifting-between-unequal-cyclotomic-thickenings-2026-12-29/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

## Archived files

PDF snapshots include presentation changes. Only revisions stated above count as manuscript revisions.

[cc4c7103](https://github.com/muaddiberrant/math/blob/cc4c7103bbd0a96ac4142f00fcdf5d5aa2315175/preprints/Jets.pdf) · [174215ff](https://github.com/muaddiberrant/math/blob/174215ff5089899d0a6d42620ab4e9b0d1914ee0/preprints/Jets.pdf) · [d544a921](https://github.com/muaddiberrant/math/blob/d544a921106f276de31f81adfd000379220af354/preprints/Jets.pdf)

# [Prime factor bounds for the Agoh–Giuga conjecture](paper.pdf)

[M0021](../../CONTENTS.md#m0021) · Preprint · December 28, 2026. Revised December 29, 2026

**Prime factors and divisibility** · Bounds on individual primes and pairs complement restrictions on fixed patterns of offsets.

## Abstract

A composite solution $N$ of Giuga’s power-sum congruence requires at least 8,146 distinct prime factors, and its Carmichael exponent requires at least 375.

For prime divisors $p<q$ the paper gives $(pq)^{27}<10^{13}N^{16}$ and the paper-only refinement $(pq)^{76}<10^{51}N^{45}$.

The 8,146 bound also appears in [Lin, Theorem 1](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/7609002dd0505fc751a9494bf814c2c54ba03d9c/paper/README.md). The 375 bound has a separate C++ check.

## Verification

- **Lean** · Selected statements · [Reproduction](../../lean/README.md)
- Prior compilation, hash matched · [Count8146](../../lean/STATEMENTS.md#count8146), [Largest](../../lean/STATEMENTS.md#largest), [Second](../../lean/STATEMENTS.md#second), [Third](../../lean/STATEMENTS.md#third), [Fourth](../../lean/STATEMENTS.md#fourth), [Height](../../lean/STATEMENTS.md#height)
- Compiled · [Pairs](../../lean/STATEMENTS.md#pairs)
- [Finite checks and commands](../../checks/README.md) · [factor_certificate.py](../../checks/factor_certificate.py), [tight/check.py](../../checks/tight/check.py), [tight/combined.py](../../checks/tight/combined.py), [support/high.cpp](../../checks/support/high.cpp)

## Related work

- [M0026 · Size and prime divisors of an Agoh–Giuga counterexample](../../preprints/size-and-prime-divisors-of-an-agoh-giuga-counterexample-2026-12-28/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

## Archived files

PDF snapshots include presentation changes. Only revisions stated above count as manuscript revisions.

[Earlier .typ source](archive/source.typ) · [174215ff](https://github.com/muaddiberrant/math/blob/174215ff5089899d0a6d42620ab4e9b0d1914ee0/preprints/Count8146.pdf) · [6c213a2a](https://github.com/muaddiberrant/math/blob/6c213a2a555e4b1001737fe5a2ce21797b99577d/preprints/Count8146.pdf) · [91e4f608](https://github.com/muaddiberrant/math/blob/91e4f608c79ba0cce2e7277a0201f3060827974e/preprints/Count8146.pdf) · [1ca5c82a](https://github.com/muaddiberrant/math/blob/1ca5c82a8967553f2d6f3f6bcde4ce25fbb152ea/preprints/Count8146.pdf)

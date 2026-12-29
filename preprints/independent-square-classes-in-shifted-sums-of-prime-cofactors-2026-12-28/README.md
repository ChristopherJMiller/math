# [Independent square classes in shifted sums of prime cofactors](paper.pdf)

[M0013](../../CONTENTS.md#m0013) · Preprint · December 28, 2026. Revised December 29, 2026

**Square classes and multiplicative rank** · Valuations and quadratic characters detect independence among sums of prime cofactors.

## Abstract

For $N$ with $k$ distinct prime factors, the valuations of nonempty shifted sums $\sum_{p\in T}N/p-1$ outside $N(N-1)$ have exponential rank modulo two for large $k$ assuming a uniform linear height bound for rational points on quintic hyperelliptic curves.

When $\log N=o(k^{3/2})$, an unconditional identity submatrix gives rank at least $\exp(c k\log k/(\log N)^{2/3})$ over every field for some $c>0$.

Theorem 1.1 is conditional. Section 2 discusses the moving binary forms estimate as an alternative input.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [parity.py](../../checks/parity.py)

## Related work

- [M0015 · Square classes from one and two prime divisors of a Giuga number](../../preprints/square-classes-from-one-and-two-prime-divisors-of-a-giuga-number-2026-12-28/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

## Archived files

PDF snapshots include presentation changes. Only revisions stated above count as manuscript revisions.

[174215ff](https://github.com/muaddiberrant/math/blob/174215ff5089899d0a6d42620ab4e9b0d1914ee0/preprints/Parity.pdf) · [f4a33caf](https://github.com/muaddiberrant/math/blob/f4a33caf4ddc9cbd3b61e75102a936c77e99ba2f/preprints/Parity.pdf)

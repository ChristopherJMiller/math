# [Four-prime Giuga and Carmichael congruences in characteristic two](paper.pdf)

[M0037](../../CONTENTS.md#m0037) · Preprint · December 29, 2026

**Polynomial congruences over finite fields** · The cofactor and shifted congruences over polynomial rings admit exact classifications in small cases.

## Abstract

Over a finite field of characteristic two, a product $N$ of four distinct monic irreducibles satisfies $P^2(P-1)\mid N-P$ at each factor exactly when the field contains $\mathbb F_8$ and the factors are translates of a single polynomial by the four elements of trace zero in $\mathbb F_8$.

The four degrees coincide. Explicit constructions over $\mathbb F_8$ give infinitely many odd and even factor degrees. The paper includes PARI/GP commands for the two starting examples.

The integer Agoh–Giuga conjecture remains open. ChatGPT generated the arguments and manuscript. Review was internal. There is no formal verification or claim of priority.

## Verification

- No associated Lean proof.

## Related work

- [M0016 · Cyclotomic contact and a quadratic form for the Agoh–Giuga congruences](../../preprints/cyclotomic-contact-and-a-quadratic-form-for-the-agoh-giuga-congruences-2026-12-28/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

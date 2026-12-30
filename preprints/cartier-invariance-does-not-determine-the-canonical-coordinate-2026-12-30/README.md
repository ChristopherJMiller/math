# [Cartier invariance does not determine the canonical coordinate](paper.pdf)

[M0043](../../CONTENTS.md#m0043) · Preprint · 30 December 2026

**Logarithmic connections** · Curvature controls convergence and the growth of denominators.

## Abstract

For order-two equations with maximal unipotent monodromy at zero, the paper gives proposed counterexamples to the conjecture following Theorem 1.3 of Vargas-Montoya on $p$-integrality of canonical coordinates.

The paper identifies an exceptional case in part (2) of that theorem and proposes a corrected equivalence. At each odd prime a change of cyclic vector in the Legendre equation preserves the first solution modulo $p$ and destroys integrality of the coordinate.

The comparison uses formal integral Frobenius matrices under Definition 1.2 of the cited paper. The change of cyclic vector may depend on the prime. ChatGPT generated the arguments, manuscript and checks. Internal AI review only. No priority claim.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [cartier_comparison.py](../../checks/cartier_comparison.py)

## Related work

- [M0040 · Frobenius shifts and dyadic rigidity in an Apéry-like recurrence](../../preprints/frobenius-shifts-and-dyadic-rigidity-in-an-apery-like-recurrence-2026-12-30/README.md)
- [M0042 · Spectral words and bounded Frobenius matrices for a Heun equation](../../preprints/spectral-words-and-bounded-frobenius-matrices-for-a-heun-equation-2026-12-30/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

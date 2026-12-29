# [Separated translates and the cost of Fourier approximation](paper.pdf)

[M0032](../../CONTENTS.md#m0032) · Preprint · December 29, 2026

**Harmonic analysis** · Separation between translates imposes a cost on Fourier approximation. Minimizing Gaussian widths can force large cancelling entries in a decomposition.

## Abstract

Suppose a function of modulus at most one on a compact abelian group has $P$ translates separated by a fixed positive distance in $L^2$ for Haar probability measure. With $L=\log P$, approximating it to vanishing mean square error as $P$ grows requires Fourier algebra norm $\omega(\sqrt L)$ and hence more than any fixed multiple of $L$ Fourier modes.

At squared error at most $\exp(-L/\log L)$, at least a constant times $L^2/(\log L)^4$ modes are required. Real cyclic examples use $O(L^2)$ modes at zero error. Applications include rank and trace norm approximation and a separation estimate for moving halving totals on positive integer Collatz cycles.

The spectral estimate gives necessary conditions for cycles. It does not establish finiteness. ChatGPT generated the proof, text and code. The finite checks cover coefficient identities and scalar inequalities.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [separated_translates.py](../../checks/separated_translates.py)

## Related work

- [M0028 · Edit distance between Collatz trajectories](../../preprints/edit-distance-between-collatz-trajectories-2026-12-29/README.md)
- [M0031 · Erasing a block of a bounded Collatz trajectory](../../preprints/erasing-a-block-of-a-bounded-collatz-trajectory-2026-12-29/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

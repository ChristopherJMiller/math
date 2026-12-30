# [Spectral multiplicities and Chow identities for K3 surfaces](paper.pdf)

[M0049](../../CONTENTS.md#m0049) · Preprint · December 30, 2026

**Chow motives** · Permutation projectors and the action of correspondences on cycles give criteria for Kimura finite-dimensionality.

## Abstract

Given an endomorphism with disjoint even and odd Betti spectra, the paper proposes a criterion for Kimura finiteness on the $(m+1)$st tensor power, where $m$ is the largest algebraic multiplicity.

It gives a lifting test for families of correspondences and proves a sixth-power identity for complex projective K3 surfaces with a non-symplectic automorphism of order eleven. For a fixed finite automorphism group on a K3 surface, it relates finiteness to injectivity of the cycle class map on the divisor and graph rings of all powers.

The K3 argument uses the invariant lattice classification, a product-of-curves construction and Kawabe’s Jacobian theorem. The general Kimura conjecture remains open. ChatGPT generated the arguments, manuscript and finite checks. Internal AI review only. No priority claim.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [chow_spectral.py](../../checks/chow_spectral.py)

## Related work

- [M0039 · A single matrix size for the free Grothendieck theorem](../../preprints/a-single-matrix-size-for-the-free-grothendieck-theorem-2026-12-30/README.md)
- [M0050 · A Chow-action test without a given parity projector](../../preprints/a-chow-action-test-without-a-given-parity-projector-2026-12-30/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

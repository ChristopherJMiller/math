# [Detecting Kimura finiteness with a single hook Schur functor](paper.pdf)

[M0051](../../CONTENTS.md#m0051) · Preprint · December 30, 2026

**Chow motives** · Permutation projectors and the action of correspondences on cycles give criteria for Kimura finite-dimensionality.

## Abstract

For any fixed hook partition, the paper gives an argument that a rational complex Chow motive is Kimura finite if and only if its image under the corresponding Schur functor is Kimura finite.

The criterion includes each positive symmetric and exterior power. A second criterion uses containment of low-dimensional cycle classes in images of countably many fixed correspondences. Only finitely many source varieties are then needed if new maps, twists and Tate terms are allowed.

The nonhook counterexample concerns complexes outside Chow motives. The required geometric coverage in general remains open. ChatGPT generated the arguments, manuscript and finite checks. Internal AI review only. No priority claim.

## Verification

- No associated Lean proof.
- [Finite checks and commands](../../checks/README.md) · [hook_checks.py](../../checks/hook_checks.py)

## Related work

- [M0050 · A Chow-action test without a given parity projector](../../preprints/a-chow-action-test-without-a-given-parity-projector-2026-12-30/README.md)
- [M0049 · Spectral multiplicities and Chow identities for K3 surfaces](../../preprints/spectral-multiplicities-and-chow-identities-for-k3-surfaces-2026-12-30/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

# [A Chow-action test without a given parity projector](paper.pdf)

[M0050](../../CONTENTS.md#m0050) · Preprint · December 30, 2026

**Chow motives** · Permutation projectors and the action of correspondences on cycles give criteria for Kimura finite-dimensionality.

## Abstract

For a smooth complex projective variety, the proposed test asks for a self-transpose correspondence whose associated operator eventually kills each algebraically trivial cycle below the middle dimension on one power.

Using the support argument in M0049, the paper relates this condition to Kimura finiteness and recovers a parity projector. A diagram model shows why the listed tensor identities alone do not prove the necessary mixed relation on zero-cycles.

Existence of the required correspondence in general remains open. The model is a formal example outside Chow motives. ChatGPT generated the arguments and manuscript. Internal AI review only. No priority claim.

## Verification

- No associated Lean proof.

## Related work

- [M0049 · Spectral multiplicities and Chow identities for K3 surfaces](../../preprints/spectral-multiplicities-and-chow-identities-for-k3-surfaces-2026-12-30/README.md)
- [M0051 · Detecting Kimura finiteness with a single hook Schur functor](../../preprints/detecting-kimura-finiteness-with-a-single-hook-schur-functor-2026-12-30/README.md)

## Manuscript files

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Attribution and citation](../../PUBLICATION.md)

The source includes its bibliography and figures. With TeX Live and Latin Modern installed, run from this directory

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

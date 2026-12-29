# Erasure entropy for confined Collatz records

[M0031](../../CONTENTS.md#m0031) · [Theorem 1 in the paper](../../preprints/erasing-a-block-of-a-bounded-collatz-trajectory-2026-12-29/paper.pdf#page=1) · [Formal statement](ErasureProof.lean#L51-L93) · [Final proof](Erasure.lean#L6-L17)

The declaration `collatz_erasure` proves `CollatzStatement.AllWidths` in Lean 4.36.0. It covers both records in Theorem 1. The Collatz conjecture and the unrestricted sub-square-root counting problem at arbitrary fixed width remain open.

## What is proved

Fix $R>1$ and $\varepsilon>0$. There are $\delta>0$ and $Y_0$ such that for every integer $Y\ge\max(2,Y_0)$, every integer origin $a$ and every distribution on admissible starts in $[a,a+Y)$, the following holds. Write $m=\log_2 Y$. If each consecutive block of a partition $\mathcal P$ has at most $\delta m$ entries, then

$$
\sum_{I\in\mathcal P} H(Z_I\mid Z_{I^c})\le\varepsilon m.
$$

The two records are the low-first padded bits of the offset and the first $\lceil(m+\log_2 R+4)/\log_2 3\rceil$ halving counts. Admissibility uses one phase per positive odd start through $\lceil m\rceil$ odd returns. Each term reveals the complement of the one erased block.

The [statement](ErasureProof.lean#L51-L93) uses nonnegative weights of total mass one on a finite type mapped injectively to the starts. One may take the support of the distribution itself. The conditional entropy in bits is the weighted logarithm of the ratio between the mass matching outside a block and the mass matching everywhere. The [conversion](ErasureProof.lean#L3414) reconciles this definition with the proof's use of natural logarithms.

## Proof map

The formal argument gives a different proof of the main theorem. It uses the exact Collatz formulas to express a later state as a sum of contributions from the blocks after conditioning on a small amount of extra information.

- The [arithmetic separation argument](ErasureProof.lean#L404) compares two actual paths and retains the real error and both local divisibilities.
- The [finite entropy inequality](ErasureProof.lean#L1567) uses a missing binary continuation. It permits dependence among the input variables.
- The [digit encoding](ErasureProof.lean#L2067) controls a rounding correction. The [gap encoding](ErasureProof.lean#L2223) uses modular representatives of the terms in the cleared affine recurrence.
- The [iteration](ErasureProof.lean#L2684) and [scale argument](ErasureProof.lean#L2833) give a uniform choice of mesh and threshold.
- The [projective comparison](ErasureProof.lean#L3580) and [integer specialization](ErasureProof.lean#L3757) connect the number-field Subspace Theorem to the forms used here. [Erasure.lean](Erasure.lean) supplies the compiled theorem and closes the proof.

The separate abstract rectangle theorem, product-counting corollary and further recovery criteria in the paper are outside this formal statement.

## Reproduction

Use this directory as its own Lake project. The [toolchain](lean-toolchain), [configuration](lakefile.toml) and [manifest](lake-manifest.json) pin Lean 4.36.0, [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and [abc-lean](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16). From the repository root run

```sh
cd lean/Erasure
lake exe cache get
lake build Erasure
lake env lean Erasure.lean
```

The initial build requires network access and substantial compilation time. The number-theory input is the [Schmidt–Schlickewei theorem for number fields](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Subspace.lean#L76-L87), from Luke Sernau's reconstruction with Claude of work by Alpöge and collaborators with Claude. The dependency is fetched at its pinned revision.

## Verification record

The local build compiled all 604 source modules required by the number-theory input after matching them to the pinned Git tree. The release check recompiled both files in this directory against those compiled modules and the pinned Mathlib cache. The final axiom reports were

```text
'Theorems.schmidt_subspace_numberField' depends on axioms: [propext, Classical.choice, Quot.sound]
'projective_23' depends on axioms: [propext, Classical.choice, Quot.sound]
'collatz_erasure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

ChatGPT generated the formal statement and application proof. The same system compared the statement with the paper. No independent human peer review or priority assessment is claimed.

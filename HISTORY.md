# Revision history

## 28 December 2026

- Added [Smith forms and Frobenius lifts for cyclotomic jets](preprints/Jets.pdf) and its [exact checks](checks/jets.py). The paper computes the elementary divisors and compares their limiting distribution with the least thickness required for a Frobenius lift. Its application to the Agoh–Giuga conjecture requires a Frobenius order of at most five.

- Added [Independent square classes in shifted sums of prime cofactors](preprints/Parity.pdf) and [finite checks](checks/parity.py). Theorem 1.1 assumes a uniform height estimate for quintic curves. Theorems 1.2 and 5.1 give unconditional results in restricted size ranges.

- Completed the LaTeX conversion of all 21 preprints and both computational reports. The last eight conversions are [Common-divisor](preprints/Common-divisor.tex), [Count8146](preprints/Count8146.tex), [Counting](preprints/Counting.tex), [FewFailures](preprints/FewFailures.tex), [Fifth](preprints/Fifth.tex), [FourPrime](preprints/FourPrime.tex), [Shuffles](preprints/Shuffles.tex) and [Size](preprints/Size.tex). The triangle diagram in Fifth is drawn directly in TikZ. The catalogue links to the current LaTeX sources. Earlier Markdown and Typst files remain available for comparison.
- Standardized running titles, subject classifications and keywords in [Products](preprints/Products.tex), [Carries](preprints/Carries.tex), [Rank](preprints/Rank.tex) and [SquareClasses](preprints/SquareClasses.tex). Rebuilt all 23 documents independently with TeX Live 2026.

- Added [unique pair products](preprints/Products.pdf), [reflection and cyclotomic contact](preprints/Carries.pdf), [multiplicative rank](preprints/Rank.pdf) and [square classes](preprints/SquareClasses.pdf). The [numerical supplement](checks/giuga.py) checks examples and the bounds used to start the rank estimates.
- Compiled [Reflection](lean/STATEMENTS.md#reflection) and [PairHeights](lean/STATEMENTS.md#pairheights) with Lean 4.28.0. The three new bindings cover cofactor inverses, detection on the largest grid and the two specified heights.

- Converted manuscripts to LaTeX in the `amsart` class, with numbered statements, proofs and bibliographies: [Contact](preprints/Contact.pdf), [Derivative](preprints/Derivative.pdf), [Fixed-patterns](preprints/Fixed-patterns.pdf), [Normal](preprints/Normal.pdf), [Pair-trace](preprints/Pair-trace.pdf), [Periods](preprints/Periods.pdf), [Residues](preprints/Residues.pdf), [Rigidity](preprints/Rigidity.pdf), [Translations](preprints/Translations.pdf), [Unitary](preprints/Unitary.pdf), [Windows](preprints/Windows.pdf). No hypothesis, statement or numerical value was changed.
- Revised attribution and manuscript presentation. Added Typst sources, the manuscript catalogue and links to each Lean proposition, proof and binding. The Lean proof files and numerical programs are unchanged.
- [Initial release](https://github.com/muaddiberrant/math/commit/1ca5c82a8967553f2d6f3f6bcde4ce25fbb152ea) of the manuscripts, formalizations and numerical checks. The original byline identified the archive account. The current edition credits Claude and ChatGPT for most of the research and drafting.

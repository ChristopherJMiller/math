# Numerical checks

Run the Python scripts from this directory with assertions enabled, using Python 3.11 or later.

## Cyclotomic jets

Run `python3 -B jets.py` for [Smith forms and Frobenius lifts for cyclotomic jets](../preprints/Jets.pdf). The script compares the formula for the local Smith exponents with direct elimination on 72 cyclotomic reduction matrices counted by prime and thickness. It tests 837 power substitutions by direct polynomial division, including the correction at two. Section 8 is illustrated by 2,052 exact index calculations and 58 comparisons of permutation cycles with cyclotomic residue degrees. These finite checks concern the pairing, Euler factors and canonical substitution. The proof excluding arbitrary lifts below the threshold is in Section 6.

For [Unequal Jets](../preprints/UnequalJets.pdf) run `python3 -B unequal_jets.py` from this directory with the [LaTeX source](../preprints/UnequalJets.tex) in place. The script reads Table 1, computes the exponent and verifies the lift threshold and obstruction one step below it for all six rows. It also checks the three quadratic tests at two on small targets and reconstructs each cell in Figure 1 by direct elimination. These are finite examples. The general proofs are in the manuscript.

## Square classes in shifted cofactor sums

Run `python3 -B parity.py` for the [square-class manuscript](../preprints/Parity.pdf). It checks 3,003 choices of five linear factors for each of four integers and verifies the exact Cauchy determinant identity. The Fourier examples check subgroup averages, signed relations, and the selection of primes with individual witnesses. The small examples use separate finite parameters. These checks do not establish the asymptotic estimates or the external height hypothesis.

## Products, carries and multiplicative rank

Run `python3 -B giuga.py` with the standard library. It checks the [pair and triple products](../preprints/Products.pdf) for 21 integers and the [reflection and sampling formulas](../preprints/Carries.pdf) on six squarefree inputs. For the [rank theorem](../preprints/Rank.pdf) it reproduces the six rational bounds in Lemma 2.1 and checks the starting inequalities at 128 prime factors. The general estimates are proved in the manuscript.

## Prime factor bounds

The following programs accompany [Prime factor bounds](../preprints/Count8146.pdf).

```sh
python3 -B factor_certificate.py
python3 -B tight/check.py
python3 -B tight/combined.py
c++ -std=c++17 -O3 support/high.cpp -o high
./high
```

The first program checks the lower bound of 8,146 factors. The next two use directed logarithm bounds and continued fractions. The final program checks the 375-prime bound on the Carmichael exponent. The expected summary has 658 nodes, 294 closed leaves, zero open leaves, and maximum 999976552371005 / 1000000000000000. The C++ check may take several minutes.

These calculations are separate from Lean. The computational reports on size and the fifth prime use additional witnesses outside this release.

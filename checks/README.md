# Numerical checks

These are the public computational supplements to [Prime factor bounds](../preprints/Count8146.pdf). Run the Python scripts from this directory with assertions enabled, using Python 3.11 or later.

```sh
python3 -B factor_certificate.py
python3 -B tight/check.py
python3 -B tight/combined.py
c++ -std=c++17 -O3 support/high.cpp -o high
./high
```

The first program checks the lower bound of 8,146 factors. The next two use directed logarithm bounds and continued fractions. The final program checks the 375-prime bound on the Carmichael exponent. The expected summary has 658 nodes, 294 closed leaves, zero open leaves, and maximum 999976552371005 / 1000000000000000. The C++ check may take several minutes.

These calculations are separate from Lean. The computational reports on size and the fifth prime use additional witnesses outside this release.

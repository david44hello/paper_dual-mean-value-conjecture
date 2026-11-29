# Comparing the Lean statements

The challenge states all 51 proved and conditional declarations of `DualSmale.Paper` (48 proved unconditionally from Lean's three standard axioms alone—including Theorem 1.3, Proposition 2.4, Proposition 3.1, Theorem 1.2 Part 1, and Theorem 1.2 Part 2(b) weak-subsequence rigidity—and 3 conditional variants proved given `DualSmale.Background.Section2ConformalHeightFact`). Each challenge theorem has an open proof. The solution in `lean/` supplies the proofs. The comparison permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The three remaining open full-paper targets listed in `lean/OPEN_ROWS.txt` (`thm_1_1_large_degree`, `thm_1_2_rigidity_full_sequence`, and `prop_5_1_bounded_spread`) are omitted from the comparator roster.

To run the comparison on Linux with Git, elan, and bubblewrap, start at the root of the checked-out repository.

```sh
set -eu
comparison_dir=$(mktemp -d)
git archive HEAD:lean | tar -xf - -C "$comparison_dir"
cp -R comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$comparison_dir/"
cd "$comparison_dir"
lake exe cache get
lake --no-cache comparator --config=comparator.json --paranoid
```

Lake compares the declarations and checks the solution. A successful run ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

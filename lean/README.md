# Coupling on a finite product

[Coupling.lean](Coupling.lean) verifies the coupling step of [Lemma 2](../dense-matchings.pdf). The theorem `fibers` uses finite alphabets and positive cell masses. It needs only pairwise independence between indicators for different coordinates. The product distribution supplies that hypothesis. The load bound must hold on each cell and the product of the number of coordinates with the load bound must be strictly below one.

For r ≥ 1 coordinates, 0 ≤ W ≤ 1 and load bound B with rB < 1, the result gives 0 ≤ g ≤ r/(1−B). The density f = (1−W)g satisfies E[f] = 1 and E[f²] ≤ (1−rB+rE[W])/(1−rB+(r−1)E[W]).

The proof constructs a nonnegative density with the prescribed marginals. With the weight W equal to the indicator of an illegal tuple, the density vanishes on illegal tuples. Passing from a degree condition to the required loads, projecting the coupling, handling the cutoff and counting matchings all remain on paper.

## Reproduce the check

Run these commands here with Elan and Git installed.

```sh
lake update
lake exe cache get
lake env bash check.sh
```

AI agents developed and checked this supplement under Sinity’s direction. No independent human review is claimed.

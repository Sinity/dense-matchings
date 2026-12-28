# The sharp third-side threshold for fractionally balanced tripartite matchings

[Preprint](rainbow.pdf) · [LaTeX](rainbow.tex) · [Lean proof of the threshold](Rainbow.lean)

Use Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The adjacent [Lake project](../lean/lakefile.toml) pins these inputs. From that project with Mathlib available run `lake env bash ../rainbow/check.sh`. The script compiles a fresh module, prints all 54 theorem statements and checks their axiom reports against propext, Classical.choice and Quot.sound.

## What Lean proves

The main declaration `Rainbow.rainbow` proves [Conjecture 1.10](https://arxiv.org/pdf/2011.01053v2#page=4) and covers every larger third side. The three parts are labelled by Fin n, Fin n and Fin k. A predicate H specifies the allowed triples. The array in `Balanced` has nonnegative real weights supported on H, positive total and constant weighted degree on each side. The three constants may differ. The conclusion `HasMatching` gives a permutation of the columns and an injective colour choice, with an allowed triple in every row.

| Declaration | What is checked |
|---|---|
| `normalize`, `margins` | Rescale to unit colour sums and derive the two strict inequalities used in the proof. |
| `capacity_threshold` | For colours of capacity at most one, a common row and column sum above 5/3 when n = 4 or above (n − 1)/2 when n ≥ 5 suffices. |
| `sharp` | At k = n(n − 1)/2, for every n ≥ 4, a simple example has degrees n − 1, n − 1 and 2, and no matching covering all rows. On each allowed triple the weight is one. Off the support it is zero by nonnegativity and the support condition. |
| `near` | At or above that boundary, at least n − 1 rows can always be matched. Add one new colour with weight 1/n in each diagonal cell after normalization, apply the threshold, then discard its entry if used. |

The formal argument takes a different route through Section 2. `blockedCost` uses assignment decomposition. In `rank_or_shrink` and `reduce`, linear dependence permits reduction to smaller support while preserving the lower bound on the common margin. A colour on a single surviving entry can be treated as private. `finish` and `extend_two` complete the reserved matching using the residual square. The proof needs no hypothesis that an optimum or a decomposition has been supplied by the caller.

Coverage of the edition is partial. The classification of reduced optima in Section 5 and the interval construction in Section 6 have written proofs. The formal proof does not verify each intermediate claim about the linear program in the paper.

## Simple regular examples in version 2

Section 6 answers the question left open in [version 1](https://github.com/Sinity/dense-matchings/tree/6f48519519e1fb512b80467e8aaf30a3b2bcbe66/rainbow). For every n ≥ 14 there are counterexamples at every integer m from 2n−1 through ⌊(n+1)²/8⌋. This is a written construction. It does not settle all smaller orders or require monotonicity.

Run `python3 -IB simple.py` from this folder. The script checks the degrees and simplicity of [378 triples](14-14-27.tsv) in zero-based row, column, colour order. It finds 324 supported permutations, each with a forced repeated colour, and a matching of size 13. It also checks the degrees and absence of duplicate triples for 10,456 parameter choices through n = 32. The finite computations illustrate the proof. They do not establish the infinite family.

AI systems developed and checked this supplement under Sinity’s direction.

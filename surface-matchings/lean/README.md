# Prescribed permanents and perfect matchings on surfaces · Lean proofs

Sinity · Companion to §§3–4 of *Prescribed permanents and perfect matchings on surfaces* (29 December 2026).

## Replay

From this directory, with the official Lean 4.37.1 release on PATH, run

```sh
bash build.sh
```

This directory stands alone. The toolchain file selects `leanprover/lean4:v4.37.1` for elan. The script checks the Lean commit `6be762c4573d467cf3159beda61a8e74cc269a36`. Only bundled Std, Bash and ordinary Unix tools (including mktemp, grep, tee and awk) are needed. With that toolchain installed, replay works offline. There is no Lake or Mathlib dependency.

Each of the 21 modules is checked once with warnings fatal. The script replaces `LEAN_PATH` with a fresh temporary directory, prints statements and axiom dependencies, and removes the build products on exit. The final line reports 125 declarations checked. The public theorems use only subsets of `propext`, `Classical.choice` and `Quot.sound`. Both dense endpoints and the iterated constructions use all three. `Powers.seed_count` uses just `propext` and `Quot.sound`. The finite certificates use kernel reduction.

## The finite theorem

[Matrix.lean](Matrix.lean), **`BinaryMatrix.dense_matrix`**. For every positive integer $N$, take the least **positive** $s$ with $N\le s!$ and the integer $b$ with $2^b\le s<2^{b+1}$. There exists a Boolean matrix on $\mathrm{Fin}(t)\times\mathrm{Fin}(t)$ of permanent $N$ with $E$ ones and $t^2-E$ zeros, where

$$
s\le t\le s+18b,\qquad t^2-E\le39bt,\qquad t^2-E\le741sb.
$$

At $N=1$ the witness is a single one. In general, $b\le\log_2 s$ gives the bounds with 22 and 41 in Theorem 4.1. The real-log comparison and asymptotic notation are written steps. The proof uses a different choice of block from the paper. Neither the selection of a maximal affordable block nor the specific output of a Python program is asserted here.

* [Matching.lean](Matching.lean) treats a simple bipartite graph as a relation. A perfect matching is a subrelation giving every row and every column a unique partner. `Count` uses an exhaustive list without repetitions. `Dense.dense_realization` in [Prescribed.lean](Prescribed.lean) counts both sides, edges, nonedges and all perfect matchings on the same graph.
* [Matrix.lean](Matrix.lean) defines the permanent separately as a sum of products. It enumerates all functions on the indices and retains precisely the bijections, once each. `permanent_spec` proves that this sum counts perfect matching relations under any two bijective labellings. `matrix_of_graph` transfers the cell counts with those same labels. The enumeration is a mathematical definition and can be very slow on large inputs.
* [PathGap](PathGap.lean) and [FactGap](FactGap.lean) prove the path difference identity and factorial bounds. [Weights](Weights.lean), [Triangle](Triangle.lean), [Block](Block.lean) and [BlockJoin](BlockJoin.lean) exchange reserved copies and encode the weights in binary. [GraphRecord](GraphRecord.lean) proves that the resulting records correspond bijectively to the unrestricted perfect matchings.
* [Reserve](Reserve.lean) and [Selection](Selection.lean) choose $m=2\lfloor(s-6)/2\rfloor$ when $s\ge10$. Below that threshold a single weight suffices, with a special single edge at $s=1$ for zero error. [Rectangle](Rectangle.lean) and [OrderBound](OrderBound.lean) control the missing entries and the factorial obstruction.

## Components of the surface construction

| File | Result |
| --- | --- |
| [Seed](Seed.lean) and [Powers](Powers.lean) | `Powers.seed_count` counts 32 matchings on five vertices per side. `rotation` verifies reciprocal neighbour orders and the partition of 40 darts into ten simple four-cycles. `hubs` gives a spanning double star. |
| [Twin](Twin.lean) | `Powers.twin_count` doubles the count at any chosen column. The new row has exactly two neighbours and becomes the next marked column after transposition. |
| [Family](Family.lean) | `Powers.from_edge` gives size $n+1$ per side and $2^n$ matchings for every $n\ge0$. `from_seed` gives size $5+k$ and $2^{5+k}$ matchings for every $k\ge0$. `all_powers` switches at $n=5$. |
| [Check](Check.lean), [Checks](Checks.lean) and [Audit](Audit.lean) | Specializations, axiom checks and boundary tests, including the empty permanent and the seed's matrix permanent on the printed labels. |

The seed rotation is a finite combinatorial certificate. Realizing it on a surface, preserving the embedding during doubling, minimum genus, optimality, interpolation, asymptotics and the full statements of Theorems 1.1 and 1.2 remain outside these proofs.

## Sources and credits

The motivating question is [Turbo, MathOverflow 273408](https://mathoverflow.net/questions/273408), with comments by Fedor Petrov. The seed data and construction are given in §3 of the paper. Section 4 discusses the path comparison of [Brualdi, Goldwasser and Michael](https://doi.org/10.1016/0097-3165(88)90019-2) and the binary construction of [Brualdi and Newman](https://doi.org/10.6028/jres.069b.018) in the simultaneous row form of [Shitov, Definition 17 and Theorem 18](https://doi.org/10.13140/RG.2.2.24021.69606). The required case is proved here. Some source comments refer to an earlier draft on powers of two.

AI systems developed and checked the arguments, formalization and text under Sinity’s direction. No independent human review or claim of priority. Code under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0), text under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

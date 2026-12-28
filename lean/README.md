# Lean proof of the theorem on hypergraphs of large minimum degree

`DenseMatchings.main` is Theorem 1 of *The number of perfect matchings in hypergraphs of large minimum degree*, which is Theorem 1.1 of *How many perfect matchings? Comparison with the random count*. It is proved in full and without further assumptions. `Statement.lean` has the definitions and `Audit.lean` repeats the statements.

| Declaration | Content |
|---|---|
| `main` | the theorem: 1 ≤ d < k/2, r = ⌈k/d⌉ and 1 − 1/r ≤ p ≤ 1 |
| `plain` | the same with notions of Mathlib only |
| `above` | both assertions for all 1 ≤ d < k and p > 1 − 1/r |
| `lower_uniform`, `uniform` | an error that does not depend on p |
| `below` | a bound for p slightly below 1 − 1/r |
| `Coupling.fibers` | the coupling lemma, as published before |

The proof does not use the theorems of Kwan, Safavi and Wang or of Kühn, Osthus and Townsend, which the short written proof cites. It combines a random greedy process with weights, as in the work of Cuckler and Kahn and of Kwan, Safavi and Wang, with absorption after Hàn, Person and Schacht.

| Files | Step |
|---|---|
| `Words`, `Select`, `Moments`, `Spread`, `Fill`, `Count`, `Rate` | random selection of disjoint ordered edges and the count of its outcomes |
| `Coupling`, `Blocks`, `Law`, `Strict`, `Degree`, `Supply` | laws on ordered edges from the coupling |
| `Swap`, `Parts`, `Good`, `Rich`, `Half`, `Lower` | absorption of the last vertices, lower bound for the number of perfect matchings |
| `Stable`, `Slack`, `End` | laws at p = 1 − 1/r and slightly below |
| `Random` | hypergraphs with few perfect matchings |
| `Statement`, `Reform`, `Range`, `Main`, `Plain`, `Further` | definitions, reformulations and results |

`Coupling.fibers` is about r ≥ 1 finite alphabets with positive cell masses and a function 0 ≤ W ≤ 1 whose mean on every cell is at most B, where rB < 1. It needs only pairwise independence of the indicators for different coordinates. It gives a function 0 ≤ g ≤ r/(1 − B) such that f = (1 − W)g keeps the laws of all coordinates and E f² ≤ (1 − rB + rE W)/(1 − rB + (r − 1)E W).

## Check

Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. In this directory, with Elan and Git installed:

```
lake update
lake exe cache get
lake env bash check.sh
```

The script checks the versions and the hashes, compiles all modules from a fresh temporary directory, looks for placeholders and compares the axiom reports. It takes about two minutes. With `KERNEL=1` in front, `leanchecker` also checks every declaration again, which takes two more minutes and up to 10 GB of memory. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. `REPLAY.txt` is the log of a run.

AI systems developed the proof and the text under Sinity's direction. There has been no independent human review. Code under Apache 2.0.

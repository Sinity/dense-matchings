# The sharp third-side threshold for fractionally balanced tripartite matchings

[Preprint](rainbow.pdf) · [LaTeX](rainbow.tex) · [Partial Lean proof](Rainbow.lean)

Use Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The adjacent [Lake project](../lean/lakefile.toml) pins these inputs. From that project with Mathlib available run `lake env bash ../rainbow/check.sh`. The script compiles a fresh module, prints the four statements and checks their axiom reports against propext, Classical.choice and Quot.sound.

| Declaration | What is checked |
|---|---|
| `Rainbow.margins` | For n ≥ 4, k > n(n − 1)/2 and n·a ≥ k imply 2a > n − 1 and 3a > n + 1. In particular n = 4 and k = 7 give a ≥ 7/4. |
| `Rainbow.terminal` | Given the rank bound, the active colour bound and the mass bound on uncovered rows, the counts must be s = n − 2 and m = n. It also gives the three inequalities used on the remaining square. |
| `Rainbow.pair` | If two opposite cells cannot supply distinct colours of positive weight and their masses differ by at most one, their combined mass is at most one under the colour capacities. |
| `Rainbow.square` | Write the four cell functions in row order as x, y, z, w. Given the margin and mass estimates in Section 3 and unit capacities, some opposite pair admits distinct colours. |

The full matching theorem remains a written proof. In particular this file does not construct an optimal array, derive the rank and mass bounds, or lift a choice of two colours to a matching. The boundary construction and classification of a reduced optimum also remain on paper.

AI systems developed and checked this supplement under Sinity’s direction.

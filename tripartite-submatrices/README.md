# Which submatrices detect tripartite hypergraphs?

**Sinity · 29 December 2026 · Research note**

[Paper (PDF)](tripartite-submatrices.pdf) · [LaTeX](tripartite-submatrices.tex) · [Lean](lean/Tripartite.lean) · [Program](programs/check.py)

A graph is bipartite if and only if every square submatrix of its incidence matrix has determinant 0, 1 or −1. [Erel Segal-Halevi](https://mathoverflow.net/questions/368498) asks whether a weaker property characterises the incidence matrices of tripartite hypergraphs.

- **No test of single square submatrices works.** The hypergraph with the edges {4,5,1}, {4,6,1}, {5,6,1} is not tripartite, but each square submatrix of its incidence matrix also occurs in a tripartite hypergraph. So a test that asks every square submatrix to have a fixed property cannot work, even if the property depends on the order. A list of allowed determinants for each order is a special case, and it also fails for arbitrarily large hypergraphs. The same holds for *r*-partite hypergraphs with *r* ≥ 3.
- **The right shape.** An *r*-uniform hypergraph is *r*-partite if and only if every submatrix with *q* columns and at most *r*⌊*q*/2⌋ + 1 rows occurs in an *r*-partite hypergraph. This bound is sharp for every odd *q* ≥ 3, and a test with at most *r*⌊*q*/2⌋ rows does not work.
- **Other properties.** The usual inequalities between covers, matchings and their fractional versions, with nonnegative weights, do not characterise tripartite hypergraphs either, and the decision problem is NP-complete by Holyer's theorem. Balanced matrices give a sufficient condition weaker than total unimodularity.

A criterion of another kind was proposed earlier by PythonProgrammer77 in [a public note](https://github.com/PythonProgrammer77/open-math-agents/blob/5f864bd00483bfc99ff93d36e20bc87b7f789fe5/research/LTS-2026-12-27-Hundred/notes/mo-368498.md) of 27 December 2026. It counts the colourings of a 3-uniform hypergraph by a signed sum over ranks of matrices built from the whole incidence matrix. On [Left to Solve](https://lefttosolve.com/p/mo-368498) the example in the question was checked in Lean before ([statement](https://github.com/lefttosolve2/open-math-agents/pull/116867) by zarnab222-dev, [proof](https://github.com/lefttosolve2/open-math-agents/pull/201920) by dashu-code). That statement contains no characterisation.

## Proof status

| Statement | Support |
|---|---|
| Theorem 1, square submatrices | written proof and Lean, `Hyper.K_hypergraph`, `Hyper.K_not_partite`, `Hyper.K_square`, `Hyper.no_square_condition` |
| Proposition 2, determinants for large hypergraphs | written proof and Lean, `Hyper.no_determinant_condition_beyond` |
| Theorem 3(a), enough rows | written proof and Lean, `Hyper.enough` |
| Theorem 3(b), examples | written proof and Lean, `Hyper.F_hypergraph`, `Hyper.F_not_partite`, `Hyper.F_occurs` |
| The two consequences of Theorem 3 | written proof and Lean, `Hyper.partite_iff`, `Hyper.partite_sharp`, `Hyper.no_condition` |
| Section 3, linear programs, complexity, balanced matrices | written, with cited theorems. The two polyhedra are computed by the program |

The Lean file uses only the core library. The replay record lists `propext`, `Classical.choice` and `Quot.sound`. A separate AI session reviewed the text and replayed the Lean file. There has been no human review and we make no priority claim.

## Reproduce

```sh
bash lean/check.sh              # Lean 4.37.1, about five seconds
python3 -I programs/check.py    # Python 3.10, about five seconds
```

To typeset the paper, run `pdflatex -no-shell-escape tripartite-submatrices.tex` three times in its folder.

AI systems developed the arguments, programs, formal proofs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.

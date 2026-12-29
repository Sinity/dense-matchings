# How many perfect matchings? Comparison with the random count

**Sinity · 29 December 2026 · Research preprint**

[Paper (PDF)](perfect-matchings.pdf) · [LaTeX](perfect-matchings.tex) · [Programs](programs/) · [Lean](../lean/)

If a random fraction *p* of all possible edges is present, a graph or hypergraph has on average *p*^*N* times as many perfect matchings as the complete one, where *N* is the number of edges in a matching. How far can other graphs be from this number?

- **Large minimum degree** (Theorem 1.1). Let 1 ≤ *d* < *k*/2 and *r* = ⌈*k*/*d*⌉. If every *d* vertices of a *k*-uniform hypergraph lie in at least a fraction *p* ≥ 1 − 1/*r* of the possible edges, there are at least (*p* − o(1))^*N* times as many perfect matchings as in the complete hypergraph, and more if the density exceeds *p*.
- **No three-by-three biclique** (Theorem 1.2). Graphs on 2*n* vertices without *K*₃,₃ have at most ((1 + o(1)) (2*n*)^(2/3)/e)^*n* perfect matchings, and this is attained. The question is [MathOverflow 410663](https://mathoverflow.net/questions/410663). Such graphs near this number, or near the largest number of edges, are sparse quasirandom (Theorem 4.2 and Corollary 4.3).
- **Matchings that share no edges** (Theorem 1.3). For large edges the bound by the degree is nearly attained. This treats the large-edge regime of [MathOverflow 347793](https://mathoverflow.net/questions/347793).
- **Random bipartite graphs** (Theorem 1.4 and Corollary 1.5). With a given number of edges, an isolated vertex is essentially the only way to have far fewer perfect matchings than expected. This includes [MathOverflow 236424](https://mathoverflow.net/questions/236424), which alireza-karimi had [answered before in Lean](https://lefttosolve.com/p/mo-236424).
- **Random matrices of zeros and ones** (Theorems 1.6 and 1.7). The permanent has a lognormal law with an explicit rate, and its leading binary digits have no limiting distribution. This answers [MathOverflow 392768](https://mathoverflow.net/questions/392768) in the asymptotic sense. The lower bound asked for there was [proved before in Lean](https://lefttosolve.com/p/mo-392768) by alireza-karimi, and [Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/issues/355937) noted that it follows from a limit theorem of Janson (1994).

Nothing is claimed in Theorem 1.1 for *p* below 1 − 1/*r*. The Lean files also contain a weaker bound slightly below this value.

This paper replaces five earlier papers and notes. Their files stay in place.

| Earlier paper | Now |
| --- | --- |
| [*The number of perfect matchings in hypergraphs of large minimum degree*](../dense-matchings.pdf) | Theorem 1.1, Section 3 |
| [*Counting perfect matchings without a three-by-three biclique*](../biclique/biclique.pdf) | Theorem 1.2, Section 4 |
| [*Perfect matchings that share no edges*](../isolated/isolated.pdf) | Theorem 1.3, Section 5 |
| [*Few perfect matchings under an edge cap*](../few/few.pdf) | Corollary 1.5, which follows from the stronger Theorem 1.4 |
| [*The dyadic phase of a random permanent*](../dyadic/dyadic.pdf) | Theorem 1.7(a), Section 7 |

## What was known

[Gvozdić](https://arxiv.org/abs/2608.19345) introduced counting thresholds and proved the lower bound of Theorem 1.1 for *d* | *k* and *p* strictly above the cutoff. [Kwan, Safavi and Wang](https://arxiv.org/abs/2408.09589) reduced the count to an entropy and settled *d* ≥ *k*/2. The upper bound of Theorem 1.2 follows the comments on the MathOverflow question. The paper gives exact references for all parts.

## What Lean proves

[`DenseMatchings.main`](../lean/DenseMatchings/Main.lean) is Theorem 1.1, in full and without further assumptions. The definitions are in [`Statement.lean`](../lean/DenseMatchings/Statement.lean), and [`plain`](../lean/DenseMatchings/Plain.lean) states the theorem in terms of Mathlib only. The formal proof does not use the published theorems of Kwan, Safavi and Wang and of Kühn, Osthus and Townsend. It also gives both assertions above the cutoff for all *d* < *k*, an error that does not depend on *p*, and a weaker bound slightly below the cutoff (`above`, `uniform`, `lower_uniform` and `below`). [`Coupling.fibers`](../lean/Coupling.lean) is the coupling lemma (Lemma 3.1) for finite spaces.

**The proof of Theorem 1.1 in Sections 3.1 to 3.5 and the proofs of all other theorems are written and not in Lean.** The proof in Sections 3.1 to 3.5 uses the two published theorems.

Separate AI sessions of the same model family reviewed this paper. One read the whole first edition and tested its steps with a program of its own. Another derived Section 3.6 again line by line, compared the Lean statements with Theorem 1.1 and Proposition 3.2, rebuilt all Lean files and checked their axioms. It also derived Section 4.3 again and tested its inequalities with a program of its own. There was no human review, and we make no claim of priority.

## Reproduce

From the root of the repository, with Python 3.10 or later and no packages:

```sh
for f in dense biclique isolated tail permanent stability; do python3 -I -B perfect-matchings/programs/$f.py; done
```

This takes a few seconds. No proof depends on these programs. To typeset the paper, run `pdflatex perfect-matchings.tex` three times in this folder.

AI systems developed the arguments, programs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under [Apache 2.0](../LICENSE).

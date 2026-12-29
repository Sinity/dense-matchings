# Counting perfect matchings

**Sinity · Research preprints**

| Paper | Contents |
| --- | --- |
| [How many perfect matchings? Comparison with the random count](perfect-matchings/) ([PDF](perfect-matchings/perfect-matchings.pdf)) | Hypergraphs of large minimum degree have at least about as many perfect matchings as random ones, and graphs without *K*₃,₃ at most about as many. Graphs without *K*₃,₃ that come close to this number are sparse quasirandom. Also matchings that share no edges, random bipartite graphs with few matchings, and the permanent of random 0-1 matrices. The theorem on hypergraphs is [proved in Lean](lean/). |
| [Domino tilings of bent strips and Latin squares with several symbols in a cell](bent-strips/) ([PDF](bent-strips/bent-strips.pdf)) | Three equal squares have fewer domino tilings as an L than as a straight strip, and the paper finds how fast the ratio falls. Also the number of square arrays with *k* symbols in each cell, and of the permutation matrices below an integer matrix. Written proofs, no Lean. |
| [Perfect matchings in random graphs and in cubic graphs, and edge colourings](matchings-and-factors/) ([PDF](matchings-and-factors/matchings-and-factors.pdf)) | The exact asymptotics of a sum in the proof of Erdős and Rényi that a random graph has a perfect matching. Cubic graphs in which the complements of all perfect matchings have the same cycle lengths. Partitions into vertex covers are exponentially fewer than edge colourings of a regular bipartite graph. Written proofs, no Lean. |
| [Prescribed permanents and perfect matchings on surfaces](surface-matchings/) ([PDF](surface-matchings/surface-matchings.pdf)) | The smallest bipartite graphs with exactly 2ⁿ perfect matchings. They have *n* + 1 vertices on each side in the plane and, for *n* ≥ 5, *n* on the torus. For growing *n* the paper finds the asymptotic size for every genus. The proof uses a nearly full zero-one matrix with any given positive permanent. [Lean](surface-matchings/lean/) proves the finite theorem on these matrices and two counting steps. Everything about surfaces and growth has written proofs. |
| [Which submatrices detect tripartite hypergraphs?](tripartite-submatrices/) ([PDF](tripartite-submatrices/tripartite-submatrices.pdf)) | A graph is bipartite if and only if all square submatrices of its incidence matrix have determinant 0, 1 or −1. For tripartite hypergraphs no fixed test of single square submatrices works. The paper gives a shape of submatrices that does, with a sharp number of rows for every odd number of columns. The main results are [proved in Lean](tripartite-submatrices/lean/). |
| [Fractionally balanced tripartite matchings](rainbow/) ([PDF](rainbow/rainbow.pdf)) | Conjecture 1.10 of Aharoni and coauthors on matchings in weighted three-partite hypergraphs. |

The first paper replaces five earlier ones. Their files stay in place, and the sections below describe them:
[large minimum degree](#large-minimum-degree-first-edition), [the dyadic phase](#the-dyadic-phase-of-a-random-permanent),
[an edge cap](#few-perfect-matchings-under-an-edge-cap), [matchings that share no edges](#perfect-matchings-that-share-no-edges) and
[no three-by-three biclique](#counting-perfect-matchings-without-a-three-by-three-biclique).

## Fractionally balanced tripartite matchings

[Preprint](rainbow/rainbow.pdf) · [LaTeX](rainbow/rainbow.tex)

For sides of sizes n, n and k with n ≥ 4, suppose that nonnegative edge weights of positive total give equal weighted degrees within each side. If k > n(n − 1)/2, there is a matching of size n. This proves [Conjecture 1.10 of Aharoni and coauthors](https://arxiv.org/html/2011.01053v2#S1) and covers every larger third side. The boundary example has equal edge weights. Section 5 describes a reduced optimum. The simple unweighted question at 2n − 1 for n ≥ 5 remains separate.

AI systems developed and checked the written proof under Sinity’s direction. No human peer review or priority claim. Build with three pdfLaTeX runs in the paper directory using TeX Live 2025.

# Earlier papers

## Large minimum degree, first edition

**27 December 2026.** Now Theorem 1.1 of [the new paper](perfect-matchings/).

[Paper (PDF)](dense-matchings.pdf) · [LaTeX](dense-matchings.tex) · [Exact finite checks](check.py)

A perfect matching of a $k$-uniform hypergraph splits its vertices into edges. Suppose every $d$ vertices lie in at least a fraction $p$ of all possible edges. How few perfect matchings can there be?

**Theorem.** Let $1\le d<k/2$, $r=\lceil k/d\rceil$ and $1-1/r\le p\le1$ be fixed, and let $n$ run through the multiples of $k$. The minimum number of perfect matchings in such a hypergraph on $n$ vertices is $(p+o(1))^{n/k}$ times their number in the complete $k$-uniform hypergraph. This is the count expected in a random hypergraph of density $p$. If $p>1-1/r$ and a hypergraph has edge density $\rho$, then its count is at least $(q-o(1))^{n/k}$ times the complete one, where

$$q=p+\frac{(1-r(1-p))(\rho-p)}{1-r(\rho-p)}.$$

For example, the cutoff is $2/3$ for triples with $d=1$, and also for $k=5$, $d=2$.

### What was known

[Gvozdić](https://arxiv.org/abs/2608.19345) (August 2026) introduced counting thresholds and proved the lower bound for $d\mid k$ and $p$ strictly above the cutoff. In particular the strict range for triples is his. New here are values of $d$ that do not divide $k$, the cutoff itself, and the gain from extra edge density. [Kwan, Safavi and Wang](https://arxiv.org/abs/2408.09589) proved the theorem that reduces the count to an entropy, and settled $d\ge k/2$. The question goes back to [Ferber, Hardiman and Mond](https://arxiv.org/abs/2110.15475). The paper gives exact references.

### Scope

The proof in this edition is a written argument that uses the cited theorems. Of its steps [Lean](lean/) verifies the coupling in Lemma 2. The theorem itself is now proved in Lean in full, by another proof that does not use the cited theorems. This edition claims nothing below the cutoff. We make no claim of priority.

`python3 -I -B check.py` uses only the standard library and takes under a second. It solves the coupling equations of Lemma 2 exactly in 60 random cases with unequal block sizes, and carries out the repair at the cutoff on a hypergraph with twelve vertices. These checks illustrate the proof and do not replace it.

To typeset the paper, run `pdflatex -halt-on-error dense-matchings.tex` three times.

AI systems developed the argument, the program and the text under Sinity's direction. There has been no independent human review. Code is released under [Apache 2.0](LICENSE), text under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## The dyadic phase of a random permanent

This note is now Theorem 1.7(a) of [the new paper](perfect-matchings/).

[Preprint](dyadic/dyadic.pdf) · [LaTeX](dyadic/dyadic.tex) · [Exact checks](dyadic/check.py)

For fixed 1 < b < a < 2, count the zero-one matrices whose permanent lies in some interval [b·2ᵐ, a·2ᵐ]. The fraction stays bounded away from zero for all sufficiently large sizes but does not converge. The paper describes its full set of subsequential limits and gives an absolute error of order n⁻¹ᐟ³. This answers both parts of [MathOverflow 392768](https://mathoverflow.net/questions/392768) in the asymptotic sense. No positive bound can hold at every size. The underlying lognormal limit is classical.

Run `python3 -IB dyadic/check.py` from the repository root with Python 3.10 or later. It checks the conditional first and second moments for every positive row-size profile through size four, the variance estimate on selected larger profiles, and a sample dyadic interval by enumeration. To rebuild the PDF, run `pdflatex -halt-on-error dyadic.tex` three times in the paper directory with TeX Live 2025.

Written proof, no Lean verification. AI systems developed and checked this note under Sinity’s direction. No human peer review or priority claim. Code under Apache 2.0 and text under CC BY 4.0.

## Few perfect matchings under an edge cap

This note is now Corollary 1.5, a consequence of the stronger Theorem 1.4, in [the new paper](perfect-matchings/).

[Preprint](few/few.pdf) · [LaTeX](few/few.tex) · [Exact checks](few/check.py)

Fix two labelled sides of size n. Count each simple graph with at most m edges once. The fraction with at most n^α perfect matchings, for any fixed α > 0, is asymptotic to the fraction with an isolated vertex. The estimate has relative error tending to zero uniformly in m, even for an exponentially small fraction. This includes the power caps in [MathOverflow 236424](https://mathoverflow.net/questions/236424) under the stated labelling convention. The classical existence threshold for a fixed number of edges is due to Erdős and Rényi.

Run `python3 -IB few/check.py` from the repository root with Python 3.10 or later. This enumerates every graph through n = 4 at α = 1 and checks a stronger discrete form of the counting bound through n = 8. To rebuild the PDF, run `pdflatex -halt-on-error few.tex` three times in the paper directory with TeX Live 2025.

Written proof, no Lean verification. AI systems developed and checked this note under Sinity’s direction. No human peer review or priority claim. Code under Apache 2.0 and text under CC BY 4.0.

## Perfect matchings that share no edges

This note is now Theorem 1.3 of [the new paper](perfect-matchings/).

[Preprint](isolated/isolated.pdf) · [LaTeX](isolated/isolated.tex) · [Exact checks](isolated/check.py)

Every edge must belong to at most one perfect matching, including any matching formed by mixing edges of the intended ones. With k ≥ 3 edges of size r per matching and r − 1 ≥ 32 log(2k), the maximum number of perfect matchings is within a factor exp(O(√r log k)) of the degree bound. This addresses the large-edge regime of [MathOverflow 347793](https://mathoverflow.net/questions/347793). The exact maximum remains open in general. The ordered partition method and the fixed-k rate have precedents in [Vrana and Christandl, Theorem 11](https://arxiv.org/pdf/1310.3244#page=9).

Run `python3 -IB isolated/check.py` from the repository root with Python 3.10 or later. It checks all 2520 ordered partitions in 120 small illustrative filters, then the collision bound at 36 parameter pairs in the theorem’s range. To rebuild the PDF, run `pdflatex -halt-on-error isolated.tex` three times in the paper directory with TeX Live 2025.

Written proof, no Lean verification. AI systems developed and checked this note under Sinity’s direction. No human peer review or priority claim. Code under Apache 2.0 and text under CC BY 4.0.

## Counting perfect matchings without a three-by-three biclique

This note is now Theorem 1.2 of [the new paper](perfect-matchings/).

[Preprint](biclique/biclique.pdf) · [LaTeX](biclique/biclique.tex) · [Exact checks](biclique/check.py)

For simple graphs on 2n vertices with no K₃,₃ subgraph, the nth root of the maximum number of perfect matchings is asymptotic to (2n)^(2/3)/e. The upper bound follows the approach in the comments on [MathOverflow 410663](https://mathoverflow.net/questions/410663). For the lower bound we count matchings across many balanced cuts of one induced subgraph of Brown’s graph.

Run `python3 -IB biclique/check.py` from the repository root with Python 3.10 or later. It checks all graphs on two, four and six vertices and the sphere construction at five primes. To rebuild the PDF, run `pdflatex -halt-on-error biclique.tex` three times in the paper directory with TeX Live 2025.

Written proof, no Lean verification. AI systems developed and checked this note under Sinity’s direction. No human peer review or priority claim. Code under Apache 2.0 and text under CC BY 4.0.

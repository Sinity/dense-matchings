# Prescribed permanents and perfect matchings on surfaces

**Sinity · 29 December 2026 · Research preprint**

[Paper (PDF)](surface-matchings.pdf) · [LaTeX](surface-matchings.tex) · [Programs](programs/)

[Turbo’s question on MathOverflow](https://mathoverflow.net/questions/273408) asks how small a bipartite graph with exactly $2^n$ perfect matchings can be. Size means the number of vertices on **each** side. Graphs are finite and simple, may be disconnected, and have positive size. Write $T(n,g)$ for the least size with orientable genus at most $g$ and $T_{=}(n,g)$ for the least size with minimum orientable genus exactly $g$.

- **Plane and torus (Theorem 1.1).** The planar minimum is $n+1$. The torus budget gives $n+1$ up to $n=4$ and $n$ thereafter. For minimum genus exactly one the sizes for $n=0,1,2,3,4$ are $5,4,4,4,5$, then $n$ for $n\ge5$.
- **Dense matrices (Theorem 4.1).** For every integer $N\ge1$, let $s$ be least positive with $s!\ge N$. A zero-one matrix of order $s+O(\log s)$ with only $O(s\log s)$ zeros has permanent $N$. The proof uses the binary construction of Brualdi and Newman in the row form of [Shitov, Theorem 18](https://doi.org/10.13140/RG.2.2.24021.69606). Shitov’s 2025 preprint gives the leading asymptotic for minimum order. The paper proves the quantitative bounds directly.
- **Growing genus (Theorems 1.2 and 6.2).** As $n\to\infty$ with $g/n\to a<\infty$, both minima divided by $n$ tend to the same variational limit $\rho(a)$, with $\rho(0)=1$. When both $n$ and $g/n$ tend to infinity, put $s=\min\{j\ge1:j!\ge2^n\}$ and $r=n/\log_2\min\{n,g/n\}$. Then

$$
T(n,g)\sim r,\qquad T_{=}(n,g)\sim\max\{r,\sqrt{(8g-s^2)_+}\}.
$$

In particular, when $g/s^2\to c>0$ is finite, the two minima divided by $s$ tend to $1$ and $\max\{1,\sqrt{(8c-1)_+}\}$ respectively. For bounded $n$ and $g\to\infty$ the exact-genus minimum is asymptotic to $\sqrt{8g}$. Section 7 also gives bounds up to absolute factors for every budget. There is no general finite formula here, and the intermediate values of $\rho$ are given by an infimum.

## Proof status

All theorems have written proofs. No proof relies on the supplementary computations. The planar counting bound for graphs with cycles is due to [Behmaram and Friedland](https://doi.org/10.37236/2845). The paper credits Petrov’s comments and the earlier planar bounds on [Left to Solve](https://lefttosolve.com/p/mo-273408), stated by romechenko and proved in Lean by muhuuh. The [proof](https://github.com/lefttosolve2/open-math-agents/pull/197491) also gives the stronger intermediate lower bound $n\le T(n,0)$.

[Lean sources and verification scope](lean/) accompany the finite dense realization in Theorem 4.1. For every $N\ge1$ the proof uses a different block choice and gives $s\le t\le s+18b$ and $t^2-E\le39bt$ with $b=\lfloor\log_2 s\rfloor$. Lean also verifies the seed count and rotation data, the bipartite doubling identity and the resulting sizes and counts in Section 3. The real-log comparison, asymptotics, embeddings, genus, optimality and interpolation remain written arguments. With Std Lean 4.37.1 on PATH, run `bash lean/build.sh` here.

AI systems developed and checked the arguments, Lean proofs, programs and text under Sinity’s direction. Separate AI reviews of earlier drafts informed this version. There has been no independent human review and we make no claim of priority.

## Reproduce

Run from this directory with Python 3.10 or later, standard library only, and pdfLaTeX.

```sh
python3 -I -B programs/surfaces.py
python3 -I -B programs/threshold.py
python3 -I -B programs/dense.py
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode surface-matchings.tex || exit 1
done
```

- `surfaces.py` reads the torus certificate from the LaTeX source, checks rotations, faces and the count of 32, tests the small examples, and checks planar and torus doubling up to size 16.
- `threshold.py` checks the minimum positive permanent by edge count through order four, the degree lists and examples through order ten, and even complete bipartite rotations through 16 by 16.
- `dense.py` checks the path calculations through even order 64, directly recounts 10,102 assembled matrices (including every $N$ from 1 to 10,000), and checks 1,196 stages of inserting edges above the block diagonal, including starting matrices. Its `build(N)` returns a list of integer row masks.

The programs do not compute minimum genus. Edge counts and genera in Theorem 6.2 may be attained by different graphs. The interpolation uses powers of two. Only the single dense block is asserted for arbitrary positive integers.

Text under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), code under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0).

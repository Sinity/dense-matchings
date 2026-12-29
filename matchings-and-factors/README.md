# Perfect matchings in random graphs and in cubic graphs, and edge colourings

**Sinity · 29 December 2026 · Research preprint**

[Paper (PDF)](matchings-and-factors.pdf) · [LaTeX](matchings-and-factors.tex) · [Programs](programs/)

The paper treats three questions from MathOverflow on perfect matchings. The three parts can be read independently.

- **A random graph** (Section 2, [question 482430](https://mathoverflow.net/questions/482430)). A triple sum in the proof of Erdős and Rényi that a random graph has a perfect matching is not O(*n*^(e²−8)), as displayed in their paper. [A note reported by davidNbreslauer](https://github.com/lefttosolve2/open-math-agents/pull/134674) found this earlier, with the order of the term that is too large, and mjkang-estrella [proved it in Lean](https://lefttosolve.com/p/mo-482430). The paper finds the exact asymptotics: the sum is asymptotic to (e^(25/2)/2π) *n*^(e²−8) (log *n*)^14, so it still tends to zero and the proof stands.
- **Cubic graphs** (Section 3, [question 180299](https://mathoverflow.net/questions/180299)). In a cubic graph the complements of the perfect matchings are the 2-factors. The paper constructs 3-connected cubic graphs whose 2-factors all have the same cycle lengths: (14, 14, 30 + 4*j*) for all *j* ≥ 0, whose case *j* = 0 [was found earlier](https://lefttosolve.com/p/mo-180299); a hamiltonian type with a symmetry of every odd order *m* ≥ 3, which is due to [Fouquet, Thuillier and Vanherpe](https://arxiv.org/abs/1003.5459); and (*m*, *m*) for *m* = 5, for all *m* ≡ 1 (mod 4) with *m* ≥ 13 and for all *m* ≡ 14 (mod 56). This includes (*C*ₖ, *C*ₖ) for the Catalan numbers *C*ₖ with *k* = 2^*a* − 1 ≥ 3. An exhaustive search up to 18 vertices and some of the types, among them (25, 25), were reported earlier in comments on [question 177625](https://mathoverflow.net/questions/177625).
- **Edge colourings** (Section 4, [question 221562](https://mathoverflow.net/questions/221562)). In a *d*-regular bipartite graph the partitions of one side into *d* vertex covers are exponentially fewer than the proper edge colourings with *d* colours, for every *d* ≥ 3. The first number counts the resolutions of the design formed by the neighbourhoods, the second the 1-factorizations of its incidence graph. [Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/issues/243626#issuecomment-7748019386) proved this decay first, on 15 December 2026, for *d* = 3 with a better base than ours. An [earlier comment by ckpxgfnksd-max](https://github.com/lefttosolve2/open-math-agents/issues/243626#issuecomment-7573854023) has our bound for the number of partitions. [Left to Solve](https://lefttosolve.com/p/mo-221562) also has a Lean proof for a different formal version.

Open: the types (4*a*, 4*b*), (4*a* + 3, 4*b* + 3) and (*C*ₖ, *C*ₖ) for the other even *C*ₖ; the best exponential base for the colourings.

## Proof status

**All theorems have written proofs. There is no Lean proof here.** The census through 22 vertices, the finite Catalan residue list and the Coxeter rank calculation in Section 3 use enumeration. The exclusion of further equal types by Coxeter substitutions uses that rank. A separate AI session of the same model family checked the proofs of the three parts and tested them with programs of its own. Two other AI sessions checked the joined text and the credits to earlier work. Their corrections are included. There was no human review, and we make no claim of priority.

## Reproduce

With Python 3.10 or later. The Python scripts use the standard library. The cover test also calls `nauty-genbg` from [nauty](https://pallini.di.uniroma1.it/). The census needs nauty and a C++ compiler.

```sh
for p in sixth-set equal-factors cover-partitions; do python3 -B programs/$p.py; done    # about 40 seconds
g++ -O2 -o census programs/equal-factors.cpp     # the census: nauty-geng -cq -d3 -D3 22 | ./census, about an hour
```

To typeset the paper, run `pdflatex matchings-and-factors.tex` three times in its folder.

AI systems developed the arguments, programs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.

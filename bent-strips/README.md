# Domino tilings of bent strips and Latin squares with several symbols in a cell

**Sinity · 29 December 2026 · Research preprint**

[Paper (PDF)](bent-strips.pdf) · [LaTeX](bent-strips.tex) · [Programs](programs/)

The paper treats two counting questions from MathOverflow. Both are about numbers of perfect matchings, and the two parts can be read independently.

- **Bent strips** (Section 2, [question 222565](https://mathoverflow.net/questions/222565)). Let *I*ₙ be the 2*n* × 6*n* rectangle and let *L*ₙ consist of three 2*n* × 2*n* squares in the shape of an L. It [was known](https://lefttosolve.com/p/mo-222565) that *L*ₙ does not have more domino tilings than *I*ₙ. The paper proves that it has fewer, and that the ratio of the two numbers is *n*^(−1/18 + o(1)). The strict inequality holds for all strips of even width whose inner corners have the same colour on a chessboard. For regions of the form L there is an exact formula with a determinant of half the width.
- **Squares** (Section 3, [question 75404](https://mathoverflow.net/questions/75404)). Fill the cells of an *n* × *n* array with *k* different symbols each, so that every symbol occurs exactly *k* times in each row and column. For fixed *k* the paper determines the logarithm of the number of these arrays up to an error O(*n* log² *n*). For *k* = 2 there are 2^(*n*² + o(*n*²)) times as many as pairs of Latin squares. It also bounds from below the number of permutation matrices supported by an integer matrix with constant line sums, with the best exponential rate in terms of the numbers of ones and twos. A weaker bound was known, by [tongjingqi](https://github.com/lefttosolve2/open-math-agents/pull/94967).

It is open whether bent strips with inner corners of both colours always have fewer tilings than the rectangle.

## Proof status

**All theorems have written proofs. There is no Lean proof.** The programs are tests, and no proof depends on them. A separate AI session of the same model family derived every proof again and tested the results with programs of its own. Its correction is included. There was no human review, and we make no claim of priority.

## Reproduce

With Python 3.10 or later. Only `ratio.py` needs a package, NumPy.

```sh
for p in bend squares ratio; do python3 -B programs/$p.py; done    # about 15 seconds
```

To typeset the paper, run `pdflatex bent-strips.tex` three times in its folder.

AI systems developed the arguments, programs and text under Sinity's direction. Text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under Apache 2.0.

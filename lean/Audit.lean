import DenseMatchings.Plain
import DenseMatchings.Further

/-! The statements that are checked, written out once more. Every name below is from Mathlib or
from `DenseMatchings/Statement.lean`. -/
open Filter Topology DenseMatchings
open scoped Nat

example : ∀ {k d : ℕ}, 1 ≤ d → 2 * d < k → ∀ {p : ℝ},
    1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) ≤ p → p ≤ 1 →
    Tendsto (fun N : ℕ => ⨅ G : {G : Graph (k * N) k // p ≤ G.minDegree d}, G.1.ratio)
      atTop (𝓝 p) ∧
    (1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) < p → ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : Graph (k * N) k,
      p ≤ G.minDegree d →
        p + (1 - ⌈(k : ℝ) / d⌉₊ * (1 - p)) * (G.density - p) /
          (1 - ⌈(k : ℝ) / d⌉₊ * (G.density - p)) - ε ≤ G.ratio) := main

example {n k : ℕ} (G : Graph n k) : G.density = (G.edges.card : ℝ) / n.choose k := rfl

example {n k d : ℕ} (G : Graph n k) : G.minDegree d =
    ⨅ S : {S : Finset (Fin n) // S.card = d},
      ((G.edges.filter fun A => S.1 ⊆ A).card : ℝ) / (n - d).choose (k - d) := rfl

example {k N : ℕ} (hk : 0 < k) (G : Graph (k * N) k) : G.ratio =
    ((G.count : ℝ) / (Graph.complete (k * N) k).count) ^ (1 / (N : ℝ)) := ratio_eq hk G

open Classical in
example {n k : ℕ} (hk : 0 < k) (G : Graph n k) : G.count = (Finset.univ.filter fun
    P : Finpartition (Finset.univ : Finset (Fin n)) => P.parts ⊆ G.edges).card :=
  count_partitions hk G

example {k N : ℕ} (hk : 0 < k) :
    (Graph.complete (k * N) k).count * (N ! * k ! ^ N) = (k * N)! := complete_count hk

/-! Extensions: every `d < k` above the endpoint, an error uniform in `p`, and a bound just below
the endpoint. -/
example : ∀ {k d : ℕ}, 1 ≤ d → d < k → ∀ {p : ℝ},
    1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) < p → p ≤ 1 →
    Tendsto (fun N : ℕ => ⨅ G : {G : Graph (k * N) k // p ≤ G.minDegree d}, G.1.ratio)
      atTop (𝓝 p) ∧
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : Graph (k * N) k, p ≤ G.minDegree d →
      p + (1 - ⌈(k : ℝ) / d⌉₊ * (1 - p)) * (G.density - p) /
        (1 - ⌈(k : ℝ) / d⌉₊ * (G.density - p)) - ε ≤ G.ratio := above

example : ∀ {k d : ℕ}, 1 ≤ d → 2 * d < k → ∀ {ε : ℝ}, 0 < ε →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : Graph (k * N) k, 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) ≤ G.minDegree d →
      G.minDegree d - ε ≤ G.ratio := lower_uniform

example : ∀ {k d : ℕ}, 1 ≤ d → 2 * d < k →
    TendstoUniformlyOn (fun (N : ℕ) (p : ℝ) =>
      ⨅ G : {G : Graph (k * N) k // p ≤ G.minDegree d}, G.1.ratio) (fun p => p) atTop
      (Set.Icc (1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ)) 1) := uniform

example : ∀ {k d : ℕ}, 1 ≤ d → 2 * d < k → ∀ {p : ℝ},
    1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) - 1 / (100 * (⌈(k : ℝ) / d⌉₊ : ℝ) ^ 6) / 4 ≤ p →
    p ≤ 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) → ∀ {ε : ℝ}, 0 < ε →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : Graph (k * N) k, p ≤ G.minDegree d →
      1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) -
        slope ⌈(k : ℝ) / d⌉₊ * (1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) - p) - ε ≤ G.ratio := below

/-- the slope is explicit -/
example (r : ℝ) : slope r = 12 + 56 * r ^ 2 *
    (2 * (1 + 1 / (1 / (100 * r ^ 6))) / (1 / (100 * r ^ 6))) := rfl

#check @plain
#print axioms Coupling.fibers
#print axioms DenseMatchings.main
#print axioms DenseMatchings.plain
#print axioms DenseMatchings.least_attained
#print axioms DenseMatchings.complete_count
#print axioms DenseMatchings.count_partitions
#print axioms DenseMatchings.above
#print axioms DenseMatchings.lower_uniform
#print axioms DenseMatchings.uniform
#print axioms DenseMatchings.below

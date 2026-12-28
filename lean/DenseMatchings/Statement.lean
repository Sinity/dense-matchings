import Mathlib

/-! Definitions for Theorem 1: uniform hypergraphs, least degree, perfect matchings and the
normalized count. -/
noncomputable section
open Finset
namespace DenseMatchings

/-- A simple `k`-uniform hypergraph on the vertex set `Fin n`. -/
structure Graph (n k : ℕ) where
  edges : Finset (Finset (Fin n))
  uniform : ∀ A ∈ edges, A.card = k

namespace Graph
variable {n k : ℕ}

/-- `K`, the hypergraph of all `k`-sets. -/
def complete (n k : ℕ) : Graph n k :=
  ⟨univ.powersetCard k, fun _ hA => (mem_powersetCard.mp hA).2⟩

/-- `ρ = |E(G)| / C(n, k)`. -/
def density (G : Graph n k) : ℝ := (G.edges.card : ℝ) / n.choose k

/-- The number of edges containing `S`. -/
def degree (G : Graph n k) (S : Finset (Fin n)) : ℕ := (G.edges.filter fun A => S ⊆ A).card

/-- `p_d(G)`, the least degree of a `d`-set divided by `C(n - d, k - d)`. -/
def minDegree (d : ℕ) (G : Graph n k) : ℝ :=
  ⨅ S : {S : Finset (Fin n) // S.card = d}, (G.degree S : ℝ) / (n - d).choose (k - d)

open Classical in
/-- Partitions of the vertex set into edges: sets of edges such that every vertex lies in exactly
one of them. -/
def matchings (G : Graph n k) : Finset (Finset (Finset (Fin n))) :=
  G.edges.powerset.filter fun M => ∀ v, ∃! A, A ∈ M ∧ v ∈ A

/-- `Φ(G)`, the number of perfect matchings. -/
def count (G : Graph n k) : ℕ := G.matchings.card

/-- `R(G) = (Φ(G) / Φ(K)) ^ (1 / N)` with `N = n / k`. -/
def ratio (G : Graph n k) : ℝ :=
  ((G.count : ℝ) / (complete n k).count) ^ (1 / ((n / k : ℕ) : ℝ))

end Graph

/-- The least value of `R` over hypergraphs on `n` vertices with `p_d ≥ p`. -/
def least (n k d : ℕ) (p : ℝ) : ℝ := ⨅ G : {G : Graph n k // p ≤ G.minDegree d}, G.1.ratio

end DenseMatchings

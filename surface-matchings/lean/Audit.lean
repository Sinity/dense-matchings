import Matrix
import Powers

/-! Inspect the common counting interface and both endpoints together.
The other files print their own dependencies. Complete the list here. -/

#print Powers.Graph
#print Powers.Count
#print Powers.One
#print Powers.Perfect
#print Powers.HasPermanent
#print PathGap.fact
#print Weights.bits
#print GraphRecord.graph
#check GraphRecord.perfect_iff
#check Dense.atThreshold
#print Powers.Board.Realizes
#print Powers.Board.Ready
#print Powers.Two
#print Powers.witness
#check Powers.seed_count
#check Powers.rotation
#check Powers.twin_count
#check Powers.from_seed
#check Powers.from_edge
#check Powers.all_powers

#print axioms PathGap.perm_upper
#print axioms PathGap.p_upper
#print axioms PathGap.gap_upper
#print axioms PathGap.gap_zero
#print axioms PathGap.gap_two
#print axioms PathGap.perm_lower
#print axioms PathGap.fact_le_p
#print axioms PathGap.fact_le_gap
#print axioms PathGap.p_lower
#print axioms PathGap.gap_lower
#print axioms Weights.exchange
#print axioms Weights.bounded
#print axioms Weights.fits_lt
#print axioms Weights.spare_lt
#print axioms Weights.size_states
#print axioms Weights.pairs_size
#print axioms Weights.pairs_unique
#print axioms Weights.assemble_size
#print axioms Weights.assemble_unique
#print axioms Weights.mem_assemble
#print axioms Weights.fits_bits
#print axioms Powers.Count.map
#print axioms Powers.One.unique
#print axioms Powers.Enumeration.census
#print axioms Powers.Enumeration.injective
#print axioms Powers.Enumeration.five
#print axioms Powers.Enumeration.allowed
#print axioms Powers.Enumeration.spec
#print axioms Powers.Count.partition
#print axioms Powers.Perfect.transpose
#print axioms Powers.direct_perfect
#print axioms Powers.One.restrict
#print axioms Powers.swap_twice
#print axioms Powers.exchange_twice
#print axioms Powers.exchange_perfect
#print axioms Powers.Size.option
#print axioms Powers.Board.grows
#print axioms Powers.Board.ready_after
#print axioms Powers.start_spec
#print axioms Powers.edge_spec

/-! Additional checks on the translation, independent of the block argument. -/
namespace BinaryMatrix

-- Empty products give one. This is why the order convention matters.
example : permanent (t := 0) (fun _ _ => false) = 1 := by decide +kernel
example : permanent (t := 1) (fun _ _ => true) = 1 := by decide +kernel
example : permanent (t := 2) (fun _ _ => true) = 2 := by decide +kernel
example : permanent (t := 2) (fun _ j => j == 0) = 0 := by decide +kernel
example : permanent (t := 3) (fun i j => i != j || i == 2) = 3 := by decide +kernel
example : factorial 0 = 1 ∧ factorial 1 = 1 ∧ factorial 5 = 120 := by decide +kernel

/-- On the printed labels the seed also has matrix permanent 32. -/
theorem seed_matrix :
    permanent (t := 5) (fun i j => decide (j ∈ Powers.rows i)) = 32 := by
  let l : Labels (Fin 5) 5 := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  apply Powers.Count.unique _ Powers.seed_count
  apply permanent_spec l l
  simp [Powers.seed,l]

#print axioms seed_matrix

end BinaryMatrix

-- Equality of edge sets gives equality of relations, hence one list item.
example {R C : Type} {M M' : Powers.Graph R C}
    (eq : ∀ i j, M i j ↔ M' i j) : M = M' :=
  funext fun i => funext fun j => propext (eq i j)

-- The initial edge does not satisfy the geometric move's degree hypothesis.
example : ¬ Powers.edge.Ready := by
  rintro ⟨x,y,ne,_⟩
  exact ne (Subsingleton.elim (α := Unit) x y)

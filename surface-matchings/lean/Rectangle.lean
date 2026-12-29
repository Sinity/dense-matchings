import GraphRecord
import BlockJoin

/-!
# Counting edges of the path-complement extension

AI-assisted formalization of the density argument in Sinity,
*Prescribed permanents and perfect matchings on surfaces*, Section 4.
Both edges and nonedges are counted as pairs of vertices.
-/

namespace Dense

open Powers GraphRecord BlockJoin

variable {R C : Type} {m n : Nat}

/-- Count a relation of constant row size by concatenating its rows. -/
private theorem countRows (G : Graph R C) (hr : Count (fun _ : R => True) m)
    (hc : ∀ r, Count (G r) n) :
    Count (fun e : R × C => G e.1 e.2) (m*n) := by
  obtain ⟨xs,nd,rfl,mem⟩ := hr
  let ys := fun r => Classical.choose (hc r)
  have spec (r) : (ys r).Nodup ∧ (ys r).length = n ∧ ∀ c, c ∈ ys r ↔ G r c :=
    Classical.choose_spec (hc r)
  refine ⟨xs.flatMap fun r => (ys r).map (r, ·), ?_, ?_, ?_⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun r _ => List.Pairwise.map _ (by simp) (spec r).1, ?_⟩
    apply List.Pairwise.imp _ nd
    intro a b h x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp [h]
  · clear nd mem
    induction xs with
    | nil => simp
    | cons r rs ih => simp [ih, (spec r).2.1, Nat.succ_mul, Nat.add_comm]
  · rintro ⟨r,c⟩
    simp [List.mem_flatMap, mem, (spec r).2.2]

/-- Partition the whole list, with complementary lengths. -/
private theorem splitCount (P : R → Prop) (h : Count (fun _ : R => True) n) :
    ∃ k, Count P k ∧ Count (fun r => ¬ P r) (n-k) ∧ k ≤ n := by
  classical
  obtain ⟨xs,nd,rfl,mem⟩ := h
  let f := fun x => decide (P x)
  have eq : (xs.filter f).length + (xs.filter (fun x => !f x)).length = xs.length := by
    clear mem nd
    induction xs with
    | nil => simp
    | cons x xs ih =>
      cases hfx : f x <;> simp [hfx] <;> omega
  exact ⟨_, ⟨xs.filter f,nd.filter _,rfl,by simp [f,mem]⟩,
    ⟨xs.filter (fun x => !f x),nd.filter _,by omega,by simp [f,mem]⟩,by omega⟩

private theorem countFin (n : Nat) : Count (fun _ : Fin n => True) n :=
  ⟨List.finRange n,List.nodup_finRange _,by simp,by simp [List.mem_finRange]⟩

/-- The subrelation on the original labels has exactly m(m−1) edges,
also for the empty rectangle. -/
theorem rectangle (m L : Nat) (ws : List Nat) :
    Count (fun e : Fin m × Fin (m+1) =>
      graph m L allowed ws (.inl e.1) (.inl e.2)) (m*(m-1)) := by
  apply countRows (fun (i : Fin m) (j : Fin (m+1)) => allowed i.val j.val) (countFin m)
  intro r
  let P := fun j : Fin (m+1) => j.val = r.val ∨ j.val = r.val+1
  have two : Count P 2 := by
    refine ⟨[r.castSucc,r.succ], ?_, rfl, ?_⟩
    · simp [Fin.ext_iff]
    · simp [P,Fin.ext_iff]
  obtain ⟨k,hk,h,_⟩ := splitCount P (countFin (m+1))
  have := hk.unique two
  rw [show m+1-k = m-1 by omega] at h
  simpa only [P,not_or,allowed,ne_eq] using h

/-- The old edges inject into all edges. -/
theorem rectangle_le (m L : Nat) (ws : List Nat) {E : Nat}
    (h : Count (fun e : Row m L × Col m L => graph m L allowed ws e.1 e.2) E) :
    m*(m-1) ≤ E := by
  obtain ⟨xs,nd,len,mem⟩ := rectangle m L ws
  obtain ⟨ys,_,eq,all⟩ := h
  let f : Fin m × Fin (m+1) → Row m L × Col m L :=
    fun e => (.inl e.1,.inl e.2)
  have unique : (xs.map f).Nodup := by
    apply List.Pairwise.map _ _ nd
    rintro ⟨_,_⟩ ⟨_,_⟩
    simp [f]
  have sub : xs.map f ⊆ ys := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact (all _).mpr ((mem x).mp hx)
  simpa only [List.length_map,len,eq] using unique.length_le_of_subset sub

/-- For an arbitrary rectangular graph, edges and nonedges partition
the product of the vertex classes. -/
theorem edgeCounts (G : Graph R C) (hr : Count (fun _ : R => True) m)
    (hc : Count (fun _ : C => True) n) :
    ∃ E, Count (fun e : R × C => G e.1 e.2) E ∧
      Count (fun e : R × C => ¬ G e.1 e.2) (m*n-E) ∧ E ≤ m*n :=
  splitCount _ (countRows (fun _ _ => True) hr (fun _ => hc))

/-- The area outside the old edges is at most (2L+3)t, t=m+1+L. -/
theorem missing_le (m L : Nat) (ws : List Nat) {E : Nat}
    (h : Count (fun e : Row m L × Col m L => graph m L allowed ws e.1 e.2) E) :
    (m+1+L)*(m+1+L)-E ≤ (2*L+3)*(m+1+L) := by
  have lower := rectangle_le m L ws h
  have sq : m*m ≤ E + m := by
    rw [Nat.mul_sub, Nat.mul_one] at lower
    omega
  have extra := Nat.mul_le_mul_right L (show m ≤ m+1+L by omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add m, Nat.mul_add m,
      Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
  rw [Nat.mul_comm (m+1+L) L] at extra
  omega

#print axioms rectangle
#print axioms rectangle_le
#print axioms edgeCounts
#print axioms missing_le

end Dense

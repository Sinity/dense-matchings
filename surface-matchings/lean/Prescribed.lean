import Rectangle
import Selection
import OrderBound

/-!
# Dense graphs with prescribed permanent

AI-assisted Lean proof of the finite construction in Sinity,
*Prescribed permanents and perfect matchings on surfaces*, Theorem 4.1.
All sizes are per side and all logarithms below are binary floors.
-/

namespace Dense

open Powers GraphRecord BlockJoin Weights

/-- All five counts concern the very same simple bipartite graph. -/
structure Realizes {R C : Type} (G : Graph R C) (N t E : Nat) : Prop where
  rows : Count (fun _ : R => True) t
  cols : Count (fun _ : C => True) t
  permanent : HasPermanent G N
  edges : Count (fun e : R × C => G e.1 e.2) E
  missing : Count (fun e : R × C => ¬ G e.1 e.2) (t*t-E)
  capacity : E ≤ t*t

/-- The order-one instance has no missing edges. -/
theorem single : Realizes (fun (_ _ : Unit) => True) 1 1 1 := by
  let G : Graph Unit Unit := fun _ _ => True
  have one : Count (fun _ : Unit => True) 1 := ⟨[()],by simp,rfl,by simp⟩
  refine ⟨one,one,⟨[G],by simp,rfl,?_⟩,⟨[((),())],by simp,rfl,?_⟩,⟨[],by simp,rfl,?_⟩,
    Nat.le_refl _⟩
  · intro M
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun _ _ _ => trivial,fun _ => ⟨(),by simp [G]⟩,fun _ => ⟨(),by simp [G]⟩⟩
    · intro h
      funext i j
      obtain ⟨k,hk⟩ := h.row i
      exact propext (iff_of_true ((hk j).mpr (Subsingleton.elim _ _)) trivial)
  · rintro ⟨⟨⟩,⟨⟩⟩
    simp
  · simp

/-- Both sides and the deficit at the least positive factorial threshold.
The zero-error endpoint uses a single edge. -/
theorem atThreshold {N s : Nat} (hn : 0 < N) (hs : Threshold N s) :
    ∃ (t E : Nat) (R C : Type) (G : Graph R C), Realizes G N t E ∧
      s ≤ t ∧ t ≤ s + 9*bits s ∧ t*t-E ≤ (18*bits s+3)*t ∧
      t ≤ s + 18*s.log2 ∧ t*t-E ≤ (39*s.log2)*t := by
  by_cases small : s = 1
  · subst s
    have le : N ≤ 1 := hs.covers
    have eq : N = 1 := by omega
    subst N
    exact ⟨1,1,Unit,Unit,_,single,by decide,by decide,by decide,by decide,by decide⟩
  obtain ⟨m,M,ws,lt,_,width,_,perm⟩ := selectGraph hs
  obtain ⟨hr,hc⟩ := sideCounts m (bits M)
  obtain ⟨E,he,hmiss,hcap⟩ := edgeCounts (graph m (bits M) allowed ws) hr hc
  have lower := hs.least _ (by omega : 0 < m+1+bits M) (permanent_le_fact hr hc perm)
  have miss := missing_le m (bits M) ws he
  have pos := hs.pos
  have log : 1 ≤ s.log2 := (Nat.le_log2 (by omega : s ≠ 0)).mpr (by omega)
  have bit : bits s = s.log2+1 := ite_eq_right (by omega : s ≠ 0)
  exact ⟨_,E,_,_,_,⟨hr,hc,perm,he,hmiss,hcap⟩,lower,by omega,
    Nat.le_trans miss (Nat.mul_le_mul_right _ (by omega)),by omega,
    Nat.le_trans miss (Nat.mul_le_mul_right _ (by omega))⟩

/-- An arbitrary positive factorial upper bound suffices. -/
theorem prescribed {N s : Nat} (hn : 0 < N) (hs : 0 < s) (h : N ≤ (PathGap.fact s).toNat) :
    ∃ (t E : Nat) (R C : Type) (G : Graph R C), Realizes G N t E ∧
      0 < t ∧ t ≤ s + 1 + 9*bits s ∧ t*t-E ≤ (18*bits s+3)*t := by
  obtain ⟨k,hk,le⟩ := threshold_of_bound hs h
  obtain ⟨t,E,R,C,G,hg,lo,hi,miss,_⟩ := atThreshold hn hk
  have := bits_mono le
  exact ⟨t,E,R,C,G,hg,Nat.lt_of_lt_of_le hk.pos lo,by omega,
    Nat.le_trans miss (Nat.mul_le_mul_right _ (by omega))⟩

/-- No auxiliary hypotheses. The threshold exists and the estimates hold
simultaneously for every positive prescribed count. -/
theorem dense_realization (N : Nat) (hn : 0 < N) :
    ∃ (s t E : Nat) (R C : Type) (G : Graph R C), Threshold N s ∧ Realizes G N t E ∧
      s ≤ t ∧ t ≤ s + 18*s.log2 ∧ t*t-E ≤ (39*s.log2)*t := by
  obtain ⟨s,hs⟩ := threshold_exists hn
  obtain ⟨t,E,R,C,G,hg,lo,_,_,hi,miss⟩ := atThreshold hn hs
  exact ⟨s,t,E,R,C,G,hs,hg,lo,hi,miss⟩

#print axioms single
#print axioms atThreshold
#print axioms prescribed
#print axioms dense_realization

end Dense

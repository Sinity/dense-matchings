import Matching
import PathGap

/-!
# The factorial obstruction for bipartite perfect matchings

AI-assisted Lean formalization for Sinity, *Prescribed permanents and
perfect matchings on surfaces*, Section 4. We only need a covering list
of the right length, so there is no need to test the graph's edges.
-/

namespace Dense

open Powers

variable {R C : Type} {G M : Graph R C}

section Enumeration

variable [DecidableEq R] [DecidableEq C]

/-- Assign an unused column to the first row and recurse. -/
private def choices : List R → List C → List (Graph R C)
  | [], _ => [fun _ _ => False]
  | r :: rs, cs => cs.flatMap fun c =>
    (choices rs (cs.erase c)).map fun A i j => if i = r then j = c else A i j

private theorem choices_length (rs : List R) (cs : List C) (h : cs.length = rs.length) :
    ((choices rs cs).length : Int) = PathGap.fact rs.length := by
  induction rs generalizing cs with
  | nil => rfl
  | cons r rs ih =>
    have flat (f : C → List (Graph R C)) :
        ((cs.flatMap f).length : Int) = (cs.map fun c => ((f c).length : Int)).sum := by
      clear h
      induction cs <;> simp_all
    rw [choices, flat, List.length_cons, PathGap.fact]
    have eq := List.map_eq_replicate_iff (l := cs) (b := PathGap.fact rs.length)
      (f := fun c => ((choices rs (cs.erase c)).length : Int))
    simp only [List.length_map]
    rw [eq.mpr (fun c hc => ih _ (by rw [List.length_erase_of_mem hc,h]; rfl)),
      List.sum_replicate_int,h,List.length_cons]

/-- Agreement on the rows still to be assigned. The matching condition
on columns means that erasing the first choice preserves availability. -/
private theorem choices_cover (p : Perfect G M) (rs : List R) (cs : List C)
    (nd : rs.Nodup) (avail : ∀ i ∈ rs, ∀ j, M i j → j ∈ cs) :
    ∃ A ∈ choices rs cs, ∀ i ∈ rs, ∀ j, A i j ↔ M i j := by
  induction rs generalizing cs with
  | nil => simp [choices]
  | cons r rs ih =>
    obtain ⟨miss,d⟩ := List.nodup_cons.mp nd
    obtain ⟨c,hc⟩ := p.row r
    have edge := (hc c).mpr rfl
    have ready : ∀ i ∈ rs, ∀ j, M i j → j ∈ cs.erase c := by
      intro i hi j hij
      have ne : j ≠ c := by
        rintro rfl
        exact miss (((p.col j).unique hij edge) ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (avail i (by simp [hi]) j hij)
    obtain ⟨A,ha,spec⟩ := ih _ d ready
    refine ⟨fun i j => if i = r then j = c else A i j, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨c,avail r List.mem_cons_self c edge,
        List.mem_map.mpr ⟨A,ha,rfl⟩⟩
    · intro i hi j
      change (if i = r then j = c else A i j) ↔ M i j
      split
      next he => subst i; exact (hc j).symm
      next he => exact spec i ((List.mem_cons.mp hi).resolve_left he) j

end Enumeration

/-- A simple balanced bipartite graph has at most t! perfect matchings. -/
theorem permanent_le_fact {t N : Nat} (hr : Count (fun _ : R => True) t)
    (hc : Count (fun _ : C => True) t) (hp : HasPermanent G N) :
    N ≤ (PathGap.fact t).toNat := by
  classical
  obtain ⟨rs,d,lr,rows⟩ := hr
  obtain ⟨cs,_,lc,cols⟩ := hc
  obtain ⟨ms,nd,len,mem⟩ := hp
  have sub : ms ⊆ choices rs cs := by
    intro M hM
    obtain ⟨A,ha,agree⟩ := choices_cover ((mem M).mp hM) rs cs d
      (fun _ _ j _ => (cols j).mpr trivial)
    have eq : A = M := funext fun i => funext fun j =>
      propext (agree i ((rows i).mpr trivial) j)
    exact eq ▸ ha
  have bound := nd.length_le_of_subset sub
  have size := choices_length rs cs (lc.trans lr.symm)
  rw [lr] at size
  omega

#print axioms permanent_le_fact

end Dense

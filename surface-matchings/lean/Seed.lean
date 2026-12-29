import Matching

namespace Powers
abbrev I := Fin 5

def rows : I → List I
  | 0 => [1,2,4,3]
  | 1 => [0,1,3]
  | 2 => [0,1,3,4,2]
  | 3 => [0,2,3,1]
  | 4 => [0,3,2,1]

def cols : I → List I
  | 0 => [1,4,2,3]
  | 1 => [0,1,3,2,4]
  | 2 => [0,4,3,2]
  | 3 => [0,2,3,4,1]
  | 4 => [0,2]

def seed : Graph I I := fun i j => j ∈ rows i

namespace Enumeration
abbrev Code := I × I × I × I × I

def pick (t : Code) : I → I
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2.1
  | 3 => t.2.2.2.1
  | 4 => t.2.2.2.2

def edges (t : Code) : Graph I I := fun i j => j = pick t i

def candidates : List Code :=
  (rows 0).flatMap fun a => (rows 1).flatMap fun b =>
  (rows 2).flatMap fun c => (rows 3).flatMap fun d =>
  (rows 4).map fun e => (a,b,c,d,e)

def valid (t : Code) := ∀ j, One (fun i => edges t i j)
instance (t : Code) : Decidable (valid t) := by
  unfold valid One edges
  infer_instance

def codes := candidates.filter fun t => decide (valid t)

set_option maxHeartbeats 8000000 in
theorem census : codes.Nodup ∧ codes.length = 32 := by
  decide +kernel

theorem injective (s t : Code) (h : edges s = edges t) : s = t := by
  have he (i : I) : pick s i = pick t i := by
    change edges t i (pick s i)
    rw [← h]
    rfl
  exact Prod.ext (he 0) (Prod.ext (he 1) (Prod.ext (he 2) (Prod.ext (he 3) (he 4))))

theorem five (p : I → Prop) (a : p 0) (b : p 1) (c : p 2) (d : p 3) (e : p 4) :
    ∀ i, p i := by
  intro i
  have cases5 : ∀ j : I, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem allowed (t : Code) : t ∈ candidates ↔ ∀ i, seed i (pick t i) := by
  obtain ⟨a,b,c,d,e⟩ := t
  simp only [candidates, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_,ha,_,hb,_,hc,_,hd,_,he,rfl,rfl,rfl,rfl,rfl⟩
    exact five _ ha hb hc hd he
  · intro h
    exact ⟨a,h 0,b,h 1,c,h 2,d,h 3,e,h 4,rfl,rfl,rfl,rfl,rfl⟩

theorem spec (M : Graph I I) : Perfect seed M ↔ ∃ t, t ∈ codes ∧ edges t = M := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h.row 0
    obtain ⟨b,hb⟩ := h.row 1
    obtain ⟨c,hc⟩ := h.row 2
    obtain ⟨d,hd⟩ := h.row 3
    obtain ⟨e,he⟩ := h.row 4
    let t : Code := (a,b,c,d,e)
    have hm : M = edges t := by
      funext i j
      exact propext (five (fun k => M k j ↔ edges t k j) (ha j) (hb j) (hc j) (hd j) (he j) i)
    subst M
    exact ⟨t, List.mem_filter.mpr ⟨(allowed t).mpr (fun i => h.sub i _ rfl),
      decide_eq_true (show valid t from h.col)⟩, rfl⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨ha,hv⟩ := List.mem_filter.mp ht
    refine ⟨?_, fun i => ⟨pick t i, fun _ => Iff.rfl⟩, (of_decide_eq_true hv : valid t)⟩
    rintro i j (rfl : j = pick t i)
    exact (allowed t).mp ha i

end Enumeration

open Enumeration in
theorem seed_count : HasPermanent seed 32 := by
  have h : Count (· ∈ codes) 32 := ⟨codes,census.1,census.2,fun _ => Iff.rfl⟩
  exact h.map edges (fun s t _ _ => injective s t) spec

#print axioms Powers.seed_count
end Powers

import Twin
import Seed

/-! Indexed graph constructions for both size bounds. No embedding claim. -/
namespace Powers

abbrev Size (A : Type) := Count (fun _ : A => True)

theorem Size.option {A : Type} {n : Nat} (h : Size A n) : Size (Option A) (n+1) := by
  obtain ⟨xs,d,l,m⟩ := h
  refine ⟨none :: xs.map some, ?_, by simp [l], ?_⟩
  · rw [List.nodup_cons]
    exact ⟨by simp, List.pairwise_map.mpr (d.imp fun ne e => ne (Option.some.inj e))⟩
  · intro x
    cases x <;> simp [m]

/-- Class labels are exchanged after every move. -/
structure Board where
  R : Type
  C : Type
  G : Graph R C
  mark : C

namespace Board

def grow (b : Board) : Board :=
  ⟨Option b.C, Option b.R, transpose (twin b.G b.mark), none⟩

def run (b : Board) : Nat → Board
  | 0 => b
  | k+1 => (run b k).grow

def Ready (b : Board) := Two b.G b.mark

def Realizes (b : Board) (side exponent : Nat) :=
  Size b.R side ∧ Size b.C side ∧ HasPermanent b.G (2^exponent)

theorem grows {b : Board} {s n : Nat} (h : b.Realizes s n) :
    b.grow.Realizes (s+1) (n+1) := by
  unfold Realizes
  rw [Nat.pow_succ]
  exact ⟨h.2.1.option, h.1.option, transpose_count (twin_count b.mark h.2.2)⟩

theorem iterate {b : Board} {s n : Nat} (h : b.Realizes s n) (k : Nat) :
    (b.run k).Realizes (s+k) (n+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact grows ih

theorem ready_after (b : Board) (k : Nat) : (b.run (k+1)).Ready :=
  next_two (b.run k).G (b.run k).mark

end Board

def start : Board := ⟨I, I, seed, 4⟩

theorem start_ready : start.Ready := by
  change Two seed 4
  refine ⟨(0 : I), (2 : I), by decide, ?_⟩
  change ∀ i : I, 4 ∈ rows i ↔ i = 0 ∨ i = 2
  decide +kernel

theorem start_spec : start.Realizes 5 5 := by
  have h : Size I 5 :=
    ⟨List.finRange 5, List.nodup_finRange 5, List.length_finRange, by simp⟩
  exact ⟨h,h,seed_count⟩

theorem from_seed (k : Nat) :
    (start.run k).Realizes (5+k) (5+k) ∧ (start.run k).Ready := by
  refine ⟨Board.iterate start_spec k, ?_⟩
  cases k with
  | zero => exact start_ready
  | succ k => exact Board.ready_after start k

def edge : Board := ⟨Unit, Unit, fun _ _ => True, ()⟩

theorem edge_spec : edge.Realizes 1 0 := by
  have s : Size Unit 1 := ⟨[()], by simp, rfl, by simp⟩
  let M : Graph Unit Unit := fun _ _ => True
  have p : Perfect M M :=
    ⟨fun _ _ h => h, fun _ => ⟨(),by simp [M]⟩, fun _ => ⟨(),by simp [M]⟩⟩
  refine ⟨s,s, ?_⟩
  change HasPermanent M 1
  refine ⟨[M], by simp, rfl, ?_⟩
  intro N
  rw [List.mem_singleton]
  constructor
  · rintro rfl
    exact p
  · intro h
    funext x y
    obtain ⟨z,u⟩ := h.row x
    exact propext ⟨fun _ => trivial, fun _ => (u y).mpr (Subsingleton.elim _ _)⟩

theorem from_edge (n : Nat) : (edge.run n).Realizes (n+1) n := by
  simpa [Nat.add_comm] using Board.iterate edge_spec n

/-- Select the smaller seed exactly for exponents below five. -/
def witness (n : Nat) := if n < 5 then edge.run n else start.run (n-5)

theorem all_powers (n : Nat) :
    (witness n).Realizes (if n < 5 then n+1 else n) n ∧
    (0 < n → (witness n).Ready) := by
  unfold witness
  split
  · refine ⟨from_edge n, ?_⟩
    cases n with
    | zero => omega
    | succ k => exact fun _ => Board.ready_after edge k
  · obtain ⟨h,r⟩ := from_seed (n-5)
    rw [Nat.add_sub_of_le (by omega : 5 ≤ n)] at h
    exact ⟨h,fun _ => r⟩

#print axioms Powers.Board.iterate
#print axioms Powers.from_seed
#print axioms Powers.from_edge
#print axioms Powers.all_powers
end Powers

import Family

/-!
Perfect matchings and rotation data for MathOverflow 273408 (Turbo).
The rotation and twin construction follow the revised Sinity note on
powers of two. AI-assisted formalization. No surface theory is assumed
or proved. All finite certificates use kernel reduction.
-/
namespace Powers


section Rotation
abbrev V := Sum I I
abbrev Dart := V × V
open Sum

def rot : V → List V
  | inl i => (rows i).map inr
  | inr j => (cols j).map inl

def verts : List V := (List.finRange 5).map inl ++ (List.finRange 5).map inr

def darts := verts.flatMap fun i => (rot i).map (i, ·)

theorem dart_iff (i j : V) : (i,j) ∈ darts ↔ j ∈ rot i := by
  have h : i ∈ verts := by cases i <;> simp [verts]
  simp [darts, h]

/-- Reverse a dart, then take the next neighbour cyclically.
The fallback is irrelevant on darts. -/
def step (d : Dart) : Dart :=
  let ns := rot d.2
  (d.2, ns[(ns.idxOf d.1 + 1) % ns.length]?.getD d.1)

abbrev Quad := I × I × I × I

def faces : List Quad :=
  [(0,1,1,3), (0,2,4,1), (0,3,2,4), (0,4,2,2), (1,0,4,3),
   (1,1,3,0), (2,0,3,2), (2,1,4,0), (2,3,3,1), (3,3,4,2)]

def boundary (q : Quad) : List Dart :=
  let (a,b,c,d) := q
  [(inl a,inr b), (inr b,inl c), (inl c,inr d), (inr d,inl a)]

def around (q : Quad) : Prop :=
  let (a,b,c,d) := q
  a ≠ c ∧ b ≠ d ∧
  step (inl a,inr b) = (inr b,inl c) ∧ step (inr b,inl c) = (inl c,inr d) ∧
  step (inl c,inr d) = (inr d,inl a) ∧ step (inr d,inl a) = (inl a,inr b)

instance (q : Quad) : Decidable (around q) := by unfold around; dsimp; infer_instance

set_option maxHeartbeats 4000000 in
/-- Each cyclic order lists precisely the neighbours on its side.
The face boundaries partition the entire dart set into simple four-cycles. -/
theorem rotation :
    (∀ i j : I, j ∈ rows i ↔ i ∈ cols j) ∧
    (∀ v ∈ verts, (rot v).Nodup) ∧
    darts.Nodup ∧ darts.length = 40 ∧
    faces.length = 10 ∧ (∀ q ∈ faces, around q) ∧
    (faces.flatMap boundary).Nodup ∧
    (∀ d ∈ darts, d ∈ faces.flatMap boundary) ∧
    (∀ d ∈ faces.flatMap boundary, d ∈ darts) := by
  repeat' first | apply And.intro | decide +kernel

/-- Column 1 and row 2 give a connected spanning double star. -/
theorem hubs : (∀ i : I, seed i 1) ∧ (∀ j : I, seed 2 j) := by
  unfold seed
  decide +kernel

end Rotation

#print axioms Powers.Count.unique
#print axioms Powers.hubs
#print axioms Powers.start_ready
#print axioms Powers.dart_iff
#print axioms Powers.rotation
end Powers

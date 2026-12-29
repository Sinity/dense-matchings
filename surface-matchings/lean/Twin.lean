import Matching

/-! Twin extension. The two classes of new matchings are distinguished by
the partner of the new row. The count does not require a degree bound. -/
namespace Powers
variable {A R C : Type} {G M : Graph R C} {n : Nat}

theorem Count.partition {P S : A → Prop} (h : Count (fun x => P x ∧ S x) n)
    (k : Count (fun x => P x ∧ ¬ S x) n) : Count P (n * 2) := by
  obtain ⟨xs,dx,lx,mx⟩ := h
  obtain ⟨ys,dy,ly,my⟩ := k
  refine ⟨xs ++ ys, List.nodup_append.mpr ⟨dx,dy,?_⟩, by simp [lx,ly,Nat.mul_two], ?_⟩
  · rintro a ha _ hb rfl
    exact ((my _).mp hb).2 ((mx _).mp ha).2
  · intro x
    by_cases h : S x <;> simp [mx,my,h]

def transpose (G : Graph R C) : Graph C R := fun c r => G r c

theorem Perfect.transpose (h : Perfect G M) : Perfect (transpose G) (transpose M) :=
  ⟨fun _ _ => h.sub _ _, h.col, h.row⟩

theorem transpose_count (h : HasPermanent G n) : HasPermanent (transpose G) n := by
  apply h.map transpose
  · exact fun _ _ _ _ eq => congrArg transpose eq
  · intro N
    exact ⟨fun p => ⟨transpose N,p.transpose,rfl⟩, by rintro ⟨_,p,rfl⟩; exact p.transpose⟩

/-- The extra column copies c. The extra row meets just these twins. -/
def twin (G : Graph R C) (c : C) : Graph (Option R) (Option C)
  | none, y => y = none ∨ y = some c
  | some r, none => G r c
  | some r, some j => G r j

def direct (M : Graph R C) : Graph (Option R) (Option C)
  | none, none => True
  | some r, some j => M r j
  | _, _ => False

theorem direct_perfect (c : C) (h : Perfect G M) : Perfect (twin G c) (direct M) := by
  constructor
  · rintro (_|r) (_|j) e
    · exact Or.inl rfl
    · contradiction
    · contradiction
    · exact h.sub r j e
  · rintro (_|r)
    · exact ⟨none, by intro y; cases y <;> simp [direct]⟩
    · obtain ⟨j,u⟩ := h.row r
      exact ⟨some j, by intro y; cases y <;> simp [direct,u]⟩
  · rintro (_|j)
    · exact ⟨none, by intro y; cases y <;> simp [direct]⟩
    · obtain ⟨r,u⟩ := h.col j
      exact ⟨some r, by intro y; cases y <;> simp [direct,u]⟩

theorem One.restrict {P : Option A → Prop} (h : One P) (hn : ¬ P none) :
    One (fun x => P (some x)) := by
  obtain ⟨_|x,u⟩ := h
  · exact False.elim (hn ((u none).mpr rfl))
  · exact ⟨x, fun y => by simp [u]⟩

theorem direct_iff (c : C) (N : Graph (Option R) (Option C)) :
    Perfect (twin G c) N ∧ N none none ↔ ∃ M, Perfect G M ∧ direct M = N := by
  constructor
  · rintro ⟨h,e⟩
    have hr (j : C) : ¬ N none (some j) := fun f => by cases (h.row none).unique e f
    have hc (r : R) : ¬ N (some r) none := fun f => by cases (h.col none).unique e f
    refine ⟨fun r j => N (some r) (some j),
      ⟨fun r j => h.sub (some r) (some j), fun r => (h.row (some r)).restrict (hc r),
       fun j => (h.col (some j)).restrict (hr j)⟩, ?_⟩
    funext x y
    cases x <;> cases y <;> simp [direct,e,hr,hc]
  · rintro ⟨M,h,rfl⟩
    exact ⟨direct_perfect c h,trivial⟩

section Swap
variable [DecidableEq C] (c : C)

def swap : Option C → Option C
  | none => some c
  | some j => if j = c then none else some j

theorem swap_twice (x : Option C) : swap c (swap c x) = x := by
  cases x with
  | none => simp [swap]
  | some j => by_cases h : j = c <;> simp [swap,h]

def exchange (N : Graph (Option R) (Option C)) : Graph (Option R) (Option C) :=
  fun x y => N x (swap c y)

theorem exchange_twice (N : Graph (Option R) (Option C)) :
    exchange c (exchange c N) = N := by
  funext x y
  simp [exchange,swap_twice]

theorem exchange_perfect {N : Graph (Option R) (Option C)} (h : Perfect (twin G c) N) :
    Perfect (twin G c) (exchange c N) := by
  constructor
  · intro x y e
    have a := h.sub x (swap c y) e
    cases y with
    | none => cases x <;> simp_all [swap,twin]
    | some j => by_cases b : j = c <;> cases x <;> simp_all [swap,twin]
  · intro x
    obtain ⟨j,u⟩ := h.row x
    refine ⟨swap c j, fun y => (u _).trans ?_⟩
    constructor <;> intro e <;> simpa only [swap_twice] using congrArg (swap c) e
  · exact fun y => h.col (swap c y)

/-- The exchange involution identifies the two disjoint classes. -/
theorem exchange_iff (N : Graph (Option R) (Option C)) :
    Perfect (twin G c) N ∧ ¬ N none none ↔
    ∃ M, (Perfect (twin G c) M ∧ M none none) ∧ exchange c M = N := by
  constructor
  · rintro ⟨h,hn⟩
    refine ⟨exchange c N, ⟨exchange_perfect c h, ?_⟩, exchange_twice c N⟩
    obtain ⟨y,u⟩ := h.row none
    have e := (u y).mpr rfl
    rcases h.sub none y e with rfl|rfl
    · contradiction
    · exact e
  · rintro ⟨M,⟨h,e⟩,rfl⟩
    refine ⟨exchange_perfect c h, fun f => ?_⟩
    cases (h.row none).unique e (show M none (some c) from f)

end Swap

theorem twin_count (c : C) (h : HasPermanent G n) : HasPermanent (twin G c) (n * 2) := by
  classical
  have first := h.map direct (fun M N _ _ eq =>
    funext fun r => funext fun j => congrFun (congrFun eq (some r)) (some j)) (direct_iff c)
  exact Count.partition (S := fun N => N none none) first
    (first.map (exchange c) (fun _ _ _ _ eq => by
      simpa only [exchange_twice] using congrArg (exchange c) eq) (exchange_iff c))

def Two (G : Graph R C) (c : C) :=
  ∃ a b, a ≠ b ∧ ∀ r, G r c ↔ r = a ∨ r = b

/-- After exchanging the classes, the new row is the next marked column. -/
theorem next_two (G : Graph R C) (c : C) : Two (transpose (twin G c)) none :=
  ⟨none,some c,(by intro h; cases h),fun _ => Iff.rfl⟩

#print axioms Powers.next_two
#print axioms Powers.transpose_count
#print axioms Powers.direct_iff
#print axioms Powers.exchange_iff
#print axioms Powers.twin_count
end Powers

import Std

/-! Exact counting by duplicate-free exhaustive lists. Both color classes
may be arbitrary types. No decidable equality on matching relations is needed. -/
namespace Powers

abbrev Graph (R C : Type) := R → C → Prop

def Count {A : Type} (P : A → Prop) (n : Nat) : Prop :=
  ∃ xs : List A, xs.Nodup ∧ xs.length = n ∧ ∀ x, x ∈ xs ↔ P x

variable {A B R C : Type} {n : Nat} {P : A → Prop} {Q : B → Prop}

/-- The exhaustive-list definition determines a unique number. -/
theorem Count.unique {m : Nat} (h : Count P n) (k : Count P m) : n = m := by
  obtain ⟨xs,d,rfl,u⟩ := h
  obtain ⟨ys,e,rfl,v⟩ := k
  exact ((List.perm_ext_iff_of_nodup d e).mpr fun a => (u a).trans (v a).symm).length_eq

theorem Count.map (h : Count P n) (f : A → B)
    (inj : ∀ x y, P x → P y → f x = f y → x = y)
    (spec : ∀ y, Q y ↔ ∃ x, P x ∧ f x = y) : Count Q n := by
  obtain ⟨xs,nd,len,mem⟩ := h
  refine ⟨xs.map f, ?_, by simpa using len, fun y => by simp [spec y, mem]⟩
  apply List.pairwise_map.mpr
  exact nd.imp_of_mem fun hx hy ne eq =>
    ne (inj _ _ ((mem _).mp hx) ((mem _).mp hy) eq)

def One (P : A → Prop) := ∃ x, ∀ y, P y ↔ y = x

theorem One.unique {x y : A} (h : One P) (hx : P x) (hy : P y) : x = y := by
  obtain ⟨_,u⟩ := h
  exact ((u x).mp hx).trans ((u y).mp hy).symm

/-- A spanning subrelation containing exactly one edge per row and per column. -/
structure Perfect (G M : Graph R C) : Prop where
  sub : ∀ r c, M r c → G r c
  row : ∀ r, One (M r)
  col : ∀ c, One (fun r => M r c)

abbrev HasPermanent (G : Graph R C) := Count (Perfect G)

end Powers

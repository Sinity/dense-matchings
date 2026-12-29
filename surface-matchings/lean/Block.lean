import Weights
import Triangle

namespace Weights

/-- Deletion fibers indexed by old column. Each entry gives the old
column used by each old row, in row order. -/
abbrev Fibers := Nat → List (List Nat)
abbrev Matching := Nat × List Nat × State

def pairs (xs : List (List Nat)) (ys : List State) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

theorem pairs_size (xs : List (List Nat)) (ys : List State) :
    (pairs xs ys).length = ys.length * xs.length := by
  induction xs <;> simp_all [pairs, Nat.mul_succ, Nat.add_comm]

theorem pairs_unique {xs : List (List Nat)} {ys : List State}
    (hx : xs.Nodup) (hy : ys.Nodup) : (pairs xs ys).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    unfold pairs
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨List.Pairwise.map _ (by simp) hy, ih hx.2, ?_⟩
    intro a ha b hb
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨z,hz,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
    intro e
    have he : x = z := congrArg Prod.fst e
    exact hx.1 (he.symm ▸ hz)

def shift (m : Matching) : Matching := (m.1+1,m.2)

def assemble (L : Nat) (f : Fibers) : List Nat → List Matching
  | [] => []
  | w :: ws =>
    (pairs (f 0) (extensions L w)).map (fun q => (0,q)) ++
    (assemble L (fun i => f (i+1)) ws).map shift

theorem assemble_size (L : Nat) (f : Fibers) (ws ps : List Nat)
    (hl : ws.length = ps.length)
    (hc : ∀ i p, ps[i]? = some p → (f i).length = p)
    (hb : ∀ w ∈ ws, w < 2^L) :
    (assemble L f ws).length = dot ws ps := by
  induction ws generalizing f ps with
  | nil => simp [assemble, dot]
  | cons w ws ih =>
    cases ps with
    | nil => simp at hl
    | cons p ps =>
      rw [assemble, List.length_append, List.length_map, List.length_map,
        pairs_size, size_extensions, Nat.mod_eq_of_lt (hb w (by simp)), hc 0 p rfl,
        ih _ ps (by simpa using hl) (fun i x h => hc (i+1) x h)
          (fun x h => hb x (by simp [h]))]
      rfl

theorem assemble_unique (L : Nat) (f : Fibers) (ws : List Nat)
    (hu : ∀ i, (f i).Nodup) : (assemble L f ws).Nodup := by
  induction ws generalizing f with
  | nil => simp [assemble]
  | cons w ws ih =>
    rw [assemble, List.nodup_append]
    refine ⟨List.Pairwise.map _ (by simp) (pairs_unique (hu 0)
      (List.Pairwise.filter _ (unique_states L))),
      List.Pairwise.map _ ?_ (ih _ (fun i => hu (i+1))), ?_⟩
    · rintro ⟨a,x⟩ ⟨b,y⟩ h e
      exact h (by simpa [shift] using e)
    · intro a ha b hb
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hb
      simp [shift]

theorem mem_assemble (L : Nat) (f : Fibers) (ws : List Nat)
    (i : Nat) (x : List Nat) (s : State) :
    (i,x,s) ∈ assemble L f ws ↔
      ∃ w, ws[i]? = some w ∧ x ∈ f i ∧ valid L s ∧ edge w s = true := by
  induction ws generalizing f i with
  | nil => simp [assemble]
  | cons w ws ih =>
    have step : (i,x,s) ∈ (assemble L (fun j => f (j+1)) ws).map shift ↔
        ∃ j, i = j+1 ∧ (j,x,s) ∈ assemble L (fun k => f (k+1)) ws := by
      rw [List.mem_map]
      constructor
      · rintro ⟨⟨j,y,t⟩,h,e⟩
        simp only [shift, Prod.mk.injEq] at e
        obtain ⟨rfl,rfl,rfl⟩ := e
        exact ⟨j,rfl,h⟩
      · rintro ⟨j,rfl,h⟩
        exact ⟨(j,x,s),h,rfl⟩
    rw [assemble, List.mem_append, step]
    cases i with
    | succ i => simp [ih]
    | zero =>
      simp only [Nat.zero_ne_add_one, false_and, exists_false, or_false,
        List.getElem?_cons_zero, Option.some.injEq]
      simp only [pairs, List.mem_map, List.mem_flatMap, extensions, List.mem_filter,
        mem_states, Prod.mk.injEq]
      grind

/-- m old rows and m+1 old columns. The head i records the deleted column. -/
def minor (m : Nat) (A : Nat → Nat → Prop) (i : Nat) (x : List Nat) :=
  (i :: x).Perm (List.range (m+1)) ∧ ∀ r j, x[r]? = some j → A r j

/-- A matching recorded by its crossing edge (spare row to i), its old
row assignments x, and its new column assignments s.2. Columns outside
the weight list have no crossing edges. -/
def perfect (m L : Nat) (A : Nat → Nat → Prop) (ws : List Nat)
    (i : Nat) (x : List Nat) (s : State) :=
  minor m A i x ∧ valid L s ∧ ∃ w, ws[i]? = some w ∧ edge w s = true

theorem gadget (m L : Nat) (A : Nat → Nat → Prop) (f : Fibers)
    (ws ps : List Nat) (hl : ws.length = ps.length)
    (hf : ∀ i x, x ∈ f i ↔ minor m A i x) (hu : ∀ i, (f i).Nodup)
    (hc : ∀ i p, ps[i]? = some p → (f i).length = p)
    (hb : ∀ w ∈ ws, w < 2^L) :
    (assemble L f ws).Nodup ∧ (assemble L f ws).length = dot ws ps ∧
    ∀ i x s, (i,x,s) ∈ assemble L f ws ↔ perfect m L A ws i x s := by
  refine ⟨assemble_unique L f ws hu, assemble_size L f ws ps hl hc hb, ?_⟩
  intro i x s
  rw [mem_assemble]
  constructor
  · rintro ⟨w,hw,hx,hs,he⟩
    exact ⟨(hf i x).mp hx,hs,w,hw,he⟩
  · rintro ⟨hx,hs,w,hw,he⟩
    exact ⟨w,hw,(hf i x).mpr hx,hs,he⟩

def bits (n : Nat) := if n = 0 then 0 else n.log2 + 1

theorem fits_bits (n : Nat) : n < 2 ^ bits n := by
  by_cases h : n = 0
  · simp [h, bits]
  · simpa [bits, h] using (Nat.lt_log2_self (n := n))

/-- The selected minors are the initial columns. Old columns can always
be labelled in this order. The new row and column counts are L+1 and L,
where L is the bit length of the actual maximum. -/
theorem realize (m : Nat) (A : Nat → Nat → Prop) (f : Fibers)
    (p : Nat) (ds : List Nat) (N : Int) (hp : 0 < p)
    (pos : ∀ d ∈ ds, 0 < d) (last : ds.getLast? = some 1)
    (hN : (cost p p ds : Int) ≤ N)
    (hf : ∀ i x, x ∈ f i ↔ minor m A i x) (hu : ∀ i, (f i).Nodup)
    (hc : ∀ i q, (values p ds)[i]? = some q → (f i).length = q) :
    ∃ (ws : List Nat) (M : Nat), ws.length = (values p ds).length ∧
      ws.max? = some M ∧ M ≤ N.toNat/p ∧ (dot ws (values p ds) : Int) = N ∧
      (assemble (bits M) f ws).Nodup ∧
      ((assemble (bits M) f ws).length : Int) = N ∧
      ∀ i x s, (i,x,s) ∈ assemble (bits M) f ws ↔ perfect m (bits M) A ws i x s := by
  obtain ⟨ws,hl,he,hb⟩ := representInt p ds N hp pos last hN
  cases hm : ws.max? with
  | none =>
    have h := List.max?_eq_none_iff.mp hm
    cases ds <;> simp [values, h] at hl
  | some M =>
    obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
    obtain ⟨hn,hs,hg⟩ := gadget m (bits M) A f ws (values p ds) hl hf hu hc
      (fun w hw => Nat.lt_of_le_of_lt (hmax w hw) (fits_bits M))
    exact ⟨ws,M,hl,hm,hb M hmem,he,hn,by rw [hs,he],hg⟩

example : (extensions 0 0).length = 0 := by decide
example : (extensions 1 1).length = 1 := by decide
example : (extensions 5 21).length = 21 := by decide
example : (extensions 3 8).length = 0 := by decide

#print axioms gadget
#print axioms realize
end Weights

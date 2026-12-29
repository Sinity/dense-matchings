import PathGap
import Block

/-!
# Path minors for the reserve construction

From the dense block in Sinity, *Dense bipartite graphs with exactly
2^n perfect matchings* (motivated by Turbo's MO 273408).
AI-assisted Lean formalization. Counts here are of matching records.
-/
namespace BlockJoin

open Weights

/-- Zero-based old rows. The permutation in `minor` supplies the bounds. -/
def allowed (r c : Nat) : Prop := c ≠ r ∧ c ≠ r+1

def assignments (r : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, C => C.flatMap fun c =>
    if c = r ∨ c = r+1 then []
    else (assignments (r+1) n (C.erase c)).map (c :: ·)

/-- Out-of-range columns cannot be deleted. -/
def fibers (m : Nat) : Fibers := fun i =>
  if i ≤ m then assignments 0 m ((List.range (m+1)).erase i) else []

def p (h : Nat) : Nat := (PathGap.p (2*h) 0).toNat

def ds (h : Nat) : List Nat :=
  (List.range h).map fun i => (PathGap.gap (2*h-2*i-1)).toNat

theorem p_pos (h : Nat) (hh : 2 ≤ h) : 0 < p h := by
  unfold p
  have := PathGap.p_zero_pos (2*h) (by omega)
  omega

@[simp] theorem ds_length (h : Nat) : (ds h).length = h := by simp [ds]

theorem ds_get (h i : Nat) (hi : i < h) :
    (ds h)[i]? = some (PathGap.gap (2*h-2*i-1)).toNat := by
  simp [ds, List.getElem?_range hi]

theorem ds_pos (h : Nat) : ∀ d ∈ ds h, 0 < d := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
  have := List.mem_range.mp hi
  have := PathGap.gap_pos (2*h-2*i-1) (by omega)
  omega

theorem ds_last (h : Nat) (hh : 0 < h) : (ds h).getLast? = some 1 := by
  rw [List.getLast?_eq_getElem?, ds_length, ds_get _ _ (by omega),
    show 2*h-2*(h-1)-1 = 1 by omega, PathGap.gap_one]
  rfl

private theorem perm_head (c : Nat) (x C : List Nat) :
    (c :: x).Perm C ↔ c ∈ C ∧ x.Perm (C.erase c) := by
  constructor
  · intro hp
    exact ⟨hp.subset (by simp), by simpa using hp.erase c⟩
  · rintro ⟨hc,hp⟩
    exact (hp.cons c).trans (List.perm_cons_erase hc).symm

private theorem mem_assignments (r n : Nat) (C x : List Nat) (hl : C.length = n) :
    x ∈ assignments r n C ↔
      x.Perm C ∧ ∀ k j, x[k]? = some j → allowed (r+k) j := by
  induction n generalizing r C x with
  | zero =>
    rw [List.length_eq_zero_iff.mp hl]
    cases x <;> simp [assignments, List.perm_nil]
  | succ n ih =>
    rw [assignments, List.mem_flatMap]
    constructor
    · rintro ⟨c,hc,h⟩
      split at h
      · simp at h
      next hgood =>
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        obtain ⟨hp,ha⟩ := (ih _ _ _ (by rw [List.length_erase_of_mem hc, hl]; rfl)).mp hy
        refine ⟨(perm_head _ _ _).mpr ⟨hc,hp⟩, ?_⟩
        intro k j hj
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst j
          simpa [allowed] using hgood
        | succ k =>
          rw [show r+k.succ = r+1+k by omega]
          exact ha k j hj
    · rintro ⟨hp,ha⟩
      cases x with
      | nil => have := hp.length_eq; simp [hl] at this
      | cons c x =>
        obtain ⟨hc,hx⟩ := (perm_head _ _ _).mp hp
        have hgood : ¬(c = r ∨ c = r+1) := by simpa [allowed] using ha 0 c rfl
        refine ⟨c,hc,?_⟩
        rw [ite_eq_right hgood, List.mem_map]
        refine ⟨x, (ih _ _ _ (by rw [List.length_erase_of_mem hc, hl]; rfl)).mpr
          ⟨hx,?_⟩, rfl⟩
        intro k j hj
        rw [show r+1+k = r+k.succ by omega]
        exact ha (k+1) j hj

private theorem assignments_nodup (r n : Nat) (C : List Nat) (hd : C.Nodup) :
    (assignments r n C).Nodup := by
  induction n generalizing r C with
  | zero => simp [assignments]
  | succ n ih =>
    rw [assignments]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro c _
      split
      · simp
      · exact List.Pairwise.map _ (by simp) (ih _ _ (hd.erase c))
    · apply List.Pairwise.imp _ hd
      intro c d hne x hx y hy
      split at hx
      · simp at hx
      split at hy
      · simp at hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      simp [hne]

private theorem flat_length (C : List Nat) (f : Nat → List (List Nat)) :
    ((C.flatMap f).length : Int) = (C.map fun c => ((f c).length : Int)).sum := by
  induction C <;> simp_all

private theorem assignments_length (r n : Nat) (C : List Nat) (hl : C.length = n) :
    ((assignments r n C).length : Int) = PathGap.perm r n C := by
  induction n generalizing r C with
  | zero => simp [assignments, PathGap.perm, hl, PathGap.fact]
  | succ n ih =>
    rw [assignments, PathGap.perm, flat_length]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    split
    · simp
    · rw [List.length_map, ih _ _ (by rw [List.length_erase_of_mem hc, hl]; rfl)]

theorem fibers_out (m i : Nat) (hi : m < i) : fibers m i = [] := by
  simp [fibers, Nat.not_le.mpr hi]

theorem mem_fibers (m i : Nat) (x : List Nat) :
    x ∈ fibers m i ↔ minor m allowed i x := by
  rw [minor, perm_head]
  by_cases hi : i ≤ m
  · have hm := List.mem_range.mpr (Nat.lt_succ_of_le hi)
    simp [fibers, hi, hm, mem_assignments 0 m _ x
      (by rw [List.length_erase_of_mem hm, List.length_range]; rfl)]
  · simp [fibers, hi, List.mem_range, Nat.lt_succ_iff]

theorem fibers_nodup (m i : Nat) : (fibers m i).Nodup := by
  unfold fibers
  split
  · exact assignments_nodup _ _ _ (List.nodup_range.erase i)
  · simp

theorem fibers_length (m i : Nat) (hi : i ≤ m) :
    ((fibers m i).length : Int) = PathGap.p m i := by
  simp only [fibers, ite_eq_left hi, PathGap.p]
  apply assignments_length
  rw [List.length_erase_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le hi)), List.length_range]
  rfl

private theorem values_zero (a : Nat) (l : List Nat) :
    (values a l)[0]? = some a := by
  cases l <;> rfl

private theorem values_step (a i d v : Nat) (l : List Nat)
    (hd : l[i]? = some d) (hv : (values a l)[i]? = some v) :
    (values a l)[i+1]? = some (v+d) := by
  induction l generalizing a i with
  | nil => simp at hd
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, values_zero] at hd hv
      subst d v
      exact values_zero (a+x) xs
    | succ i => exact ih (a+x) i hd hv

theorem values_length (h : Nat) : (values (p h) (ds h)).length = h+1 := by
  suffices ∀ (l : List Nat) (a : Nat), (values a l).length = l.length+1 by
    rw [this, ds_length]
  intro l
  induction l <;> simp_all [values]

theorem values_get (h i : Nat) (hi : i ≤ h) :
    (values (p h) (ds h))[i]? = some (PathGap.p (2*h) i).toNat := by
  induction i with
  | zero => exact values_zero _ _
  | succ i ih =>
    have step := values_step _ _ _ _ _ (ds_get h i hi) (ih (by omega))
    rw [step]
    have := PathGap.difference (2*h) i (by omega)
    have := PathGap.increasing h i hi
    have hn : 0 ≤ PathGap.p (2*h) i := PathGap.perm_nonneg _ _ _
    congr 1
    omega

/-- All selected columns, including the middle column h. -/
theorem values_eq (h : Nat) :
    values (p h) (ds h) =
      (List.range (h+1)).map fun i => (PathGap.p (2*h) i).toNat := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i ≤ h
  · rw [values_get h i hi, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by rw [values_length]; omega),
      List.getElem?_eq_none (by simp; omega)]

/-- Reserve and triangular construction with the actual path deletion fibers.
Only the initial h+1 old columns can be exits. -/
theorem realize (h : Nat) (N : Int) (hh : 2 ≤ h)
    (hN : (cost (p h) (p h) (ds h) : Int) ≤ N) :
    ∃ (ws : List Nat) (M : Nat), ws.length = h+1 ∧
      ws.max? = some M ∧ M ≤ N.toNat / p h ∧
      (dot ws (values (p h) (ds h)) : Int) = N ∧
      (assemble (bits M) (fibers (2*h)) ws).Nodup ∧
      ((assemble (bits M) (fibers (2*h)) ws).length : Int) = N ∧
      ∀ i x s, (i,x,s) ∈ assemble (bits M) (fibers (2*h)) ws ↔
        perfect (2*h) (bits M) allowed ws i x s := by
  rw [← values_length h]
  apply Weights.realize _ _ _ _ _ _ (p_pos h hh) (ds_pos h) (ds_last h (by omega))
    hN (mem_fibers _) (fibers_nodup _)
  intro i q hq
  have hi : i ≤ h := by
    obtain ⟨hl,_⟩ := List.getElem?_eq_some_iff.mp hq
    rw [values_length] at hl
    omega
  rw [values_get h i hi, Option.some.injEq] at hq
  have := fibers_length (2*h) i (by omega)
  omega

-- First admissible board and its exact reserve threshold.
example : p 2 = 3 ∧ ds 2 = [1,1] ∧ values (p 2) (ds 2) = [3,4,5] ∧
    cost (p 2) (p 2) (ds 2) = 6 := by decide +kernel

example : (List.range 6).map (fun i => (fibers 4 i).length) = [3,4,5,4,3,0] := by
  decide +kernel

example : ∃ ws M, ws.length = 3 ∧ ws.max? = some M ∧
    ((assemble (bits M) (fibers 4) ws).length : Int) = 6 := by
  obtain ⟨ws,M,hl,hm,_,_,_,hc,_⟩ := realize 2 6 (by decide) (by decide +kernel)
  exact ⟨ws,M,hl,hm,hc⟩

end BlockJoin

#print axioms BlockJoin.p_pos
#print axioms BlockJoin.ds_length
#print axioms BlockJoin.ds_get
#print axioms BlockJoin.ds_pos
#print axioms BlockJoin.ds_last
#print axioms BlockJoin.fibers_out
#print axioms BlockJoin.mem_fibers
#print axioms BlockJoin.fibers_nodup
#print axioms BlockJoin.fibers_length
#print axioms BlockJoin.values_length
#print axioms BlockJoin.values_get
#print axioms BlockJoin.values_eq
#print axioms BlockJoin.realize

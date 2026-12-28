import Mathlib

/-! Absorption: leftover rows are exchanged with rows of absorbing blocks, one at a time. -/
noncomputable section
open Finset
open scoped Classical
namespace DenseMatchings

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {q T s : ℕ}

/-- rows: `q` blocks of `k` rows, `T` main rows and `s` leftover rows -/
abbrev Rows (q T s k : ℕ) := (Fin q × Fin k) ⊕ (Fin T ⊕ Fin s)

def row {R W : Type*} (x : R × Fin k → W) (ρ : R) : Fin k → W := fun a => x (ρ, a)

/-- After exchanging the first column of `b` with `t`, all `k + 1` rows are legal. -/
def Absorbs (Leg : (Fin k → V) → Prop) (b : Fin k → Fin k → V) (t : Fin k → V) : Prop :=
  Leg (fun l => b l 0) ∧ ∀ l, Leg (Function.update (b l) 0 (t l))

def block (x : Rows q T s k × Fin k → V) (j : Fin q) : Fin k → Fin k → V :=
  fun l => row x (Sum.inl (j, l))

/-- exchange leftover row `i` with the first column of block `j` -/
def swapFun (i : Fin s) (j : Fin q) : Rows q T s k × Fin k → Rows q T s k × Fin k
  | (Sum.inl (j', l), a) =>
      if j' = j ∧ a = 0 then (Sum.inr (Sum.inr i), l) else (Sum.inl (j', l), a)
  | (Sum.inr (Sum.inl t), a) => (Sum.inr (Sum.inl t), a)
  | (Sum.inr (Sum.inr i'), l) =>
      if i' = i then (Sum.inl (j, l), 0) else (Sum.inr (Sum.inr i'), l)

theorem swapFun_involutive (i : Fin s) (j : Fin q) :
    Function.Involutive (swapFun (k := k) (T := T) i j) := by
  rintro ⟨(⟨j', l⟩ | t | i'), a⟩
  · by_cases h : j' = j ∧ a = 0
    · simp [swapFun, h]
    · simp [swapFun, h]
  · rfl
  · by_cases h : i' = i
    · simp [swapFun, h]
    · simp [swapFun, h]

def swapPerm (i : Fin s) (j : Fin q) : Equiv.Perm (Rows q T s k × Fin k) :=
  (swapFun_involutive i j).toPerm

/-- all rows except the first `u` leftover rows are legal, and every word has at least
`R + u` absorbing blocks -/
def Settled (Leg : (Fin k → V) → Prop) (R u : ℕ) (x : Rows q T s k × Fin k ↪ V) : Prop :=
  (∀ i, Leg (row x (Sum.inr (Sum.inl i)))) ∧ (∀ j l, Leg (row x (Sum.inl (j, l)))) ∧
  (∀ i : Fin s, u ≤ i → Leg (row x (Sum.inr (Sum.inr i)))) ∧
  ∀ t, R + u ≤ (univ.filter fun j => Absorbs Leg (block x j) t).card

omit [Fintype V] [DecidableEq V] in
theorem Settled.swap {Leg : (Fin k → V) → Prop} {R u : ℕ} {x : Rows q T s k × Fin k ↪ V}
    (hx : Settled Leg R (u + 1) x) (hu : u < s) {j : Fin q}
    (hj : Absorbs Leg (block x j) (row x (Sum.inr (Sum.inr ⟨u, hu⟩)))) :
    Settled Leg R u ((swapPerm ⟨u, hu⟩ j).toEmbedding.trans x) := by
  set i : Fin s := ⟨u, hu⟩ with hi
  set x' := (swapPerm i j).toEmbedding.trans x with hx'
  have ap (p) : x' p = x (swapFun i j p) := rfl
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have other {j' : Fin q} (h : j' ≠ j) : block x' j' = block x j' := by
    funext l a
    simp only [block, row, ap, swapFun, h, false_and, ite_false]
  refine ⟨fun t => ?_, fun j' l => ?_, fun i' hi' => ?_, fun t => ?_⟩
  · exact h1 t
  · by_cases h : j' = j
    · subst h
      have : row x' (Sum.inl (j', l)) =
          Function.update (block x j' l) 0 (row x (Sum.inr (Sum.inr i)) l) := by
        funext a
        by_cases ha : a = 0
        · subst ha
          simp [row, ap, swapFun]
        · rw [Function.update_of_ne ha]
          simp [row, ap, swapFun, ha, block]
      rw [this]
      exact hj.2 l
    · have := congrFun (other h) l
      change Leg (block x' j' l)
      rw [this]
      exact h2 j' l
  · by_cases h : i' = i
    · subst h
      have : row x' (Sum.inr (Sum.inr i)) = fun l => block x j l 0 := by
        funext l
        simp [row, ap, swapFun, block]
      rw [this]
      exact hj.1
    · have e : row x' (Sum.inr (Sum.inr i')) = row x (Sum.inr (Sum.inr i')) := by
        funext l
        simp [row, ap, swapFun, h]
      rw [e]
      refine h3 i' ?_
      have : (i' : ℕ) ≠ u := fun q => h (Fin.ext q)
      omega
  · have le : (univ.filter fun j' => Absorbs Leg (block x j') t).card ≤
        (univ.filter fun j' => Absorbs Leg (block x' j') t).card + 1 := by
      refine le_trans (card_le_card (t := insert j
        (univ.filter fun j' => Absorbs Leg (block x' j') t)) fun j' hj' => ?_)
        (card_insert_le _ _)
      by_cases h : j' = j
      · exact mem_insert.mpr (Or.inl h)
      · refine mem_insert.mpr (Or.inr ?_)
        rw [mem_filter] at hj' ⊢
        rw [other h]
        exact hj'
    have := h4 t
    omega

omit [DecidableEq V] in
theorem settled_step (Leg : (Fin k → V) → Prop) (R u : ℕ) (hu : u < s) :
    (R + (u + 1)) * (univ.filter fun x : Rows q T s k × Fin k ↪ V => Settled Leg R (u + 1) x).card ≤
      q * (univ.filter fun x : Rows q T s k × Fin k ↪ V => Settled Leg R u x).card := by
  set A := univ.filter fun x : Rows q T s k × Fin k ↪ V => Settled Leg R (u + 1) x with hA
  set B := univ.filter fun x : Rows q T s k × Fin k ↪ V => Settled Leg R u x with hB
  let P (x : Rows q T s k × Fin k ↪ V) (j : Fin q) : Prop :=
    Absorbs Leg (block x j) (row x (Sum.inr (Sum.inr ⟨u, hu⟩)))
  calc (R + (u + 1)) * A.card = ∑ _x ∈ A, (R + (u + 1)) := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ A, (univ.filter fun j => P x j).card :=
        sum_le_sum fun x hx => (mem_filter.mp hx).2.2.2.2 _
    _ = ∑ j : Fin q, (A.filter fun x => P x j).card := by
        simp only [card_filter]
        rw [sum_comm]
    _ ≤ ∑ _j : Fin q, B.card := by
        refine sum_le_sum fun j _ => ?_
        refine card_le_card_of_injOn (fun x => (swapPerm ⟨u, hu⟩ j).toEmbedding.trans x)
          (fun x hx => ?_) fun x _ x' _ h => ?_
        · have hx := mem_filter.mp hx
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx.1).2.swap hu hx.2⟩
        · ext p
          have := congrArg (fun e : Rows q T s k × Fin k ↪ V =>
            e ((swapPerm ⟨u, hu⟩ j).symm p)) h
          simpa using this
    _ = q * B.card := by simp

omit [DecidableEq V] in
theorem settled_all (Leg : (Fin k → V) → Prop) (R : ℕ) :
    R ^ s * (univ.filter fun x : Rows q T s k × Fin k ↪ V => Settled Leg R s x).card ≤
      q ^ s * (univ.filter fun x : Rows q T s k × Fin k ↪ V => ∀ ρ, Leg (row x ρ)).card := by
  have ind (u : ℕ) : u ≤ s →
      R ^ u * (univ.filter fun x : Rows q T s k × Fin k ↪ V => Settled Leg R u x).card ≤
      q ^ u * (univ.filter fun x : Rows q T s k × Fin k ↪ V => Settled Leg R 0 x).card := by
    induction u with
    | zero => intro _; simp
    | succ u ih =>
        intro hu
        have h1 := settled_step (q := q) (T := T) Leg R u (by omega : u < s)
        have h2 := ih (by omega)
        calc R ^ (u + 1) * (univ.filter fun x : Rows q T s k × Fin k ↪ V =>
              Settled Leg R (u + 1) x).card
            = R ^ u * (R * (univ.filter fun x : Rows q T s k × Fin k ↪ V =>
              Settled Leg R (u + 1) x).card) := by ring
          _ ≤ R ^ u * ((R + (u + 1)) * (univ.filter fun x : Rows q T s k × Fin k ↪ V =>
              Settled Leg R (u + 1) x).card) := by gcongr; omega
          _ ≤ R ^ u * (q * (univ.filter fun x : Rows q T s k × Fin k ↪ V =>
              Settled Leg R u x).card) := Nat.mul_le_mul_left _ h1
          _ = q * (R ^ u * (univ.filter fun x : Rows q T s k × Fin k ↪ V =>
              Settled Leg R u x).card) := by ring
          _ ≤ q * (q ^ u * (univ.filter fun x : Rows q T s k × Fin k ↪ V =>
              Settled Leg R 0 x).card) := Nat.mul_le_mul_left _ h2
          _ = _ := by ring
  refine (ind s le_rfl).trans (Nat.mul_le_mul_left _ (card_le_card fun x hx => ?_))
  obtain ⟨h1, h2, h3, _⟩ := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rintro (⟨j, l⟩ | i | i)
  · exact h2 j l
  · exact h1 i
  · exact h3 i (Nat.zero_le _)

end DenseMatchings

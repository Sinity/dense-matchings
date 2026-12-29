import FactGap
import BlockJoin

/-!
# Factorial bounds for the reserve and the weights

AI-assisted formalization of the reserve argument in Sinity's surface
matchings paper. We use the stronger path-specific lower bounds and
allow any factorial index between the block size and seven above it.
-/

namespace Reserve
open BlockJoin Weights

private abbrev F (n : Nat) := (PathGap.fact n).toNat

private theorem step (n : Nat) : F (n+1) = F n * (n+1) := by
  have hn : 0 ≤ PathGap.fact n := by
    induction n with
    | zero => decide
    | succ n ih => exact Int.mul_nonneg (by omega) ih
  unfold F
  rw [PathGap.fact, Int.toNat_mul (by omega) hn, Int.toNat_natCast, Nat.mul_comm]

private theorem upper (k n b e : Nat) (hb : 0 < b) (hkn : k ≤ n)
    (hnb : n ≤ b) (he : n ≤ k+e) : F n ≤ F k * b^e := by
  induction e generalizing n with
  | zero => simp [show n = k by omega]
  | succ e ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    by_cases h : k = n
    · subst n
      exact Nat.le_trans (ih k (by omega) hnb (by omega)) (Nat.le_mul_of_pos_right _ hb)
    obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
    rw [step]
    exact Nat.mul_le_mul (ih j (by omega) (by omega) (by omega)) hnb

private theorem lower (m e : Nat) : m^e * F m ≤ F (m+e) := by
  rw [Nat.mul_comm]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.add_succ, step]
    exact Nat.mul_le_mul ih (by omega)

/-- The initial denomination absorbs all but at most nine factors of s!. -/
theorem weight_le (h s N : Nat) (hh : 2 ≤ h) (lo : 2*h ≤ s)
    (hi : s ≤ 2*h+7) (hN : N ≤ (PathGap.fact s).toNat) :
    N / p h ≤ s^9 := by
  have hp : F (2*h-2) ≤ p h :=
    Int.toNat_le_toNat (PathGap.fact_le_p _ 0 (by omega) (by omega))
  apply Nat.div_le_of_le_mul
  exact Nat.le_trans hN (Nat.le_trans
    (upper (2*h-2) s s 9 (by omega) (by omega) (by omega) (by omega))
    (Nat.mul_le_mul_right _ hp))

/-- A coefficient at a nonterminal gap. The numerator is bounded by
r!, where r is m at the first step and q+2 thereafter. -/
private theorem ratio (a q r m : Nat) (hq : 3 ≤ q) (hl : q ≤ r)
    (hr : r ≤ q+2) (hm : r ≤ m) (ha : a ≤ F r) :
    (a-1) / (PathGap.gap q).toNat ≤ m^4 := by
  apply Nat.div_le_of_le_mul
  calc
    a-1 ≤ F r := by omega
    _ ≤ F (q-2) * m^4 := upper _ _ _ _ (by omega) (by omega) hm (by omega)
    _ ≤ _ := Nat.mul_le_mul_right _ (Int.toNat_le_toNat (PathGap.fact_le_gap q hq))

/-- Index the previous gap by prepending the initial denomination. -/
theorem coefficient_le (h i : Nat) (hh : 2 ≤ h) (hi : i < h) :
    (((p h :: ds h)[i]?).getD 0 - 1) / ((ds h)[i]?).getD 0 ≤ (2*h)^4 := by
  rw [ds_get h i hi, Option.getD_some]
  cases i with
  | zero =>
    exact ratio (p h) _ (2*h) _ (by omega) (by omega) (by omega) (by omega)
      (Int.toNat_le_toNat (PathGap.p_upper _ 0 (by omega)))
  | succ i =>
    rw [List.getElem?_cons_succ, ds_get h i (by omega), Option.getD_some]
    by_cases last : i+2 = h
    · rw [show 2*h-2*i-1 = 3 by omega, PathGap.gap_three]
      simp
    exact ratio _ _ (2*h-2*i-1) _ (by omega) (by omega) (by omega) (by omega)
      (Int.toNat_le_toNat (PathGap.gap_upper _))

private theorem total (l : List Nat) (x a B : Nat)
    (bound : ∀ i, i < l.length →
      ((((a :: l)[i]?).getD 0 - 1) / (l[i]?).getD 0) *
        ((values x l)[i]?).getD 0 ≤ B) :
    cost x a l ≤ l.length * B := by
  induction l generalizing x a with
  | nil => simp [cost]
  | cons d l ih =>
    rw [cost, List.length_cons, Nat.succ_mul, Nat.add_comm (l.length * B)]
    refine Nat.add_le_add (bound 0 (by simp)) (ih (x+d) d ?_)
    intro i hi
    exact bound (i+1) (by simpa)

/-- Total reserve for the block of order 2h. -/
theorem cost_le_pow (h : Nat) (hh : 2 ≤ h) :
    cost (p h) (p h) (ds h) ≤ (2*h)^5 * (PathGap.fact (2*h)).toNat := by
  apply Nat.le_trans (total _ _ _ ((2*h)^4 * F (2*h)) ?_)
  · rw [ds_length, ← Nat.mul_assoc, show (2*h)^5 = 2*h * (2*h)^4 from Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  intro i hi
  rw [ds_length] at hi
  rw [values_get h i (by omega), Option.getD_some]
  exact Nat.mul_le_mul (coefficient_le h i hh hi)
    (Int.toNat_le_toNat (PathGap.p_upper _ i (by omega)))

/-- Five further factorial factors cover the entire reserve. -/
theorem cost_le_fact (h : Nat) (hh : 2 ≤ h) :
    cost (p h) (p h) (ds h) ≤ (PathGap.fact (2*h+5)).toNat :=
  Nat.le_trans (cost_le_pow h hh) (lower (2*h) 5)

end Reserve

#print axioms Reserve.weight_le
#print axioms Reserve.coefficient_le
#print axioms Reserve.cost_le_pow
#print axioms Reserve.cost_le_fact

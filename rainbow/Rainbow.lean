import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! Section 3, the residual square. The reduction to these four cells, including
the margin estimates, is a written argument. The four functions record weights
by colour. The no-rainbow assumption here is local to the two diagonals. -/
namespace Rainbow
open Finset
variable {ι : Type*} [Fintype ι]

def Blocked (x y : ι → ℝ) : Prop :=
  ∀ i j, 0 < x i → 0 < y j → i = j

theorem pair (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (cap : ∀ i, x i + y i ≤ 1) (block : Blocked x y)
    (lo : (∑ i, x i) - (∑ i, y i) ≤ 1)
    (hi : (∑ i, y i) - (∑ i, x i) ≤ 1) :
    (∑ i, x i) + (∑ i, y i) ≤ 1 := by
  classical
  by_cases X : ∃ i, 0 < x i
  · obtain ⟨i, xi⟩ := X
    by_cases Y : ∃ j, 0 < y j
    · obtain ⟨j, yj⟩ := Y
      have e := block i j xi yj
      subst j
      have sx : (∑ k, x k) = x i := by
        apply sum_eq_single_of_mem i (mem_univ i)
        intro k _ h
        exact le_antisymm (le_of_not_gt fun p => h (block k i p yj)) (hx k)
      have sy : (∑ k, y k) = y i := by
        apply sum_eq_single_of_mem i (mem_univ i)
        intro k _ h
        exact le_antisymm (le_of_not_gt fun p => h (block i k xi p).symm) (hy k)
      rw [sx, sy]
      exact cap i
    · have h : (∑ i, y i) = 0 := sum_eq_zero fun i _ =>
        le_antisymm (le_of_not_gt fun p => Y ⟨i, p⟩) (hy i)
      linarith
  · have h : (∑ i, x i) = 0 := sum_eq_zero fun i _ =>
      le_antisymm (le_of_not_gt fun p => X ⟨i, p⟩) (hx i)
    linarith

theorem square (x y z w : ι → ℝ) (a m : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i)
    (cap : ∀ i, x i + y i + z i + w i ≤ 1)
    (slack : m - 2*a ≤ 1) (large : 4*a - m > 2)
    (mass : 4*a - m ≤ (∑ i, x i) + (∑ i, y i) + (∑ i, z i) + (∑ i, w i))
    (top : 3*a - m ≤ (∑ i, x i) + (∑ i, y i) ∧ (∑ i, x i) + (∑ i, y i) ≤ a)
    (left : 3*a - m ≤ (∑ i, x i) + (∑ i, z i) ∧ (∑ i, x i) + (∑ i, z i) ≤ a)
    (right : 3*a - m ≤ (∑ i, y i) + (∑ i, w i) ∧ (∑ i, y i) + (∑ i, w i) ≤ a) :
    ¬ (Blocked x w ∧ Blocked y z) := by
  rintro ⟨b, c⟩
  have p := pair x w hx hw (fun i => by linarith [cap i, hy i, hz i]) b
    (by linarith [top.2, right.1]) (by linarith [top.1, right.2])
  have q := pair y z hy hz (fun i => by linarith [cap i, hx i, hw i]) c
    (by linarith [top.2, left.1]) (by linarith [top.1, left.2])
  linarith
end Rainbow

namespace Rainbow

/-- After normalization, an integral third side above the binomial threshold
gives both strict margins, including the exceptional four-row case. -/
theorem margins (n k : ℕ) (hn : 4 ≤ n) (hk : n * (n - 1) / 2 < k)
    (a : ℝ) (total : (k : ℝ) ≤ n * a) :
    (n : ℝ) - 1 < 2*a ∧ (n : ℝ) + 1 < 3*a := by
  have step : n * (n-1) + 2 ≤ 2*k := by
    have even : 2 ∣ n * (n-1) := by
      rcases Nat.even_or_odd n with h|h
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
      · obtain ⟨j,hj⟩ := h
        exact dvd_mul_of_dvd_right (show 2 ∣ n-1 from ⟨j, by omega⟩) _
    omega
  have h : (n : ℝ) * ((n : ℝ)-1) + 2 ≤ 2*(k : ℝ) := by
    have e : (n : ℝ) * ((n-1 : ℕ) : ℝ) + 2 ≤ 2*(k : ℝ) := by exact_mod_cast step
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at e
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have first : (n : ℝ)-1 < 2*a := by
    by_contra! hbad
    nlinarith [mul_le_mul_of_nonneg_left hbad (show (0:ℝ) ≤ n by linarith)]
  refine ⟨first, ?_⟩
  rcases eq_or_lt_of_le hn with e|e
  · subst n
    norm_num at *
    linarith
  · have h5 : (5 : ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
    linarith

/-- Support rank, the active-colour capacity and the mass on uncovered
rows imply the two-cell regime. No claim here about obtaining the LP vertex. -/
theorem terminal (n s m : ℕ) (a : ℝ) (hn : 4 ≤ n)
    (first : (n : ℝ)-1 < 2*a) (second : (n : ℝ)+1 < 3*a)
    (rank : s+m ≤ 2*n-2) (active : 2*a ≤ m)
    (uncovered : ((n : ℝ)-s)*a ≤ m) :
    s+2=n ∧ m=n ∧ (m : ℝ)-2*a < 1 ∧ 4*a-(m : ℝ)>2 ∧ 3*a > m := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hm : n ≤ m := by
    by_contra! h
    have le : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
    linarith
  have eq : s+2=n := by
    by_contra ne
    have h3 : (s:ℝ)+3 ≤ n := by exact_mod_cast (show s+3 ≤ n by omega)
    have r : (s:ℝ)+m+2 ≤ 2*n := by exact_mod_cast (show s+m+2 ≤ 2*n by omega)
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (n:ℝ)-s-3 by linarith)
      (show 0 ≤ a-1 by linarith)]
  have me : m=n := by omega
  subst m
  exact ⟨eq,rfl,by linarith,by linarith,by linarith⟩
end Rainbow

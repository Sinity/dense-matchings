import Mathlib

/-! Weighted sums over words of a fixed length. With weights of total one this is the
expectation over independent letters, with weights one it counts words. -/
noncomputable section
open Finset
namespace DenseMatchings

variable {α : Type*} [Fintype α]

/-- `Ex w m F = ∑ w a₁ ⋯ w aₘ F [a₁, …, aₘ]` -/
def Ex (w : α → ℝ) : ℕ → (List α → ℝ) → ℝ
  | 0, F => F []
  | m + 1, F => ∑ a, w a * Ex w m (fun l => F (a :: l))

variable (w : α → ℝ)

theorem ex_congr {m : ℕ} {F G : List α → ℝ} (h : ∀ l, l.length = m → F l = G l) :
    Ex w m F = Ex w m G := by
  induction m generalizing F G with
  | zero => exact h [] rfl
  | succ m ih =>
    refine sum_congr rfl fun a _ => ?_
    rw [ih fun l hl => h (a :: l) (by simp [hl])]

theorem ex_add (m : ℕ) (F G : List α → ℝ) :
    Ex w m (fun l => F l + G l) = Ex w m F + Ex w m G := by
  induction m generalizing F G with
  | zero => rfl
  | succ m ih => simp only [Ex, ih, mul_add, sum_add_distrib]

theorem ex_mul (m : ℕ) (c : ℝ) (F : List α → ℝ) :
    Ex w m (fun l => c * F l) = c * Ex w m F := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih => simp only [Ex, ih, mul_sum, mul_left_comm]

theorem ex_zero (m : ℕ) : Ex w m (fun _ => 0) = 0 := by
  simpa using ex_mul w m 0 (fun _ => 0)

theorem ex_sum {ι : Type*} (s : Finset ι) (m : ℕ) (F : ι → List α → ℝ) :
    Ex w m (fun l => ∑ i ∈ s, F i l) = ∑ i ∈ s, Ex w m (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ex_zero w m
  | insert i s hi ih => simp only [sum_insert hi, ex_add, ih]

theorem ex_sub (m : ℕ) (F G : List α → ℝ) :
    Ex w m (fun l => F l - G l) = Ex w m F - Ex w m G := by
  have h := ex_add w m F (fun l => (-1) * G l)
  rw [ex_mul] at h
  simpa [sub_eq_add_neg] using h

theorem ex_const (m : ℕ) (c : ℝ) : Ex w m (fun _ => c) = (∑ a, w a) ^ m * c := by
  induction m with
  | zero => simp [Ex]
  | succ m ih => simp only [Ex, ih, ← sum_mul, pow_succ]; ring

/-- product functions -/
theorem ex_prod (m : ℕ) (f : α → ℝ) :
    Ex w m (fun l => (l.map f).prod) = (∑ a, w a * f a) ^ m := by
  induction m with
  | zero => simp [Ex]
  | succ m ih => simp only [Ex, List.map_cons, List.prod_cons, ex_mul, ih, pow_succ, ← mul_assoc,
      ← sum_mul]; ring

theorem ex_snoc (m : ℕ) (F : List α → ℝ) :
    Ex w (m + 1) F = Ex w m (fun l => ∑ a, w a * F (l ++ [a])) := by
  induction m generalizing F with
  | zero => simp [Ex]
  | succ m ih =>
    exact sum_congr rfl fun a _ => congrArg (w a * ·) (ih fun l => F (a :: l))

/-- letters after position `s` do not matter -/
theorem ex_take (one : ∑ a, w a = 1) {s m : ℕ} (h : s ≤ m) (F : List α → ℝ) :
    Ex w m (fun l => F (l.take s)) = Ex w s F := by
  induction s generalizing m F with
  | zero => simp [ex_const, one, Ex]
  | succ s ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.lt_of_lt_of_le s.succ_pos h)
    simp only [Ex, List.take_succ_cons]
    refine sum_congr rfl fun a _ => ?_
    rw [ih (by omega) (fun l => F (a :: l))]

variable {w}

theorem ex_mono (hw : 0 ≤ w) {m : ℕ} {F G : List α → ℝ}
    (h : ∀ l, l.length = m → F l ≤ G l) : Ex w m F ≤ Ex w m G := by
  induction m generalizing F G with
  | zero => exact h [] rfl
  | succ m ih =>
    exact sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (ih fun l hl => h (a :: l) (by simp [hl])) (hw a)

theorem ex_nonneg (hw : 0 ≤ w) {m : ℕ} {F : List α → ℝ}
    (h : ∀ l, l.length = m → 0 ≤ F l) : 0 ≤ Ex w m F := by
  rw [← ex_zero w m]; exact ex_mono hw h

/-- one word is at most the sum over all words -/
theorem le_count {T : ℕ} {F : List α → ℝ} (h : ∀ l, 0 ≤ F l) (e : List α)
    (he : e.length = T) : F e ≤ Ex (fun _ => 1) T F := by
  induction T generalizing F e with
  | zero => rw [List.length_eq_zero_iff.mp he]; exact le_rfl
  | succ T ih =>
    match e, he with
    | a :: e, he =>
      refine (ih (F := fun l => F (a :: l)) (fun l => h _) e (by simpa using he)).trans ?_
      have := single_le_sum (s := univ)
        (f := fun b => (1 : ℝ) * Ex (fun _ => 1) T (fun l => F (b :: l)))
        (fun b _ => mul_nonneg zero_le_one (ex_nonneg (fun _ => zero_le_one) fun l _ => h _))
        (mem_univ a)
      simpa [Ex] using this

/-- exchange of two word sums -/
theorem ex_comm {β : Type*} [Fintype β] (w : α → ℝ) (v : β → ℝ) (m T : ℕ)
    (F : List α → List β → ℝ) :
    Ex w m (fun l => Ex v T (fun e => F l e)) = Ex v T (fun e => Ex w m (fun l => F l e)) := by
  induction T generalizing F with
  | zero => rfl
  | succ T ih => simp only [Ex, ex_sum, ex_mul, ih]

/-- word sums as sums over functions -/
theorem ex_ofFn (m : ℕ) (F : List α → ℝ) :
    Ex (fun _ => 1) m F = ∑ e : Fin m → α, F (List.ofFn e) := by
  induction m generalizing F with
  | zero => simp [Ex]
  | succ m ih =>
    simp only [Ex, ih, one_mul]
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => α)).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv, List.ofFn_succ]

end DenseMatchings

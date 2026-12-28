import DenseMatchings.Words

/-! Random sequential selection. Letters are proposals with a finite support. A proposal is
accepted when its support is still free, and then the support is removed. The probability that
a set stays free satisfies an exact linear recursion, which is solved here up to a small error
for all sets at once. -/
noncomputable section
open Finset
namespace DenseMatchings

variable {V α : Type*} [DecidableEq V]

/-- one proposal -/
def step (S : α → Finset V) (U : Finset V) (a : α) : Finset V :=
  if S a ⊆ U then U \ S a else U

/-- free vertices after a word of proposals -/
def free (S : α → Finset V) (U : Finset V) (l : List α) : Finset V := l.foldl (step S) U

variable (S : α → Finset V)

@[simp] theorem free_nil (U : Finset V) : free S U [] = U := rfl
@[simp] theorem free_cons (U : Finset V) (a : α) (l : List α) :
    free S U (a :: l) = free S (step S U a) l := rfl
theorem free_append (U : Finset V) (l l' : List α) :
    free S U (l ++ l') = free S (free S U l) l' := List.foldl_append ..

theorem step_subset (U : Finset V) (a : α) : step S U a ⊆ U := by
  unfold step; split_ifs
  · exact sdiff_subset
  · exact Subset.rfl

theorem free_subset (U : Finset V) (l : List α) : free S U l ⊆ U := by
  induction l generalizing U with
  | nil => exact Subset.rfl
  | cons a l ih => exact (ih _).trans (step_subset S U a)

theorem free_take_anti (U : Finset V) (l : List α) {s t : ℕ} (h : s ≤ t) :
    free S U (l.take t) ⊆ free S U (l.take s) := by
  have : l.take t = l.take s ++ (l.take t).drop s := by
    conv_lhs => rw [← List.take_append_drop s (l.take t)]
    rw [List.take_take, min_eq_left h]
  rw [this, free_append]
  exact free_subset S _ _

theorem subset_step {T U : Finset V} {a : α} :
    T ⊆ step S U a ↔ T ⊆ U ∧ ¬((S a ∩ T).Nonempty ∧ S a ⊆ U) := by
  unfold step
  split_ifs with h
  · rw [subset_sdiff, not_and', and_congr_right_iff]
    intro _
    simp [h, disjoint_iff_inter_eq_empty, inter_comm]
  · simp [h]

variable [Fintype α] (w : α → ℝ)

/-- probability that `T` is still free after `s` proposals -/
def alive (U T : Finset V) (s : ℕ) : ℝ := Ex w s (fun l => if T ⊆ free S U l then 1 else 0)

theorem alive_succ (one : ∑ a, w a = 1) (U T : Finset V) (s : ℕ) :
    alive S w U T (s + 1) = alive S w U T s -
      ∑ a with (S a ∩ T).Nonempty, w a * alive S w U (T ∪ S a) s := by
  unfold alive
  rw [ex_snoc]
  simp only [← ex_mul, ← ex_sum, ← ex_sub]
  refine ex_congr w fun l _ => ?_
  have (a : α) : (if T ⊆ free S U (l ++ [a]) then (1 : ℝ) else 0) =
      (if T ⊆ free S U l then 1 else 0) -
        if (S a ∩ T).Nonempty then (if T ∪ S a ⊆ free S U l then 1 else 0) else 0 := by
    simp only [free_append, free_cons, free_nil, union_subset_iff, subset_step]
    split_ifs <;> simp_all
  simp only [this, mul_sub, sum_sub_distrib, ← sum_mul, one, one_mul, sum_filter]
  congr 1
  exact sum_congr rfl fun a _ => by split_ifs <;> simp

theorem alive_zero (T : Finset V) [Fintype V] : alive S w univ T 0 = 1 := by simp [alive, Ex]

variable {w}

theorem alive_nonneg (hw : 0 ≤ w) (U T : Finset V) (s : ℕ) : 0 ≤ alive S w U T s :=
  ex_nonneg hw fun l _ => by split_ifs <;> norm_num

theorem alive_le_one (hw : 0 ≤ w) (one : ∑ a, w a = 1) (U T : Finset V) (s : ℕ) :
    alive S w U T s ≤ 1 := by
  refine (ex_mono hw (G := fun _ => 1) fun l _ => ?_).trans_eq (by rw [ex_const, one]; simp)
  split_ifs <;> norm_num

/-- free fraction in the regular model -/
def level (k : ℕ) (N : ℝ) : ℕ → ℝ
  | 0 => 1
  | s + 1 => level k N s - level k N s ^ k / N

theorem level_mem {k : ℕ} (hk : 1 ≤ k) {N : ℝ} (hN : 1 < N) (s : ℕ) :
    0 < level k N s ∧ level k N s ≤ 1 := by
  induction s with
  | zero => simp [level]
  | succ s ih =>
    obtain ⟨h0, h1⟩ := ih
    have hp : level k N s ^ k ≤ level k N s := pow_le_of_le_one h0.le h1 (by omega)
    have h2 : level k N s ^ k / N < level k N s := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    have h3 : 0 ≤ level k N s ^ k / N := by positivity
    exact ⟨by simp only [level]; linarith, by simp only [level]; linarith⟩

theorem level_succ_le {k : ℕ} (hk : 1 ≤ k) {N : ℝ} (hN : 1 < N) (s : ℕ) :
    level k N (s + 1) ≤ level k N s := by
  have := (level_mem hk hN s).1
  simp only [level]
  have : 0 ≤ level k N s ^ k / N := by positivity
  linarith

theorem level_anti {k : ℕ} (hk : 1 ≤ k) {N : ℝ} (hN : 1 < N) : Antitone (level k N) :=
  antitone_nat_of_succ_le (level_succ_le hk hN)

theorem level_lip {k : ℕ} (hk : 1 ≤ k) {N : ℝ} (hN : 1 < N) (s m : ℕ) :
    level k N s ≤ level k N (s + m) + m / N := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := level_mem hk hN (s + m)
    have : level k N (s + m) ^ k / N ≤ 1 / N :=
      div_le_div_of_nonneg_right (pow_le_one₀ h.1.le h.2) (by linarith)
    rw [← add_assoc]
    simp only [level]
    push_cast
    rw [add_div]
    linarith

theorem level_sum (k : ℕ) (N : ℝ) (M : ℕ) :
    ∑ s ∈ range M, level k N s ^ k / N = 1 - level k N M := by
  induction M with
  | zero => simp [level]
  | succ M ih => rw [sum_range_succ, ih]; simp only [level]; ring

theorem level_small {k : ℕ} (hk : 1 ≤ k) {N : ℝ} (hN : 1 < N) {δ : ℝ} (hδ : 0 < δ) {M : ℕ}
    (hM : N ≤ M * δ ^ k) : level k N M ≤ δ := by
  by_contra! h
  have hs := level_sum k N M
  have : ∑ s ∈ range M, δ ^ k / N ≤ ∑ s ∈ range M, level k N s ^ k / N := by
    refine sum_le_sum fun s hs => div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ.le ?_ k) (by linarith)
    exact h.le.trans (level_anti hk hN (mem_range.mp hs).le)
  rw [hs, sum_const, card_range, nsmul_eq_mul, mul_div_assoc', le_sub_comm] at this
  have h1 : 1 ≤ M * δ ^ k / N := by rwa [le_div_iff₀ (by linarith), one_mul]
  linarith

end DenseMatchings

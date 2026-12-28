import DenseMatchings.Parts

/-! Many sequences of disjoint legal blocks are absorbing for every word. -/
noncomputable section
open Finset
open scoped Classical
namespace DenseMatchings

section collisions
variable {P V : Type*} [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V] [Nonempty V]

theorem unif_eq (p : P) (v : V) :
    unif (P → V) (fun f => if f p = v then 1 else 0) = 1 / Fintype.card V := by
  rw [unif_coord (A := fun _ : P => V) p (fun b => if b = v then (1 : ℝ) else 0), unif_apply]
  simp

theorem unif_same {p p' : P} (h : p ≠ p') :
    unif (P → V) (fun f => if f p = f p' then 1 else 0) = 1 / Fintype.card V := by
  have e : (fun f : P → V => if f p = f p' then (1 : ℝ) else 0) =
      ∑ v : V, fun f => (if f p = v then 1 else 0) * if f p' = v then 1 else 0 := by
    funext f
    simp [Finset.sum_apply]
  rw [e, map_sum]
  have (v : V) := unif_pair (A := fun _ : P => V) h (fun b => if b = v then (1 : ℝ) else 0)
    (fun b => if b = v then (1 : ℝ) else 0)
  simp only [this, unif_apply, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  have n0 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- functions that repeat a value or leave `U` -/
theorem collisions (U : Finset V) :
    ((univ.filter fun f : P → V => ¬(Function.Injective f ∧ ∀ p, f p ∈ U)).card : ℝ) ≤
      (Fintype.card P ^ 2 + Fintype.card P * Uᶜ.card) *
        ((Fintype.card V : ℝ) ^ Fintype.card P / Fintype.card V) := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have total : (Fintype.card (P → V) : ℝ) = (Fintype.card V : ℝ) ^ Fintype.card P := by simp
  have t0 : (0 : ℝ) < Fintype.card (P → V) := by rw [total]; positivity
  have h : unif (P → V) (fun f => if ¬(Function.Injective f ∧ ∀ p, f p ∈ U) then 1 else 0) ≤
      (Fintype.card P ^ 2 + Fintype.card P * Uᶜ.card) * (1 / Fintype.card V) := by
    have le : (fun f : P → V => if ¬(Function.Injective f ∧ ∀ p, f p ∈ U) then (1 : ℝ) else 0) ≤
        (∑ p : P, ∑ p' : P, if p = p' then 0 else fun f => if f p = f p' then 1 else 0) +
          ∑ p : P, ∑ v ∈ Uᶜ, fun f => if f p = v then 1 else 0 := by
      intro f
      simp only [Pi.add_apply, Finset.sum_apply]
      have n1 (p p' : P) : 0 ≤ (if p = p' then (0 : (P → V) → ℝ) else
          fun f => if f p = f p' then 1 else 0) f := by
        split_ifs
        · exact le_rfl
        · change (0 : ℝ) ≤ if f p = f p' then 1 else 0
          split_ifs <;> norm_num
      have n2 (p : P) (v : V) : (0 : ℝ) ≤ if f p = v then 1 else 0 := by split_ifs <;> norm_num
      have s1 := sum_nonneg fun p (_ : p ∈ univ) => sum_nonneg fun p' (_ : p' ∈ univ) => n1 p p'
      have s2 := sum_nonneg fun p (_ : p ∈ univ) => sum_nonneg fun v (_ : v ∈ Uᶜ) => n2 p v
      by_cases q : Function.Injective f ∧ ∀ p, f p ∈ U
      · rw [ite_eq_right (not_not.mpr q)]
        linarith
      · rw [ite_eq_left q]
        rcases not_and_or.mp q with q | q
        · unfold Function.Injective at q
          push Not at q
          obtain ⟨p, p', e, ne⟩ := q
          have := (single_le_sum (fun p' _ => n1 p p') (mem_univ p')).trans
            (single_le_sum (fun p _ => sum_nonneg fun p' _ => n1 p p') (mem_univ p))
          rw [ite_eq_right ne] at this
          simp only [e, ite_true] at this
          linarith
        · push Not at q
          obtain ⟨p, hp⟩ := q
          have := (single_le_sum (fun v _ => n2 p v) (mem_compl.mpr hp)).trans
            (single_le_sum (f := fun p => ∑ v ∈ Uᶜ, if f p = v then (1 : ℝ) else 0)
              (fun p _ => sum_nonneg fun v _ => n2 p v) (mem_univ p))
          simp only [ite_true] at this
          linarith
    refine (unif_mono le).trans ?_
    rw [map_add, map_sum, map_sum, add_mul]
    refine add_le_add ?_ ?_
    · simp only [map_sum]
      calc ∑ p : P, ∑ p' : P, unif (P → V) (if p = p' then 0 else
            fun f => if f p = f p' then 1 else 0)
          ≤ ∑ _p : P, ∑ _p' : P, 1 / (Fintype.card V : ℝ) := by
            refine sum_le_sum fun p _ => sum_le_sum fun p' _ => ?_
            split_ifs with q
            · rw [map_zero]; positivity
            · exact (unif_same q).le
        _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring
    · simp only [map_sum, unif_eq, sum_const, card_univ, nsmul_eq_mul]
      exact le_of_eq (by ring)
  rw [unif_apply, sum_boole, div_le_iff₀ t0, total] at h
  refine h.trans (le_of_eq (by ring))

end collisions

/-- greedy lower bound for sequences of disjoint sets -/
theorem greedy {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] (S : α → Finset V) {K B : ℕ}
    (size : ∀ a, (S a).card ≤ K) {m₀ : ℝ} (m0 : 0 ≤ m₀)
    (h : ∀ U : Finset V, Uᶜ.card ≤ B →
      m₀ ≤ (univ.filter fun a => (S a).Nonempty ∧ S a ⊆ U).card) (q : ℕ) :
    ∀ U : Finset V, Uᶜ.card + K * q ≤ B →
      m₀ ^ q ≤ Ex (fun _ : α => 1) q (fun e => if Seq S U e then 1 else 0) := by
  induction q with
  | zero => intro U _; simp [Ex, Seq]
  | succ q ih =>
      intro U hU
      rw [mul_add, mul_one] at hU
      have e (a : α) (l : List α) : (if Seq S U (a :: l) then (1 : ℝ) else 0) =
          if (S a).Nonempty ∧ S a ⊆ U then (if Seq S (U \ S a) l then 1 else 0) else 0 := by
        by_cases p : (S a).Nonempty ∧ S a ⊆ U
        · simp [Seq, p.1, p.2]
        · have : ¬Seq S U (a :: l) := fun q => p ⟨q.1, q.2.1⟩
          simp [p, this]
      calc m₀ ^ (q + 1) = m₀ * m₀ ^ q := by ring
        _ ≤ (univ.filter fun a => (S a).Nonempty ∧ S a ⊆ U).card * m₀ ^ q :=
            mul_le_mul_of_nonneg_right (h U (by omega)) (by positivity)
        _ = ∑ a, if (S a).Nonempty ∧ S a ⊆ U then m₀ ^ q else 0 := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            refine sum_le_sum fun a _ => ?_
            simp only [e, one_mul]
            split_ifs with p
            · refine ih _ ?_
              have : (U \ S a)ᶜ.card ≤ Uᶜ.card + (S a).card := by
                have : (U \ S a)ᶜ ⊆ Uᶜ ∪ S a := by
                  intro v hv
                  simp only [mem_compl, mem_sdiff, not_and, not_not, mem_union] at hv ⊢
                  by_cases vU : v ∈ U
                  · exact Or.inr (hv vU)
                  · exact Or.inl vU
                exact (card_le_card this).trans (card_union_le _ _)
              have := size a
              omega
            · simp [ex_zero]

/-- exponential moment bound for words with few absorbing blocks -/
theorem few_hits {α : Type*} [Fintype α] (L A : α → Prop) [DecidablePred L] [DecidablePred A]
    (q R : ℕ) :
    ((univ.filter fun c : Fin q → α => (∀ j, L (c j)) ∧
      (univ.filter fun j => A (c j)).card < R).card : ℝ) ≤
      Real.exp R * ((univ.filter L).card - (univ.filter fun a => L a ∧ A a).card / 2) ^ q := by
  let φ (a : α) : ℝ := (if L a then 1 else 0) * if A a then Real.exp (-1) else 1
  have φ0 (a) : 0 ≤ φ a := by
    simp only [φ]
    have := Real.exp_pos (-1)
    split_ifs <;> positivity
  have half : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have sum : ∑ a, φ a ≤ (univ.filter L).card - (univ.filter fun a => L a ∧ A a).card / 2 := by
    rw [← sum_boole, ← sum_boole, sum_div, ← sum_sub_distrib]
    refine sum_le_sum fun a _ => ?_
    simp only [φ]
    by_cases h1 : L a <;> by_cases h2 : A a <;> simp [h1, h2]
    linarith
  calc ((univ.filter fun c : Fin q → α => (∀ j, L (c j)) ∧
        (univ.filter fun j => A (c j)).card < R).card : ℝ)
      = ∑ c : Fin q → α, if (∀ j, L (c j)) ∧ (univ.filter fun j => A (c j)).card < R
          then 1 else 0 := (sum_boole _ _).symm
    _ ≤ ∑ c : Fin q → α, Real.exp R * ∏ j, φ (c j) := by
        refine sum_le_sum fun c _ => ?_
        have p0 : 0 ≤ ∏ j, φ (c j) := prod_nonneg fun j _ => φ0 _
        split_ifs with h
        · have : ∏ j, φ (c j) = Real.exp (-1) ^ (univ.filter fun j => A (c j)).card := by
            simp only [φ, h.1, ite_true, one_mul]
            rw [prod_ite, prod_const, prod_const_one, mul_one]
          rw [this, ← Real.exp_natCast_mul, ← Real.exp_add]
          refine Real.one_le_exp ?_
          have : ((univ.filter fun j => A (c j)).card : ℝ) ≤ R := by exact_mod_cast h.2.le
          linarith
        · positivity
    _ = Real.exp R * (∑ a, φ a) ^ q := by rw [← mul_sum, Fintype.sum_pow]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact pow_le_pow_left₀ (sum_nonneg fun a _ => φ0 a) sum q

end DenseMatchings

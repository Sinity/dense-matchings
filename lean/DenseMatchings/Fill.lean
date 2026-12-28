import DenseMatchings.Spread

/-! The accepted letters, their law, and the bound for the probability of a given beginning. -/
noncomputable section
open Finset
namespace DenseMatchings

variable {V α : Type*} [DecidableEq V]

/-- accepted letters, in order; letters with an empty set are skipped -/
def acc (S : α → Finset V) : Finset V → List α → List α
  | _, [] => []
  | U, a :: l => if (S a).Nonempty ∧ S a ⊆ U then a :: acc S (U \ S a) l else acc S U l

/-- successive nonempty disjoint sets inside `U` -/
def Seq (S : α → Finset V) : Finset V → List α → Prop
  | _, [] => True
  | U, a :: e => (S a).Nonempty ∧ S a ⊆ U ∧ Seq S (U \ S a) e

theorem step_eq {S : α → Finset V} {U : Finset V} {a : α} (h : ¬((S a).Nonempty ∧ S a ⊆ U)) :
    step S U a = U := by
  unfold step
  split_ifs with b
  · have : S a = ∅ := by
      by_contra q
      exact h ⟨ne_empty_iff_nonempty.mp q, b⟩
    simp [this]
  · rfl

theorem seq_acc (S : α → Finset V) (l : List α) : ∀ U, Seq S U (acc S U l) := by
  induction l with
  | nil => intro U; trivial
  | cons a l ih =>
      intro U
      unfold acc
      split_ifs with h
      · exact ⟨h.1, h.2, ih _⟩
      · exact ih U

theorem seq_take (S : α → Finset V) (e : List α) : ∀ U T, Seq S U e → Seq S U (e.take T) := by
  induction e with
  | nil => intro U T _; simp [Seq]
  | cons a e ih =>
      intro U T h
      cases T with
      | zero => simp [Seq]
      | succ T => exact ⟨h.1, h.2.1, ih _ T h.2.2⟩

theorem free_acc (S : α → Finset V) (l : List α) : ∀ U, free S U (acc S U l) = free S U l := by
  induction l with
  | nil => intro U; rfl
  | cons a l ih =>
      intro U
      unfold acc
      split_ifs with h
      · rw [free_cons, free_cons]
        have : step S U a = U \ S a := by unfold step; exact ite_eq_left h.2
        rw [this]; exact ih _
      · rw [free_cons, step_eq h]; exact ih U

/-- each state between two acceptances is a state of the process -/
theorem free_acc_take (S : α → Finset V) (l : List α) : ∀ U j,
    ∃ s ≤ l.length, free S U ((acc S U l).take j) = free S U (l.take s) := by
  induction l with
  | nil => intro U j; exact ⟨0, le_rfl, by simp [acc]⟩
  | cons a l ih =>
      intro U j
      unfold acc
      split_ifs with h
      · cases j with
        | zero => exact ⟨0, Nat.zero_le _, by simp⟩
        | succ j =>
            obtain ⟨s, hs, e⟩ := ih (U \ S a) j
            refine ⟨s + 1, by simpa using hs, ?_⟩
            have : step S U a = U \ S a := by unfold step; exact ite_eq_left h.2
            rw [List.take_succ_cons, List.take_succ_cons, free_cons, free_cons, this, e]
      · obtain ⟨s, hs, e⟩ := ih U j
        refine ⟨s + 1, by simpa using hs, ?_⟩
        rw [List.take_succ_cons, free_cons, step_eq h, e]

theorem card_free {S : α → Finset V} {k : ℕ} (size : ∀ a, S a = ∅ ∨ (S a).card = k)
    (e : List α) : ∀ U, Seq S U e → (free S U e).card + k * e.length = U.card := by
  induction e with
  | nil => intro U _; simp [free]
  | cons a e ih =>
      intro U h
      have st : step S U a = U \ S a := by unfold step; exact ite_eq_left h.2.1
      have := ih _ h.2.2
      have ca : (S a).card = k := (size a).resolve_left h.1.ne_empty
      have le := card_le_card h.2.1
      rw [card_sdiff_of_subset h.2.1, ca] at this
      rw [free_cons, st, List.length_cons, mul_add]
      omega

variable [Fintype α]

/-- upper bound for the probability that the accepted letters begin with a given word -/
def bound (S : α → Finset V) (w : α → ℝ) : Finset V → List α → ℝ
  | _, [] => 1
  | U, a :: e => if (S a).Nonempty ∧ S a ⊆ U then w a / mass S w U * bound S w (U \ S a) e else 0

variable {S : α → Finset V} {w : α → ℝ}

theorem mass_nonneg (hw : 0 ≤ w) (U : Finset V) : 0 ≤ mass S w U := by
  rw [mass_eq]
  exact sum_nonneg fun a _ => mul_nonneg (hw a) (by split_ifs <;> norm_num)

theorem le_mass (hw : 0 ≤ w) {U : Finset V} {a : α} (h : (S a).Nonempty ∧ S a ⊆ U) :
    w a ≤ mass S w U := by
  rw [mass_eq]
  have := single_le_sum (f := fun a => w a * if S a ⊆ U ∧ (S a).Nonempty then (1 : ℝ) else 0)
    (fun a _ => mul_nonneg (hw a) (by split_ifs <;> norm_num)) (mem_univ a)
  simpa [h.1, h.2] using this

theorem bound_nonneg (hw : 0 ≤ w) (e : List α) : ∀ U, 0 ≤ bound S w U e := by
  induction e with
  | nil => intro U; exact zero_le_one
  | cons a e ih =>
      intro U
      unfold bound
      split_ifs
      · exact mul_nonneg (div_nonneg (hw a) (mass_nonneg hw U)) (ih _)
      · exact le_rfl

open Classical in
theorem prefix_le (hw : 0 ≤ w) (one : ∑ a, w a = 1) (M : ℕ) : ∀ U e,
    Ex w M (fun l => if e <+: acc S U l then 1 else 0) ≤ bound S w U e := by
  induction M with
  | zero =>
      intro U e
      cases e with
      | nil => simp [Ex, bound]
      | cons a e => simpa [Ex, acc] using bound_nonneg hw (a :: e) U
  | succ M ih =>
      intro U e
      cases e with
      | nil =>
          simp [ex_const, one, bound]
      | cons a e =>
          set q := bound S w U (a :: e) with hq
          set r := bound S w (U \ S a) e with hr
          have q0 : 0 ≤ q := bound_nonneg hw _ _
          have r0 : 0 ≤ r := bound_nonneg hw _ _
          have key : mass S w U * q = if (S a).Nonempty ∧ S a ⊆ U then w a * r else 0 := by
            rw [hq]; unfold bound
            split_ifs with h
            · by_cases z : mass S w U = 0
              · have : w a = 0 := le_antisymm (z ▸ le_mass hw h) (hw a)
                simp [this]
              · rw [← hr]; field_simp
            · simp
          have each (b : α) : w b * Ex w M (fun l => if (a :: e) <+: acc S U (b :: l) then 1 else 0) ≤
              w b * ((if b = a then (if (S a).Nonempty ∧ S a ⊆ U then r else 0) else 0) +
                (1 - if S b ⊆ U ∧ (S b).Nonempty then 1 else 0) * q) := by
            refine mul_le_mul_of_nonneg_left ?_ (hw b)
            by_cases hb : (S b).Nonempty ∧ S b ⊆ U
            · have ab (l) : acc S U (b :: l) = b :: acc S (U \ S b) l := by
                rw [acc]; exact ite_eq_left hb
              simp only [ab, List.cons_prefix_cons, hb.1, hb.2, and_self, ite_true, sub_self,
                zero_mul, add_zero]
              by_cases ba : b = a
              · subst ba
                simp only [true_and, ite_true, hb.1, hb.2, and_self]
                exact ih _ _
              · have : ¬a = b := fun h => ba h.symm
                simp only [this, false_and, ite_false, ex_zero, ba, le_refl]
            · have ab (l) : acc S U (b :: l) = acc S U l := by
                rw [acc]; exact ite_eq_right hb
              have hb' : ¬(S b ⊆ U ∧ (S b).Nonempty) := fun h => hb h.symm
              simp only [ab, hb', ite_false, sub_zero, one_mul]
              have : (if b = a then (if (S a).Nonempty ∧ S a ⊆ U then r else 0) else 0) = 0 := by
                split_ifs with h1 h2
                · subst h1; exact absurd h2 hb
                · rfl
                · rfl
              rw [this, zero_add]
              exact ih _ _
          have total : ∑ b, w b * ((if b = a then (if (S a).Nonempty ∧ S a ⊆ U then r else 0) else 0) +
                (1 - if S b ⊆ U ∧ (S b).Nonempty then 1 else 0) * q) = q := by
            have e1 (b : α) : w b * ((if b = a then (if (S a).Nonempty ∧ S a ⊆ U then r else 0) else 0) +
                (1 - if S b ⊆ U ∧ (S b).Nonempty then 1 else 0) * q) =
                (if b = a then w b * (if (S a).Nonempty ∧ S a ⊆ U then r else 0) else 0) + w b * q -
                  (w b * if S b ⊆ U ∧ (S b).Nonempty then 1 else 0) * q := by
              split_ifs <;> ring
            simp only [e1, sum_sub_distrib, sum_add_distrib, ← sum_mul, one, ← mass_eq,
              sum_ite_eq', mem_univ, ite_true]
            have : w a * (if (S a).Nonempty ∧ S a ⊆ U then r else 0) = mass S w U * q := by
              rw [key]; split_ifs <;> simp
            rw [this]; ring
          exact (sum_le_sum fun b _ => each b).trans total.le

/-- the mass stays above a function of the number of free vertices -/
def Heavy (S : α → Finset V) (w : α → ℝ) (g : ℕ → ℝ) : Finset V → List α → Prop
  | _, [] => True
  | U, a :: e => (S a).Nonempty ∧ S a ⊆ U ∧ g U.card ≤ mass S w U ∧ Heavy S w g (U \ S a) e

theorem heavy_of {g : ℕ → ℝ} (e : List α) : ∀ U, Seq S U e →
    (∀ j < e.length, g (free S U (e.take j)).card ≤ mass S w (free S U (e.take j))) →
    Heavy S w g U e := by
  induction e with
  | nil => intro U _ _; trivial
  | cons a e ih =>
      intro U h m
      have st : step S U a = U \ S a := by unfold step; exact ite_eq_left h.2.1
      refine ⟨h.1, h.2.1, by simpa [free] using m 0 (by simp), ih _ h.2.2 fun j hj => ?_⟩
      have := m (j + 1) (by simpa using hj)
      rwa [List.take_succ_cons, free_cons, st] at this

theorem Heavy.seq {g : ℕ → ℝ} (e : List α) : ∀ U, Heavy S w g U e → Seq S U e := by
  induction e with
  | nil => intro U _; trivial
  | cons a e ih => intro U h; exact ⟨h.1, h.2.1, ih _ h.2.2.2⟩

theorem bound_le (hw : 0 ≤ w) {k : ℕ} (size : ∀ a, S a = ∅ ∨ (S a).card = k) {g : ℕ → ℝ}
    (e : List α) : ∀ U, Heavy S w g U e → (∀ j < e.length, 0 < g (U.card - k * j)) →
    bound S w U e * ∏ j ∈ range e.length, g (U.card - k * j) ≤ (e.map w).prod := by
  induction e with
  | nil => intro U _ _; simp [bound]
  | cons a e ih =>
      intro U h pos
      have ca : (S a).card = k := (size a).resolve_left h.1.ne_empty
      have cu : (U \ S a).card = U.card - k := by rw [card_sdiff_of_subset h.2.1, ca]
      have sh (j : ℕ) : (U \ S a).card - k * j = U.card - k * (j + 1) := by
        rw [cu, Nat.sub_sub, mul_add, mul_one, add_comm]
      have := ih _ h.2.2.2 fun j hj => by rw [sh]; exact pos (j + 1) (by simpa using hj)
      simp only [sh] at this
      have g0 : 0 < g U.card := by simpa using pos 0 (by simp)
      have m0 : 0 < mass S w U := g0.trans_le h.2.2.1
      have ok : (S a).Nonempty ∧ S a ⊆ U := ⟨h.1, h.2.1⟩
      have b0 := bound_nonneg (S := S) hw e (U \ S a)
      have p0 : 0 ≤ ∏ j ∈ range e.length, g (U.card - k * (j + 1)) :=
        prod_nonneg fun j hj => (pos (j + 1) (by simpa using hj)).le
      rw [bound, ite_eq_left ok, List.length_cons, prod_range_succ', List.map_cons, List.prod_cons]
      simp only [mul_zero, Nat.sub_zero]
      calc w a / mass S w U * bound S w (U \ S a) e *
            ((∏ j ∈ range e.length, g (U.card - k * (j + 1))) * g U.card)
          = (w a * (g U.card / mass S w U)) *
            (bound S w (U \ S a) e * ∏ j ∈ range e.length, g (U.card - k * (j + 1))) := by ring
        _ ≤ (w a * 1) * (e.map w).prod :=
            mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_one m0).mpr h.2.2.1) (hw a)) this
              (mul_nonneg b0 p0) (mul_nonneg (hw a) zero_le_one)
        _ = _ := by rw [mul_one]

omit [Fintype α] in
/-- arithmetic and geometric mean -/
theorem prod_le_pow {f : α → ℝ} (hf : 0 ≤ f) {c : ℝ} (hc : 0 < c) (e : List α)
    (h : (e.map f).sum ≤ c * e.length) : (e.map f).prod ≤ c ^ e.length := by
  have key (e : List α) : (e.map f).prod ≤ c ^ e.length *
      Real.exp ((e.map f).sum / c - e.length) := by
    induction e with
    | nil => simp
    | cons a e ih =>
        have h1 : f a ≤ c * Real.exp (f a / c - 1) := by
          have := Real.add_one_le_exp (f a / c - 1)
          rw [sub_add_cancel, div_le_iff₀ hc] at this
          linarith
        have p : 0 ≤ (e.map f).prod := List.prod_nonneg (by simpa using fun a _ => hf a)
        simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
        calc f a * (e.map f).prod ≤ (c * Real.exp (f a / c - 1)) * (c ^ e.length *
              Real.exp ((e.map f).sum / c - e.length)) :=
              mul_le_mul h1 ih p (by positivity)
          _ = c ^ (e.length + 1) * (Real.exp (f a / c - 1) *
                Real.exp ((e.map f).sum / c - e.length)) := by ring
          _ = _ := by
            rw [← Real.exp_add]
            congr 2
            push_cast
            ring
  refine (key e).trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [Real.exp_le_one_iff, sub_nonpos, div_le_iff₀ hc]
  linarith

omit [DecidableEq V] [Fintype α] in
theorem falling_le {u n : ℕ} (h : u ≤ n) (k : ℕ) :
    u.descFactorial k * n ^ k ≤ n.descFactorial k * u ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have : (u - k) * n ≤ (n - k) * u := by
        rcases le_total u k with q | q
        · simp [Nat.sub_eq_zero_of_le q]
        · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le q
          obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h
          have : k + x + y - k = x + y := by omega
          rw [this, Nat.add_sub_cancel_left]
          nlinarith [Nat.zero_le (k * y)]
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      calc (u - k) * u.descFactorial k * (n ^ k * n)
          = ((u - k) * n) * (u.descFactorial k * n ^ k) := by ring
        _ ≤ ((n - k) * u) * (n.descFactorial k * u ^ k) := Nat.mul_le_mul this ih
        _ = _ := by ring

end DenseMatchings

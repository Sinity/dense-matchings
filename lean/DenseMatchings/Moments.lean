import DenseMatchings.Select

/-! Survival probabilities of all sets under sequential selection with a flat law. -/
noncomputable section
open Finset
namespace DenseMatchings

variable {V α : Type*} [DecidableEq V] [Fintype V] [Fintype α]

/-- Proposal law whose supports have size `k`, cover every vertex with probability close to
`1/N` and every pair with probability at most `D/N²`. Letters with empty support do nothing. -/
structure Flat (S : α → Finset V) (w : α → ℝ) (k : ℕ) (N η D : ℝ) : Prop where
  nonneg : 0 ≤ w
  one : ∑ a, w a = 1
  size : ∀ a, S a = ∅ ∨ (S a).card = k
  single : ∀ v, |∑ a with v ∈ S a, w a - 1 / N| ≤ η / N
  pair : ∀ u v, u ≠ v → ∑ a with u ∈ S a ∧ v ∈ S a, w a ≤ D / N ^ 2

variable {S : α → Finset V} {w : α → ℝ} {k : ℕ} {N η D : ℝ}

omit [Fintype V] in
theorem Flat.incidence (h : Flat S w k N η D) (T : Finset V) :
    |∑ a, w a * ((S a ∩ T).card : ℝ) - T.card / N| ≤ T.card * (η / N) := by
  have e : ∑ a, w a * ((S a ∩ T).card : ℝ) = ∑ v ∈ T, ∑ a with v ∈ S a, w a := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, inter_comm, ← filter_mem_eq_inter]
  have e' : (T.card : ℝ) / N = ∑ v ∈ T, 1 / N := by simp [div_eq_mul_inv]
  rw [e, e', ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => h.single v).trans_eq ?_)
  simp

omit [Fintype V] in
theorem Flat.incidence_two (h : Flat S w k N η D) (T : Finset V) :
    ∑ a, w a * (((S a ∩ T).card : ℝ) * ((S a ∩ T).card - 1)) ≤
      T.card * (T.card - 1) * (D / N ^ 2) := by
  have c (U : Finset V) : ((U.offDiag.card : ℕ) : ℝ) = U.card * (U.card - 1) := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  have e (a : α) : ((S a ∩ T).card : ℝ) * ((S a ∩ T).card - 1) =
      ∑ p ∈ T.offDiag, if p.1 ∈ S a ∧ p.2 ∈ S a then 1 else 0 := by
    rw [← c, sum_boole]
    congr 2
    ext p
    simp only [mem_offDiag, mem_inter, mem_filter]
    tauto
  simp only [e, mul_sum]
  rw [sum_comm, ← c, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p hp => ?_
  refine le_trans (le_of_eq ?_) (h.pair p.1 p.2 (mem_offDiag.mp hp).2.2)
  rw [sum_filter]
  exact sum_congr rfl fun a _ => by split_ifs <;> simp

theorem pow_taylor {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (q : ℕ) :
    1 - q * y ≤ (1 - y) ^ q ∧ (1 - y) ^ q ≤ 1 - q * y + (q * y) ^ 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨a, b⟩ := ih
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have hy : 0 ≤ 1 - y := by linarith
    rw [pow_succ]
    push_cast
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right a hy, mul_nonneg hq (mul_nonneg h0 h0)]
    · nlinarith [mul_le_mul_of_nonneg_right b hy, mul_nonneg hq (mul_nonneg h0 h0),
        mul_nonneg (mul_nonneg hq hq) (mul_nonneg h0 (mul_nonneg h0 h0)), mul_nonneg h0 h0]

/-- one step of the recursion for the error -/
theorem alive_step {m : ℕ} (h : Flat S w (m + 1) N η D) (hN : 1 < N) (hη : 0 ≤ η) (hD : 0 ≤ D)
    {s : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (ih : ∀ T : Finset V, |alive S w univ T s - level (m + 1) N s ^ T.card| ≤ E * 2 ^ T.card)
    (T : Finset V) :
    |alive S w univ T (s + 1) - level (m + 1) N (s + 1) ^ T.card| ≤ E * 2 ^ T.card +
      T.card / N * ((1 + η) * (E * 2 ^ (T.card + m)) + η + (D + 1) * T.card / N) := by
  set φ := level (m + 1) N s with hφ
  set q := T.card with hq
  obtain ⟨p0, p1⟩ : 0 < φ ∧ φ ≤ 1 := level_mem (by omega) hN s
  have N0 : 0 < N := by linarith
  let I (a : α) : ℝ := ((S a ∩ T).card : ℝ)
  have I0 (a) : 0 ≤ I a := Nat.cast_nonneg _
  have ppow : 0 ≤ φ ^ (q + m) ∧ φ ^ (q + m) ≤ 1 := ⟨by positivity, pow_le_one₀ p0.le p1⟩
  -- the loss of one step against the model
  have each (a : α) :
      |(if (S a ∩ T).Nonempty then alive S w univ (T ∪ S a) s else 0) - φ ^ (q + m) * I a| ≤
        E * 2 ^ (q + m) * I a + I a * (I a - 1) := by
    have hE' : 0 ≤ E * 2 ^ (q + m) := by positivity
    rcases Nat.lt_or_ge (S a ∩ T).card 2 with hc | hc
    · rcases Nat.lt_or_ge (S a ∩ T).card 1 with hc' | hc'
      · have z : (S a ∩ T).card = 0 := by omega
        have : S a ∩ T = ∅ := card_eq_zero.mp z
        simp [I, this]
      · have z : (S a ∩ T).card = 1 := by omega
        have ne : (S a ∩ T).Nonempty := card_pos.mp (by omega)
        have sz : (S a).card = m + 1 := by
          rcases h.size a with e | e
          · simp [e] at z
          · exact e
        have cu : (T ∪ S a).card = q + m := by
          have := card_union_add_card_inter T (S a)
          rw [inter_comm, z, sz] at this; omega
        have := ih (T ∪ S a)
        rw [cu] at this
        simpa [I, z, ne] using this
    · have ne : (S a ∩ T).Nonempty := card_pos.mp (by omega)
      have two : (2 : ℝ) ≤ I a := by
        change (2 : ℝ) ≤ ((S a ∩ T).card : ℝ)
        exact_mod_cast hc
      have l0 := alive_nonneg S h.nonneg univ (T ∪ S a) s
      have l1 := alive_le_one S h.nonneg h.one univ (T ∪ S a) s
      rw [ite_eq_left ne, abs_le]
      have := mul_le_mul_of_nonneg_right ppow.2 (I0 a)
      have := mul_nonneg ppow.1 (I0 a)
      have := mul_nonneg hE' (I0 a)
      constructor <;> nlinarith
  have loss : |(∑ a with (S a ∩ T).Nonempty, w a * alive S w univ (T ∪ S a) s) -
      φ ^ (q + m) * ∑ a, w a * I a| ≤
      E * 2 ^ (q + m) * ∑ a, w a * I a + ∑ a, w a * (I a * (I a - 1)) := by
    have e1 : (∑ a with (S a ∩ T).Nonempty, w a * alive S w univ (T ∪ S a) s) -
        φ ^ (q + m) * ∑ a, w a * I a = ∑ a, w a *
        ((if (S a ∩ T).Nonempty then alive S w univ (T ∪ S a) s else 0) - φ ^ (q + m) * I a) := by
      rw [sum_filter, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by split_ifs <;> ring
    have e2 : E * 2 ^ (q + m) * ∑ a, w a * I a + ∑ a, w a * (I a * (I a - 1)) =
        ∑ a, w a * (E * 2 ^ (q + m) * I a + I a * (I a - 1)) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [e1, e2]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg (h.nonneg a)]
    exact mul_le_mul_of_nonneg_left (each a) (h.nonneg a)
  have inc := h.incidence T
  have inc2 := h.incidence_two T
  -- the model itself
  set y := φ ^ m / N with hy
  have y0 : 0 ≤ y := by positivity
  have yN : y ≤ 1 / N := div_le_div_of_nonneg_right (pow_le_one₀ p0.le p1) N0.le
  have y1 : y ≤ 1 := yN.trans (by rw [div_le_one N0]; exact hN.le)
  have model : level (m + 1) N (s + 1) ^ q = φ ^ q * (1 - y) ^ q := by
    rw [← mul_pow]
    congr 1
    simp only [level, ← hφ, hy]
    ring
  obtain ⟨t1, t2⟩ := pow_taylor y0 y1 q
  have qN : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have fq : 0 ≤ φ ^ q ∧ φ ^ q ≤ 1 := ⟨by positivity, pow_le_one₀ p0.le p1⟩
  have m1 : |φ ^ q * (1 - y) ^ q - φ ^ q + φ ^ (q + m) * (q / N)| ≤ (q / N) ^ 2 := by
    have : φ ^ q * (1 - y) ^ q - φ ^ q + φ ^ (q + m) * (q / N) =
        φ ^ q * ((1 - y) ^ q - (1 - q * y)) := by rw [hy, pow_add]; ring
    rw [this, abs_mul, abs_of_nonneg fq.1, abs_of_nonneg (by linarith)]
    have qy : q * y ≤ q / N := by
      calc q * y ≤ q * (1 / N) := mul_le_mul_of_nonneg_left yN qN
        _ = q / N := by ring
    calc φ ^ q * ((1 - y) ^ q - (1 - q * y)) ≤ 1 * (q * y) ^ 2 :=
          mul_le_mul fq.2 (by linarith) (by linarith) zero_le_one
      _ ≤ (q / N) ^ 2 := by rw [one_mul]; exact pow_le_pow_left₀ (by positivity) qy 2
  rw [alive_succ S w h.one, model]
  have a1 := ih T
  rw [abs_le] at a1 loss inc m1 ⊢
  set J := ∑ a, w a * I a with hJ
  have J2 : ∑ a, w a * (I a * (I a - 1)) ≤ q * (q - 1) * (D / N ^ 2) := inc2
  change -(q * (η / N)) ≤ J - q / N ∧ J - q / N ≤ q * (η / N) at inc
  set L := ∑ a with (S a ∩ T).Nonempty, w a * alive S w univ (T ∪ S a) s
  set K := ∑ a, w a * (I a * (I a - 1))
  have E2 : 0 ≤ E * 2 ^ (q + m) := by positivity
  have Jle : J ≤ q / N * (1 + η) := by
    have : q / N * (1 + η) = q / N + q * (η / N) := by ring
    linarith [inc.2]
  have b1 : E * 2 ^ (q + m) * J ≤ E * 2 ^ (q + m) * (q / N * (1 + η)) :=
    mul_le_mul_of_nonneg_left Jle E2
  have b2 : φ ^ (q + m) * (J - q / N) ≤ q * (η / N) := by
    calc φ ^ (q + m) * (J - q / N) ≤ φ ^ (q + m) * (q * (η / N)) :=
          mul_le_mul_of_nonneg_left inc.2 ppow.1
      _ ≤ 1 * (q * (η / N)) := mul_le_mul_of_nonneg_right ppow.2 (by positivity)
      _ = _ := one_mul _
  have b3 : -(q * (η / N)) ≤ φ ^ (q + m) * (J - q / N) := by
    have : φ ^ (q + m) * (-(J - q / N)) ≤ q * (η / N) := by
      calc φ ^ (q + m) * (-(J - q / N)) ≤ φ ^ (q + m) * (q * (η / N)) :=
            mul_le_mul_of_nonneg_left (by linarith [inc.1]) ppow.1
        _ ≤ 1 * (q * (η / N)) := mul_le_mul_of_nonneg_right ppow.2 (by positivity)
        _ = _ := one_mul _
    linarith
  have b4 : K ≤ q ^ 2 * (D / N ^ 2) := by
    refine J2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith
  have goal_eq : q / N * ((1 + η) * (E * 2 ^ (q + m)) + η + (D + 1) * q / N) =
      E * 2 ^ (q + m) * (q / N * (1 + η)) + q * (η / N) + q ^ 2 * (D / N ^ 2) + (q / N) ^ 2 := by
    field_simp
    ring
  rw [goal_eq]
  have c1 : φ ^ (q + m) * (J - q / N) = φ ^ (q + m) * J - φ ^ (q + m) * (q / N) := by ring
  constructor <;> linarith [a1.1, a1.2, loss.1, loss.2, m1.1, m1.2]

/-- All survival probabilities follow the regular model. The error exponent decays only by a
constant factor per unit of time, so any fixed time is reached as the law becomes flat. -/
theorem alive_close {m : ℕ} (h : Flat S w (m + 1) N η D) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hD : 0 ≤ D) (hN : 2 ^ (m + 2) + 2 ≤ N) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (small : η + 2 * (D + 1) * Λ / N ≤ Real.exp (-Λ)) (s : ℕ) (T : Finset V) :
    |alive S w univ T s - level (m + 1) N s ^ T.card| ≤
      Real.exp (-(Λ * (1 - (2 ^ (m + 2) + 2) / N) ^ s)) * 2 ^ T.card := by
  set c : ℝ := 2 ^ (m + 2) + 2 with hc
  have c2 : 2 < c := by have : (0 : ℝ) < 2 ^ (m + 2) := by positivity
                        linarith
  have N0 : 0 < N := by linarith
  have N1 : 1 < N := by linarith
  have θ0 : 0 ≤ 1 - c / N := by rw [sub_nonneg, div_le_one N0]; exact hN
  have θ1 : 1 - c / N ≤ 1 := by have : 0 ≤ c / N := by positivity
                                linarith
  induction s generalizing T with
  | zero =>
    rw [alive_zero]
    simp only [level, one_pow, sub_self, abs_zero]
    positivity
  | succ s ih =>
    set θ := (1 - c / N) ^ s with hθ
    have t0 : 0 ≤ θ := by positivity
    have t1 : θ ≤ 1 := pow_le_one₀ θ0 θ1
    set E := Real.exp (-(Λ * θ)) with hE
    have E0 : 0 < E := Real.exp_pos _
    set q := T.card with hq
    have next : Real.exp (-(Λ * (1 - c / N) ^ (s + 1))) = E * Real.exp (Λ * θ * (c / N)) := by
      rw [hE, ← Real.exp_add]; congr 1; rw [pow_succ, ← hθ]; ring
    rw [next]
    have grow : 1 + Λ * θ * (c / N) ≤ Real.exp (Λ * θ * (c / N)) := by
      linarith [Real.add_one_le_exp (Λ * θ * (c / N))]
    have gr0 : 0 ≤ Λ * θ * (c / N) := by positivity
    have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    rcases le_or_gt 1 (E * 2 ^ q) with big | sm
    · -- the bound is trivial
      have l0 := alive_nonneg S h.nonneg univ T (s + 1)
      have l1 := alive_le_one S h.nonneg h.one univ T (s + 1)
      obtain ⟨p0, p1⟩ := level_mem (k := m + 1) (by omega) N1 (s + 1)
      have p2 : level (m + 1) N (s + 1) ^ q ≤ 1 := pow_le_one₀ p0.le p1
      have p3 : 0 ≤ level (m + 1) N (s + 1) ^ q := by positivity
      have : 1 ≤ E * Real.exp (Λ * θ * (c / N)) * 2 ^ q := by
        calc (1 : ℝ) ≤ E * 2 ^ q := big
          _ ≤ E * 2 ^ q * Real.exp (Λ * θ * (c / N)) :=
              le_mul_of_one_le_right (by positivity) (by linarith)
          _ = _ := by ring
      rw [abs_le]; constructor <;> linarith
    · -- few vertices in `T`
      have few : (q : ℝ) ≤ 2 * (Λ * θ) := by
        have h1 : Real.exp (q * Real.log 2) < Real.exp (Λ * θ) := by
          have : Real.exp (q * Real.log 2) = 2 ^ q := by
            rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
          rw [this]
          have e : E * Real.exp (Λ * θ) = 1 := by rw [hE, ← Real.exp_add]; simp
          by_contra! hcon
          have := mul_le_mul_of_nonneg_left hcon E0.le
          linarith
        have h2 := Real.exp_lt_exp.mp h1
        have h3 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith [mul_le_mul_of_nonneg_left h3 q0]
      have few' : (q : ℝ) ≤ 2 * Λ := few.trans (by nlinarith)
      have key := alive_step h N1 hη hD E0.le ih T
      refine key.trans ?_
      have base : η + (D + 1) * q / N ≤ E * 2 ^ q := by
        have b1 : (D + 1) * q / N ≤ 2 * (D + 1) * Λ / N :=
          div_le_div_of_nonneg_right (by nlinarith) N0.le
        have b2 : Real.exp (-Λ) ≤ E := Real.exp_le_exp.mpr (by nlinarith)
        have b3 : E ≤ E * 2 ^ q := le_mul_of_one_le_right E0.le (one_le_pow₀ (by norm_num))
        linarith
      have half : (1 + η) * (E * 2 ^ (q + m)) ≤ E * 2 ^ q * 2 ^ (m + 1) := by
        have : 0 ≤ E * 2 ^ (q + m) := by positivity
        calc (1 + η) * (E * 2 ^ (q + m)) ≤ 2 * (E * 2 ^ (q + m)) :=
              mul_le_mul_of_nonneg_right (by linarith) this
          _ = _ := by ring
      have tot : (1 + η) * (E * 2 ^ (q + m)) + η + (D + 1) * q / N ≤ E * 2 ^ q * (c / 2) := by
        have : E * 2 ^ q * (c / 2) = E * 2 ^ q * 2 ^ (m + 1) + E * 2 ^ q := by rw [hc]; ring
        linarith
      have qN : 0 ≤ (q : ℝ) / N := by positivity
      calc E * 2 ^ q + q / N * ((1 + η) * (E * 2 ^ (q + m)) + η + (D + 1) * q / N)
          ≤ E * 2 ^ q + q / N * (E * 2 ^ q * (c / 2)) := by
            linarith [mul_le_mul_of_nonneg_left tot qN]
        _ = E * 2 ^ q * (1 + q / 2 * (c / N)) := by ring
        _ ≤ E * 2 ^ q * (1 + Λ * θ * (c / N)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : 0 ≤ c / N := by positivity
            nlinarith
        _ ≤ E * 2 ^ q * Real.exp (Λ * θ * (c / N)) :=
            mul_le_mul_of_nonneg_left grow (by positivity)
        _ = _ := by ring

end DenseMatchings

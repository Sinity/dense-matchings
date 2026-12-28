import DenseMatchings.Count

/-! Choice of parameters: flat laws give at least `((1-ε) T / (N β))^T` of all sequences. -/
noncomputable section
open Finset
namespace DenseMatchings

theorem exp_le_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  refine le_trans ?_ (Real.add_one_le_exp (2 * x))
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

/-- the survival probabilities follow the model up to time `C N` -/
theorem uniform_close {k : ℕ} (hk : 1 ≤ k) {D C τ : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ) :
    ∃ η₀ > 0, ∃ N₀ : ℝ, ∀ {V α : Type} [DecidableEq V] [Fintype V] [Fintype α]
      (S : α → Finset V) (w : α → ℝ) (N η : ℝ), N₀ ≤ N → 0 ≤ η → η ≤ η₀ → Flat S w k N η D →
      ∀ s : ℕ, s ≤ C * N → ∀ T : Finset V, T.card ≤ 2 * k →
        |alive S w univ T s - level k N s ^ T.card| ≤ τ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set c : ℝ := 2 ^ (m + 2) + 2 with hc
  have c0 : 0 < c := by positivity
  set θ := Real.exp (-(2 * c * C)) with hθ
  have θ0 : 0 < θ := Real.exp_pos _
  set Λ := 2 ^ (2 * (m + 1)) / (τ * θ) with hΛ
  have Λ0 : 0 < Λ := by positivity
  refine ⟨min 1 (Real.exp (-Λ) / 2), by positivity,
    max (2 * c) (4 * (D + 1) * Λ / Real.exp (-Λ)), ?_⟩
  intro V α _ _ _ S w N η hN h0 hη h s hs T hT
  have N1 : 2 * c ≤ N := (le_max_left _ _).trans hN
  have N0 : 0 < N := by linarith
  have N2 := (le_max_right _ _).trans hN
  rw [div_le_iff₀ (Real.exp_pos _)] at N2
  have small : η + 2 * (D + 1) * Λ / N ≤ Real.exp (-Λ) := by
    have : 2 * (D + 1) * Λ / N ≤ Real.exp (-Λ) / 2 := by
      rw [div_le_iff₀ N0]; linarith
    have := hη.trans (min_le_right _ _)
    linarith
  refine (alive_close h h0 (hη.trans (min_le_left _ _)) hD (by linarith) Λ0.le small s T).trans ?_
  have x1 : c / N ≤ 1 / 2 := by rw [div_le_iff₀ N0]; linarith
  have lower : θ ≤ (1 - c / N) ^ s := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le
      (exp_le_one_sub (by positivity) x1) s)
    rw [← Real.exp_natCast_mul, hθ, Real.exp_le_exp]
    have : (s : ℝ) * -(2 * (c / N)) = -(2 * c * (s / N)) := by ring
    rw [this, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rwa [div_le_iff₀ N0]
  have e1 : Real.exp (-(Λ * (1 - c / N) ^ s)) ≤ 1 / (Λ * θ) := by
    have p : 0 < Λ * θ := by positivity
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le p ?_
    have := Real.add_one_le_exp (Λ * (1 - c / N) ^ s)
    have := mul_le_mul_of_nonneg_left lower Λ0.le
    linarith
  calc Real.exp (-(Λ * (1 - c / N) ^ s)) * 2 ^ T.card
      ≤ 1 / (Λ * θ) * 2 ^ (2 * (m + 1)) :=
        mul_le_mul e1 (pow_le_pow_right₀ one_le_two hT) (by positivity) (by positivity)
    _ = τ := by rw [hΛ]; field_simp

theorem falling_prod {n k T : ℕ} (hn : 0 < n) :
    (n.descFactorial (k * T) : ℝ) ≤
      (n.descFactorial k : ℝ) ^ T * ∏ j ∈ range T, (((n - k * j : ℕ) : ℝ) / n) ^ k := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  induction T with
  | zero => simp
  | succ T ih =>
      have e : n.descFactorial (k * (T + 1)) =
          (n - k * T).descFactorial k * n.descFactorial (k * T) := by
        have := Nat.descFactorial_mul_descFactorial (n := n) (k := k * T) (m := k * (T + 1))
          (Nat.mul_le_mul_left k (Nat.le_succ T))
        rw [← this]
        congr 2
        rw [mul_add, mul_one]; omega
      have f : ((n - k * T).descFactorial k : ℝ) ≤
          n.descFactorial k * (((n - k * T : ℕ) : ℝ) / n) ^ k := by
        have := falling_le (Nat.sub_le n (k * T)) k
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
        exact_mod_cast this
      rw [e, prod_range_succ, pow_succ]
      push_cast
      calc ((n - k * T).descFactorial k : ℝ) * n.descFactorial (k * T)
          ≤ (n.descFactorial k * (((n - k * T : ℕ) : ℝ) / n) ^ k) *
            ((n.descFactorial k : ℝ) ^ T * ∏ j ∈ range T, (((n - k * j : ℕ) : ℝ) / n) ^ k) :=
            mul_le_mul f ih (by positivity) (by positivity)
        _ = _ := by ring

theorem good_probability {k : ℕ} (hk : 1 ≤ k) {g : ℕ} {N n η τ ζ ε C M : ℝ} (N0 : 0 < N)
    (h0 : 0 ≤ η) (η2 : η ≤ τ) (τ0 : 0 < τ) (τ1 : τ ≤ 1) (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) (e5 : 0 < ε)
    (C0 : 0 ≤ C) (gm : M ≤ C * N)
    (τ2 : τ ≤ ζ * ε ^ 2 / (72 * (g + 1))) (τ3 : τ ≤ ζ / (4 * (C + 1)))
    (hn : n = k * N) (n2 : 2 * k ≤ τ * N) :
    ζ / 8 ≤ 1 - (g + 1) * ((η ^ 2 + 3 * τ + 2 * k / N) / ε ^ 2 +
      (3 * τ + 1 / n) / ε ^ 2) - (N + M * τ) / ((1 + ζ) * N) := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  have a1 : η ^ 2 ≤ τ := by nlinarith
  have a2 : 2 * k / N ≤ τ := by rwa [div_le_iff₀ N0]
  have a3 : 1 / n ≤ τ := by
    refine le_trans ?_ a2
    rw [hn, div_le_div_iff₀ (by positivity) N0]
    have := mul_le_mul_of_nonneg_right k1 (mul_pos k0 N0).le
    nlinarith [mul_le_mul_of_nonneg_right k1 N0.le]
  have b1 : (g + 1) * ((η ^ 2 + 3 * τ + 2 * k / N) / ε ^ 2 + (3 * τ + 1 / n) / ε ^ 2) ≤
      ζ / 8 := by
    rw [← add_div]
    have : (η ^ 2 + 3 * τ + 2 * k / N + (3 * τ + 1 / n)) / ε ^ 2 ≤ 9 * τ / ε ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc ((g : ℝ) + 1) * ((η ^ 2 + 3 * τ + 2 * k / N + (3 * τ + 1 / n)) / ε ^ 2)
        ≤ (g + 1) * (9 * τ / ε ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ (g + 1) * (9 * (ζ * ε ^ 2 / (72 * (g + 1))) / ε ^ 2) := by gcongr
      _ = ζ / 8 := by field_simp; norm_num
  have b2 : (N + M * τ) / ((1 + ζ) * N) ≤ 1 - ζ / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : M * τ ≤ ζ / 4 * N := by
      calc M * τ ≤ C * N * (ζ / (4 * (C + 1))) := mul_le_mul gm τ3 τ0.le (by positivity)
        _ = ζ / 4 * N * (C / (C + 1)) := by field_simp
        _ ≤ ζ / 4 * N * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_one (by positivity)]; linarith
        _ = _ := mul_one _
    have : (1 : ℝ) + ζ / 4 ≤ (1 - ζ / 4) * (1 + ζ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this N0.le]
  linarith

theorem rearrange {ε β N X G κ : ℝ} {T : ℕ} (hε : 0 < ε) (hε1 : ε < 1) (β0 : 0 < β)
    (N0 : 0 < N) (T0 : (0 : ℝ) < T) (G0 : 0 ≤ G)
    (h : κ / 8 * ((1 - ε / 2) ^ T * G) ≤ X * ((1 + ε / 2) * β * N / T) ^ T) (κ0 : 0 < κ) :
    κ / 8 * ((1 - ε) * T / (N * β)) ^ T * G ≤ X := by
  have p0 : 0 < (1 + ε / 2) * β * N / T := by positivity
  rw [← div_le_iff₀ (by positivity)] at h
  refine le_trans ?_ h
  rw [le_div_iff₀ (by positivity)]
  have e : (1 - ε) * T / (N * β) * ((1 + ε / 2) * β * N / T) = (1 - ε) * (1 + ε / 2) := by
    field_simp
  have q : 0 ≤ (1 - ε) * (1 + ε / 2) := mul_nonneg (by linarith) (by linarith)
  calc κ / 8 * ((1 - ε) * T / (N * β)) ^ T * G * ((1 + ε / 2) * β * N / T) ^ T
      = κ / 8 * (((1 - ε) * T / (N * β) * ((1 + ε / 2) * β * N / T)) ^ T * G) := by
        rw [mul_pow]; ring
    _ ≤ _ := by
        rw [e]
        have : (1 - ε) * (1 + ε / 2) ≤ 1 - ε / 2 := by nlinarith
        gcongr

/-- comparison with the number of all sequences -/
theorem compare {ε β N X b κ : ℝ} {n k T : ℕ} (hε : 0 < ε) (hε1 : ε < 1) (β0 : 0 < β)
    (N0 : 0 < N) (T1 : 1 ≤ T) (V0 : 0 < n) (X0 : 0 ≤ X) (b0 : 0 ≤ b)
    (hβ : n.descFactorial k * b ≤ β)
    (rk : ∀ j < T, ε ^ k ≤ (((n - k * j : ℕ) : ℝ) / n) ^ k)
    (fin : κ / 8 * ∏ j ∈ range T, ((((n - k * j : ℕ) : ℝ) / n) ^ k - ε / 2 * ε ^ k) ≤
      X * ((1 + ε / 2) * b * N / T) ^ T) (κ0 : 0 < κ) :
    κ / 8 * ((1 - ε) * T / (N * β)) ^ T * n.descFactorial (k * T) ≤ X := by
  set P := ∏ j ∈ range T, ((((n - k * j : ℕ) : ℝ) / n) ^ k - ε / 2 * ε ^ k) with hP
  set F := (n.descFactorial k : ℝ) with hF
  have F0 : 0 ≤ F := Nat.cast_nonneg _
  have T0 : (0 : ℝ) < T := by exact_mod_cast T1
  have cmp : (1 - ε / 2) ^ T * (n.descFactorial (k * T) : ℝ) ≤ F ^ T * P := by
    refine (mul_le_mul_of_nonneg_left (falling_prod V0) (pow_nonneg (by linarith) _)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg F0 _)
    have : (1 - ε / 2) ^ T = ∏ _j ∈ range T, (1 - ε / 2) := by simp
    rw [this, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun j _ => mul_nonneg (by linarith) (by positivity)) fun j hj => ?_
    have := rk j (by simpa using hj)
    nlinarith
  refine rearrange hε hε1 β0 N0 T0 (Nat.cast_nonneg _) ?_ κ0
  calc κ / 8 * ((1 - ε / 2) ^ T * (n.descFactorial (k * T) : ℝ))
      ≤ κ / 8 * (F ^ T * P) := mul_le_mul_of_nonneg_left cmp (by positivity)
    _ = F ^ T * (κ / 8 * P) := by ring
    _ ≤ F ^ T * (X * ((1 + ε / 2) * b * N / T) ^ T) :=
        mul_le_mul_of_nonneg_left fin (pow_nonneg F0 _)
    _ = X * ((1 + ε / 2) * (F * b) * N / T) ^ T := by
        rw [mul_left_comm, ← mul_pow]; ring
    _ ≤ X * ((1 + ε / 2) * β * N / T) ^ T := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) X0
        gcongr

theorem left_ratio {n k T j : ℕ} {N ε : ℝ} (k0 : (0 : ℝ) < k) (hV : (n : ℝ) = k * N)
    (V0 : (0 : ℝ) < n) (hε : 0 ≤ ε) (hT : (T : ℝ) ≤ (1 - ε) * N) (hj : j < T) :
    ε ≤ ((n - k * j : ℕ) : ℝ) / n := by
  rw [le_div_iff₀ V0]
  have hj' : (j : ℝ) ≤ (1 - ε) * N := le_trans (by exact_mod_cast hj.le) hT
  have kj : (k : ℝ) * j ≤ (1 - ε) * (k * N) := by
    calc (k : ℝ) * j ≤ k * ((1 - ε) * N) := mul_le_mul_of_nonneg_left hj' k0.le
      _ = _ := by ring
  have le : k * j ≤ n := by
    have : ((k * j : ℕ) : ℝ) ≤ n := by
      push_cast
      have := mul_nonneg hε V0.le
      rw [hV] at this ⊢
      linarith
    exact_mod_cast this
  rw [Nat.cast_sub le]
  push_cast
  rw [hV]; linarith

set_option maxHeartbeats 600000 in
open Classical in
/-- Lower bound for sequences of disjoint letters. -/
theorem count_lower {k : ℕ} (hk : 1 ≤ k) {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ η₀ > 0, ∃ κ > 0, ∃ N₀ : ℝ, ∀ {V α : Type} [DecidableEq V] [Fintype V] [Fintype α]
      (S : α → Finset V) (w : α → ℝ) (N η β : ℝ) (T : ℕ), N₀ ≤ N → 0 ≤ η → η ≤ η₀ →
      Flat S w k N η D → (Fintype.card V : ℝ) = k * N → 1 ≤ T → T ≤ (1 - ε) * N → 0 < β →
      (Fintype.card V).descFactorial k * energy S w ≤ β →
      κ * ((1 - ε) * T / (N * β)) ^ T * (Fintype.card V).descFactorial (k * T) ≤
        Ex (fun _ : α => 1) T (fun e => if Seq S univ e then 1 else 0) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  set ζ := ε / 2 with hζ
  set ε₃ := ε / 2 * ε ^ k with h3
  have e3 : 0 < ε₃ := by positivity
  have epk : ε ^ k ≤ 1 := pow_le_one₀ hε.le hε1.le
  have epk0 : 0 < ε ^ k := by positivity
  have e3' : ε₃ < ε ^ k := mul_lt_of_lt_one_left epk0 (by linarith)
  set ε₅ := ε₃ / (2 * (k + 1)) with h5
  have e5 : 0 < ε₅ := by positivity
  have e5' : ε₅ * (k + 1) = ε₃ / 2 := by rw [h5]; field_simp
  set σ := ε₃ / (4 * k) with hσ
  have s0 : 0 < σ := by positivity
  set g := ⌈1 / (σ * (ε / 2) ^ k)⌉₊ with hg
  have g1 : 1 / (σ * (ε / 2) ^ k) ≤ g := Nat.le_ceil _
  set C := 2 * g * σ with hC
  have C0 : 0 ≤ C := by positivity
  set τ := min 1 (min (ζ * ε₅ ^ 2 / (72 * (g + 1))) (ζ / (4 * (C + 1)))) with hτ
  have τ0 : 0 < τ := by positivity
  have τ1 : τ ≤ 1 := min_le_left _ _
  have τ2 : τ ≤ ζ * ε₅ ^ 2 / (72 * (g + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have τ3 : τ ≤ ζ / (4 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η₀, hη₀, N₀, close⟩ := uniform_close (C := C) hk hD τ0
  refine ⟨min η₀ (min τ (1 / 2)), by positivity, ζ / 8, by positivity,
    max N₀ (max (1 / σ) (max (2 * k / τ) 2)), ?_⟩
  intro V α _ _ _ S w N η β T hN h0 hη h hV T1 hT β0 hβ
  have n0' := (le_max_left _ _).trans hN
  have n1 : 1 / σ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have n2 : 2 * k / τ ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have n3 : 2 ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have N0 : 0 < N := by linarith
  have N1 : 1 < N := by linarith
  have η1 : η ≤ η₀ := hη.trans (min_le_left _ _)
  have η2 : η ≤ τ := hη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have η3 : η ≤ 1 / 2 := hη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have V0 : (0 : ℝ) < Fintype.card V := by rw [hV]; positivity
  have V0' : 0 < Fintype.card V := by exact_mod_cast V0
  have : Nonempty V := Fintype.card_pos_iff.mp V0'
  set m := ⌈σ * N⌉₊ with hm
  have sN : 1 ≤ σ * N := by rwa [div_le_iff₀ s0, mul_comm] at n1
  have m1 : σ * N ≤ m := Nat.le_ceil _
  have m2 : (m : ℝ) ≤ 2 * (σ * N) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ σ * N by positivity)
    linarith
  have m0 : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  have gm : ((g * m : ℕ) : ℝ) ≤ C * N := by
    push_cast
    calc (g : ℝ) * m ≤ g * (2 * (σ * N)) := mul_le_mul_of_nonneg_left m2 (Nat.cast_nonneg _)
      _ = C * N := by rw [hC]; ring
  have lev : level k N (g * m) ≤ ε / 2 := by
    refine level_small hk N1 (by positivity) ?_
    have p : 0 < σ * (ε / 2) ^ k := by positivity
    rw [div_le_iff₀ p] at g1
    push_cast
    calc N = 1 * N := (one_mul N).symm
      _ ≤ (g * (σ * (ε / 2) ^ k)) * N := mul_le_mul_of_nonneg_right g1 N0.le
      _ = g * (σ * N) * (ε / 2) ^ k := by ring
      _ ≤ g * m * (ε / 2) ^ k := by gcongr
  have small5 : ε₅ ≤ ε / 2 := by
    have a1 : ε₃ ≤ ε / 2 := by
      rw [h3]; exact mul_le_of_le_one_right (by positivity) epk
    have : ε₅ ≤ ε₅ * (k + 1) := le_mul_of_one_le_right e5.le (by linarith)
    linarith
  have h1 : k * (m / N + ε₅) + ε₅ ≤ ε₃ := by
    have : (k : ℝ) * (m / N) ≤ ε₃ / 2 := by
      have : (m : ℝ) / N ≤ 2 * σ := by rw [div_le_iff₀ N0]; linarith
      calc (k : ℝ) * (m / N) ≤ k * (2 * σ) := mul_le_mul_of_nonneg_left this k0.le
        _ = ε₃ / 2 := by rw [hσ]; field_simp; ring
    linarith
  have ratio (j : ℕ) (hj : j < T) := left_ratio k0 hV V0 hε.le hT hj
  have rk (j : ℕ) (hj : j < T) :
      ε ^ k ≤ (((Fintype.card V - k * j : ℕ) : ℝ) / Fintype.card V) ^ k :=
    pow_le_pow_left₀ hε.le (ratio j hj) k
  have core := count_core (T := T) (ε := ε₅) (ε' := ε₃) (δ := ε) (τ := τ) (ζ := ζ) (g := g) (m := m)
    h hk N1 (by linarith) hV m0 e5 (by positivity) τ0.le h1 (by linarith) hT T1
    (fun j hj => e3'.trans_le (rk j hj))
    (fun s hs T hT => close S w N η n0' h0 η1 h s
      (le_trans (by exact_mod_cast hs) gm) T hT)
  set P := ∏ j ∈ range T, ((((Fintype.card V - k * j : ℕ) : ℝ) / Fintype.card V) ^ k - ε₃) with hP
  set X := Ex (fun _ : α => 1) T (fun e => if Seq S univ e then 1 else 0) with hX
  have X0 : 0 ≤ X := ex_nonneg (fun _ => zero_le_one) fun e _ => by split_ifs <;> norm_num
  have P0 : 0 ≤ P := prod_nonneg fun j hj =>
    sub_nonneg.mpr (e3'.le.trans (rk j (by simpa using hj)))
  have prob := good_probability (g := g) (M := ((g * m : ℕ) : ℝ)) (C := C) hk N0 (h0) η2 τ0 τ1
    (by positivity) (by linarith) e5 C0 gm τ2 τ3 hV
    (by rw [div_le_iff₀ τ0] at n2; linarith)
  have fin := (mul_le_mul_of_nonneg_right prob P0).trans core
  exact compare hε hε1 β0 N0 T1 V0' X0 (sum_nonneg fun a _ => sq_nonneg _) hβ rk fin
    (by positivity)

end DenseMatchings

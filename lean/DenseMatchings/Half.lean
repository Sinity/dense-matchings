import DenseMatchings.Rich

/-! Numerical form of the count of good block families, and the choice of integer sizes. -/
noncomputable section
open Finset
open scoped Classical
namespace DenseMatchings

theorem dens_pos {k : ℕ} {δ : ℝ} (hδ : 1 / 2 < δ) : 0 < dens k δ := by
  unfold dens
  have : 0 < 2 * δ - 1 := by linarith
  positivity

theorem dens_le {k : ℕ} {δ : ℝ} (hδ : 1 / 2 < δ) (h1 : δ ≤ 1) : dens k δ ≤ 1 / 2 := by
  unfold dens
  have : (2 * δ - 1) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  linarith

/-- half of the legal families survive the removal of poor ones -/
theorem half_power {x X c A : ℝ} {q : ℕ} (hX : 0 < X) (c0 : 0 < c)
    (h1 : c * X ≤ x) (h2 : x ≤ X) (hA : 0 ≤ A) (small : A * Real.exp (-(3 * c / 8 * q)) ≤ 1 / 2) :
    1 / 2 * (c / 2 * X) ^ q ≤ (x - c * X / 8) ^ q - A * (x - c * X / 2) ^ q := by
  have cX : 0 < c * X := mul_pos c0 hX
  have y0 : 0 ≤ x - c * X / 8 := by linarith
  have key : x - c * X / 2 ≤ (x - c * X / 8) * Real.exp (-(3 * c / 8)) := by
    have e : 1 - 3 * c / 8 ≤ Real.exp (-(3 * c / 8)) := by
      have := Real.add_one_le_exp (-(3 * c / 8)); linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e y0)
    nlinarith
  have p1 : (x - c * X / 2) ^ q ≤ (x - c * X / 8) ^ q * Real.exp (-(3 * c / 8 * q)) := by
    refine (pow_le_pow_left₀ (by linarith) key q).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_natCast_mul]
    congr 2
    ring
  have p0 : 0 ≤ (x - c * X / 8) ^ q := pow_nonneg y0 q
  have p2 : A * (x - c * X / 2) ^ q ≤ 1 / 2 * (x - c * X / 8) ^ q := by
    calc A * (x - c * X / 2) ^ q ≤ A * ((x - c * X / 8) ^ q * Real.exp (-(3 * c / 8 * q))) :=
          mul_le_mul_of_nonneg_left p1 hA
      _ = (A * Real.exp (-(3 * c / 8 * q))) * (x - c * X / 8) ^ q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right small p0
  have p3 : (c / 2 * X) ^ q ≤ (x - c * X / 8) ^ q :=
    pow_le_pow_left₀ (by positivity) (by linarith) q
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k : ℕ} [NeZero k]

theorem families_half (Leg : (Fin k → V) → Prop) {δ : ℝ} (hδ : 1 / 2 < δ) (hδ1 : δ ≤ 1)
    (deg : ∀ v, δ * slice V k ≤ (univ.filter fun y : Fin k → V => Leg y ∧ y 0 = v).card)
    (q R : ℕ)
    (h1 : ((k * k : ℕ) ^ 2 + (k * k : ℕ) * (k * k * q : ℕ) : ℝ) ≤ dens k δ / 8 * Fintype.card V)
    (h2 : (Fintype.card V : ℝ) ^ k * Real.exp R * Real.exp (-(3 * dens k δ / 8 * q)) ≤ 1 / 2) :
    1 / 2 * (dens k δ / 2 * (Fintype.card V : ℝ) ^ (k * k)) ^ q ≤ (Families Leg q R).card := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have c0 := dens_pos (k := k) hδ
  have c1 := dens_le (k := k) hδ hδ1
  set X := (Fintype.card V : ℝ) ^ (k * k) with hX
  have X0 : 0 < X := by positivity
  set c := dens k δ with hc
  set x : ℝ := ((univ.filter fun β : Fin k → Fin k → V => ∀ l, Leg (β l)).card : ℝ) with hx
  have ab := absorb_count Leg hδ.le deg
  have lo : c * X ≤ x := by
    refine (ab (fun _ => Classical.arbitrary V)).trans ?_
    rw [hx]
    norm_cast
    exact card_le_card fun β hβ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hβ).2.1⟩
  have up : x ≤ X := by
    have : (univ.filter fun β : Fin k → Fin k → V => ∀ l, Leg (β l)).card ≤
        Fintype.card (Fin k → Fin k → V) := card_le_univ _
    have := (Nat.cast_le (α := ℝ)).mpr this
    refine this.trans (le_of_eq ?_)
    rw [hX, pow_mul]
    simp
  have ls : loss (Fintype.card V) k (k * k * q) ≤ c * X / 8 := by
    unfold loss
    calc (((k * k : ℕ) : ℝ) ^ 2 + (k * k : ℕ) * (k * k * q : ℕ)) * (X / Fintype.card V)
        ≤ (c / 8 * Fintype.card V) * (X / Fintype.card V) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = c * X / 8 := by field_simp
  have fam := families_ge Leg q R (m₀ := x - c * X / 8) (c := c * X)
    (by nlinarith [mul_pos c0 X0]) (by linarith) ab
  refine le_trans ?_ fam
  have := half_power (q := q) (A := (Fintype.card V : ℝ) ^ k * Real.exp R) X0 c0
    lo up (by positivity) h2
  refine this.trans (le_of_eq ?_)
  ring

theorem poly_exp (k : ℕ) {b : ℝ} (b0 : 0 < b) :
    ∃ M : ℕ, ∀ N ≥ M, ((k * N : ℕ) : ℝ) ^ k * Real.exp (-(b * N)) ≤ 1 / 2 := by
  have t := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k)
  have t2 : Filter.Tendsto (fun N : ℕ => b * (N : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop b0 tendsto_natCast_atTop_atTop
  have t3 := (t.comp t2).const_mul ((k / b) ^ k)
  rw [mul_zero] at t3
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (t3.eventually (ge_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 2)))
  refine ⟨M, fun N hN => ?_⟩
  refine le_trans (le_of_eq ?_) (hM N hN)
  simp only [Function.comp]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  congr 2
  field_simp

theorem sizes_blocks {k N : ℕ} (hk : 1 ≤ k) {c a : ℝ} (c0 : 0 < c) (c1 : c ≤ 1) (a0 : 0 < a)
    (a1 : a * k ≤ 1 / 2) (g5 : 128 ≤ c * (a * N)) :
    ∃ q N' : ℕ, q * k + N' = N ∧ (q : ℝ) ≤ a * N ∧ 1 ≤ q ∧ c * (a * N) - 1 ≤ c * q ∧
      (N : ℝ) / 2 ≤ N' ∧ (N' : ℝ) ≤ N := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have aN0 : 0 ≤ a * (N : ℝ) := by positivity
  have aN : 128 ≤ a * N := g5.trans (mul_le_of_le_one_left aN0 c1)
  set q := ⌊a * N⌋₊ with hq
  have q1 : (q : ℝ) ≤ a * N := Nat.floor_le aN0
  have q2 : a * N - 1 ≤ q := by have := Nat.lt_floor_add_one (a * N); linarith
  have qk : (q : ℝ) * k ≤ N / 2 := by
    calc (q : ℝ) * k ≤ a * N * k := mul_le_mul_of_nonneg_right q1 k0.le
      _ = (a * k) * N := by ring
      _ ≤ 1 / 2 * N := mul_le_mul_of_nonneg_right a1 (Nat.cast_nonneg _)
      _ = N / 2 := by ring
  have N00 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have qkN : q * k ≤ N := by
    have : ((q * k : ℕ) : ℝ) ≤ N := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨N', hN'⟩ := Nat.exists_eq_add_of_le qkN
  have cN' : (N : ℝ) = q * k + N' := by exact_mod_cast hN'
  have qk0 : (0 : ℝ) ≤ q * k := by positivity
  refine ⟨q, N', hN'.symm, q1, ?_, ?_, by linarith, by linarith⟩
  · have : (0 : ℝ) < q := by linarith
    exact_mod_cast this
  · have := mul_le_mul_of_nonneg_left q2 c0.le
    linarith

theorem sizes_rows {N N' q : ℕ} {c a ε : ℝ} (c0 : 0 < c) (e0 : 0 < ε) (e1 : ε ≤ c * a / 64)
    (e2 : ε ≤ 1 / 4) (g4 : 4 ≤ ε * N) (g5 : 128 ≤ c * (a * N)) (q2 : c * (a * N) - 1 ≤ c * q)
    (n1 : (N : ℝ) / 2 ≤ N') (n2 : (N' : ℝ) ≤ N) :
    ∃ T s R : ℕ, T + s = N' ∧ 1 ≤ T ∧ (T : ℝ) ≤ (1 - ε) * N' ∧ (1 - 2 * ε) * N' ≤ T ∧
      (s : ℝ) ≤ c * (a * N) / 64 + 1 ∧ c / 16 * q ≤ R ∧ ((R + s : ℕ) : ℝ) ≤ c * q / 8 := by
  have N'0 : (0 : ℝ) ≤ N' := Nat.cast_nonneg _
  have εN : 2 ≤ ε * N' := by
    have := mul_le_mul_of_nonneg_left n1 e0.le
    linarith
  set T := ⌊(1 - ε) * N'⌋₊ with hT
  have T1 : (T : ℝ) ≤ (1 - ε) * N' := Nat.floor_le (mul_nonneg (by linarith) N'0)
  have T2 : (1 - ε) * N' - 1 ≤ T := by
    have := Nat.lt_floor_add_one ((1 - ε) * (N' : ℝ)); linarith
  have TN : T ≤ N' := by
    have : (T : ℝ) ≤ N' := by linarith
    exact_mod_cast this
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le TN
  have cs : (N' : ℝ) = T + s := by exact_mod_cast hs
  have s1 : (s : ℝ) ≤ c * (a * N) / 64 + 1 := by
    have h : ε * N' ≤ c * a / 64 * N := mul_le_mul e1 n2 N'0 (by linarith)
    have : c * a / 64 * N = c * (a * N) / 64 := by ring
    linarith
  set R' := ⌊c * q / 8⌋₊ with hR'
  have r1 : (R' : ℝ) ≤ c * q / 8 := Nat.floor_le (by positivity)
  have r2 : c * q / 8 - 1 ≤ R' := by have := Nat.lt_floor_add_one (c * q / 8); linarith
  have sR : (s : ℝ) + c / 16 * q ≤ R' := by
    have : c / 16 * (q : ℝ) = c * q / 16 := by ring
    rw [this]; linarith
  have sR' : s ≤ R' := by
    have : (s : ℝ) ≤ R' := by
      have : 0 ≤ c / 16 * (q : ℝ) := by positivity
      linarith
    exact_mod_cast this
  obtain ⟨R, hR⟩ := Nat.exists_eq_add_of_le sR'
  have cR : (R' : ℝ) = s + R := by exact_mod_cast hR
  refine ⟨T, s, R, hs.symm, ?_, T1, by linarith, s1, by linarith, ?_⟩
  · have h : ε * N' ≤ 1 / 4 * N' := mul_le_mul_of_nonneg_right e2 N'0
    have : (0 : ℝ) < T := by linarith
    exact_mod_cast this
  · push_cast; linarith

theorem sizes_loss {k q N : ℕ} (hk : 1 ≤ k) {c a : ℝ} (c0 : 0 < c)
    (a2 : a * (16 * k ^ 3) ≤ c) (q1 : (q : ℝ) ≤ a * N) (g6 : 32 * k ^ 3 ≤ c * N) :
    ((k * k : ℕ) ^ 2 + (k * k : ℕ) * (k * k * q : ℕ) : ℝ) ≤ c / 8 * (k * N) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have b1 : (k : ℝ) ^ 4 * q ≤ c * (k * N) / 16 := by
    calc (k : ℝ) ^ 4 * q ≤ k ^ 4 * (a * N) := mul_le_mul_of_nonneg_left q1 (by positivity)
      _ = (a * (16 * k ^ 3)) * (k * N) / 16 := by ring
      _ ≤ c * (k * N) / 16 := by gcongr
  have b2 : (k : ℝ) ^ 4 ≤ c * (k * N) / 32 := by
    have := mul_le_mul_of_nonneg_left g6 k0.le
    have e : (k : ℝ) * (32 * k ^ 3) = 32 * k ^ 4 := by ring
    have e' : (k : ℝ) * (c * N) = c * (k * N) := by ring
    linarith
  have p : 0 ≤ c * (k * (N : ℝ)) := by positivity
  push_cast
  have : ((k : ℝ) * k) ^ 2 + k * k * (k * k * q) = k ^ 4 + k ^ 4 * q := by ring
  rw [this]
  linarith

/-- Integer sizes used in the assembly. -/
theorem sizes {k : ℕ} (hk : 1 ≤ k) {c a ε : ℝ} (c0 : 0 < c) (c1 : c ≤ 1) (a0 : 0 < a)
    (a1 : a * k ≤ 1 / 2) (a2 : a * (16 * k ^ 3) ≤ c) (e0 : 0 < ε) (e1 : ε ≤ c * a / 64)
    (e2 : ε ≤ 1 / 4) (N₁ : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ q T s R : ℕ,
      q * k + (T + s) = N ∧ (q : ℝ) ≤ a * N ∧ 1 ≤ q ∧ 1 ≤ T ∧
      (T : ℝ) ≤ (1 - ε) * (T + s : ℕ) ∧ (1 - 2 * ε) * (T + s : ℕ) ≤ T ∧ N₁ ≤ (T + s : ℕ) ∧
      (s : ℝ) ≤ a * N + 1 ∧ c / 16 * q ≤ R ∧
      ((k * k : ℕ) ^ 2 + (k * k : ℕ) * (k * k * q : ℕ) : ℝ) ≤ c / 8 * (k * N) ∧
      ((k * N : ℕ) : ℝ) ^ k * Real.exp (R + s : ℕ) * Real.exp (-(3 * c / 8 * q)) ≤ 1 / 2 := by
  have ca : 0 < c * a := mul_pos c0 a0
  obtain ⟨M, hM⟩ := poly_exp k (b := c * a / 8) (by positivity)
  obtain ⟨M₂, hM₂⟩ := exists_nat_ge (max (2 * N₁) (max (4 / ε) (max (128 / (c * a))
    (32 * k ^ 3 / c))))
  refine ⟨max M M₂, fun N hN => ?_⟩
  have g1 : M ≤ N := (le_max_left _ _).trans hN
  have g2 : (max (2 * N₁) (max (4 / ε) (max (128 / (c * a)) (32 * k ^ 3 / c)))) ≤ (N : ℝ) :=
    hM₂.trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have g3 : 2 * N₁ ≤ N := (le_max_left _ _).trans g2
  have g4 : 4 / ε ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans g2
  have g5 : 128 / (c * a) ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans g2
  have g6 : 32 * k ^ 3 / c ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans g2
  rw [div_le_iff₀ e0, mul_comm] at g4
  rw [div_le_iff₀ ca, mul_comm, mul_assoc] at g5
  rw [div_le_iff₀ c0, mul_comm _ c] at g6
  obtain ⟨q, N', h1, q1, q0, q2, n1, n2⟩ := sizes_blocks hk c0 c1 a0 a1 g5
  obtain ⟨T, s, R, rfl, T0, T1, T2, s1, R1, R2⟩ := sizes_rows c0 e0 e1 e2 g4 g5 q2 n1 n2
  refine ⟨q, T, s, R, h1, q1, q0, T0, T1, T2, by linarith, ?_, R1,
    sizes_loss hk c0 a2 q1 g6, ?_⟩
  · have : c * (a * N) ≤ a * N := mul_le_of_le_one_left (by positivity) c1
    linarith
  · have : Real.exp (R + s : ℕ) * Real.exp (-(3 * c / 8 * q)) ≤ Real.exp (-(c * a / 8 * N)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have e : 3 * c / 8 * (q : ℝ) = 3 * (c * q) / 8 := by ring
      have e' : c * a / 8 * (N : ℝ) = c * (a * N) / 8 := by ring
      rw [e, e']; linarith
    calc ((k * N : ℕ) : ℝ) ^ k * Real.exp (R + s : ℕ) * Real.exp (-(3 * c / 8 * q))
        = ((k * N : ℕ) : ℝ) ^ k * (Real.exp (R + s : ℕ) * Real.exp (-(3 * c / 8 * q))) := by ring
      _ ≤ ((k * N : ℕ) : ℝ) ^ k * Real.exp (-(c * a / 8 * N)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 1 / 2 := hM N g1

end DenseMatchings

import DenseMatchings.Main

/-! Two extensions of Theorem 1: an error term uniform in `p`, and a bound just below the
endpoint. -/
noncomputable section
open Finset Filter Topology
namespace DenseMatchings

theorem minDegree_le {n k d : ℕ} (hd : d ≤ k) (hn : k ≤ n) (G : Graph n k) :
    G.minDegree d ≤ 1 := (le_density hd hn G le_rfl).trans (density_le hn G)

/-- Every hypergraph with least degree at least `1 - 1 / r` satisfies `R(G) ≥ p_d(G) - o(1)`, with
an error that depends only on `k`, `d` and `N`. -/
theorem lower_uniform {k d : ℕ} (hd : 1 ≤ d) (hk : 2 * d < k) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : Graph (k * N) k, 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) ≤ G.minDegree d →
      G.minDegree d - ε ≤ G.ratio := by
  obtain ⟨a0, a1⟩ := cutoff hd (show d < k by omega)
  set a := 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ)
  have step (j : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : Graph (k * N) k,
      min 1 (a + j * (ε / 2)) ≤ G.minDegree d → min 1 (a + j * (ε / 2)) - ε / 2 ≤ G.ratio :=
    lower_all hd hk (le_min a1 (by linarith [show 0 ≤ j * (ε / 2) by positivity]))
      (min_le_left _ _) (half_pos ε0)
  choose M hM using step
  refine ⟨max 1 ((range (⌈2 / ε⌉₊ + 1)).sup M), fun N hN G hG => ?_⟩
  have kn : k ≤ k * N := Nat.le_mul_of_pos_right k ((le_max_left _ _).trans hN)
  have p1 := minDegree_le (by omega : d ≤ k) kn G
  set p := G.minDegree d
  set j := ⌊(p - a) / (ε / 2)⌋₊ with hj
  have q0 : 0 ≤ (p - a) / (ε / 2) := div_nonneg (by linarith) (by linarith)
  have j1 : (j : ℝ) * (ε / 2) ≤ p - a := by
    have := Nat.floor_le q0
    rwa [← hj, le_div_iff₀ (half_pos ε0)] at this
  have j2 : p - a ≤ j * (ε / 2) + ε / 2 := by
    have := (Nat.lt_floor_add_one ((p - a) / (ε / 2))).le
    rw [← hj, div_le_iff₀ (half_pos ε0)] at this
    linarith
  have j3 : j ≤ ⌈2 / ε⌉₊ := by
    refine Nat.floor_le_of_le (le_trans ?_ (Nat.le_ceil _))
    rw [div_le_iff₀ (half_pos ε0)]
    have : 2 / ε * (ε / 2) = 1 := by field_simp
    rw [this]; linarith
  have n1 : M j ≤ N := (le_sup (f := M) (mem_range.mpr (by omega))).trans
    ((le_max_right _ _).trans hN)
  have e : min 1 (a + j * (ε / 2)) = a + j * (ε / 2) := min_eq_right (by linarith)
  have := hM j N n1 G (by rw [e]; linarith)
  rw [e] at this
  linarith

/-- The convergence in Theorem 1 is uniform on `[1 - 1 / r, 1]`. -/
theorem uniform {k d : ℕ} (hd : 1 ≤ d) (hk : 2 * d < k) :
    TendstoUniformlyOn (fun (N : ℕ) (p : ℝ) => least (k * N) k d p) (fun p => p) atTop
      (Set.Icc (1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ)) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε ε0
  obtain ⟨a0, a1⟩ := cutoff hd (show d < k by omega)
  set a := 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ)
  obtain ⟨N₁, h₁⟩ := lower_uniform hd hk (half_pos ε0)
  have step (j : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ G : Graph (k * N) k,
      min 1 (a + j * (ε / 4)) ≤ G.minDegree d ∧ G.ratio ≤ min 1 (a + j * (ε / 4)) + ε / 4 :=
    upper_all (show d < k by omega) (le_min zero_le_one (add_nonneg a0 (by positivity))) (min_le_left _ _)
      (by linarith)
  choose M hM using step
  refine eventually_atTop.mpr ⟨max N₁ (max 1 ((range (⌈4 / ε⌉₊ + 2)).sup M)), fun N hN p hp => ?_⟩
  obtain ⟨p0, p1⟩ := hp
  have n1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have n2 : 1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have kn : k ≤ k * N := Nat.le_mul_of_pos_right k n2
  obtain ⟨G, hG, e, le⟩ := least_attained (p := p) (by omega : d ≤ k) kn p1
  set j := ⌈(p - a) / (ε / 4)⌉₊ with hj
  have ε4 : 0 < ε / 4 := by linarith
  have q0 : 0 ≤ (p - a) / (ε / 4) := div_nonneg (by linarith) ε4.le
  have j1 : p - a ≤ j * (ε / 4) := by
    have := Nat.le_ceil ((p - a) / (ε / 4))
    rwa [← hj, div_le_iff₀ ε4] at this
  have j2 : (j : ℝ) * (ε / 4) ≤ p - a + ε / 4 := by
    have := (Nat.ceil_lt_add_one q0).le
    rw [← hj] at this
    have := mul_le_mul_of_nonneg_right this ε4.le
    rw [add_mul, div_mul_cancel₀ _ ε4.ne', one_mul] at this
    exact this
  have j3 : j ≤ ⌈4 / ε⌉₊ := by
    refine Nat.ceil_le_ceil ?_
    rw [div_le_iff₀ ε4]
    have : 4 / ε * (ε / 4) = 1 := by field_simp
    rw [this]; linarith
  have n3 : M j ≤ N := (le_sup (f := M) (mem_range.mpr (by omega))).trans
    (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  obtain ⟨G', hG', u⟩ := hM j N n3
  have a := h₁ N n1 G (p0.trans hG)
  have b := (le G' ((le_min p1 (by linarith)).trans hG')).trans u
  have c := min_le_right 1 (1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) + j * (ε / 4))
  rw [dist_comm, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Below the endpoint `p₀ = 1 - 1 / r` the least value is at least `p₀ - C (p₀ - p) - o(1)`, for
`p₀ - p ≤ gap r / 4 = 1 / (400 r ^ 6)` and an explicit constant `C = slope r`. -/
theorem below {k d : ℕ} (hd : 1 ≤ d) (hk : 2 * d < k) {p : ℝ}
    (hp : 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) - gap ⌈(k : ℝ) / d⌉₊ / 4 ≤ p)
    (hp' : p ≤ 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ)) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : Graph (k * N) k, p ≤ G.minDegree d →
      1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) -
        slope ⌈(k : ℝ) / d⌉₊ * (1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) - p) - ε ≤ G.ratio := by
  obtain ⟨hr, r3⟩ := ceil_facts hd hk
  obtain ⟨-, a1⟩ := cutoff hd (show d < k by omega)
  have k0 : 0 < k := by omega
  have : NeZero k := ⟨k0.ne'⟩
  obtain ⟨N₀, h⟩ := lower_near hd (by omega) hr r3 (p := p)
    (z := 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) - p) (by linarith) (by linarith) (by linarith)
    (hp'.trans a1) ε0
  refine ⟨max N₀ 1, fun N hN G hG => ?_⟩
  have N1 : 1 ≤ N := (le_max_right _ _).trans hN
  have kn : k ≤ k * N := Nat.le_mul_of_pos_right k N1
  obtain ⟨t, t0, t1, t2⟩ := h G.edges N ((le_max_left _ _).trans hN) (by simp) G.uniform
    ((le_minDegree (by omega) kn G).mp hG)
  exact t1.trans (ratio_lower k0 N1 G t0 t2)

end DenseMatchings

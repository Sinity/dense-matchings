import DenseMatchings.End
import DenseMatchings.Random

/-! Theorem 1: the least normalized number of perfect matchings at given minimum `d`-degree. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace DenseMatchings

theorem count_eq {n k : ℕ} (G : Graph n k) :
    G.count = (G.edges.powerset.filter Perfect).card := by
  unfold Graph.count Graph.matchings Perfect
  congr

theorem mem_complete {n k : ℕ} (A : Finset (Fin n)) :
    A ∈ (Graph.complete n k).edges ↔ A.card = k := by
  simp [Graph.complete, mem_powersetCard]

theorem complete_pos {k N : ℕ} : 0 < (Graph.complete (k * N) k).count := by
  rw [count_eq, card_pos]
  have e : Fintype.card (Fin N × Fin k) = Fintype.card (Fin (k * N)) := by simp [mul_comm]
  let x : Fin N × Fin k ↪ Fin (k * N) := (Fintype.equivOfCardEq e).toEmbedding
  refine ⟨parts x, mem_filter.mpr ⟨mem_powerset.mpr ((parts_edge _ x).mpr fun i => ?_),
    parts_perfect (by simp) x⟩⟩
  have inj : Function.Injective (row x i) := fun a b q => (Prod.mk.inj (x.injective q)).2
  exact ⟨inj, (mem_complete _).mpr (by rw [card_image_of_injective _ inj]; simp)⟩

theorem ratio_eq {k N : ℕ} (k0 : 0 < k) (G : Graph (k * N) k) :
    G.ratio = ((G.count : ℝ) / (Graph.complete (k * N) k).count) ^ (1 / (N : ℝ)) := by
  unfold Graph.ratio
  rw [Nat.mul_div_cancel_left N k0]

theorem ratio_lower {k N : ℕ} (k0 : 0 < k) (N0 : 0 < N) (G : Graph (k * N) k) {t : ℝ} (t0 : 0 ≤ t)
    (h : t ^ N * (Fintype.card (Fin (k * N))).factorial ≤ arrangements (Edge (k := k) G.edges) N) :
    t ≤ G.ratio := by
  have hC : (0 : ℝ) < (Graph.complete (k * N) k).count := by exact_mod_cast complete_pos
  have e := arrangements_mul (N := N) k0 (by simp) G.edges (Graph.complete (k * N) k).edges
    G.uniform mem_complete
  rw [← count_eq, ← count_eq] at e
  have e := congrArg (Nat.cast (R := ℝ)) e
  push_cast at e
  have f : (0 : ℝ) < (Fintype.card (Fin (k * N))).factorial := by
    exact_mod_cast Nat.factorial_pos _
  have h1 : t ^ N ≤ (G.count : ℝ) / (Graph.complete (k * N) k).count := by
    rw [le_div_iff₀ hC]
    refine le_of_mul_le_mul_right ?_ f
    rw [← e]
    calc t ^ N * (Graph.complete (k * N) k).count * (Fintype.card (Fin (k * N))).factorial
        = t ^ N * (Fintype.card (Fin (k * N))).factorial * (Graph.complete (k * N) k).count := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h hC.le
  rw [ratio_eq k0]
  calc t = (t ^ N) ^ (1 / (N : ℝ)) := by rw [one_div, Real.pow_rpow_inv_natCast t0 N0.ne']
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by positivity)

theorem ratio_upper {k N : ℕ} (k0 : 0 < k) (N0 : 0 < N) (G : Graph (k * N) k) {w c : ℝ}
    (w0 : 0 ≤ w) (c0 : 0 ≤ c) (h : (G.count : ℝ) ≤ c * w ^ N * (Graph.complete (k * N) k).count) :
    G.ratio ≤ c ^ (1 / (N : ℝ)) * w := by
  have hC : (0 : ℝ) < (Graph.complete (k * N) k).count := by exact_mod_cast complete_pos
  rw [ratio_eq k0]
  calc _ ≤ (c * w ^ N) ^ (1 / (N : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (by rwa [div_le_iff₀ hC]) (by positivity)
    _ = _ := by
        rw [Real.mul_rpow c0 (by positivity), one_div, Real.pow_rpow_inv_natCast w0 N0.ne']

theorem ratio_nonneg {n k : ℕ} (G : Graph n k) : 0 ≤ G.ratio := by
  unfold Graph.ratio; positivity

theorem le_minDegree {n k d : ℕ} (hd : d ≤ k) (hn : k ≤ n) (G : Graph n k) {p : ℝ} :
    p ≤ G.minDegree d ↔ ∀ S : Finset (Fin n), S.card = d →
      p * ((Fintype.card (Fin n) - d).choose (k - d) : ℕ) ≤
        (G.edges.filter fun A => S ⊆ A).card := by
  have c0 : (0 : ℝ) < (n - d).choose (k - d) := by
    exact_mod_cast Nat.choose_pos (by omega)
  obtain ⟨S₀, -, hS₀⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := d)
    (by simp; omega)
  have : Nonempty {S : Finset (Fin n) // S.card = d} := ⟨⟨S₀, hS₀⟩⟩
  unfold Graph.minDegree Graph.degree
  rw [le_ciInf_iff (Set.finite_range _).bddBelow, Fintype.card_fin]
  constructor
  · intro h S hS
    have h1 := h ⟨S, hS⟩
    rw [le_div_iff₀ c0] at h1
    refine h1.trans (le_of_eq ?_)
    congr
  · rintro h ⟨S, hS⟩
    rw [le_div_iff₀ c0]
    refine (h S hS).trans (le_of_eq ?_)
    congr

theorem minDegree_complete {n k d : ℕ} (hd : d ≤ k) (hn : k ≤ n) :
    1 ≤ (Graph.complete n k).minDegree d := by
  rw [le_minDegree hd hn]
  intro S hS
  rw [one_mul]
  have := card_above (k := k) S hS hd
  rw [← this]
  rfl

theorem density_le {n k : ℕ} (hn : k ≤ n) (G : Graph n k) : G.density ≤ 1 := by
  have c0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hn
  unfold Graph.density
  rw [div_le_one c0]
  have : G.edges ⊆ univ.powersetCard k := fun A hA =>
    mem_powersetCard.mpr ⟨subset_univ A, G.uniform A hA⟩
  have := card_le_card this
  rw [card_powersetCard, card_univ, Fintype.card_fin] at this
  exact_mod_cast this

/-- The density is at least the least degree. -/
theorem le_density {n k d : ℕ} (hd : d ≤ k) (hn : k ≤ n) (G : Graph n k) {p : ℝ}
    (h : p ≤ G.minDegree d) : p ≤ G.density := by
  have c0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hn
  have c1 : (0 : ℝ) < k.choose d := by exact_mod_cast Nat.choose_pos hd
  have h := (le_minDegree hd hn G).mp h
  rw [Fintype.card_fin] at h
  unfold Graph.density
  rw [le_div_iff₀ c0]
  have dc : ∑ S ∈ univ.powersetCard d, (G.edges.filter fun A => S ⊆ A).card =
      G.edges.card * k.choose d := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ.powersetCard d)
      (t := G.edges) fun (S A : Finset (Fin n)) => S ⊆ A
    unfold bipartiteAbove bipartiteBelow at this
    rw [this, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun A hA => ?_
    have e : (univ.powersetCard d).filter (fun S => S ⊆ A) = A.powersetCard d := by
      ext S
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      exact and_comm
    rw [e, card_powersetCard, G.uniform A hA]
  have s : ∑ _S ∈ (univ : Finset (Fin n)).powersetCard d, p * ((n - d).choose (k - d) : ℕ) ≤
      ∑ S ∈ univ.powersetCard d, ((G.edges.filter fun A => S ⊆ A).card : ℝ) :=
    sum_le_sum fun S hS => h S (mem_powersetCard.mp hS).2
  rw [← Nat.cast_sum, dc, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at s
  have ch := Nat.choose_mul (n := n) hd
  have ch := congrArg (Nat.cast (R := ℝ)) ch
  push_cast at ch s
  refine le_of_mul_le_mul_right ?_ c1
  calc p * n.choose k * k.choose d = p * (n.choose k * k.choose d) := by ring
    _ = n.choose d * (p * (n - d).choose (k - d)) := by rw [ch]; ring
    _ ≤ _ := s

theorem ceil_two {k d : ℕ} (hd : 1 ≤ d) (hk : d < k) :
    k ≤ ⌈(k : ℝ) / d⌉₊ * d ∧ 2 ≤ ⌈(k : ℝ) / d⌉₊ := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · have := Nat.le_ceil ((k : ℝ) / d)
    rw [div_le_iff₀ d0] at this
    exact_mod_cast this
  · have : 1 < ⌈(k : ℝ) / d⌉₊ := by
      rw [Nat.lt_ceil, lt_div_iff₀ d0]
      exact_mod_cast (by omega : 1 * d < k)
    omega

theorem ceil_facts {k d : ℕ} (hd : 1 ≤ d) (hk : 2 * d < k) :
    k ≤ ⌈(k : ℝ) / d⌉₊ * d ∧ 3 ≤ ⌈(k : ℝ) / d⌉₊ := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨(ceil_two hd (by omega)).1, ?_⟩
  have : 2 < ⌈(k : ℝ) / d⌉₊ := by
    rw [Nat.lt_ceil, lt_div_iff₀ d0]
    exact_mod_cast hk
  omega

/-- The second statement: the gain from extra edges above the endpoint. This needs only
`d < k`. -/
theorem gain {k d : ℕ} (hd : 1 ≤ d) (hk : d < k) {p : ℝ}
    (hp : 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) < p) (p1 : p ≤ 1) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : Graph (k * N) k, p ≤ G.minDegree d →
      p + (1 - ⌈(k : ℝ) / d⌉₊ * (1 - p)) * (G.density - p) /
        (1 - ⌈(k : ℝ) / d⌉₊ * (G.density - p)) - ε ≤ G.ratio := by
  obtain ⟨hr, r2⟩ := ceil_two hd hk
  set r := ⌈(k : ℝ) / d⌉₊
  have r0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have k0 : 0 < k := by omega
  have : NeZero k := ⟨k0.ne'⟩
  have hp' : r * (1 - p) < 1 := by
    have : 1 - p < 1 / r := by linarith
    rw [lt_div_iff₀ r0] at this
    linarith
  obtain ⟨N₀, h⟩ := lower_strict hd (by omega) hr r2 hp' p1 ε0
  refine ⟨max N₀ 1, fun N hN G hG => ?_⟩
  have N1 : 1 ≤ N := (le_max_right _ _).trans hN
  have kn : k ≤ k * N := Nat.le_mul_of_pos_right k N1
  have c0 : (0 : ℝ) < (k * N).choose k := by exact_mod_cast Nat.choose_pos kn
  obtain ⟨t, t0, t1, t2⟩ := h G.edges N G.density ((le_max_left _ _).trans hN) (by simp) G.uniform
    ((le_minDegree (by omega) kn G).mp hG) (le_density (by omega) kn G hG) (density_le kn G)
    (by rw [Fintype.card_fin]; unfold Graph.density; rw [div_mul_cancel₀ _ c0.ne'])
  exact t1.trans (ratio_lower k0 N1 G t0 t2)

/-- The lower bound above the endpoint, for every `d < k`. -/
theorem lower_above {k d : ℕ} (hd : 1 ≤ d) (hk : d < k) {p : ℝ}
    (hp : 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) < p) (p1 : p ≤ 1) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : Graph (k * N) k, p ≤ G.minDegree d → p - ε ≤ G.ratio := by
  obtain ⟨-, r2⟩ := ceil_two hd hk
  obtain ⟨N₀, h⟩ := gain hd hk hp p1 ε0
  refine ⟨max N₀ 1, fun N hN G hG => le_trans ?_ (h N ((le_max_left _ _).trans hN) G hG)⟩
  have kn : k ≤ k * N := Nat.le_mul_of_pos_right k ((le_max_right _ _).trans hN)
  set r := ⌈(k : ℝ) / d⌉₊
  have r0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h1 : 0 < 1 - r * (1 - p) := by
    have : 1 - p < 1 / r := by linarith
    rw [lt_div_iff₀ r0] at this
    linarith
  have h2 := le_density hk.le kn G hG
  have h3 := density_le kn G
  have h4 : 0 < 1 - r * (G.density - p) := by
    have : r * (G.density - p) ≤ r * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) r0.le
    linarith
  have : 0 ≤ (1 - r * (1 - p)) * (G.density - p) / (1 - r * (G.density - p)) :=
    div_nonneg (mul_nonneg h1.le (by linarith)) h4.le
  linarith

/-- The lower bound on the whole range, with the endpoint. -/
theorem lower_all {k d : ℕ} (hd : 1 ≤ d) (hk : 2 * d < k) {p : ℝ}
    (hp : 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) ≤ p) (p1 : p ≤ 1) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : Graph (k * N) k, p ≤ G.minDegree d → p - ε ≤ G.ratio := by
  obtain ⟨hr, r3⟩ := ceil_facts hd hk
  have k0 : 0 < k := by omega
  have : NeZero k := ⟨k0.ne'⟩
  rcases hp.lt_or_eq with hp' | hp'
  · exact lower_above hd (by omega) hp' p1 ε0
  · obtain ⟨N₀, h⟩ := lower_near hd (by omega) hr r3 (p := p) le_rfl
      (by have := gap_pos (by exact_mod_cast (show 0 < ⌈(k : ℝ) / d⌉₊ by omega) :
            (0 : ℝ) < (⌈(k : ℝ) / d⌉₊ : ℝ)); linarith) (by linarith) p1 ε0
    refine ⟨max N₀ 1, fun N hN G hG => ?_⟩
    have N1 : 1 ≤ N := (le_max_right _ _).trans hN
    have kn : k ≤ k * N := Nat.le_mul_of_pos_right k N1
    obtain ⟨t, t0, t1, t2⟩ := h G.edges N ((le_max_left _ _).trans hN) (by simp) G.uniform
      ((le_minDegree (by omega) kn G).mp hG)
    rw [mul_zero, sub_zero] at t1
    rw [← hp']
    exact t1.trans (ratio_lower k0 N1 G t0 t2)

/-- Sharpness: some hypergraph with the prescribed least degree has few perfect matchings. -/
theorem upper_all {k d : ℕ} (hk : d < k) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    {ε : ℝ} (ε0 : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ G : Graph (k * N) k, p ≤ G.minDegree d ∧ G.ratio ≤ p + ε := by
  have k0 : 0 < k := by omega
  rcases le_or_gt 1 (p + ε / 2) with h | h
  · refine ⟨1, fun N hN => ⟨Graph.complete _ _, p1.trans (minDegree_complete (by omega)
      (Nat.le_mul_of_pos_right k hN)), ?_⟩⟩
    have C : (0 : ℝ) < (Graph.complete (k * N) k).count := by exact_mod_cast complete_pos
    rw [ratio_eq k0, div_self C.ne', Real.one_rpow]
    linarith
  · set w := p + ε / 2 with hw
    obtain ⟨N₁, h₁⟩ := sparse hk (w := w) (p := p) h.le p0 (by linarith)
    have t : Tendsto (fun N : ℕ => (3 : ℝ) ^ (1 / (N : ℝ)) * w) atTop (𝓝 (3 ^ (0 : ℝ) * w)) :=
      ((Real.continuous_const_rpow (by norm_num : (3 : ℝ) ≠ 0)).tendsto 0 |>.comp
        tendsto_one_div_atTop_nhds_zero_nat).mul_const w
    rw [Real.rpow_zero, one_mul] at t
    obtain ⟨N₂, h₂⟩ := eventually_atTop.mp (t.eventually (ge_mem_nhds (show w < p + ε by linarith)))
    refine ⟨max N₁ (max N₂ 1), fun N hN => ?_⟩
    have n1 : N₁ ≤ N := (le_max_left _ _).trans hN
    have n2 : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have n3 : 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    obtain ⟨E, uni, deg, cnt⟩ := h₁ (V := Fin (k * N)) N n1 (by simp)
    refine ⟨⟨E, uni⟩, (le_minDegree (by omega) (Nat.le_mul_of_pos_right k n3) _).mpr deg, ?_⟩
    refine (ratio_upper k0 n3 _ (w := w) (c := 3) (by linarith) (by norm_num) ?_).trans (h₂ N n2)
    rw [count_eq, count_eq]
    exact cnt

/-- The least value is attained. -/
theorem least_attained {n k d : ℕ} (hd : d ≤ k) (hn : k ≤ n) {p : ℝ} (p1 : p ≤ 1) :
    ∃ G : Graph n k, p ≤ G.minDegree d ∧ G.ratio = least n k d p ∧
      ∀ G' : Graph n k, p ≤ G'.minDegree d → least n k d p ≤ G'.ratio := by
  have fin : Finite (Graph n k) := Finite.of_injective Graph.edges fun G G' h => by
    cases G; cases G'; congr
  have ne : Nonempty {G : Graph n k // p ≤ G.minDegree d} :=
    ⟨⟨Graph.complete n k, p1.trans (minDegree_complete hd hn)⟩⟩
  obtain ⟨G, hG⟩ := exists_eq_ciInf_of_finite (f := fun G : {G : Graph n k // p ≤ G.minDegree d} =>
    G.1.ratio)
  exact ⟨G.1, G.2, hG, fun G' h => ciInf_le (Set.finite_range _).bddBelow
    (⟨G', h⟩ : {G : Graph n k // p ≤ G.minDegree d})⟩

/-- The least value tends to `p` as soon as the lower bound holds. -/
theorem tends_of {k d : ℕ} (hk : d < k) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (low : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : Graph (k * N) k, p ≤ G.minDegree d →
      p - ε ≤ G.ratio) : Tendsto (fun N : ℕ => least (k * N) k d p) atTop (𝓝 p) := by
  rw [Metric.tendsto_atTop]
  intro ε ε0
  obtain ⟨N₁, h₁⟩ := low (ε / 2) (half_pos ε0)
  obtain ⟨N₂, h₂⟩ := upper_all hk p0 p1 (half_pos ε0)
  refine ⟨max N₁ (max N₂ 1), fun N hN => ?_⟩
  have n1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have n2 : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have n3 : 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨G, hG, e, le⟩ := least_attained (p := p) (by omega : d ≤ k)
    (Nat.le_mul_of_pos_right k n3) p1
  obtain ⟨G', hG', u⟩ := h₂ N n2
  have a := h₁ N n1 G hG
  have b := (le G' hG').trans u
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem cutoff {k d : ℕ} (hd : 1 ≤ d) (hk : d < k) :
    0 ≤ 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) ∧ 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) ≤ 1 := by
  obtain ⟨-, r2⟩ := ceil_two hd hk
  have h : (1 : ℝ) ≤ ⌈(k : ℝ) / d⌉₊ := by exact_mod_cast (by omega : 1 ≤ ⌈(k : ℝ) / d⌉₊)
  have h1 := (div_le_one (by linarith : (0 : ℝ) < ⌈(k : ℝ) / d⌉₊)).mpr h
  have h2 : 0 ≤ 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) := by positivity
  constructor <;> linarith

/-- **Theorem 1.** Let `1 ≤ d < k / 2`, `r = ⌈k / d⌉` and `1 - 1 / r ≤ p ≤ 1`. Along `n = k N` the
least value of `R(G)` over `k`-uniform hypergraphs with `p_d(G) ≥ p` tends to `p`. If
`p > 1 - 1 / r`, then every such hypergraph of density `ρ` satisfies the bound with the gain, with
an error that depends only on `k`, `d`, `p` and `N`. -/
theorem main {k d : ℕ} (hd : 1 ≤ d) (hk : 2 * d < k) {p : ℝ}
    (hp : 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) ≤ p) (p1 : p ≤ 1) :
    Tendsto (fun N : ℕ => least (k * N) k d p) atTop (𝓝 p) ∧
      (1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) < p → ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : Graph (k * N) k,
        p ≤ G.minDegree d →
          p + (1 - ⌈(k : ℝ) / d⌉₊ * (1 - p)) * (G.density - p) /
            (1 - ⌈(k : ℝ) / d⌉₊ * (G.density - p)) - ε ≤ G.ratio) :=
  ⟨tends_of (by omega) ((cutoff hd (by omega)).1.trans hp) p1 fun _ ε0 => lower_all hd hk hp p1 ε0,
    fun h _ ε0 => gain hd (by omega) h p1 ε0⟩

/-- Above the endpoint both statements hold for every `d < k`. For `d ≥ k / 2` the condition is
`p > 1 / 2`. The case `k = 2`, `d = 1` concerns graphs of least degree above half the order. -/
theorem above {k d : ℕ} (hd : 1 ≤ d) (hk : d < k) {p : ℝ}
    (hp : 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) < p) (p1 : p ≤ 1) :
    Tendsto (fun N : ℕ => least (k * N) k d p) atTop (𝓝 p) ∧
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ G : Graph (k * N) k, p ≤ G.minDegree d →
        p + (1 - ⌈(k : ℝ) / d⌉₊ * (1 - p)) * (G.density - p) /
          (1 - ⌈(k : ℝ) / d⌉₊ * (G.density - p)) - ε ≤ G.ratio :=
  ⟨tends_of hk ((cutoff hd hk).1.trans hp.le) p1 fun _ ε0 => lower_above hd hk hp p1 ε0,
    fun _ ε0 => gain hd hk hp p1 ε0⟩

end DenseMatchings

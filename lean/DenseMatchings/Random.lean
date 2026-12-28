import DenseMatchings.Reform

/-! Random graphs: many edges at every `d`-set and few perfect matchings. -/
noncomputable section
open Finset
open scoped Classical
namespace DenseMatchings

section binomial
variable {α : Type} [DecidableEq α]

/-- expectation when every element of `K` is kept independently with probability `w` -/
def binom (K : Finset α) (w : ℝ) (g : Finset α → ℝ) : ℝ :=
  ∑ E ∈ K.powerset, w ^ E.card * (1 - w) ^ (K.card - E.card) * g E

omit [DecidableEq α] in
theorem binom_mono (K : Finset α) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) {g h : Finset α → ℝ}
    (H : ∀ E ⊆ K, g E ≤ h E) : binom K w g ≤ binom K w h :=
  sum_le_sum fun E hE => mul_le_mul_of_nonneg_left (H E (mem_powerset.mp hE))
    (mul_nonneg (pow_nonneg w0 _) (pow_nonneg (by linarith) _))

omit [DecidableEq α] in
theorem binom_add (K : Finset α) (w : ℝ) (g h : Finset α → ℝ) :
    binom K w (fun E => g E + h E) = binom K w g + binom K w h := by
  unfold binom; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq α] in
theorem binom_mul (K : Finset α) (w c : ℝ) (g : Finset α → ℝ) :
    binom K w (fun E => c * g E) = c * binom K w g := by
  unfold binom; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq α] in
theorem binom_sum {ι : Type} (K : Finset α) (w : ℝ) (s : Finset ι) (g : ι → Finset α → ℝ) :
    binom K w (fun E => ∑ i ∈ s, g i E) = ∑ i ∈ s, binom K w (g i) := by
  unfold binom
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [mul_sum]

theorem binom_sub (K : Finset α) (w : ℝ) {M : Finset α} (hM : M ⊆ K) :
    binom K w (fun E => if M ⊆ E then 1 else 0) = w ^ M.card := by
  unfold binom
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have : ∑ E ∈ K.powerset.filter (M ⊆ ·), w ^ E.card * (1 - w) ^ (K.card - E.card) =
      ∑ F ∈ (K \ M).powerset,
        w ^ M.card * (w ^ F.card * (1 - w) ^ ((K \ M).card - F.card)) := by
    symm
    refine sum_nbij' (fun F => M ∪ F) (fun E => E \ M) ?_ ?_ ?_ ?_ ?_
    · intro F hF
      have hF := mem_powerset.mp hF
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hM (hF.trans sdiff_subset)),
        subset_union_left⟩
    · intro E hE
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hE).1) le_rfl)
    · intro F hF
      have dj : Disjoint M F := disjoint_of_subset_right (mem_powerset.mp hF) disjoint_sdiff
      exact union_sdiff_cancel_left dj
    · intro E hE
      exact union_sdiff_of_subset (mem_filter.mp hE).2
    · intro F hF
      have hF := mem_powerset.mp hF
      have dj : Disjoint M F := disjoint_of_subset_right hF disjoint_sdiff
      rw [card_union_of_disjoint dj, card_sdiff_of_subset hM, pow_add, Nat.sub_add_eq]
      ring
  rw [this, ← mul_sum, sum_pow_mul_eq_add_pow]
  simp

theorem binom_const (K : Finset α) (w c : ℝ) : binom K w (fun _ => c) = c := by
  have h := binom_sub K w (empty_subset K)
  simp only [empty_subset, ite_true, card_empty, pow_zero] at h
  have := binom_mul K w c fun _ => 1
  simp only [mul_one] at this
  rw [this, h, mul_one]

/-- generating function of the number of kept elements of `D` -/
theorem binom_gen (K : Finset α) (w x : ℝ) {D : Finset α} (hD : D ⊆ K) :
    binom K w (fun E => x ^ (D ∩ E).card) = (w * x + (1 - w)) ^ D.card := by
  have h := prod_add (fun a => w * if a ∈ D then x else 1) (fun _ => 1 - w) K
  have e1 : ∏ a ∈ K, ((w * if a ∈ D then x else 1) + (1 - w)) = (w * x + (1 - w)) ^ D.card := by
    rw [← prod_sdiff hD, prod_eq_one fun a ha => by rw [ite_eq_right (mem_sdiff.mp ha).2]; ring,
      one_mul, prod_congr rfl fun a ha => by rw [ite_eq_left ha], prod_const]
  rw [← e1, h]
  refine sum_congr rfl fun E hE => ?_
  rw [prod_mul_distrib, prod_const, prod_const, prod_ite_mem, prod_const, inter_comm,
    card_sdiff_of_subset (mem_powerset.mp hE)]
  ring

/-- exponential bound for the probability that few elements of `D` are kept -/
theorem binom_low (K : Finset α) {w p : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (p0 : 0 ≤ p) (pw : p < w)
    {D : Finset α} (hD : D ⊆ K) :
    binom K w (fun E => if p * D.card ≤ (D ∩ E).card then 0 else 1) ≤
      Real.exp (-((w - p) ^ 2 / 4 * D.card)) := by
  set u := w - p with hu
  have u0 : 0 < u := by linarith
  set l := u / 2 with hl
  set m : ℝ := (D.card : ℝ) with hm
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have pt (E : Finset α) (_ : E ⊆ K) : (if p * m ≤ (D ∩ E).card then (0 : ℝ) else 1) ≤
      Real.exp (l * (p * m)) * Real.exp (-l) ^ (D ∩ E).card := by
    split_ifs with h
    · positivity
    · push Not at h
      rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.one_le_exp_iff]
      have := mul_le_mul_of_nonneg_left h.le (show 0 ≤ l by positivity)
      linarith
  refine (binom_mono K w0 w1 pt).trans ?_
  rw [binom_mul, binom_gen K w _ hD]
  have e1 : Real.exp (-l) ≤ 1 - l + l ^ 2 := by
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -l) (by
      rw [abs_neg, abs_of_nonneg (by positivity)]; linarith))).2
    linarith [neg_sq l]
  have e2 : w * Real.exp (-l) + (1 - w) ≤ Real.exp (-(w * (l - l ^ 2))) := by
    have h1 := mul_le_mul_of_nonneg_left e1 w0
    have h2 := Real.add_one_le_exp (-(w * (l - l ^ 2)))
    linarith
  have e3 : 0 ≤ w * Real.exp (-l) + (1 - w) := by
    have := mul_nonneg w0 (Real.exp_pos (-l)).le
    linarith
  calc Real.exp (l * (p * m)) * (w * Real.exp (-l) + (1 - w)) ^ D.card
      ≤ Real.exp (l * (p * m)) * Real.exp (-(w * (l - l ^ 2))) ^ D.card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e3 e2 _) (Real.exp_pos _).le
    _ = Real.exp (-((l * u - w * l ^ 2) * m)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        rw [hu]; ring
    _ ≤ _ := by
        rw [Real.exp_le_exp, neg_le_neg_iff]
        refine mul_le_mul_of_nonneg_right ?_ m0
        have h1 : w * l ^ 2 ≤ 1 * l ^ 2 := mul_le_mul_of_nonneg_right w1 (sq_nonneg l)
        have h2 : l * u - 1 * l ^ 2 = u ^ 2 / 4 := by rw [hl]; ring
        linarith

/-- A random subset has few members of a family and many elements of each given set. -/
theorem random_exists {ι : Type} (K : Finset α) {w p : ℝ} (w0 : 0 < w) (w1 : w ≤ 1) (p0 : 0 ≤ p)
    (pw : p < w) {𝓜 : Finset (Finset α)} {N : ℕ} (hM : ∀ M ∈ 𝓜, M ⊆ K ∧ M.card = N)
    (ne : 𝓜.Nonempty) (T : Finset ι) (D : ι → Finset α) {m : ℕ}
    (hD : ∀ i ∈ T, D i ⊆ K ∧ (D i).card = m)
    (small : 3 * (T.card * Real.exp (-((w - p) ^ 2 / 4 * m))) ≤ 1) :
    ∃ E ⊆ K, ((𝓜.filter fun M => M ⊆ E).card : ℝ) ≤ 3 * w ^ N * 𝓜.card ∧
      ∀ i ∈ T, p * m ≤ (D i ∩ E).card := by
  by_contra q
  push Not at q
  have c0 : 0 < 3 * w ^ N * (𝓜.card : ℝ) := by
    have : (0 : ℝ) < 𝓜.card := by exact_mod_cast card_pos.mpr ne
    positivity
  have h0 (E : Finset α) (i : ι) :
      (0 : ℝ) ≤ if p * (D i).card ≤ (D i ∩ E).card then 0 else 1 := by split_ifs <;> norm_num
  have big (E : Finset α) (hE : E ⊆ K) : (1 : ℝ) ≤
      1 / (3 * w ^ N * 𝓜.card) * ((𝓜.filter fun M => M ⊆ E).card : ℝ) +
        ∑ i ∈ T, if p * (D i).card ≤ (D i ∩ E).card then 0 else 1 := by
    by_cases h : ((𝓜.filter fun M => M ⊆ E).card : ℝ) ≤ 3 * w ^ N * 𝓜.card
    · obtain ⟨i, hi, h1⟩ := q E hE h
      have h2 : (if p * (D i).card ≤ (D i ∩ E).card then (0 : ℝ) else 1) = 1 :=
        ite_eq_right (by rw [(hD i hi).2]; exact not_le.mpr h1)
      have h3 := single_le_sum (fun j _ => h0 E j) hi
      rw [h2] at h3
      have h4 : 0 ≤ 1 / (3 * w ^ N * (𝓜.card : ℝ)) *
        ((𝓜.filter fun M => M ⊆ E).card : ℝ) := by positivity
      exact h3.trans (le_add_of_nonneg_left h4)
    · push Not at h
      have h1 : (1 : ℝ) ≤ 1 / (3 * w ^ N * 𝓜.card) * ((𝓜.filter fun M => M ⊆ E).card : ℝ) := by
        rw [one_div_mul_eq_div, le_div_iff₀ c0, one_mul]; exact h.le
      exact h1.trans (le_add_of_nonneg_right (sum_nonneg fun j _ => h0 E j))
  have total := binom_mono K w0.le w1 big
  rw [binom_const, binom_add, binom_mul, binom_sum] at total
  have e1 : binom K w (fun E => ((𝓜.filter fun M => M ⊆ E).card : ℝ)) = w ^ N * 𝓜.card := by
    have : (fun E : Finset α => ((𝓜.filter fun M => M ⊆ E).card : ℝ)) =
        fun E => ∑ M ∈ 𝓜, if M ⊆ E then 1 else 0 := by funext E; rw [sum_boole]
    rw [this, binom_sum, sum_congr rfl fun M h => by rw [binom_sub K w (hM M h).1, (hM M h).2],
      sum_const, nsmul_eq_mul, mul_comm]
  have e2 : ∑ i ∈ T, binom K w (fun E => if p * (D i).card ≤ (D i ∩ E).card then 0 else 1) ≤
      T.card * Real.exp (-((w - p) ^ 2 / 4 * m)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    have := binom_low K w0.le w1 p0 pw (hD i hi).1
    rw [(hD i hi).2] at this ⊢
    exact this
  rw [e1] at total
  have e3 : 1 / (3 * w ^ N * (𝓜.card : ℝ)) * (w ^ N * 𝓜.card) = 1 / 3 := by
    have : (𝓜.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ne).ne'
    field_simp
  rw [e3] at total
  linarith

end binomial

/-- number of `k`-sets that contain a given set -/
theorem card_above {V : Type} [Fintype V] [DecidableEq V] {k d : ℕ} (S : Finset V)
    (hS : S.card = d) (hd : d ≤ k) :
    ((univ.powersetCard k).filter fun A => S ⊆ A).card = (Fintype.card V - d).choose (k - d) := by
  have : (Sᶜ.powersetCard (k - d)).card = (Fintype.card V - d).choose (k - d) := by
    rw [card_powersetCard, card_compl, hS]
  rw [← this]
  refine card_nbij' (fun A => A \ S) (fun B => S ∪ B) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨h1, h2⟩ := mem_filter.mp hA
    refine mem_powersetCard.mpr ⟨fun v hv => mem_compl.mpr (mem_sdiff.mp hv).2, ?_⟩
    rw [card_sdiff_of_subset h2, (mem_powersetCard.mp h1).2, hS]
  · intro B hB
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hB
    have dj : Disjoint S B := disjoint_of_subset_right h1 disjoint_compl_right
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_left⟩
    rw [card_union_of_disjoint dj, hS, h2]; omega
  · intro A hA
    exact union_sdiff_of_subset (mem_filter.mp hA).2
  · intro B hB
    have dj : Disjoint S B :=
      disjoint_of_subset_right (mem_powersetCard.mp hB).1 disjoint_compl_right
    exact union_sdiff_cancel_left dj

/-- the union bound over all sets of `d` vertices -/
theorem union_small {d k : ℕ} (hk : d < k) {c : ℝ} (c0 : 0 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, k ≤ n ∧
      3 * (n.choose d * Real.exp (-(c * (n - d).choose (k - d)))) ≤ 1 := by
  set j := k - d with hj
  have f0 : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  set b := c / (2 * j.factorial) with hb
  have b0 : 0 < b := by positivity
  have t : Filter.Tendsto (fun n : ℕ => (b * (n : ℝ)) ^ d * Real.exp (-(b * n))) Filter.atTop
      (nhds 0) := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (Filter.Tendsto.const_mul_atTop b0 tendsto_natCast_atTop_atTop)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (t.eventually (ge_mem_nhds
    (show (0 : ℝ) < b ^ d / 3 by positivity)))
  refine ⟨max M (max (2 * k) 2), fun n hn => ?_⟩
  have n1 : M ≤ n := (le_max_left _ _).trans hn
  have n2 : 2 * k ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have n3 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  refine ⟨by omega, ?_⟩
  have n3' : (2 : ℝ) ≤ n := by exact_mod_cast n3
  have h1 : (n.choose d : ℝ) ≤ n ^ d := by exact_mod_cast Nat.choose_le_pow n d
  have h2 := Nat.pow_le_choose (α := ℝ) j (n - d)
  have h3 : (n : ℝ) / 2 ≤ (n - d + 1 - j : ℕ) := by
    have : n ≤ 2 * (n - d + 1 - j) := by omega
    have : (n : ℝ) ≤ 2 * (n - d + 1 - j : ℕ) := by exact_mod_cast this
    linarith
  have h4 : (n : ℝ) / 2 / j.factorial ≤ (n - d).choose j :=
    (div_le_div_of_nonneg_right ((le_self_pow₀ (by linarith) (by omega)).trans
      (pow_le_pow_left₀ (by positivity) h3 j)) f0.le).trans h2
  have h5 : b * n ≤ c * (n - d).choose j := by
    have := mul_le_mul_of_nonneg_left h4 c0.le
    have e : b * n = c * ((n : ℝ) / 2 / j.factorial) := by rw [hb]; field_simp
    rwa [e]
  have h6 := hM n n1
  rw [mul_pow, mul_assoc] at h6
  have h7 : (n : ℝ) ^ d * Real.exp (-(b * n)) ≤ 1 / 3 := by
    refine le_of_mul_le_mul_left (h6.trans (le_of_eq ?_)) (show 0 < b ^ d by positivity)
    ring
  have h8 : (n.choose d : ℝ) * Real.exp (-(c * (n - d).choose j)) ≤
      n ^ d * Real.exp (-(b * n)) :=
    mul_le_mul h1 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
  linarith

/-- A graph with large degrees and few perfect matchings. -/
theorem sparse {d k : ℕ} (hk : d < k) {w p : ℝ} (w1 : w ≤ 1) (p0 : 0 ≤ p) (pw : p < w) : ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (N : ℕ), N₀ ≤ N →
      Fintype.card V = k * N → ∃ E : Finset (Finset V), (∀ A ∈ E, A.card = k) ∧
        (∀ S : Finset V, S.card = d → p * ((Fintype.card V - d).choose (k - d) : ℕ) ≤
          (E.filter fun A => S ⊆ A).card) ∧
        ((E.powerset.filter Perfect).card : ℝ) ≤
          3 * w ^ N * ((univ.powersetCard k : Finset (Finset V)).powerset.filter Perfect).card := by
  have k0 : 0 < k := by omega
  obtain ⟨n₀, h₀⟩ := union_small hk (c := (w - p) ^ 2 / 4) (by
    have : 0 < w - p := by linarith
    positivity)
  refine ⟨n₀, fun {V} _ _ N hN hV => ?_⟩
  obtain ⟨n1, n2⟩ := h₀ (Fintype.card V) (by rw [hV]; nlinarith)
  set K : Finset (Finset V) := univ.powersetCard k with hK
  have mK (A : Finset V) : A ∈ K ↔ A.card = k := by simp [hK, mem_powersetCard]
  have hM (M) (h : M ∈ K.powerset.filter Perfect) : M ⊆ K ∧ M.card = N := by
    obtain ⟨h1, h2⟩ := mem_filter.mp h
    have h1 := mem_powerset.mp h1
    exact ⟨h1, perfect_card k0 hV h2 fun A hA => (mK A).mp (h1 hA)⟩
  have ne : (K.powerset.filter Perfect).Nonempty := by
    have e : Fintype.card (Fin N × Fin k) = Fintype.card V := by simp [hV, mul_comm]
    let x : Fin N × Fin k ↪ V := (Fintype.equivOfCardEq e).toEmbedding
    refine ⟨parts x, mem_filter.mpr ⟨mem_powerset.mpr ((parts_edge K x).mpr fun i => ?_),
      parts_perfect hV x⟩⟩
    have inj : Function.Injective (row x i) := fun a b q => (Prod.mk.inj (x.injective q)).2
    exact ⟨inj, (mK _).mpr (by rw [card_image_of_injective _ inj]; simp)⟩
  obtain ⟨E, hE, h1, h2⟩ := random_exists K (by linarith) w1 p0 pw hM ne
    (univ.powersetCard d : Finset (Finset V)) (fun S => K.filter fun A => S ⊆ A)
    (m := (Fintype.card V - d).choose (k - d)) (fun S hS => ⟨filter_subset _ _,
      card_above S (mem_powersetCard.mp hS).2 (by omega)⟩)
    (by rw [card_powersetCard, card_univ]; exact n2)
  refine ⟨E, fun A hA => (mK A).mp (hE hA), fun S hS => ?_, ?_⟩
  · refine (h2 S (mem_powersetCard.mpr ⟨subset_univ _, hS⟩)).trans (le_of_eq ?_)
    congr 2
    ext A
    simp only [mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hE h.1, h.2⟩, h.1⟩⟩
  · refine le_trans (le_of_eq ?_) h1
    congr 2
    ext M
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨⟨h.1.trans hE, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

end DenseMatchings

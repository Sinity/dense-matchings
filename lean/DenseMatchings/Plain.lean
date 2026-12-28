import DenseMatchings.Main

/-! Theorem 1 restated with notions from Mathlib only, and the count for the complete
hypergraph. -/
noncomputable section
open Finset
open scoped Classical Nat
namespace DenseMatchings

/-- orderings of a perfect matching -/
theorem fibre_card {V : Type} [Fintype V] [DecidableEq V] {k N : ℕ} (k0 : 0 < k)
    (hV : Fintype.card V = k * N) {M : Finset (Finset V)} (h : Perfect M)
    (uni : ∀ A ∈ M, A.card = k) :
    (univ.filter fun x : Fin N × Fin k ↪ V => parts x = M).card = N ! * k ! ^ N := by
  obtain ⟨x₀, rfl⟩ := parts_surj k0 hV h uni
  let T := Equiv.Perm (Fin N) × (Fin N → Equiv.Perm (Fin k))
  have cT : Fintype.card T = N ! * k ! ^ N := by
    simp [T, Fintype.card_prod, Fintype.card_perm]
  let act (t : T) : Fin N × Fin k ↪ V := ⟨fun p => x₀ (t.1 p.1, t.2 p.1 p.2), fun p q e => by
    have e := Prod.mk.inj (x₀.injective e)
    have e1 : p.1 = q.1 := t.1.injective e.1
    refine Prod.ext e1 ?_
    have e2 := e.2
    rw [e1] at e2
    exact (t.2 q.1).injective e2⟩
  have im (t : T) (i : Fin N) : univ.image (row (act t) i) = univ.image (row x₀ (t.1 i)) := by
    ext v
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨t.2 i a, rfl⟩
    · rintro ⟨a, rfl⟩
      refine ⟨(t.2 i).symm a, ?_⟩
      change x₀ (t.1 i, t.2 i ((t.2 i).symm a)) = _
      rw [Equiv.apply_symm_apply]; rfl
  rw [← cT, ← card_univ]
  symm
  refine card_bij (fun t _ => act t) (fun t _ => ?_) (fun t _ t' _ e => ?_) fun x hx => ?_
  · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    ext A
    simp only [parts, mem_image, mem_univ, true_and, im]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨t.1 i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨t.1.symm i, by rw [Equiv.apply_symm_apply]⟩
  · have e (i a) : t.1 i = t'.1 i ∧ t.2 i a = t'.2 i a :=
      Prod.mk.inj (x₀.injective (congrArg (fun y : Fin N × Fin k ↪ V => y (i, a)) e))
    have a₀ : Fin k := ⟨0, k0⟩
    exact Prod.ext (Equiv.ext fun i => (e i a₀).1) (funext fun i => Equiv.ext fun a => (e i a).2)
  · have hx := (mem_filter.mp hx).2
    have near (i : Fin N) : ∃ j, univ.image (row x₀ j) = univ.image (row x i) := by
      have : univ.image (row x i) ∈ parts x₀ := by rw [← hx]; exact mem_image_of_mem _ (mem_univ i)
      obtain ⟨j, -, hj⟩ := mem_image.mp this
      exact ⟨j, hj⟩
    choose π hπ using near
    have πi : Function.Injective π := by
      intro i j e
      have h1 := (hπ i).symm.trans ((congrArg (fun l => univ.image (row x₀ l)) e).trans (hπ j))
      have : row x i ⟨0, k0⟩ ∈ univ.image (row x j) := by
        rw [← h1]; exact mem_image_of_mem _ (mem_univ _)
      obtain ⟨b, -, hb⟩ := mem_image.mp this
      exact (Prod.mk.inj (x.injective hb)).1.symm
    have pos (i a) : ∃ b, x₀ (π i, b) = x (i, a) := by
      have : row x i a ∈ univ.image (row x₀ (π i)) := by
        rw [hπ]; exact mem_image_of_mem _ (mem_univ a)
      obtain ⟨b, -, hb⟩ := mem_image.mp this
      exact ⟨b, hb⟩
    choose σ hσ using pos
    have σi (i) : Function.Injective (σ i) := fun a b e => by
      have := (hσ i a).symm.trans ((congrArg (fun c => x₀ (π i, c)) e).trans (hσ i b))
      exact (Prod.mk.inj (x.injective this)).2
    refine ⟨(Equiv.ofBijective π (Finite.injective_iff_bijective.mp πi),
      fun i => Equiv.ofBijective (σ i) (Finite.injective_iff_bijective.mp (σi i))), mem_univ _, ?_⟩
    ext ⟨i, a⟩
    exact hσ i a

/-- `Φ(K) = n! / ((k!) ^ N N!)`. -/
theorem complete_count {k N : ℕ} (k0 : 0 < k) :
    (Graph.complete (k * N) k).count * (N ! * k ! ^ N) = (k * N)! := by
  have hV : Fintype.card (Fin (k * N)) = k * N := by simp
  have e : (k * N)! = (univ : Finset (Fin N × Fin k ↪ Fin (k * N))).card := by
    rw [card_univ, Fintype.card_embedding_eq]
    simp [mul_comm N k, Nat.descFactorial_self]
  rw [e, count_eq, card_eq_sum_card_fiberwise (f := parts)
    (t := (Graph.complete (k * N) k).edges.powerset.filter Perfect)]
  · rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun M hM => ?_
    obtain ⟨h1, h2⟩ := mem_filter.mp hM
    exact (fibre_card k0 hV h2 fun A hA => (mem_complete A).mp (mem_powerset.mp h1 hA)).symm
  · intro x _
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr ((parts_edge _ x).mpr fun i => ?_),
      parts_perfect hV x⟩)
    have inj : Function.Injective (row x i) := fun a b q => (Prod.mk.inj (x.injective q)).2
    exact ⟨inj, (mem_complete _).mpr (by rw [card_image_of_injective _ inj]; simp)⟩

/-- Perfect matchings are the partitions of the vertex set whose parts are edges. -/
theorem count_partitions {n k : ℕ} (k0 : 0 < k) (G : Graph n k) :
    G.count = (univ.filter fun P : Finpartition (univ : Finset (Fin n)) => P.parts ⊆ G.edges).card := by
  rw [count_eq]
  symm
  refine card_bij (fun P _ => P.parts) (fun P hP => ?_) (fun P _ Q _ e => Finpartition.ext e)
    fun M hM => ?_
  · exact mem_filter.mpr ⟨mem_powerset.mpr (mem_filter.mp hP).2, fun v =>
      P.existsUnique_mem (mem_univ v)⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp hM
    have h1 := mem_powerset.mp h1
    refine ⟨Finpartition.ofExistsUnique M (fun A _ => subset_univ A) (fun v _ => h2 v) ?_,
      mem_filter.mpr ⟨mem_univ _, h1⟩, rfl⟩
    intro e
    have := G.uniform ∅ (h1 e)
    rw [card_empty] at this
    omega

theorem ratio_pow {k N : ℕ} (k0 : 0 < k) (N0 : 0 < N) (G : Graph (k * N) k) :
    G.ratio ^ N * ((k * N)! / (k ! ^ N * N ! : ℝ)) =
      (univ.filter fun P : Finpartition (univ : Finset (Fin (k * N))) => P.parts ⊆ G.edges).card := by
  have hC : (0 : ℝ) < (Graph.complete (k * N) k).count := by exact_mod_cast complete_pos
  have h := congrArg (Nat.cast (R := ℝ)) (complete_count (k := k) (N := N) k0)
  push_cast at h
  have e : ((k * N)! / (k ! ^ N * N ! : ℝ)) = (Graph.complete (k * N) k).count := by
    have : (k ! ^ N * N ! : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff this, ← h]; ring
  rw [e, ← count_partitions k0, ratio_eq k0, one_div,
    Real.rpow_inv_natCast_pow (by positivity) N0.ne', div_mul_cancel₀ _ hC.ne']

/-- **Theorem 1** without auxiliary definitions. Here `E` is the edge set of a `k`-uniform
hypergraph on `n = k N` vertices. A perfect matching is a partition of the vertex set whose parts
are edges, and the complete hypergraph has `n! / ((k!) ^ N N!)` of them. -/
theorem plain {k d : ℕ} (hd : 1 ≤ d) (hk : 2 * d < k) {p : ℝ}
    (hp : 1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) ≤ p) (p1 : p ≤ 1) :
    (∀ c : ℝ, 0 ≤ c → c < p → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ E : Finset (Finset (Fin (k * N))),
      (∀ A ∈ E, A.card = k) →
      (∀ S : Finset (Fin (k * N)), S.card = d →
        p * ((k * N - d).choose (k - d) : ℕ) ≤ (E.filter fun A => S ⊆ A).card) →
      c ^ N * ((k * N)! / (k ! ^ N * N ! : ℝ)) ≤
        (univ.filter fun P : Finpartition (univ : Finset (Fin (k * N))) => P.parts ⊆ E).card) ∧
    (∀ c : ℝ, p < c → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ E : Finset (Finset (Fin (k * N))),
      (∀ A ∈ E, A.card = k) ∧
      (∀ S : Finset (Fin (k * N)), S.card = d →
        p * ((k * N - d).choose (k - d) : ℕ) ≤ (E.filter fun A => S ⊆ A).card) ∧
      (univ.filter fun P : Finpartition (univ : Finset (Fin (k * N))) => P.parts ⊆ E).card ≤
        c ^ N * ((k * N)! / (k ! ^ N * N ! : ℝ))) ∧
    (1 - 1 / (⌈(k : ℝ) / d⌉₊ : ℝ) < p → ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ E : Finset (Finset (Fin (k * N))), (∀ A ∈ E, A.card = k) →
      (∀ S : Finset (Fin (k * N)), S.card = d →
        p * ((k * N - d).choose (k - d) : ℕ) ≤ (E.filter fun A => S ⊆ A).card) →
      ∀ ρ : ℝ, ρ = E.card / (k * N).choose k →
      ∀ c : ℝ, 0 ≤ c → c ≤ p + (1 - ⌈(k : ℝ) / d⌉₊ * (1 - p)) * (ρ - p) /
          (1 - ⌈(k : ℝ) / d⌉₊ * (ρ - p)) - ε →
        c ^ N * ((k * N)! / (k ! ^ N * N ! : ℝ)) ≤
          (univ.filter fun P : Finpartition (univ : Finset (Fin (k * N))) => P.parts ⊆ E).card) := by
  have k0 : 0 < k := by omega
  have p0 : 0 ≤ p := by
    obtain ⟨-, r3⟩ := ceil_facts hd hk
    have : (1 : ℝ) ≤ ⌈(k : ℝ) / d⌉₊ := by exact_mod_cast (by omega : 1 ≤ ⌈(k : ℝ) / d⌉₊)
    have := (div_le_one (by linarith : (0 : ℝ) < ⌈(k : ℝ) / d⌉₊)).mpr this
    linarith
  have deg {N : ℕ} (N1 : 1 ≤ N) (G : Graph (k * N) k) : p ≤ G.minDegree d ↔
      ∀ S : Finset (Fin (k * N)), S.card = d →
        p * ((k * N - d).choose (k - d) : ℕ) ≤ (G.edges.filter fun A => S ⊆ A).card := by
    rw [le_minDegree (by omega) (Nat.le_mul_of_pos_right k N1), Fintype.card_fin]
  have pos (N : ℕ) : 0 ≤ ((k * N)! / (k ! ^ N * N ! : ℝ)) := by positivity
  refine ⟨fun c c0 cp => ?_, fun c pc => ?_, fun hp' ε ε0 => ?_⟩
  · obtain ⟨N₀, h⟩ := lower_all hd hk hp p1 (sub_pos.mpr cp)
    refine ⟨max N₀ 1, fun N hN E uni hE => ?_⟩
    have N1 : 1 ≤ N := (le_max_right _ _).trans hN
    have h1 := h N ((le_max_left _ _).trans hN) ⟨E, uni⟩ ((deg N1 _).mpr hE)
    rw [← ratio_pow k0 N1 ⟨E, uni⟩]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c0 (by linarith) N) (pos N)
  · obtain ⟨N₀, h⟩ := upper_all (show d < k by omega) p0 p1 (sub_pos.mpr pc)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have N1 : 1 ≤ N := (le_max_right _ _).trans hN
    obtain ⟨G, hG, h1⟩ := h N ((le_max_left _ _).trans hN)
    refine ⟨G.edges, G.uniform, (deg N1 G).mp hG, ?_⟩
    rw [← ratio_pow k0 N1 G]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ratio_nonneg G) (by linarith) N) (pos N)
  · obtain ⟨N₀, h⟩ := gain hd (by omega) hp' p1 ε0
    refine ⟨max N₀ 1, fun N hN E uni hE ρ hρ c c0 hc => ?_⟩
    have N1 : 1 ≤ N := (le_max_right _ _).trans hN
    have h1 := h N ((le_max_left _ _).trans hN) ⟨E, uni⟩ ((deg N1 _).mpr hE)
    have e : (⟨E, uni⟩ : Graph (k * N) k).density = ρ := by rw [hρ]; rfl
    rw [e] at h1
    rw [← ratio_pow k0 N1 ⟨E, uni⟩]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c0 (hc.trans h1) N) (pos N)

end DenseMatchings

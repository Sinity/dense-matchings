import DenseMatchings.Half

/-! Lower bound for the number of legal arrangements when every large induced structure
carries a flat law. -/
noncomputable section
open Finset
open scoped Classical
namespace DenseMatchings

theorem exponents {c κ g τ a ε β : ℝ} {N q s T N' : ℕ} (c0 : 0 < c) (hg : Real.exp (-g) = c / 16)
    (g0 : 0 < g) (κ0 : 0 < κ) (a1 : 2 * g * a ≤ τ / 8) (e0 : 0 < ε) (e1 : ε ≤ τ / 32)
    (e2 : ε ≤ 1 / 4) (hβ : 1 ≤ β) (sq : (s + q : ℝ) ≤ 2 * a * N + 1) (TN : T ≤ N)
    (T1 : (1 - 2 * ε) * N' ≤ T) (N'0 : 0 < N')
    (big : 1 ≤ κ / 2 * Real.exp (-g) * Real.exp (τ / 2 * N)) :
    (Real.exp (-τ) / β) ^ N ≤ κ / 2 * (c / 16) ^ (s + q) * ((1 - ε) * T / (N' * β)) ^ T := by
  have N'1 : (0 : ℝ) < N' := by exact_mod_cast N'0
  have b0 : 0 < β := by linarith
  have h1 : Real.exp (-(8 * ε)) ≤ (1 - ε) * (T / N') := by
    have x1 := exp_le_one_sub (x := 2 * ε) (by linarith) (by linarith)
    have x2 : 1 - 2 * ε ≤ (T : ℝ) / N' := by rwa [le_div_iff₀ N'1]
    calc Real.exp (-(8 * ε)) = Real.exp (-(2 * (2 * ε))) * Real.exp (-(2 * (2 * ε))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 - 2 * ε) * (1 - 2 * ε) := mul_le_mul x1 x1 (Real.exp_pos _).le (by linarith)
      _ ≤ (1 - ε) * (T / N') := mul_le_mul (by linarith) x2 (by linarith) (by linarith)
  have h2 : (Real.exp (-(8 * ε)) / β) ^ N ≤ ((1 - ε) * T / (N' * β)) ^ T := by
    have y0 : 0 ≤ Real.exp (-(8 * ε)) / β := by positivity
    have y1 : Real.exp (-(8 * ε)) / β ≤ 1 := by
      rw [div_le_one b0]
      exact (Real.exp_le_one_iff.mpr (by linarith)).trans hβ
    refine (pow_le_pow_of_le_one y0 y1 TN).trans (pow_le_pow_left₀ y0 ?_ T)
    have : (1 - ε) * T / (N' * β) = (1 - ε) * (T / N') / β := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_right h1 b0.le
  have h3 : Real.exp (-g) * Real.exp (-(τ / 8 * N)) ≤ (c / 16) ^ (s + q) := by
    rw [← hg, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    have x1 : g * (s + q) ≤ g * (2 * a * N + 1) := mul_le_mul_of_nonneg_left sq g0.le
    have x2 : 2 * g * a * N ≤ τ / 8 * N := mul_le_mul_of_nonneg_right a1 (Nat.cast_nonneg _)
    linarith
  have h4 : Real.exp (-(τ / 4 * N)) * (1 / β) ^ N ≤ (Real.exp (-(8 * ε)) / β) ^ N := by
    rw [div_eq_mul_one_div (Real.exp (-(8 * ε))), mul_pow, ← Real.exp_natCast_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    have := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg (α := ℝ) N)
    linarith
  calc (Real.exp (-τ) / β) ^ N = Real.exp (-(τ * N)) * (1 / β) ^ N * 1 := by
        rw [div_eq_mul_one_div (Real.exp (-τ)), mul_pow, ← Real.exp_natCast_mul, mul_one]
        congr 2; ring
    _ ≤ Real.exp (-(τ * N)) * (1 / β) ^ N * (κ / 2 * Real.exp (-g) * Real.exp (τ / 2 * N)) :=
        mul_le_mul_of_nonneg_left big (by positivity)
    _ ≤ Real.exp (-(τ * N)) * (1 / β) ^ N *
          (κ / 2 * Real.exp (-g) * Real.exp (5 * τ / 8 * N)) := by
        have τ0 : 0 ≤ τ * N := mul_nonneg (by linarith) (Nat.cast_nonneg _)
        have : Real.exp (τ / 2 * N) ≤ Real.exp (5 * τ / 8 * N) :=
          Real.exp_le_exp.mpr (by linarith)
        gcongr
    _ = κ / 2 * (Real.exp (-g) * Real.exp (-(τ / 8 * N))) *
          (Real.exp (-(τ / 4 * N)) * (1 / β) ^ N) := by
        have : Real.exp (-(τ * N)) * Real.exp (5 * τ / 8 * N) =
            Real.exp (-(τ / 8 * N)) * Real.exp (-(τ / 4 * N)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc _ = κ / 2 * Real.exp (-g) * (1 / β) ^ N *
              (Real.exp (-(τ * N)) * Real.exp (5 * τ / 8 * N)) := by ring
          _ = _ := by rw [this]; ring
    _ ≤ κ / 2 * (c / 16) ^ (s + q) * ((1 - ε) * T / (N' * β)) ^ T := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) (h4.trans h2)
          (by positivity) (by positivity)

theorem chain {c κ X m G M F F' n cnt l : ℝ} {R q s : ℕ} (c0 : 0 < c) (κ0 : 0 < κ)
    (l0 : 0 ≤ l) (q0 : 1 ≤ q) (hR : c / 16 * q ≤ R)
    (h : (R : ℝ) ^ s * (G * (M * F)) ≤ (q : ℝ) ^ s * cnt)
    (hG : 1 / 2 * (c / 2 * X) ^ q ≤ G) (X0 : 0 ≤ X) (hM : m ≤ M) (F0 : 0 ≤ F)
    (hm : m * F = κ * l * F') (hn : n ≤ X ^ q * F') (F'0 : 0 ≤ F') :
    κ / 2 * (c / 16) ^ (s + q) * l * n ≤ cnt := by
  have q1 : (0 : ℝ) < q := by exact_mod_cast q0
  have h1 : (c / 16 * q) ^ s ≤ (R : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hR s
  have h2 : (c / 16) ^ q * X ^ q ≤ (c / 2 * X) ^ q := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) q)
      (by positivity)
  have mF : 0 ≤ m * F := by rw [hm]; positivity
  have g0 : 0 ≤ 1 / 2 * (c / 2 * X) ^ q := by positivity
  have h3 : (c / 16 * q) ^ s * (1 / 2 * (c / 2 * X) ^ q * (m * F)) ≤ (q : ℝ) ^ s * cnt := by
    refine le_trans ?_ h
    refine mul_le_mul h1 (mul_le_mul hG (mul_le_mul_of_nonneg_right hM F0) mF (g0.trans hG))
      (mul_nonneg g0 mF) (by positivity)
  have qs : (0 : ℝ) < (q : ℝ) ^ s := by positivity
  refine le_of_mul_le_mul_left (le_trans ?_ h3) qs
  rw [hm, mul_pow, pow_add]
  calc (q : ℝ) ^ s * (κ / 2 * ((c / 16) ^ s * (c / 16) ^ q) * l * n)
      ≤ (q : ℝ) ^ s * (κ / 2 * ((c / 16) ^ s * (c / 16) ^ q) * l * (X ^ q * F')) := by gcongr
    _ = (c / 16) ^ s * (q : ℝ) ^ s * (1 / 2 * ((c / 16) ^ q * X ^ q) * (κ * l * F')) := by ring
    _ ≤ (c / 16) ^ s * (q : ℝ) ^ s * (1 / 2 * (c / 2 * X) ^ q * (κ * l * F')) := by gcongr

/-- the structure induced outside `Z` -/
def restrict {V : Type} {k : ℕ} (Leg : (Fin k → V) → Prop) (Z : Finset V) :
    (Fin k → {v : V // v ∉ Z}) → Prop := fun y => Leg fun a => (y a).1

/-- flat laws of cost `β` on all structures induced outside small sets -/
def Supply {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (Leg : (Fin k → V) → Prop)
    (α η D β : ℝ) : Prop :=
  ∀ (Z : Finset V) (N' : ℝ), (Z.card : ℝ) ≤ α * Fintype.card V → 0 < N' →
    (Fintype.card (Out Z) : ℝ) = k * N' →
    ∃ w : (Fin k → Out Z) → ℝ, Flat (edge (restrict Leg Z)) w k N' η D ∧
      (Fintype.card (Out Z)).descFactorial k * energy (edge (restrict Leg Z)) w ≤ β

/-- legal arrangements of `N` rows -/
def arrangements {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (Leg : (Fin k → V) → Prop)
    (N : ℕ) : ℕ :=
  (univ.filter fun x : Fin N × Fin k ↪ V => ∀ i, Leg (row x i)).card

theorem arrangements_congr {V : Type} [Fintype V] [DecidableEq V] {k N : ℕ}
    (Leg : (Fin k → V) → Prop) {R : Type} [Fintype R] [DecidableEq R] (e : R ≃ Fin N) :
    (univ.filter fun x : R × Fin k ↪ V => ∀ i, Leg (row x i)).card = arrangements Leg N := by
  unfold arrangements
  refine card_equiv (Equiv.embeddingCongr (Equiv.prodCongr e (Equiv.refl _)) (Equiv.refl V))
    fun x => ?_
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h i
    have := h (e.symm i)
    exact this
  · intro h i
    have := h (e i)
    have e1 : row ((Equiv.embeddingCongr (Equiv.prodCongr e (Equiv.refl _)) (Equiv.refl V)) x)
        (e i) = row x i := by
      funext a
      simp [row, Equiv.embeddingCongr]
    rwa [e1] at this

/-- main rows outside a set, from the counting theorem -/
theorem main_rows {k : ℕ} [NeZero k] {η D β κ ε N₁ : ℝ}
    (count : ∀ {V α : Type} [DecidableEq V] [Fintype V] [Fintype α]
      (S : α → Finset V) (w : α → ℝ) (N η' β : ℝ) (T : ℕ), N₁ ≤ N → 0 ≤ η' → η' ≤ η →
      Flat S w k N η' D → (Fintype.card V : ℝ) = k * N → 1 ≤ T → T ≤ (1 - ε) * N → 0 < β →
      (Fintype.card V).descFactorial k * energy S w ≤ β →
      κ * ((1 - ε) * T / (N * β)) ^ T * (Fintype.card V).descFactorial (k * T) ≤
        Ex (fun _ : α => 1) T (fun e => if Seq S univ e then 1 else 0))
    {V : Type} [Fintype V] [DecidableEq V] {Leg : (Fin k → V) → Prop}
    (inj : ∀ y, Leg y → Function.Injective y) {α : ℝ} (sup : Supply Leg α η D β) (η0 : 0 ≤ η)
    (b0 : 0 < β) (Z : Finset V) {N' T : ℕ} (hZ : (Z.card : ℝ) ≤ α * Fintype.card V)
    (hc : Fintype.card (Out Z) = k * N') (N'0 : 0 < N') (hN : N₁ ≤ N') (T1 : 1 ≤ T)
    (T2 : (T : ℝ) ≤ (1 - ε) * N') :
    κ * ((1 - ε) * T / (N' * β)) ^ T * (k * N').descFactorial (k * T) ≤
      (univ.filter fun x : Fin T × Fin k ↪ Out Z => ∀ i, Leg fun a => (row x i a).1).card := by
  obtain ⟨w, flat, en⟩ := sup Z N' hZ (by exact_mod_cast N'0) (by exact_mod_cast hc)
  have := count (edge (restrict Leg Z)) w N' η β T hN η0 le_rfl flat (by exact_mod_cast hc) T1 T2
    b0 en
  rw [hc] at this
  refine this.trans ((seq_le_rows (restrict Leg Z) (fun y hy a b h => ?_) T).trans (le_of_eq ?_))
  · exact inj _ hy (congrArg Subtype.val h)
  · rfl

theorem lower {k : ℕ} [NeZero k] {δ D θ α : ℝ} (hδ : 1 / 2 < δ) (hδ1 : δ ≤ 1) (hD : 0 ≤ D)
    (θ0 : 0 < θ) (θ1 : θ < 1) (α0 : 0 < α) :
    ∃ η > 0, ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (Leg : (Fin k → V) → Prop)
      (N : ℕ) (β : ℝ), (∀ y, Leg y → Function.Injective y) → N₀ ≤ N → Fintype.card V = k * N →
      (∀ v, δ * slice V k ≤ (univ.filter fun y : Fin k → V => Leg y ∧ y 0 = v).card) →
      Supply Leg α η D β → 1 ≤ β →
      (θ / β) ^ N * (Fintype.card V).factorial ≤ arrangements Leg N := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  set c := dens k δ with hc
  have c0 : 0 < c := dens_pos hδ
  have c1 : c ≤ 1 / 2 := dens_le hδ hδ1
  set g := -Real.log (c / 16) with hg
  have g0 : 0 < g := by
    rw [hg, neg_pos]; exact Real.log_neg (by positivity) (by linarith)
  have eg : Real.exp (-g) = c / 16 := by rw [hg, neg_neg, Real.exp_log (by positivity)]
  set τ := -Real.log θ with hτ
  have τ0 : 0 < τ := by rw [hτ, neg_pos]; exact Real.log_neg θ0 θ1
  have eτ : Real.exp (-τ) = θ := by rw [hτ, neg_neg, Real.exp_log θ0]
  set a := min (α / k) (min (1 / (2 * k)) (min (c / (16 * k ^ 3)) (τ / (16 * g)))) with ha
  have a0 : 0 < a := by positivity
  have a1 : a * k ≤ α := by
    have : a ≤ α / k := min_le_left _ _
    rwa [le_div_iff₀ k0] at this
  have a2 : a * k ≤ 1 / 2 := by
    have : a ≤ 1 / (2 * k) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have a3 : a * (16 * k ^ 3) ≤ c := by
    have : a ≤ c / (16 * k ^ 3) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have a4 : 2 * g * a ≤ τ / 8 := by
    have : a ≤ τ / (16 * g) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set ε := min (c * a / 64) (min (1 / 4) (τ / 32)) with hε
  have e0 : 0 < ε := by positivity
  have e1 : ε ≤ c * a / 64 := min_le_left _ _
  have e2 : ε ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ τ / 32 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η, η0, κ, κ0, N₁, count⟩ := count_lower hk hD e0 (by linarith)
  obtain ⟨N₂, hN₂⟩ := sizes hk c0 (by linarith) a0 a2 a3 e0 e1 e2 (max N₁ 1)
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, ∀ N ≥ N₃,
      1 ≤ κ / 2 * Real.exp (-g) * Real.exp (τ / 2 * (N : ℕ)) := by
    have p : 0 < κ / 2 * Real.exp (-g) * (τ / 2) := by positivity
    obtain ⟨M, hM⟩ := exists_nat_ge (1 / (κ / 2 * Real.exp (-g) * (τ / 2)))
    refine ⟨M, fun N hN => ?_⟩
    have h1 : 1 / (κ / 2 * Real.exp (-g) * (τ / 2)) ≤ (N : ℝ) := hM.trans (by exact_mod_cast hN)
    rw [div_le_iff₀ p] at h1
    have h2 := Real.add_one_le_exp (τ / 2 * (N : ℝ))
    calc (1 : ℝ) ≤ κ / 2 * Real.exp (-g) * (τ / 2 * N) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨η, η0, max N₂ N₃, ?_⟩
  intro V _ _ Leg N β inj hN hV deg sup hβ
  have b0 : 0 < β := by linarith
  obtain ⟨q, T, s, R, h1, q1, q0, T0, T1, T2, hN', s1, R1, ls, small⟩ :=
    hN₂ N ((le_max_left _ _).trans hN)
  set N' := T + s with hN'e
  have N'1 : 1 ≤ N' := by
    have : (1 : ℝ) ≤ N' := (le_max_right _ _).trans hN'
    exact_mod_cast this
  have Npos : 0 < N := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; positivity)
  have split : k * N = q * k * k + k * N' := by rw [← h1]; ring
  -- good families
  have fam := families_half Leg hδ hδ1 deg q (R + s) (by rw [hV]; push_cast at ls ⊢; linarith)
    (by rw [hV]; exact small)
  -- main rows
  set m := κ * ((1 - ε) * T / (N' * β)) ^ T * (k * N').descFactorial (k * T) with hm
  have rowsb (b) (_ : b ∈ Families Leg q (R + s)) : ⌈m⌉₊ ≤
      (univ.filter fun x : Fin T × Fin k ↪ Out (rng b) =>
        ∀ i, Leg fun a => (row x i a).1).card := by
    refine Nat.ceil_le.mpr ?_
    have cr : (rng b).card = q * k * k := by rw [card_rng]; simp
    refine main_rows count inj sup η0.le b0 (rng b) ?_ ?_ N'1 ((le_max_left _ _).trans hN') T0 T1
    · rw [cr, hV]
      push_cast
      calc (q : ℝ) * k * k ≤ a * N * k * k := by gcongr
        _ = (a * k) * (k * N) := by ring
        _ ≤ α * (k * N) := by gcongr
    · rw [card_out, cr, hV, split, Nat.add_sub_cancel_left]
  have lc := legal_count (T := T) (s := s) Leg R ⌈m⌉₊ (Families Leg q (R + s))
    (fun b hb => (mem_filter.mp hb).2) rowsb
  have rows : Fintype.card (Rows q T s k) = N := by simp; omega
  rw [arrangements_congr Leg (Fintype.equivFinOfCardEq rows)] at lc
  have rest : Fintype.card V - q * k * k - T * k = s * k := by
    rw [hV, split, Nat.add_sub_cancel_left, hN'e]
    rw [mul_add, mul_comm k T, mul_comm k s, Nat.add_sub_cancel_left]
  rw [rest, Nat.descFactorial_self] at lc
  have lc := (Nat.cast_le (α := ℝ)).mpr lc
  push_cast at lc
  have fN' : (k * N').descFactorial (k * T) * (s * k).factorial = (k * N').factorial := by
    have := Nat.factorial_mul_descFactorial (n := k * N') (k := k * T)
      (Nat.mul_le_mul_left k (by omega))
    rw [← this, mul_comm]
    congr 2
    rw [hN'e, mul_add, Nat.add_sub_cancel_left, mul_comm]
  have fN : (Fintype.card V).factorial ≤ ((Fintype.card V) ^ (k * k)) ^ q * (k * N').factorial := by
    have h2 := Nat.factorial_mul_descFactorial (n := Fintype.card V) (k := q * k * k)
      (by rw [hV, split]; omega)
    have e : Fintype.card V - q * k * k = k * N' := by
      rw [hV, split, Nat.add_sub_cancel_left]
    rw [e] at h2
    rw [← h2, mul_comm, ← pow_mul]
    refine Nat.mul_le_mul_right _ ((Nat.descFactorial_le_pow _ _).trans (le_of_eq ?_))
    congr 1; ring
  have ch := chain (c := c) (κ := κ) (X := (Fintype.card V : ℝ) ^ (k * k)) (m := m)
    (F := ((s * k).factorial : ℝ)) (F' := ((k * N').factorial : ℝ))
    (n := ((Fintype.card V).factorial : ℝ)) (l := ((1 - ε) * T / (N' * β)) ^ T)
    c0 κ0 (by
      have : 0 ≤ 1 - ε := by linarith
      positivity) q0 R1 lc fam (by positivity) (Nat.le_ceil _) (by positivity)
    (by rw [hm, mul_assoc, ← Nat.cast_mul, fN']) (by exact_mod_cast fN) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) ch
  rw [← eτ]
  refine exponents c0 eg g0 κ0 a4 e0 e3 e2 hβ ?_ (by omega) T2 N'1
    (hN₃ N ((le_max_right _ _).trans hN))
  linarith

end DenseMatchings

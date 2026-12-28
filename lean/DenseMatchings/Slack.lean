import DenseMatchings.Stable

/-! Nearly uniform laws on legal points when loads are slightly above `1 / r`. -/
noncomputable section
open Finset
open scoped Classical
namespace DenseMatchings

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]

theorem unif_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    unif Ω (fun x => f x + g x) = unif Ω f + unif Ω g := map_add (unif Ω) f g

theorem unif_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    unif Ω (fun x => f x - g x) = unif Ω f - unif Ω g := map_sub (unif Ω) f g

theorem unif_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    unif Ω (fun x => c * f x) = c * unif Ω f := map_smul (unif Ω) c f

theorem unif_sum {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (F : ι → Ω → ℝ) :
    unif Ω (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, unif Ω (F i) := by
  have : (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, F i := by funext x; simp
  rw [this, map_sum]

theorem unif_ge {Ω : Type*} [Fintype Ω] {f : Ω → ℝ} (f0 : ∀ x, 0 ≤ f x) (x : Ω) :
    f x / Fintype.card Ω ≤ unif Ω f := by
  rw [unif_apply]
  exact div_le_div_of_nonneg_right (single_le_sum (fun y _ => f0 y) (mem_univ x))
    (Nat.cast_nonneg _)

/-- positive part of a sum of functions of single coordinates, on legal points -/
def plus (W : (∀ i, A i) → ℝ) (w : ∀ i, A i → ℝ) (x : ∀ i, A i) : ℝ :=
  (1 - W x) * max (tot univ w x) 0

/-- the penalized dual functional -/
def Psi (W : (∀ i, A i) → ℝ) (ε : ℝ) (w : ∀ i, A i → ℝ) : ℝ :=
  1 / 2 * unif (∀ i, A i) (fun x => (1 - W x) * max (tot univ w x) 0 ^ 2) -
    ∑ i, unif (A i) (w i) + ε / 2 * ∑ i, unif (A i) fun a => w i a ^ 2

theorem psi_continuous (W : (∀ i, A i) → ℝ) (ε : ℝ) : Continuous (Psi W ε) := by
  unfold Psi tot
  simp only [unif_apply]
  fun_prop

theorem psi_zero (W : (∀ i, A i) → ℝ) (ε : ℝ) : Psi W ε 0 = 0 := by
  have h1 : (fun x : ∀ i, A i => (1 - W x) * max (tot univ (0 : ∀ i, A i → ℝ) x) 0 ^ 2) = 0 := by
    funext x; simp [tot]
  have h2 (i : I) : unif (A i) ((0 : ∀ i, A i → ℝ) i) = 0 := map_zero (unif (A i))
  have h3 (i : I) : unif (A i) (fun a => (0 : ∀ i, A i → ℝ) i a ^ 2) = 0 := by
    have : (fun a => (0 : ∀ i, A i → ℝ) i a ^ 2) = 0 := by funext a; simp
    rw [this, map_zero]
  unfold Psi
  simp only [h1, h2, h3, map_zero, sum_const_zero]
  ring

theorem psi_large [∀ i, Nonempty (A i)] {W : (∀ i, A i) → ℝ} (hW : ∀ x, W x ≤ 1) {ε : ℝ}
    (ε0 : 0 < ε) (w : ∀ i, A i → ℝ) (i : I) (a : A i) :
    ε / 4 * w i a ^ 2 / Fintype.card (A i) ≤ Psi W ε w + Fintype.card I / ε := by
  let h (i : I) (a : A i) : ℝ := ε / 2 * w i a ^ 2 - w i a + 1 / ε
  have h1 (i a) : ε / 4 * w i a ^ 2 ≤ h i a := by
    have : h i a - ε / 4 * w i a ^ 2 = (ε * w i a - 2) ^ 2 / (4 * ε) := by
      simp only [h]; field_simp; ring
    have p : 0 ≤ (ε * w i a - 2) ^ 2 / (4 * ε) := by positivity
    linarith
  have h0 (i a) : 0 ≤ h i a := le_trans (by positivity) (h1 i a)
  have e (i : I) : unif (A i) (h i) =
      ε / 2 * unif (A i) (fun a => w i a ^ 2) - unif (A i) (w i) + 1 / ε := by
    simp only [h]
    rw [unif_add (fun a => ε / 2 * w i a ^ 2 - w i a), unif_const, unif_sub, unif_mul]
  have s : ∑ i, unif (A i) (h i) = ε / 2 * ∑ i, unif (A i) (fun a => w i a ^ 2) -
      ∑ i, unif (A i) (w i) + Fintype.card I / ε := by
    simp only [e]
    rw [sum_add_distrib, sum_sub_distrib, mul_sum, sum_const, card_univ, nsmul_eq_mul]
    ring
  have p : 0 ≤ unif (∀ i, A i) (fun x => (1 - W x) * max (tot univ w x) 0 ^ 2) :=
    unif_nonneg fun x => mul_nonneg (by linarith [hW x]) (by positivity)
  have b : h i a / Fintype.card (A i) ≤ ∑ i, unif (A i) (h i) :=
    (unif_ge (h0 i) a).trans (single_le_sum (f := fun i => unif (A i) (h i))
      (fun j _ => unif_nonneg (h0 j)) (mem_univ i))
  have c := div_le_div_of_nonneg_right (h1 i a) (Nat.cast_nonneg (α := ℝ) (Fintype.card (A i)))
  unfold Psi
  linarith

theorem exists_min [∀ i, Nonempty (A i)] {W : (∀ i, A i) → ℝ} (hW : ∀ x, W x ≤ 1) {ε : ℝ}
    (ε0 : 0 < ε) : ∃ w, ∀ w', Psi W ε w ≤ Psi W ε w' := by
  set m : ℝ := ∑ i, (Fintype.card (A i) : ℝ) with hm
  have m0 : 0 ≤ m := by rw [hm]; positivity
  set R : ℝ := 1 + 4 * m * Fintype.card I / ε ^ 2 with hR
  have R1 : 1 ≤ R := by rw [hR]; linarith [show 0 ≤ 4 * m * Fintype.card I / ε ^ 2 by positivity]
  refine (psi_continuous W ε).exists_forall_le' 0 ?_
  have ev := (tendsto_norm_cocompact_atTop (E := ∀ i, A i → ℝ)).eventually
    (Filter.eventually_ge_atTop R)
  filter_upwards [ev] with w hw
  rw [psi_zero]
  obtain ⟨i, a, hia⟩ : ∃ i a, R ≤ |w i a| := by
    by_contra q
    push Not at q
    have : ‖w‖ < R := by
      rw [pi_norm_lt_iff (by linarith)]
      intro i
      rw [pi_norm_lt_iff (by linarith)]
      exact q i
    linarith
  have h1 := psi_large hW ε0 w i a
  have c0 : (0 : ℝ) < Fintype.card (A i) := by exact_mod_cast Fintype.card_pos
  have cm : (Fintype.card (A i) : ℝ) ≤ m :=
    single_le_sum (f := fun i => (Fintype.card (A i) : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (mem_univ i)
  have sq : R ≤ w i a ^ 2 := by
    calc R ≤ R * R := le_mul_of_one_le_left (by linarith) R1
      _ ≤ |w i a| * |w i a| := mul_le_mul hia hia (by linarith) (abs_nonneg _)
      _ = w i a ^ 2 := by rw [abs_mul_abs_self]; ring
  have h2 : Fintype.card I / ε ≤ ε / 4 * w i a ^ 2 / Fintype.card (A i) := by
    rw [le_div_iff₀ c0]
    calc Fintype.card I / ε * Fintype.card (A i) ≤ Fintype.card I / ε * m := by gcongr
      _ = ε / 4 * (4 * m * Fintype.card I / ε ^ 2) := by field_simp
      _ ≤ ε / 4 * R := by gcongr; rw [hR]; linarith
      _ ≤ _ := by gcongr
  linarith

theorem zero_of_quadratic {b c : ℝ} (h : ∀ τ : ℝ, 0 ≤ τ * b + τ ^ 2 * c) : b = 0 := by
  have c0 : 0 ≤ c := by
    have h1 := h 1
    have h2 := h (-1)
    linarith
  have h1 := h (-b / (c + 1))
  have e : -b / (c + 1) * b + (-b / (c + 1)) ^ 2 * c = -(b ^ 2 / (c + 1) ^ 2) := by
    field_simp; ring
  rw [e] at h1
  have h2 : b ^ 2 / (c + 1) ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
  have h3 : (c + 1) ^ 2 ≠ 0 := by positivity
  rw [div_eq_zero_iff] at h2
  rcases h2 with h2 | h2
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
  · exact absurd h2 h3

/-- Stationarity in every direction. -/
theorem euler {W : (∀ i, A i) → ℝ} (hW : ∀ x, W x ≤ 1) {ε : ℝ} {w : ∀ i, A i → ℝ}
    (hw : ∀ w', Psi W ε w ≤ Psi W ε w') (v : ∀ i, A i → ℝ) :
    unif (∀ i, A i) (fun x => plus W w x * tot univ v x) =
      ∑ i, unif (A i) (fun a => (1 - ε * w i a) * v i a) := by
  have key := zero_of_quadratic (b := unif (∀ i, A i) (fun x => plus W w x * tot univ v x) -
      ∑ i, unif (A i) (fun a => (1 - ε * w i a) * v i a))
    (c := 1 / 2 * unif (∀ i, A i) (fun x => (1 - W x) * tot univ v x ^ 2) +
      ε / 2 * ∑ i, unif (A i) fun a => v i a ^ 2) fun τ => ?_
  · linarith
  have h := hw (w + τ • v)
  have t (x : ∀ i, A i) : tot univ (w + τ • v) x = tot univ w x + τ * tot univ v x := by
    unfold tot
    rw [mul_sum, ← sum_add_distrib]
    rfl
  have s1 : unif (∀ i, A i) (fun x => (1 - W x) * max (tot univ (w + τ • v) x) 0 ^ 2) ≤
      unif (∀ i, A i) (fun x => (1 - W x) * max (tot univ w x) 0 ^ 2) +
        (2 * τ * unif (∀ i, A i) (fun x => plus W w x * tot univ v x) +
          τ ^ 2 * unif (∀ i, A i) (fun x => (1 - W x) * tot univ v x ^ 2)) := by
    rw [← unif_mul, ← unif_mul, ← unif_add, ← unif_add]
    refine unif_le fun x => ?_
    rw [t]
    have q : max (tot univ w x + τ * tot univ v x) 0 ^ 2 ≤ max (tot univ w x) 0 ^ 2 +
        (2 * τ * (max (tot univ w x) 0 * tot univ v x) + τ ^ 2 * tot univ v x ^ 2) := by
      set a := tot univ w x
      set b := τ * tot univ v x with hb
      have e : 2 * τ * (max a 0 * tot univ v x) + τ ^ 2 * tot univ v x ^ 2 =
          2 * (max a 0) * b + b ^ 2 := by rw [hb]; ring
      rw [e]
      rcases le_total (a + b) 0 with h1 | h1
      · rw [max_eq_right h1]
        have : max a 0 ^ 2 + (2 * max a 0 * b + b ^ 2) = (max a 0 + b) ^ 2 := by ring
        rw [this]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · rw [max_eq_left h1]
        have : max a 0 ^ 2 + (2 * max a 0 * b + b ^ 2) = (max a 0 + b) ^ 2 := by ring
        rw [this]
        exact pow_le_pow_left₀ h1 (by linarith [le_max_left a 0]) 2
    calc (1 - W x) * max (tot univ w x + τ * tot univ v x) 0 ^ 2
        ≤ (1 - W x) * (max (tot univ w x) 0 ^ 2 +
          (2 * τ * (max (tot univ w x) 0 * tot univ v x) + τ ^ 2 * tot univ v x ^ 2)) :=
          mul_le_mul_of_nonneg_left q (by linarith [hW x])
      _ = _ := by unfold plus; ring
  have s2 (i : I) : unif (A i) ((w + τ • v) i) = unif (A i) (w i) + τ * unif (A i) (v i) := by
    rw [← unif_mul, ← unif_add]; rfl
  have s3 (i : I) : unif (A i) (fun a => (w + τ • v) i a ^ 2) = unif (A i) (fun a => w i a ^ 2) +
      (2 * τ * unif (A i) (fun a => w i a * v i a) + τ ^ 2 * unif (A i) fun a => v i a ^ 2) := by
    rw [← unif_mul, ← unif_mul, ← unif_add, ← unif_add]
    refine congrArg _ (funext fun a => ?_)
    change (w i a + τ * v i a) ^ 2 = _
    ring
  have s4 (i : I) : unif (A i) (fun a => (1 - ε * w i a) * v i a) =
      unif (A i) (v i) - ε * unif (A i) (fun a => w i a * v i a) := by
    rw [← unif_mul, ← unif_sub]
    refine congrArg _ (funext fun a => ?_)
    ring
  unfold Psi at h
  simp only [s2, s3, sum_add_distrib, ← mul_sum] at h
  simp only [s4, sum_sub_distrib, ← mul_sum]
  linarith

/-- Stationarity along functions of one coordinate. -/
theorem euler_one {W : (∀ i, A i) → ℝ} (hW : ∀ x, W x ≤ 1) {ε : ℝ} {w : ∀ i, A i → ℝ}
    (hw : ∀ w', Psi W ε w ≤ Psi W ε w') (i : I) (φ : A i → ℝ) :
    unif (∀ i, A i) (fun x => plus W w x * φ (x i)) =
      unif (A i) (fun a => (1 - ε * w i a) * φ a) := by
  have h := euler hW hw (Function.update 0 i φ)
  have e1 (x : ∀ i, A i) : tot univ (Function.update (0 : ∀ i, A i → ℝ) i φ) x = φ (x i) := by
    unfold tot
    rw [sum_eq_single i (fun j _ hj => by rw [Function.update_of_ne hj]; rfl)
      (fun q => absurd (mem_univ i) q), Function.update_self]
  simp only [e1] at h
  rw [h, sum_eq_single i (fun j _ hj => ?_) (fun q => absurd (mem_univ i) q)]
  · rw [Function.update_self]
  · rw [Function.update_of_ne hj]
    simp only [Pi.zero_apply, mul_zero]
    exact map_zero (unif (A j))

omit [DecidableEq I] [∀ i, Fintype (A i)] in
theorem plus_sq {W : (∀ i, A i) → ℝ} (hW : ∀ x, W x = 0 ∨ W x = 1) (w : ∀ i, A i → ℝ)
    (x : ∀ i, A i) : plus W w x * tot univ w x = plus W w x * plus W w x := by
  unfold plus
  rcases hW x with h | h
  · rw [h]
    rcases le_total (tot univ w x) 0 with h1 | h1
    · rw [max_eq_right h1]; ring
    · rw [max_eq_left h1]; ring
  · rw [h]; ring

omit [DecidableEq I] [∀ i, Fintype (A i)] in
theorem plus_nonneg {W : (∀ i, A i) → ℝ} (hW : ∀ x, W x = 0 ∨ W x = 1) (w : ∀ i, A i → ℝ)
    (x : ∀ i, A i) : 0 ≤ plus W w x := by
  unfold plus
  refine mul_nonneg ?_ (le_max_right _ _)
  rcases hW x with h | h <;> rw [h] <;> norm_num

section cells
variable [∀ i, DecidableEq (A i)]

theorem unif_free [∀ i, Nonempty (A i)] {i : I} {F : (∀ i, A i) → ℝ}
    (hF : ∀ x a, F (Function.update x i a) = F x) (s : A i) :
    unif (∀ i, A i) (fun x => F x * if x i = s then 1 else 0) =
      unif (∀ i, A i) F * (1 / Fintype.card (A i)) := by
  rw [← unif_update i]
  simp only [hF, Function.update_self]
  have (a : A i) : unif (∀ i, A i) (fun x => F x * if a = s then 1 else 0) =
      unif (∀ i, A i) F * if a = s then 1 else 0 := by
    rw [mul_comm, ← unif_mul]; simp only [mul_comm]
  simp only [this]
  rw [unif_mul]
  congr 1
  rw [unif_apply]
  simp

/-- a bound for the law, depending on the number of blocks only -/
def top (r : ℝ) : ℝ := 2 * (1 + 1 / gap r) / gap r

theorem gap_pos {r : ℝ} (hr : 0 < r) : 0 < gap r := by unfold gap; positivity

theorem top_pos {r : ℝ} (hr : 0 < r) : 0 < top r := by
  have := gap_pos hr
  unfold top; positivity

section bounds
variable [∀ i, Nonempty (A i)] {W : (∀ i, A i) → ℝ} (hW : ∀ x, W x = 0 ∨ W x = 1)
  {ε : ℝ} (ε0 : 0 < ε) {w : ∀ i, A i → ℝ} (hw : ∀ w', Psi W ε w ≤ Psi W ε w')
include hW ε0 hw

omit [∀ i, DecidableEq (A i)] in
theorem mean_nonneg [Nonempty I] (i : I) : 0 ≤ unif (A i) (w i) := by
  have W1 (x) : W x ≤ 1 := by rcases hW x with h | h <;> rw [h]; norm_num
  have h (j : I) : unif (∀ i, A i) (plus W w) = 1 - ε * unif (A j) (w j) := by
    have := euler_one W1 hw j fun _ => 1
    simp only [mul_one] at this
    rw [show plus W w = fun x => plus W w x from rfl, this, unif_sub, unif_const, unif_mul]
  have same (j : I) : unif (A j) (w j) = unif (A i) (w i) := by
    have := (h j).symm.trans (h i)
    have : ε * unif (A j) (w j) = ε * unif (A i) (w i) := by linarith
    exact mul_left_cancel₀ ε0.ne' this
  have e := euler W1 hw w
  have e1 (j : I) : unif (A j) (fun a => (1 - ε * w j a) * w j a) =
      unif (A j) (w j) - ε * unif (A j) (fun a => w j a * w j a) := by
    rw [← unif_mul, ← unif_sub]
    exact congrArg _ (funext fun a => by ring)
  simp only [e1, sum_sub_distrib, same, sum_const, card_univ, nsmul_eq_mul] at e
  have p1 : 0 ≤ unif (∀ i, A i) fun x => plus W w x * tot univ w x :=
    unif_nonneg fun x => by rw [plus_sq hW w]; exact mul_self_nonneg _
  have p2 : 0 ≤ ∑ j, ε * unif (A j) (fun a => w j a * w j a) :=
    sum_nonneg fun j _ => mul_nonneg ε0.le (unif_nonneg fun a => mul_self_nonneg _)
  have c : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have : 0 ≤ (Fintype.card I : ℝ) * unif (A i) (w i) := by linarith
  exact nonneg_of_mul_nonneg_right this c

/-- all maxima together are bounded -/
theorem max_bound (r3 : 3 ≤ Fintype.card I) {γ : ℝ} (hγ : γ ≤ gap (Fintype.card I) / 2)
    (load : ∀ i a, unif (∀ i, A i) (fun x => W x * if x i = a then 1 else 0) ≤
      (1 / (Fintype.card I : ℝ) + γ) * (1 / Fintype.card (A i)))
    {s : ∀ i, A i} (hs : ∀ i a, w i a ≤ w i (s i)) :
    ∑ i, w i (s i) ≤ top (Fintype.card I) := by
  have ne : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have W1 (x) : W x ≤ 1 := by rcases hW x with h | h <;> rw [h]; norm_num
  set r : ℝ := (Fintype.card I : ℝ) with hr
  have r3' : (3 : ℝ) ≤ r := by rw [hr]; exact_mod_cast r3
  set g := gap r with hg
  have g0 : 0 < g := gap_pos (by linarith)
  set K := ∑ i, w i (s i) with hK
  set l := 2 / g with hl
  have l0 : 0 < l := by positivity
  have tl : top r = (1 + 1 / g) * l := by unfold top; rw [← hg, hl]; ring
  rw [tl]
  by_contra q
  push Not at q
  have Kl : l < K := by
    have : l ≤ (1 + 1 / g) * l := le_mul_of_one_le_left l0.le (by linarith [show 0 < 1 / g by positivity])
    linarith
  have kl : 0 < K - l := by linarith
  let y (i : I) (a : A i) : ℝ := (w i (s i) - w i a) / (K - l)
  have y0 (i a) : 0 ≤ y i a := div_nonneg (by linarith [hs i a]) kl.le
  have st := stable r3 y0 fun j => ?_
  · have e (j : I) : unif (A j) (y j) = (w j (s j) - unif (A j) (w j)) * (1 / (K - l)) := by
      have : y j = fun a => 1 / (K - l) * (w j (s j) - w j a) := by
        funext a; simp only [y]; ring
      rw [this, unif_mul, unif_sub, unif_const]; ring
    simp only [e] at st
    rw [← sum_mul, sum_sub_distrib, ← hK] at st
    have p : 0 ≤ ∑ j, unif (A j) (w j) := sum_nonneg fun j _ => mean_nonneg hW ε0 hw j
    have h1 : (K - ∑ j, unif (A j) (w j)) * (1 / (K - l)) ≤ K * (1 / (K - l)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 := st.trans h1
    rw [mul_one_div, le_div_iff₀ kl] at h2
    have h3 : g * K ≤ (1 + g) * l := by linarith
    have h4 : (1 + 1 / g) * l = (1 + g) * l / g := by field_simp; ring
    rw [h4, div_lt_iff₀ g0] at q
    linarith
  -- probability that the other terms are large
  · set S := (univ : Finset I).erase j with hS
    let F : (∀ i, A i) → ℝ := fun x => 1 - reach S y x
    have Fup (x : ∀ i, A i) (a : A j) : F (Function.update x j a) = F x := by
      have : tot S y (Function.update x j a) = tot S y x :=
        sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
      simp only [F, reach, this]
    have h1 := unif_free Fup (s j)
    have c0 : (0 : ℝ) < Fintype.card (A j) := by exact_mod_cast Fintype.card_pos
    have h2 : unif (∀ i, A i) (fun x => F x * if x j = s j then 1 else 0) ≤
        unif (∀ i, A i) (fun x => W x * if x j = s j then 1 else 0) +
          g / 2 * unif (∀ i, A i) (fun x => plus W w x * if x j = s j then 1 else 0) := by
      rw [← unif_mul, ← unif_add]
      refine unif_le fun x => ?_
      by_cases h : x j = s j
      · rw [ite_eq_left h, mul_one, mul_one, mul_one]
        have p := plus_nonneg hW w x
        have p' : 0 ≤ g / 2 * plus W w x := by positivity
        rcases hW x with h3 | h3
        · by_cases h4 : 1 ≤ tot S y x
          · simp only [F, reach, ite_eq_left h4]
            linarith
          · simp only [F, reach, ite_eq_right h4]
            push Not at h4
            have e1 : tot S y x = (∑ i ∈ S, (w i (s i) - w i (x i))) / (K - l) := by
              simp only [tot, y, sum_div]
            rw [e1, div_lt_one kl, sum_sub_distrib] at h4
            have e2 : K = w j (s j) + ∑ i ∈ S, w i (s i) := (add_sum_erase _ _ (mem_univ j)).symm
            have e3 : tot univ w x = w j (x j) + ∑ i ∈ S, w i (x i) :=
              (add_sum_erase _ _ (mem_univ j)).symm
            have h5 : l < tot univ w x := by rw [e3, h]; linarith
            have h6 : plus W w x = tot univ w x := by
              unfold plus; rw [h3, max_eq_left (by linarith)]; ring
            have h7 : 1 ≤ g / 2 * plus W w x := by
              rw [h6]
              calc 1 = g / 2 * l := by rw [hl]; field_simp
                _ ≤ _ := mul_le_mul_of_nonneg_left h5.le (by positivity)
            rw [h3]; linarith
        · have : F x ≤ 1 := by simp only [F, reach]; split_ifs <;> norm_num
          rw [h3]; linarith
      · rw [ite_eq_right h, mul_zero, mul_zero, mul_zero]; simp
    have h3 : unif (∀ i, A i) (fun x => plus W w x * if x j = s j then 1 else 0) ≤
        1 / Fintype.card (A j) := by
      rw [euler_one W1 hw j fun a => if a = s j then 1 else 0, unif_apply]
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
      have m0 : 0 ≤ w j (s j) := (mean_nonneg hW ε0 hw j).trans
        ((unif_le (hs j)).trans (le_of_eq (unif_const _)))
      exact div_le_div_of_nonneg_right (by linarith [mul_nonneg ε0.le m0]) c0.le
    have h4 := load j (s j)
    have h5 : unif (∀ i, A i) F = 1 - unif (∀ i, A i) (reach S y) := by
      simp only [F]
      rw [unif_sub, unif_const]
    rw [h1, h5] at h2
    have h6 : (1 - unif (∀ i, A i) (reach S y)) * (1 / Fintype.card (A j)) ≤
        (1 / r + γ + g / 2) * (1 / Fintype.card (A j)) := by
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ g / 2 by positivity)
      linarith
    have h7 := le_of_mul_le_mul_right h6 (by positivity)
    change 1 - 1 / r - g ≤ unif (∀ i, A i) (reach S y)
    linarith

end bounds

/-- A nearly uniform law on legal points, with comparison of second moments. -/
theorem slack [∀ i, Nonempty (A i)] {W : (∀ i, A i) → ℝ} (hW : ∀ x, W x = 0 ∨ W x = 1)
    (r3 : 3 ≤ Fintype.card I) {γ : ℝ} (hγ : γ ≤ gap (Fintype.card I) / 2)
    (load : ∀ i a, unif (∀ i, A i) (fun x => W x * if x i = a then 1 else 0) ≤
      (1 / (Fintype.card I : ℝ) + γ) * (1 / Fintype.card (A i))) {η : ℝ} (η0 : 0 < η) :
    ∃ f : (∀ i, A i) → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ top (Fintype.card I)) ∧
      (∀ x, W x = 1 → f x = 0) ∧
      (∀ i a, |unif (∀ i, A i) (fun x => f x * if x i = a then 1 else 0) -
        1 / Fintype.card (A i)| ≤ η / Fintype.card (A i)) ∧
      ∀ (f₁ : (∀ i, A i) → ℝ) (ζ : ℝ), (∀ x, 0 ≤ f₁ x) → (∀ x, W x = 1 → f₁ x = 0) →
        (∀ i a, (1 - ζ) / Fintype.card (A i) ≤
            unif (∀ i, A i) (fun x => f₁ x * if x i = a then 1 else 0) ∧
          unif (∀ i, A i) (fun x => f₁ x * if x i = a then 1 else 0) ≤
            1 / Fintype.card (A i)) →
        unif (∀ i, A i) (fun x => f x * f x) ≤
          unif (∀ i, A i) (fun x => f₁ x * f₁ x) + 2 * ζ * top (Fintype.card I) := by
  have ne : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have W1 (x) : W x ≤ 1 := by rcases hW x with h | h <;> rw [h]; norm_num
  set H := top (Fintype.card I) with hH
  have H0 : 0 < H := top_pos (by exact_mod_cast Fintype.card_pos)
  set ε := η / H with hε
  have ε0 : 0 < ε := by positivity
  obtain ⟨w, hw⟩ := exists_min W1 ε0
  choose s hs using fun i => Finite.exists_max (w i)
  have K := max_bound hW ε0 hw r3 hγ load hs
  rw [← hH] at K
  have M0 (i : I) : 0 ≤ w i (s i) := (mean_nonneg hW ε0 hw i).trans
    ((unif_le (hs i)).trans (le_of_eq (unif_const _)))
  have Mi (i : I) : w i (s i) ≤ H := (single_le_sum (f := fun i => w i (s i))
    (fun j _ => M0 j) (mem_univ i)).trans K
  have marg (i : I) (a : A i) : unif (∀ i, A i) (fun x => plus W w x * if x i = a then 1 else 0) =
      (1 - ε * w i a) / Fintype.card (A i) := by
    rw [euler_one W1 hw i fun b => if b = a then 1 else 0, unif_apply]
    simp
  have wb (i : I) (a : A i) : |w i a| ≤ H := by
    refine abs_le.mpr ⟨?_, (hs i a).trans (Mi i)⟩
    by_contra q
    push Not at q
    have z : unif (∀ i, A i) (fun x => plus W w x * if x i = a then 1 else 0) = 0 := by
      have : (fun x : ∀ i, A i => plus W w x * if x i = a then (1 : ℝ) else 0) = 0 := by
        funext x
        by_cases h : x i = a
        · have h1 : tot univ w x ≤ 0 := by
            have e1 : tot univ w x = w i (x i) + ∑ j ∈ univ.erase i, w j (x j) :=
              (add_sum_erase _ _ (mem_univ i)).symm
            have e2 : ∑ j ∈ univ.erase i, w j (x j) ≤ ∑ j ∈ univ.erase i, w j (s j) :=
              sum_le_sum fun j _ => hs j _
            have e3 : ∑ j ∈ univ.erase i, w j (s j) ≤ ∑ j, w j (s j) := by
              rw [← add_sum_erase univ _ (mem_univ i)]
              linarith [M0 i]
            rw [e1, h]; linarith
          simp [plus, max_eq_right h1]
        · simp [h]
      rw [this, map_zero]
    rw [marg i a, div_eq_zero_iff] at z
    have c0 : (Fintype.card (A i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rcases z with z | z
    · have : ε * w i a < 0 := mul_neg_of_pos_of_neg ε0 (by linarith)
      linarith
    · exact c0 z
  refine ⟨plus W w, plus_nonneg hW w, fun x => ?_, fun x h => by simp [plus, h], ?_, ?_⟩
  · have h1 : tot univ w x ≤ H := (sum_le_sum fun i _ => hs i (x i)).trans K
    unfold plus
    rcases hW x with h | h
    · rw [h, sub_zero, one_mul]; exact max_le h1 H0.le
    · rw [h, sub_self, zero_mul]; exact H0.le
  · intro i a
    rw [marg i a]
    have c0 : (0 : ℝ) < Fintype.card (A i) := by exact_mod_cast Fintype.card_pos
    have e : (1 - ε * w i a) / Fintype.card (A i) - 1 / Fintype.card (A i) =
        -(ε * w i a) / Fintype.card (A i) := by ring
    rw [e, abs_div, abs_neg, abs_of_pos c0, abs_mul, abs_of_pos ε0]
    refine div_le_div_of_nonneg_right ?_ c0.le
    calc ε * |w i a| ≤ ε * H := mul_le_mul_of_nonneg_left (wb i a) ε0.le
      _ = η := by rw [hε]; field_simp
  · intro f₁ ζ f0 fW fm
    have e := euler W1 hw w
    have e1 : ∑ j, unif (A j) (fun a => (1 - ε * w j a) * w j a) ≤ ∑ j, unif (A j) (w j) := by
      refine sum_le_sum fun j _ => unif_le fun a => ?_
      have : 0 ≤ ε * (w j a * w j a) := mul_nonneg ε0.le (mul_self_nonneg _)
      linarith
    have e2 : unif (∀ i, A i) (fun x => plus W w x * plus W w x) ≤ ∑ j, unif (A j) (w j) := by
      simp only [← plus_sq hW w]
      rw [e]; exact e1
    have e3 : unif (∀ i, A i) (fun x => f₁ x * tot univ w x) ≤
        1 / 2 * unif (∀ i, A i) (fun x => f₁ x * f₁ x) +
          1 / 2 * unif (∀ i, A i) (fun x => plus W w x * plus W w x) := by
      rw [← unif_mul, ← unif_mul, ← unif_add]
      refine unif_le fun x => ?_
      have h1 : f₁ x * tot univ w x ≤ f₁ x * plus W w x := by
        rcases hW x with h | h
        · refine mul_le_mul_of_nonneg_left ?_ (f0 x)
          unfold plus; rw [h, sub_zero, one_mul]; exact le_max_left _ _
        · rw [fW x h, zero_mul, zero_mul]
      have h2 : 0 ≤ (f₁ x - plus W w x) * (f₁ x - plus W w x) := mul_self_nonneg _
      linarith
    have e4 : ∑ j, unif (A j) (w j) - ζ * ∑ j, w j (s j) ≤
        unif (∀ i, A i) (fun x => f₁ x * tot univ w x) := by
      have h1 : unif (∀ i, A i) (fun x => f₁ x * tot univ w x) =
          ∑ j, unif (∀ i, A i) (fun x => f₁ x * w j (x j)) := by
        rw [← unif_sum]
        refine congrArg _ (funext fun x => ?_)
        unfold tot; rw [mul_sum]
      rw [h1, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun j _ => ?_
      have h2 : unif (∀ i, A i) (fun x => f₁ x * w j (x j)) =
          ∑ a, w j a * unif (∀ i, A i) (fun x => f₁ x * if x j = a then 1 else 0) := by
        simp only [← unif_mul]
        rw [← unif_sum]
        refine congrArg _ (funext fun x => ?_)
        rw [sum_eq_single (x j) (fun a _ h => by rw [ite_eq_right h.symm]; ring)
          (fun q => absurd (mem_univ _) q), ite_eq_left rfl]
        ring
      have c0 : (0 : ℝ) < Fintype.card (A j) := by exact_mod_cast Fintype.card_pos
      have h3 : unif (A j) (w j) - ζ * w j (s j) =
          ∑ a, (w j a * (1 / Fintype.card (A j)) - w j (s j) * (ζ / Fintype.card (A j))) := by
        rw [unif_apply, sum_sub_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
        field_simp
      rw [h2, h3]
      refine sum_le_sum fun a _ => ?_
      obtain ⟨h4, h5⟩ := fm j a
      set m := unif (∀ i, A i) (fun x => f₁ x * if x j = a then 1 else 0)
      have h6 : w j a * (1 / Fintype.card (A j) - m) ≤
          w j (s j) * (1 / Fintype.card (A j) - m) :=
        mul_le_mul_of_nonneg_right (hs j a) (by linarith)
      have h7 : w j (s j) * (1 / Fintype.card (A j) - m) ≤
          w j (s j) * (ζ / Fintype.card (A j)) := by
        refine mul_le_mul_of_nonneg_left ?_ (M0 j)
        have : (1 - ζ) / Fintype.card (A j) = 1 / Fintype.card (A j) - ζ / Fintype.card (A j) := by
          ring
        linarith
      linarith
    have ζ0 : 0 ≤ ζ := by
      obtain ⟨h4, h5⟩ := fm (Classical.arbitrary I) (s _)
      have c0 : (0 : ℝ) < Fintype.card (A (Classical.arbitrary I)) := by
        exact_mod_cast Fintype.card_pos
      have := h4.trans h5
      rw [div_le_div_iff_of_pos_right c0] at this
      linarith
    have e5 : ζ * ∑ j, w j (s j) ≤ ζ * H := mul_le_mul_of_nonneg_left K ζ0
    linarith

end cells

end DenseMatchings

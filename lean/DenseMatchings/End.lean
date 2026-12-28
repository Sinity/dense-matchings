import DenseMatchings.Slack
import DenseMatchings.Range

/-! The flat laws and the lower bound at the endpoint `p = 1 - 1 / r`. -/
noncomputable section
open Finset
open scoped Classical
namespace DenseMatchings

/-- second moment bound at the endpoint -/
def cap (r γ : ℝ) : ℝ := (r / (r - 1) + 8 * r ^ 2 * γ * top r) * (1 + 6 * γ)

section generic
variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

theorem unif_cells (i : I) (f : (∀ i, A i) → ℝ) :
    unif (∀ i, A i) f = ∑ a, unif (∀ i, A i) (fun x => f x * if x i = a then 1 else 0) := by
  rw [← unif_sum]
  refine congrArg _ (funext fun x => ?_)
  simp

/-- the law of the coupling after illegal points are discounted -/
theorem soft [∀ i, Nonempty (A i)] {W : (∀ i, A i) → ℝ} (hW : ∀ x, W x = 0 ∨ W x = 1)
    {r : ℝ} (hr : (Fintype.card I : ℝ) = r) (r3 : 3 ≤ r) {γ : ℝ} (γ0 : 0 < γ) (γ1 : 2 * r * γ ≤ 1)
    (load : ∀ i a, unif (∀ i, A i) (fun x => W x * if x i = a then 1 else 0) ≤
      (1 / r + γ) * (1 / Fintype.card (A i))) :
    ∃ f : (∀ i, A i) → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, W x = 1 → f x = 0) ∧
      (∀ i a, (1 - 4 * r ^ 2 * γ) / Fintype.card (A i) ≤
          unif (∀ i, A i) (fun x => f x * if x i = a then 1 else 0) ∧
        unif (∀ i, A i) (fun x => f x * if x i = a then 1 else 0) ≤ 1 / Fintype.card (A i)) ∧
      unif (∀ i, A i) (fun x => f x * f x) ≤ r / (r - 1) := by
  have r0 : 0 < r := by linarith
  have ne : Nonempty I := by
    rw [← Fintype.card_pos_iff]
    have : (0 : ℝ) < Fintype.card I := by rw [hr]; exact r0
    exact_mod_cast this
  have W0 (x) : 0 ≤ W x := by rcases hW x with h | h <;> rw [h]; norm_num
  have W1 (x) : W x ≤ 1 := by rcases hW x with h | h <;> rw [h]; norm_num
  set t := 2 * r * γ with ht
  have t0 : 0 < t := by positivity
  set B := (1 - t) * (1 / r + γ) with hB
  have rB : r * B = 1 - r * γ - 2 * (r * γ) ^ 2 := by rw [hB, ht]; field_simp; ring
  have rB1 : r * B < 1 := by
    rw [rB]
    have : 0 < r * γ := by positivity
    linarith [sq_nonneg (r * γ)]
  have Br : B ≤ 1 / r := by rw [le_div_iff₀ r0]; linarith
  let U : (∀ i, A i) → ℝ := fun x => (1 - t) * W x
  have U0 : 0 ≤ U := fun x => mul_nonneg (by linarith) (W0 x)
  have U1 : U ≤ 1 := fun x => by
    change (1 - t) * W x ≤ 1
    have := mul_le_mul_of_nonneg_right (show 1 - t ≤ 1 by linarith) (W0 x)
    linarith [W1 x]
  have ld (i) (a : A i) : unif (∀ i, A i) (fun x => (if x i = a then 1 else 0) * U x) ≤
      B * (1 / Fintype.card (A i)) := by
    have e : (fun x : ∀ i, A i => (if x i = a then (1 : ℝ) else 0) * U x) =
        fun x => (1 - t) * (W x * if x i = a then 1 else 0) := by
      funext x; simp only [U]; ring
    rw [e, unif_mul, hB, mul_assoc]
    exact mul_le_mul_of_nonneg_left (load i a) (by linarith)
  obtain ⟨g, g0, gC, _, gm, g2⟩ := coupled U B U0 U1 ld (by rw [hr]; exact rB1)
  rw [hr] at gC g2
  have g0 (x) : 0 ≤ g x := g0 x
  have gC' (x) : g x ≤ 2 * r := by
    refine (gC x).trans ?_
    have h1 : 1 / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ 2 * r * (1 / 2 - B) := mul_nonneg (by linarith) (by linarith)
    linarith
  have mean : unif (∀ i, A i) U ≤ B := by
    have i := Classical.arbitrary I
    rw [unif_cells i]
    calc ∑ a, unif (∀ i, A i) (fun x => U x * if x i = a then 1 else 0)
        ≤ ∑ _a : A i, B * (1 / Fintype.card (A i)) := by
          refine sum_le_sum fun a _ => le_trans (le_of_eq ?_) (ld i a)
          exact congrArg _ (funext fun x => mul_comm _ _)
      _ = B := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          have : (Fintype.card (A i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
          field_simp
  have m0 : 0 ≤ unif (∀ i, A i) U := unif_nonneg U0
  have cm := cost_mono (by linarith) rB1 m0 mean
  refine ⟨fun x => (1 - W x) * g x, fun x => mul_nonneg (by linarith [W1 x]) (g0 x),
    fun x h => by simp [h], fun i a => ?_, ?_⟩
  · have e : (fun x : ∀ i, A i => (1 - U x) * g x * if x i = a then 1 else 0) =
        fun x => ((1 - W x) * g x * if x i = a then 1 else 0) +
          t * (W x * g x * if x i = a then 1 else 0) := by
      funext x; simp only [U]; ring
    have h := gm i a
    rw [e, unif_add, unif_mul] at h
    have c0 : (0 : ℝ) < Fintype.card (A i) := by exact_mod_cast Fintype.card_pos
    have q0 : 0 ≤ unif (∀ i, A i) (fun x => W x * g x * if x i = a then 1 else 0) :=
      unif_nonneg fun x => mul_nonneg (mul_nonneg (W0 x) (g0 x)) (by split_ifs <;> norm_num)
    have q1 : unif (∀ i, A i) (fun x => W x * g x * if x i = a then 1 else 0) ≤
        2 * r * (1 / Fintype.card (A i)) := by
      rw [← unif_cell i a, ← unif_mul]
      refine unif_le fun x => mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> norm_num)
      calc W x * g x ≤ 1 * g x := mul_le_mul_of_nonneg_right (W1 x) (g0 x)
        _ ≤ 2 * r := by rw [one_mul]; exact gC' x
    have q2 := mul_le_mul_of_nonneg_left q1 t0.le
    have q3 := mul_nonneg t0.le q0
    have e2 : (1 - 4 * r ^ 2 * γ) / Fintype.card (A i) =
        1 / Fintype.card (A i) - t * (2 * r * (1 / Fintype.card (A i))) := by
      rw [ht]; field_simp; ring
    exact ⟨by rw [e2]; linarith, by linarith⟩
  · refine le_trans (unif_le fun x => ?_) (g2.trans (cm.trans ?_))
    · have h1 : (1 - W x) * g x ≤ (1 - U x) * g x := by
        refine mul_le_mul_of_nonneg_right ?_ (g0 x)
        simp only [U]
        linarith [mul_nonneg t0.le (W0 x)]
      have h0 : 0 ≤ (1 - W x) * g x := mul_nonneg (by linarith [W1 x]) (g0 x)
      exact mul_le_mul h1 h1 h0 (h0.trans h1)
    · have e : 1 - r * B + r * B = 1 := by ring
      have e2 : 1 - r * B + (r - 1) * B = 1 - B := by ring
      rw [e, e2]
      have h1 : 0 < r - 1 := by linarith
      have h2 : 1 / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
      rw [div_le_div_iff₀ (by linarith) h1]
      have : r * B ≤ r * (1 / r) := mul_le_mul_of_nonneg_left Br r0.le
      rw [mul_one_div_cancel r0.ne'] at this
      linarith

/-- normalized nearly uniform law -/
theorem near [∀ i, Nonempty (A i)] {W : (∀ i, A i) → ℝ} (hW : ∀ x, W x = 0 ∨ W x = 1)
    {r : ℝ} (hr : (Fintype.card I : ℝ) = r) (r3 : 3 ≤ r) {γ : ℝ} (γ0 : 0 < γ)
    (hγ : γ ≤ gap r / 2)
    (load : ∀ i a, unif (∀ i, A i) (fun x => W x * if x i = a then 1 else 0) ≤
      (1 / r + γ) * (1 / Fintype.card (A i))) {η : ℝ} (η0 : 0 < η) :
    ∃ f : (∀ i, A i) → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 2 * top r) ∧ (∀ x, W x = 1 → f x = 0) ∧
      unif (∀ i, A i) f = 1 ∧
      (∀ i a, |unif (∀ i, A i) (fun x => f x * if x i = a then 1 else 0) -
        1 / Fintype.card (A i)| ≤ η / Fintype.card (A i)) ∧
      unif (∀ i, A i) (fun x => f x * f x) ≤ cap r γ := by
  have r0 : 0 < r := by linarith
  have ne : Nonempty I := by
    rw [← Fintype.card_pos_iff]
    have : (0 : ℝ) < Fintype.card I := by rw [hr]; exact r0
    exact_mod_cast this
  have g1 : gap r * (100 * r ^ 6) = 1 := by unfold gap; field_simp
  have gp := gap_pos r0
  have r6 : r ≤ r ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have rg : gap r * r ≤ 1 / 100 := by
    have := mul_le_mul_of_nonneg_left r6 gp.le
    linarith
  have γr : γ * r ≤ 1 / 200 := by
    have := mul_le_mul_of_nonneg_right hγ r0.le
    linarith
  have H0 := top_pos r0
  set θ := min (η / 4) (min γ (1 / 4)) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ η / 4 := min_le_left _ _
  have θ2 : θ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have θ3 : θ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have c3 : 3 ≤ Fintype.card I := by
    have : (3 : ℝ) ≤ Fintype.card I := by rw [hr]; exact r3
    exact_mod_cast this
  obtain ⟨f, f0, fC, fW, fm, fe⟩ := slack hW c3 (γ := γ) (by rw [hr]; exact hγ) (by rw [hr]; exact load) θ0
  rw [hr] at fC fe
  obtain ⟨h, h0, hWh, hm, he⟩ := soft hW hr r3 γ0 (by linarith) load
  have fe := (fe h _ h0 hWh hm).trans (add_le_add_left he _)
  set S := unif (∀ i, A i) f with hS
  have dS : |S - 1| ≤ θ := by
    have i := Classical.arbitrary I
    have c0 : (Fintype.card (A i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have e : S - 1 = ∑ a, (unif (∀ i, A i) (fun x => f x * if x i = a then 1 else 0) -
        1 / Fintype.card (A i)) := by
      rw [sum_sub_distrib, ← unif_cells i, sum_const, card_univ, nsmul_eq_mul,
        mul_one_div_cancel c0]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => fm i a).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  obtain ⟨S1, S2⟩ := abs_le.mp dS
  have S0 : 0 < S := by linarith
  have inv : 1 / S ≤ 2 := by rw [div_le_iff₀ S0]; linarith
  refine ⟨fun x => 1 / S * f x, fun x => by have := f0 x; positivity, fun x => ?_,
    fun x hx => by simp [fW x hx], ?_, fun i a => ?_, ?_⟩
  · exact mul_le_mul inv (fC x) (f0 x) (by norm_num)
  · rw [unif_mul, ← hS]; field_simp
  · have e : (fun x : ∀ i, A i => 1 / S * f x * if x i = a then (1 : ℝ) else 0) =
        fun x => 1 / S * (f x * if x i = a then 1 else 0) := by funext x; ring
    rw [e, unif_mul]
    have h1 := fm i a
    set m := unif (∀ i, A i) (fun x => f x * if x i = a then 1 else 0)
    have c0 : (0 : ℝ) < Fintype.card (A i) := by exact_mod_cast Fintype.card_pos
    set c : ℝ := (Fintype.card (A i) : ℝ)
    have e2 : 1 / S * m - 1 / c = 1 / S * ((m - 1 / c) - (S - 1) * (1 / c)) := by
      field_simp; ring
    rw [e2, abs_mul, abs_of_pos (by positivity : 0 < 1 / S)]
    have h2 : |(m - 1 / c) - (S - 1) * (1 / c)| ≤ 2 * θ / c := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / c)]
      have := mul_le_mul_of_nonneg_right dS (by positivity : 0 ≤ 1 / c)
      have e3 : 2 * θ / c = θ / c + θ * (1 / c) := by ring
      linarith
    calc 1 / S * |(m - 1 / c) - (S - 1) * (1 / c)| ≤ 2 * (2 * θ / c) :=
          mul_le_mul inv h2 (abs_nonneg _) (by norm_num)
      _ = 4 * θ / c := by ring
      _ ≤ η / c := div_le_div_of_nonneg_right (by linarith) c0.le
  · have e : (fun x : ∀ i, A i => 1 / S * f x * (1 / S * f x)) =
        fun x => (1 / S) ^ 2 * (f x * f x) := by funext x; ring
    rw [e, unif_mul]
    have q0 : 0 ≤ unif (∀ i, A i) (fun x => f x * f x) := unif_nonneg fun x => mul_self_nonneg _
    have h1 : (1 / S) ^ 2 ≤ 1 + 6 * γ := by
      have h2 : (1 - θ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h3 : 1 ≤ (1 + 6 * θ) * (1 - θ) ^ 2 := by
        have : (1 + 6 * θ) * (1 - θ) ^ 2 = 1 + θ * (4 - 11 * θ + 6 * θ ^ 2) := by ring
        rw [this]
        have := mul_nonneg θ0.le (show 0 ≤ 4 - 11 * θ + 6 * θ ^ 2 by
          linarith [sq_nonneg θ])
        linarith
      rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
      calc 1 ≤ (1 + 6 * θ) * (1 - θ) ^ 2 := h3
        _ ≤ (1 + 6 * γ) * S ^ 2 := mul_le_mul (by linarith) h2 (by positivity) (by linarith)
    calc (1 / S) ^ 2 * unif (∀ i, A i) (fun x => f x * f x)
        ≤ (1 + 6 * γ) * (r / (r - 1) + 2 * (4 * r ^ 2 * γ) * top r) :=
          mul_le_mul h1 (by linarith) q0 (by linarith)
      _ = cap r γ := by unfold cap; ring

end generic

section words
variable {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ} {blk : Fin k → Fin r}

theorem end_law {Leg : (Fin k → V) → Prop} (inj : ∀ y, Leg y → Function.Injective y) (k0 : 0 < k)
    (r3 : 3 ≤ r) {N p γ η : ℝ} (N0 : 0 < N) (hV : (Fintype.card V : ℝ) = k * N)
    (large : 2 * k ^ 2 ≤ Fintype.card V) (p0 : 0 < p) (γ0 : 0 < γ) (hγ : γ ≤ gap r / 2)
    (hp : 1 - p ≤ 1 / r + γ) (η0 : 0 < η)
    (deg : ∀ i (s : Fib blk i ↪ V), p * (Fintype.card V : ℝ) ^ (k - Fintype.card (Fib blk i)) ≤
      (univ.filter fun y : Fin k → V => Leg y ∧ ∀ a : Fib blk i, y a = s a).card) :
    ∃ w : (Fin k → V) → ℝ, Flat (edge Leg) w k N η (2 * (2 * top r)) ∧
      (Fintype.card V).descFactorial k * energy (edge Leg) w ≤ cap r γ := by
  have kn : k ≤ Fintype.card V := by nlinarith [Nat.le_self_pow (two_ne_zero) k]
  have em := fib_nonempty (V := V) (blk := blk) kn
  have r3' : (3 : ℝ) ≤ r := by exact_mod_cast r3
  have b01 (x : Lists blk V) : bad Leg x = 0 ∨ bad Leg x = 1 := by
    unfold bad; split_ifs <;> simp
  obtain ⟨f, f0, fC, fW, f1, fm, fe⟩ := near (A := fun i => Fib blk i ↪ V) (W := bad Leg) b01
    (by rw [Fintype.card_fin]) r3' γ0 hγ (fun i s => by
      have h := load_le inj kn p0 i s (deg i s)
      have e : (fun x : Lists blk V => bad Leg x * if x i = s then 1 else 0) =
          fun x => (if x i = s then 1 else 0) * bad Leg x := by funext x; ring
      rw [e]
      exact h.trans (mul_le_mul_of_nonneg_right hp (by positivity))) η0
  have main := flat_of_density inj k0 N0 hV large f f0 fC
    (by have := top_pos (show (0 : ℝ) < r by linarith); positivity)
    (fun x h => fW x (by simp [bad, h])) f1 fm
  exact ⟨push f, main.1, main.2.trans fe⟩

theorem supply_end {d : ℕ} (hb : ∀ i, Fintype.card (Fib blk i) ≤ d) (k0 : 0 < k) (hd : d ≤ k)
    (r3 : 3 ≤ r) (E : Finset (Finset V)) (uni : ∀ A ∈ E, A.card = k) {p α x γ η : ℝ} (p1 : p ≤ 1)
    (deg : ∀ S : Finset V, S.card = d → p * ((Fintype.card V - d).choose (k - d) : ℕ) ≤
      (E.filter fun A => S ⊆ A).card)
    (large : 4 * k ^ 2 ≤ Fintype.card V) (hα : α ≤ 1 / 2)
    (hx : (k : ℝ) ^ 2 / Fintype.card V + k * α ≤ x) (px : 0 < p - x) (γ0 : 0 < γ)
    (hγ : γ ≤ gap r / 2) (hp : 1 - (p - x) ≤ 1 / r + γ) (η0 : 0 < η) :
    Supply (Edge (k := k) E) α η (2 * (2 * top r)) (cap r γ) := by
  intro Z N' hZ N0 hc
  have kn : k ≤ Fintype.card V := by nlinarith [Nat.le_self_pow (two_ne_zero) k]
  have V0 : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have l' : 2 * k ^ 2 ≤ Fintype.card (Out Z) := by
    have h1 : (Fintype.card (Out Z) : ℝ) = Fintype.card V - Z.card := by
      rw [card_out, Nat.cast_sub (card_le_univ Z)]
    have h2 : ((4 * k ^ 2 : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast large
    have h3 : ((2 * k ^ 2 : ℕ) : ℝ) ≤ Fintype.card (Out Z) := by
      rw [h1]; push_cast at h2 ⊢
      have : α * (Fintype.card V : ℝ) ≤ 1 / 2 * Fintype.card V :=
        mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)
      linarith
    exact_mod_cast h3
  have W0 : Nonempty (Out Z) := Fintype.card_pos_iff.mp (by
    have : 0 < k ^ 2 := by positivity
    omega)
  exact end_law (blk := blk) (p := p - x) (fun y hy a b h => hy.1 (congrArg Subtype.val h)) k0 r3 N0
    hc l' px γ0 hγ hp η0 (fib_deg hb _ fun B hB f hf =>
      induced_ge E uni hd kn p1 deg Z hZ hx px.le B hB f hf)

/-- slope of the lower bound below the endpoint -/
def slope (r : ℝ) : ℝ := 12 + 56 * r ^ 2 * top r

theorem slope_pos {r : ℝ} (hr : 0 < r) : 0 < slope r := by
  have := top_pos hr
  unfold slope; positivity

theorem cap_inv {r γ : ℝ} (r3 : 3 ≤ r) (γ0 : 0 < γ) (g1 : γ ≤ 1) :
    1 ≤ cap r γ ∧ 1 - 1 / r - slope r * γ ≤ 1 / cap r γ := by
  have H := top_pos (show 0 < r by linarith)
  set a := r / (r - 1) with ha
  have r1 : 0 < r - 1 := by linarith
  have a1 : 1 ≤ a := by rw [ha, le_div_iff₀ r1]; linarith
  have a2 : a ≤ 2 := by rw [ha, div_le_iff₀ r1]; linarith
  have ai : 1 / a = 1 - 1 / r := by rw [ha]; field_simp
  set ε := slope r * γ with hε
  have ε0 : 0 < ε := mul_pos (slope_pos (by linarith)) γ0
  have c1 : a ≤ cap r γ := by
    unfold cap
    have p1 : 0 ≤ 8 * r ^ 2 * γ * top r := by positivity
    calc a ≤ a + 8 * r ^ 2 * γ * top r := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by linarith) (by linarith)
  have c2 : cap r γ ≤ a + ε := by
    unfold cap
    rw [← ha]
    have e : (a + 8 * r ^ 2 * γ * top r) * (1 + 6 * γ) =
        a + 6 * (a * γ) + 8 * r ^ 2 * top r * γ + 48 * r ^ 2 * top r * (γ * γ) := by ring
    have h1 : a * γ ≤ 2 * γ := mul_le_mul_of_nonneg_right a2 γ0.le
    have h2 : 48 * r ^ 2 * top r * (γ * γ) ≤ 48 * r ^ 2 * top r * (1 * γ) := by gcongr
    have h3 : ε = 12 * γ + 56 * r ^ 2 * top r * γ := by rw [hε]; unfold slope; ring
    rw [e]; linarith
  refine ⟨a1.trans c1, ?_⟩
  rw [← ai]
  have p : 0 < cap r γ := by linarith
  rw [le_div_iff₀ p]
  have a0 : 0 < a := by linarith
  by_cases q : 0 ≤ 1 / a - ε
  · calc (1 / a - ε) * cap r γ ≤ (1 / a - ε) * (a + ε) := mul_le_mul_of_nonneg_left c2 q
      _ = 1 + ε * (1 / a) - ε * a - ε * ε := by field_simp; ring
      _ ≤ 1 := by
        have h1 : 1 / a ≤ 1 := by rw [div_le_one a0]; exact a1
        have h2 : ε * (1 / a) ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 ε0.le
        have h3 : ε * 1 ≤ ε * a := mul_le_mul_of_nonneg_left a1 ε0.le
        have h4 : 0 ≤ ε * ε := by positivity
        linarith
  · push Not at q
    have := mul_nonpos_of_nonpos_of_nonneg q.le p.le
    linarith

/-- Near the endpoint: a lower bound in terms of arrangements. The endpoint is `z = 0`. -/
theorem lower_near {k d r : ℕ} [NeZero k] (hd : 1 ≤ d) (hdk : d ≤ k) (hr : k ≤ r * d)
    (r3 : 3 ≤ r) {p ε z : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ gap r / 4) (hp : 1 - p ≤ 1 / r + z)
    (p1 : p ≤ 1) (ε0 : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Finset V)) (N : ℕ),
      N₀ ≤ N → Fintype.card V = k * N → (∀ A ∈ E, A.card = k) →
      (∀ S : Finset V, S.card = d → p * ((Fintype.card V - d).choose (k - d) : ℕ) ≤
        (E.filter fun A => S ⊆ A).card) →
      ∃ t : ℝ, 0 ≤ t ∧ 1 - 1 / (r : ℝ) - slope r * z - ε ≤ t ∧
        t ^ N * (Fintype.card V).factorial ≤ arrangements (Edge (k := k) E) N := by
  have k0 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  have r3' : (3 : ℝ) ≤ r := by exact_mod_cast r3
  have r0 : (0 : ℝ) < r := by linarith
  have ri : 1 / (r : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3'
  have gp := gap_pos r0
  have g1 : gap r ≤ 1 / 100 := by
    unfold gap
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (1 : ℝ) ≤ r ^ 6 := one_le_pow₀ (by linarith)
    linarith
  have H0 := top_pos r0
  have C0 := slope_pos r0
  set x := min (ε / (2 * slope r)) (gap r / 4) with hx
  have x0 : 0 < x := by positivity
  have x1 : slope r * x ≤ ε / 2 := by
    have : x ≤ ε / (2 * slope r) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have x2 : x ≤ gap r / 4 := min_le_right _ _
  set γ := z + x with hγ
  have γ0 : 0 < γ := by positivity
  have γ2 : γ ≤ gap r / 2 := by linarith
  obtain ⟨β1, inv⟩ := cap_inv r3' γ0 (by linarith)
  set α := min (x / (2 * k)) (1 / 2) with hα
  have α0 : 0 < α := by positivity
  have α1 : k * α ≤ x / 2 := by
    have : α ≤ x / (2 * k) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set θ := max (1 - ε / 2) (1 / 2) with hθ
  have θ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have θ1 : θ < 1 := max_lt (by linarith) (by norm_num)
  obtain ⟨η, η0, N₁, key⟩ := lower (k := k) (δ := 3 / 5) (D := 2 * (2 * top r)) (θ := θ) (α := α)
    (by norm_num) (by norm_num) (by positivity) θ0 θ1 α0
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (2 * k / x)
  refine ⟨max N₁ (max N₂ (4 * k)), ?_⟩
  intro V _ _ E N hN hV uni deg
  have n1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have n2 : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have n3 : 4 * k ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have large : 4 * k ^ 2 ≤ Fintype.card V := by
    rw [hV]
    calc 4 * k ^ 2 = k * (4 * k) := by ring
      _ ≤ k * N := Nat.mul_le_mul_left k n3
  have kk : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have kn : k ≤ Fintype.card V := by omega
  have N0 : 0 < N := by omega
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  have V0 : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hx1 : (k : ℝ) ^ 2 / Fintype.card V ≤ x / 2 := by
    have h : 2 * k / x ≤ (N : ℝ) := hN₂.trans (by exact_mod_cast n2)
    rw [div_le_iff₀ x0] at h
    rw [hV, div_le_iff₀ (by positivity)]
    push_cast
    have := mul_le_mul_of_nonneg_left h k0'.le
    linarith
  have sup := supply_end (blk := blocks hr) (blocks_card hr hd) k0 hdk r3 E uni p1 deg
    large (min_le_right _ _) (α := α) (x := x) (γ := γ) (by linarith) (by linarith) γ0 γ2
    (by linarith) η0
  have main := key (Edge (k := k) E) N _ (fun y hy => hy.1) n1 hV (fun v => ?_) sup β1
  · refine ⟨θ / cap r γ, by positivity, ?_, main⟩
    have h2 : 1 - ε / 2 ≤ θ := le_max_left _ _
    have h3 : 0 < 1 / cap r γ := by positivity
    have h4 : 1 / cap r γ ≤ 1 := by rw [div_le_one (by linarith)]; exact β1
    rw [div_eq_mul_one_div θ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 h3.le)
    have h5 : 1 / cap r γ * (ε / 2) ≤ 1 * (ε / 2) :=
      mul_le_mul_of_nonneg_right h4 (by linarith)
    have h6 : slope r * γ = slope r * z + slope r * x := by rw [hγ]; ring
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_right (by linarith) ?_) (first_deg E uni hdk hd kn p1 deg
      (hx1.trans (by linarith : x / 2 ≤ x)) (by linarith) v)
    unfold slice; positivity

end words
end DenseMatchings

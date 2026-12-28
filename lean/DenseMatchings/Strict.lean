import DenseMatchings.Law

/-! The flat law in the strict range `r (1 - p) < 1`. -/
noncomputable section
open Finset
namespace DenseMatchings

variable {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ} {blk : Fin k → Fin r}
variable {Leg : (Fin k → V) → Prop} [DecidablePred Leg]

/-- second moment bound of the coupling for degree `p` and density `ρ` -/
def cost (r p ρ : ℝ) : ℝ :=
  (1 - r * (1 - p) + r * (1 - ρ)) / (1 - r * (1 - p) + (r - 1) * (1 - ρ))

theorem cost_mono {r B e e' : ℝ} (hr : 1 ≤ r) (hB : r * B < 1) (h0 : 0 ≤ e) (h : e ≤ e') :
    (1 - r * B + r * e) / (1 - r * B + (r - 1) * e) ≤
      (1 - r * B + r * e') / (1 - r * B + (r - 1) * e') := by
  have a : 0 ≤ (r - 1) * e := mul_nonneg (by linarith) h0
  have b : 0 ≤ (r - 1) * e' := mul_nonneg (by linarith) (h0.trans h)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hB.le) (sub_nonneg.mpr h)]

section cells
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*} [∀ i, Fintype (A i)]
  [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]

theorem unif_cell (i : I) (a : A i) :
    unif (∀ i, A i) (fun x => if x i = a then 1 else 0) = 1 / Fintype.card (A i) := by
  rw [unif_coord i (fun b => if b = a then (1 : ℝ) else 0), unif_apply]
  simp

theorem unif_cell_pair {i j : I} (h : i ≠ j) (a : A i) (b : A j) :
    unif (∀ i, A i) (fun x => (if x i = a then 1 else 0) * if x j = b then 1 else 0) =
      1 / Fintype.card (A i) * (1 / Fintype.card (A j)) := by
  rw [unif_pair h (fun c => if c = a then (1 : ℝ) else 0) (fun c => if c = b then (1 : ℝ) else 0),
    unif_apply, unif_apply]
  simp

/-- The coupling lemma for the uniform law on a finite product. -/
theorem coupled {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {A : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)]
    (W : (∀ i, A i) → ℝ) (B : ℝ) (w : 0 ≤ W) (w' : W ≤ 1)
    (load : ∀ i a, unif (∀ i, A i) (fun x => (if x i = a then 1 else 0) * W x) ≤
      B * (1 / Fintype.card (A i))) (small : Fintype.card I * B < 1) :
    ∃ g : (∀ i, A i) → ℝ, 0 ≤ g ∧ (∀ x, g x ≤ Fintype.card I / (1 - B)) ∧
      unif (∀ i, A i) (fun x => (1 - W x) * g x) = 1 ∧
      (∀ i s, unif (∀ i, A i) (fun x => (1 - W x) * g x * if x i = s then 1 else 0) =
        1 / Fintype.card (A i)) ∧
      unif (∀ i, A i) (fun x => (1 - W x) * g x * ((1 - W x) * g x)) ≤
        (1 - Fintype.card I * B + Fintype.card I * unif (∀ i, A i) W) /
          (1 - Fintype.card I * B + (Fintype.card I - 1) * unif (∀ i, A i) W) := by
  have cellE (i : I) (s : A i) :
      unif (∀ i, A i) (Coupling.cell (fun i (x : ∀ i, A i) => x i) i s) =
        1 / Fintype.card (A i) := unif_cell i s
  obtain ⟨g, g0, gC, hg⟩ := Coupling.fibers (unif (∀ i, A i))
    (fun i (x : ∀ i, A i) => x i) unif_mono unif_one
    (fun i s => by rw [cellE]; positivity)
    (fun i j h a b => by
      rw [cellE, cellE]
      exact unif_cell_pair h a b)
    W B w w' (fun i s => by rw [cellE]; exact load i s) small
  obtain ⟨f0, f1, fm, f2⟩ := hg _ rfl
  refine ⟨g, g0, gC, f1, fun i s => ?_, f2⟩
  rw [← cellE, ← fm]
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Coupling.cell]
  ring

end cells

theorem sum_fibers : ∑ i, Fintype.card (Fib blk i) = k := by
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv blk), Fintype.card_fin]

omit [DecidableEq V] in
/-- number of lists on the other blocks -/
theorem lists_div_le (i : Fin r) [Nonempty (Fib blk i ↪ V)] :
    (Fintype.card (Lists blk V) : ℝ) / Fintype.card (Fib blk i ↪ V) ≤
      (Fintype.card V : ℝ) ^ (k - Fintype.card (Fib blk i)) := by
  have p0 : (0 : ℝ) < Fintype.card (Fib blk i ↪ V) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ p0, Fintype.card_pi, ← mul_prod_erase univ _ (mem_univ i)]
  push_cast
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ p0.le
  have e : k - Fintype.card (Fib blk i) = ∑ j ∈ univ.erase i, Fintype.card (Fib blk j) := by
    have := sum_fibers (blk := blk)
    rw [← add_sum_erase univ _ (mem_univ i)] at this
    omega
  rw [e, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => ?_
  rw [Fintype.card_embedding_eq]
  exact_mod_cast Nat.descFactorial_le_pow _ _

omit [DecidableEq V] in
theorem glue_count (inj : ∀ y, Leg y → Function.Injective y) (P : (Fin k → V) → Prop)
    [DecidablePred P] :
    (univ.filter fun x : Lists blk V => Leg (glue x) ∧ P (glue x)).card =
      (univ.filter fun y : Fin k → V => Leg y ∧ P y).card := by
  refine card_bij (fun x _ => glue x) (fun x hx => by simpa using hx)
    (fun x _ x' _ h => glue_injective h) fun y hy => ?_
  have hy' : Leg y ∧ P y := by simpa using hy
  exact ⟨cut ⟨y, inj y hy'.1⟩, by simpa [glue_cut] using hy', rfl⟩

omit [DecidableEq V] in
theorem fib_nonempty (kn : k ≤ Fintype.card V) (i : Fin r) : Nonempty (Fib blk i ↪ V) := by
  refine Function.Embedding.nonempty_of_card_le (le_trans ?_ kn)
  simpa using Fintype.card_subtype_le (fun a : Fin k => blk a = i)

/-- indicator of illegal lists -/
def bad (Leg : (Fin k → V) → Prop) [DecidablePred Leg] (x : Lists blk V) : ℝ :=
  if Leg (glue x) then 0 else 1

omit [Fintype V] [DecidableEq V] in
theorem bad_nonneg : (0 : Lists blk V → ℝ) ≤ bad Leg := fun x => by
  unfold bad; split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
theorem bad_le_one : (bad Leg : Lists blk V → ℝ) ≤ 1 := fun x => by
  unfold bad; split_ifs <;> simp

theorem load_le (inj : ∀ y, Leg y → Function.Injective y) (kn : k ≤ Fintype.card V) {p : ℝ}
    (p0 : 0 < p) (i : Fin r) (s : Fib blk i ↪ V)
    (deg : p * (Fintype.card V : ℝ) ^ (k - Fintype.card (Fib blk i)) ≤
      (univ.filter fun y : Fin k → V => Leg y ∧ ∀ a : Fib blk i, y a = s a).card) :
    unif (Lists blk V) (fun x => (if x i = s then 1 else 0) * bad Leg x) ≤
      (1 - p) * (1 / Fintype.card (Fib blk i ↪ V)) := by
  have em := fib_nonempty (V := V) (blk := blk) kn
  have L0 : (0 : ℝ) < Fintype.card (Lists blk V) := by exact_mod_cast Fintype.card_pos
  have A0 : (0 : ℝ) < Fintype.card (Fib blk i ↪ V) := by exact_mod_cast Fintype.card_pos
  have e : (fun x : Lists blk V => (if x i = s then (1 : ℝ) else 0) * bad Leg x) =
      (fun x => if x i = s then 1 else 0) -
        fun x => if Leg (glue x) ∧ ∀ a : Fib blk i, glue x a = s a then 1 else 0 := by
    funext x
    simp only [Pi.sub_apply, bad]
    have : (∀ a : Fib blk i, glue x a = s a) ↔ x i = s := by
      constructor
      · intro h; ext a; rw [← glue_apply]; exact h a
      · rintro rfl a; exact glue_apply x a
    simp only [this]
    by_cases h1 : x i = s <;> by_cases h2 : Leg (glue x) <;> simp [h1, h2]
  rw [e, map_sub, unif_cell]
  have : p * (1 / Fintype.card (Fib blk i ↪ V)) ≤ unif (Lists blk V)
      (fun x => if Leg (glue x) ∧ ∀ a : Fib blk i, glue x a = s a then 1 else 0) := by
    rw [unif_apply, sum_boole, glue_count inj (fun y => ∀ a : Fib blk i, y a = s a),
      le_div_iff₀ L0]
    refine le_trans ?_ deg
    have := mul_le_mul_of_nonneg_left (lists_div_le (V := V) (blk := blk) i) p0.le
    calc p * (1 / Fintype.card (Fib blk i ↪ V)) * Fintype.card (Lists blk V)
        = p * (Fintype.card (Lists blk V) / Fintype.card (Fib blk i ↪ V)) := by ring
      _ ≤ _ := this
  linarith

omit [DecidableEq V] in
theorem mean_le (inj : ∀ y, Leg y → Function.Injective y) (kn : k ≤ Fintype.card V) {ρ : ℝ}
    (dens : ρ * (Fintype.card V : ℝ) ^ k ≤ (univ.filter fun y : Fin k → V => Leg y).card) :
    unif (Lists blk V) (bad Leg) ≤ 1 - ρ := by
  have em := fib_nonempty (V := V) (blk := blk) kn
  have L0 : (0 : ℝ) < Fintype.card (Lists blk V) := by exact_mod_cast Fintype.card_pos
  have : (bad Leg : Lists blk V → ℝ) =
      1 - fun x => if Leg (glue x) ∧ True then (1 : ℝ) else 0 := by
    funext x; simp only [bad, Pi.sub_apply, Pi.one_apply]; split_ifs <;> simp_all
  rw [this, map_sub, unif_one, unif_apply, sum_boole, glue_count inj (fun _ => True)]
  have L1 : (Fintype.card (Lists blk V) : ℝ) ≤ (Fintype.card V : ℝ) ^ k := by
    have := Fintype.card_le_of_injective (glue (blk := blk) (V := V)) glue_injective
    simpa using (show (Fintype.card (Lists blk V) : ℝ) ≤ (Fintype.card (Fin k → V) : ℝ) by
      exact_mod_cast this)
  have : ρ ≤ ((univ.filter fun y : Fin k → V => Leg y ∧ True).card : ℝ) /
      Fintype.card (Lists blk V) := by
    rw [le_div_iff₀ L0]
    simp only [and_true]
    by_cases h : 0 ≤ ρ
    · exact (mul_le_mul_of_nonneg_left L1 h).trans dens
    · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le L0.le).trans (Nat.cast_nonneg _)
  linarith

theorem strict_law (inj : ∀ y, Leg y → Function.Injective y) (k0 : 0 < k)
    {N p ρ : ℝ} (N0 : 0 < N) (hV : (Fintype.card V : ℝ) = k * N)
    (large : 2 * k ^ 2 ≤ Fintype.card V) (p0 : 0 < p) (hr : r * (1 - p) < 1)
    (deg : ∀ i (s : Fib blk i ↪ V), p * (Fintype.card V : ℝ) ^ (k - Fintype.card (Fib blk i)) ≤
      (univ.filter fun y : Fin k → V => Leg y ∧ ∀ a : Fib blk i, y a = s a).card)
    (dens : ρ * (Fintype.card V : ℝ) ^ k ≤ (univ.filter fun y : Fin k → V => Leg y).card) :
    ∃ w : (Fin k → V) → ℝ, Flat (edge Leg) w k N 0 (2 * (r / p)) ∧
      (Fintype.card V).descFactorial k * energy (edge Leg) w ≤ cost r p ρ := by
  have kn : k ≤ Fintype.card V := by nlinarith [Nat.le_self_pow (two_ne_zero) k]
  have em := fib_nonempty (V := V) (blk := blk) kn
  have rn : Nonempty (Fin r) := ⟨blk ⟨0, k0⟩⟩
  have r1 : (1 : ℝ) ≤ r := by
    have : 0 < r := Fin.pos_iff_nonempty.mpr rn
    exact_mod_cast this
  obtain ⟨g, g0, gC, f1, fm, f2⟩ := coupled (A := fun i => Fib blk i ↪ V) (bad Leg) (1 - p)
    bad_nonneg bad_le_one (fun i s => load_le inj kn p0 i s (deg i s)) (by simpa using hr)
  rw [Fintype.card_fin] at gC f2
  have bd : (r : ℝ) / (1 - (1 - p)) = r / p := by congr 1; ring
  have b0 (x : Lists blk V) : 0 ≤ bad Leg x := bad_nonneg x
  have b1 (x : Lists blk V) : bad Leg x ≤ 1 := bad_le_one x
  have main := flat_of_density (η := 0) inj k0 N0 hV large (fun x => (1 - bad Leg x) * g x)
    (fun x => mul_nonneg (sub_nonneg.mpr (b1 x)) (g0 x)) (C := r / p) (fun x => by
      have h1 := gC x
      rw [bd] at h1
      calc (1 - bad Leg x) * g x ≤ 1 * g x :=
            mul_le_mul_of_nonneg_right (by linarith [b0 x]) (g0 x)
        _ ≤ _ := by linarith)
    (by positivity) (fun x h => by simp [bad, h]) f1
    fun i s => by rw [fm]; simp
  refine ⟨push _, main.1, main.2.trans (f2.trans ?_)⟩
  have e0 : 0 ≤ unif (Lists blk V) (bad Leg) := by
    rw [← map_zero (unif (Lists blk V))]; exact unif_mono bad_nonneg
  exact cost_mono r1 hr e0 (mean_le inj kn dens)

end DenseMatchings

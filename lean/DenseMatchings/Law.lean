import DenseMatchings.Blocks

/-! A density on lists with nearly uniform marginals gives a flat law on legal words. -/
noncomputable section
open Finset
namespace DenseMatchings

variable {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ} {blk : Fin k → Fin r}
variable {Leg : (Fin k → V) → Prop} [DecidablePred Leg]

theorem flat_of_density (inj : ∀ y, Leg y → Function.Injective y) (k0 : 0 < k)
    {N η C : ℝ} (N0 : 0 < N) (hV : (Fintype.card V : ℝ) = k * N) (large : 2 * k ^ 2 ≤ Fintype.card V)
    (f : Lists blk V → ℝ) (f0 : 0 ≤ f) (fC : ∀ x, f x ≤ C) (C0 : 0 ≤ C)
    (ill : ∀ x, ¬Leg (glue x) → f x = 0) (one : unif (Lists blk V) f = 1)
    (marg : ∀ i s, |unif (Lists blk V) (fun x => f x * if x i = s then 1 else 0) -
      1 / Fintype.card (Fib blk i ↪ V)| ≤ η / Fintype.card (Fib blk i ↪ V)) :
    Flat (edge Leg) (push f) k N η (2 * C) ∧
      (Fintype.card V).descFactorial k * energy (edge Leg) (push f) ≤
        unif (Lists blk V) (fun x => f x * f x) := by
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  have n0 : (0 : ℝ) < Fintype.card V := by rw [hV]; positivity
  have n0' : 0 < Fintype.card V := by exact_mod_cast n0
  have kn : k ≤ Fintype.card V := by nlinarith [Nat.le_self_pow (two_ne_zero) k]
  have em (i : Fin r) : Nonempty (Fib blk i ↪ V) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    refine le_trans ?_ kn
    simpa using Fintype.card_subtype_le (fun a : Fin k => blk a = i)
  have L0 : (0 : ℝ) < Fintype.card (Lists blk V) := by exact_mod_cast Fintype.card_pos
  have w0 := push_nonneg f0
  have total : ∑ y, push f y = 1 := by
    have := push_sum f (fun _ => 1)
    simpa [one] using this
  -- one position
  have pos (a : Fin k) (v : V) :
      |∑ y, push f y * (if y a = v then 1 else 0) - 1 / Fintype.card V| ≤ η / Fintype.card V := by
    rw [push_sum]
    have e1 (x : Lists blk V) : f x * (if glue x a = v then 1 else 0) =
        ∑ s : Fib blk (blk a) ↪ V, (if s ⟨a, rfl⟩ = v then 1 else 0) *
          (f x * if x (blk a) = s then 1 else 0) := by
      have : (if glue x a = v then (1 : ℝ) else 0) =
          if x (blk a) ⟨a, rfl⟩ = v then 1 else 0 := rfl
      rw [this]
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp
    have e2 : unif (Lists blk V) (fun x => f x * (if glue x a = v then 1 else 0)) =
        ∑ s : Fib blk (blk a) ↪ V, (if s ⟨a, rfl⟩ = v then 1 else 0) *
          unif (Lists blk V) (fun x => f x * if x (blk a) = s then 1 else 0) := by
      have : (fun x => f x * (if glue x a = v then (1 : ℝ) else 0)) =
          ∑ s : Fib blk (blk a) ↪ V, (if s ⟨a, rfl⟩ = v then (1 : ℝ) else 0) •
            (fun x : Lists blk V => f x * if x (blk a) = s then 1 else 0) := by
        funext x; rw [e1]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [this, map_sum]
      exact sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]
    have e3 := unif_embedding (B := Fib blk (blk a)) (V := V) ⟨a, rfl⟩ v
    rw [unif_apply] at e3
    set m : ℝ := (Fintype.card (Fib blk (blk a) ↪ V) : ℝ) with hm
    rw [e2]
    have e4 : ∑ s : Fib blk (blk a) ↪ V, (if s ⟨a, rfl⟩ = v then (1 : ℝ) else 0) *
          unif (Lists blk V) (fun x => f x * if x (blk a) = s then 1 else 0) -
            1 / Fintype.card V =
        ∑ s : Fib blk (blk a) ↪ V, (if s ⟨a, rfl⟩ = v then (1 : ℝ) else 0) *
          (unif (Lists blk V) (fun x => f x * if x (blk a) = s then 1 else 0) - 1 / m) := by
      rw [← e3, sum_div]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun s _ => by ring
    rw [e4]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s : Fib blk (blk a) ↪ V, |(if s ⟨a, rfl⟩ = v then (1 : ℝ) else 0) *
          (unif (Lists blk V) (fun x => f x * if x (blk a) = s then 1 else 0) - 1 / m)|
        ≤ ∑ s : Fib blk (blk a) ↪ V, (if s ⟨a, rfl⟩ = v then (1 : ℝ) else 0) * (η / m) := by
          refine sum_le_sum fun s _ => ?_
          rw [abs_mul]
          split_ifs
          · rw [abs_one, one_mul, one_mul]; exact marg _ s
          · simp
      _ = η * ((∑ s : Fib blk (blk a) ↪ V, if s ⟨a, rfl⟩ = v then (1 : ℝ) else 0) / m) := by
          rw [← sum_mul]; ring
      _ = η / Fintype.card V := by rw [e3]; ring
  -- two positions
  have two (a b : Fin k) (hab : a ≠ b) (u v : V) :
      ∑ y, push f y * (if y a = u ∧ y b = v then 1 else 0) ≤ 2 * C / Fintype.card V ^ 2 := by
    rw [push_sum]
    have h1 : unif (Lists blk V) (fun x => f x * (if glue x a = u ∧ glue x b = v then 1 else 0)) ≤
        C * ((univ.filter fun y : Fin k → V => y a = u ∧ y b = v).card : ℝ) /
          Fintype.card (Lists blk V) := by
      rw [unif_apply]
      refine div_le_div_of_nonneg_right ?_ L0.le
      calc ∑ x : Lists blk V, f x * (if glue x a = u ∧ glue x b = v then 1 else 0)
          ≤ ∑ x : Lists blk V, C * (if glue x a = u ∧ glue x b = v then 1 else 0) :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (fC x) (by split_ifs <;> norm_num)
        _ = C * ((univ.filter fun x : Lists blk V => glue x a = u ∧ glue x b = v).card : ℝ) := by
            rw [← mul_sum, sum_boole]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ C0
            norm_cast
            refine card_le_card_of_injOn glue (fun x hx => ?_) (glue_injective.injOn)
            simpa using hx
    refine h1.trans ?_
    have h2 := card_two hab u v
    have h3 := falling_half large n0'
    have h4 : ((Fintype.card V).descFactorial k : ℝ) ≤ Fintype.card (Lists blk V) := by
      exact_mod_cast card_lists_ge
    rw [div_le_div_iff₀ L0 (by positivity)]
    calc C * ((univ.filter fun y : Fin k → V => y a = u ∧ y b = v).card : ℝ) *
          Fintype.card V ^ 2 = C * (Fintype.card V : ℝ) ^ k := by rw [mul_assoc, h2]
      _ ≤ C * (2 * Fintype.card (Lists blk V)) :=
          mul_le_mul_of_nonneg_left (h3.trans (by linarith)) C0
      _ = _ := by ring
  have memb (y : Fin k → V) (hy : Leg y) (v : V) :
      (if v ∈ edge Leg y then (1 : ℝ) else 0) = ∑ a, if y a = v then 1 else 0 := by
    unfold edge
    rw [ite_eq_left hy]
    by_cases h : v ∈ univ.image y
    · obtain ⟨a, _, rfl⟩ := mem_image.mp h
      rw [ite_eq_left h]
      simp [(inj y hy).eq_iff]
    · rw [ite_eq_right h]
      symm
      refine sum_eq_zero fun a _ => ite_eq_right fun q => h ?_
      exact mem_image.mpr ⟨a, mem_univ _, q⟩
  have zero (y : Fin k → V) (hy : ¬Leg y) : push f y = 0 := push_illegal ill hy
  refine ⟨⟨w0, total, fun y => ?_, fun v => ?_, fun u v huv => ?_⟩, ?_⟩
  · unfold edge
    by_cases h : Leg y
    · right
      rw [ite_eq_left h, card_image_of_injective _ (inj y h), card_univ, Fintype.card_fin]
    · left; exact ite_eq_right h
  · have e : ∑ y with v ∈ edge Leg y, push f y =
        ∑ a : Fin k, ∑ y, push f y * if y a = v then 1 else 0 := by
      rw [sum_comm, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : Leg y
      · rw [← mul_sum, ← memb y h v]; split_ifs <;> simp
      · simp [zero y h]
    rw [e]
    have : ∑ a : Fin k, ∑ y, push f y * (if y a = v then 1 else 0) - 1 / N =
        ∑ a : Fin k, (∑ y, push f y * (if y a = v then 1 else 0) - 1 / Fintype.card V) := by
      rw [sum_sub_distrib]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hV]
      congr 1; field_simp
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => pos a v).trans (le_of_eq ?_))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hV]
    field_simp
  · have e : ∑ y with u ∈ edge Leg y ∧ v ∈ edge Leg y, push f y ≤
        ∑ a : Fin k, ∑ b : Fin k, if a = b then 0 else
          ∑ y, push f y * if y a = u ∧ y b = v then 1 else 0 := by
      have e1 : ∑ a : Fin k, ∑ b : Fin k, (if a = b then 0 else
          ∑ y, push f y * if y a = u ∧ y b = v then (1 : ℝ) else 0) =
          ∑ y, push f y * ∑ a : Fin k, ∑ b : Fin k,
            if a = b then 0 else if y a = u ∧ y b = v then (1 : ℝ) else 0 := by
        simp only [mul_sum]
        rw [sum_comm]
        conv_rhs => rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        split_ifs with h
        · simp
        · rfl
      rw [e1, sum_filter]
      refine sum_le_sum fun y _ => ?_
      by_cases h : Leg y
      · split_ifs with q
        · refine le_mul_of_one_le_right (w0 y) ?_
          obtain ⟨q1, q2⟩ := q
          unfold edge at q1 q2
          rw [ite_eq_left h] at q1 q2
          obtain ⟨a, _, ha⟩ := mem_image.mp q1
          obtain ⟨b, _, hb⟩ := mem_image.mp q2
          have ab : a ≠ b := by rintro rfl; exact huv (ha.symm.trans hb)
          have nn (a b : Fin k) : (0 : ℝ) ≤
              if a = b then 0 else if y a = u ∧ y b = v then (1 : ℝ) else 0 := by
            split_ifs <;> norm_num
          refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun b _ => nn a b)
            (mem_univ a))
          refine le_trans ?_ (single_le_sum (fun b _ => nn a b) (mem_univ b))
          rw [ite_eq_right ab, ite_eq_left ⟨ha, hb⟩]
        · refine mul_nonneg (w0 y) (sum_nonneg fun a _ => sum_nonneg fun b _ => ?_)
          split_ifs <;> norm_num
      · simp [zero y h]
    refine e.trans ?_
    calc ∑ a : Fin k, ∑ b : Fin k, (if a = b then 0 else
          ∑ y, push f y * if y a = u ∧ y b = v then (1 : ℝ) else 0)
        ≤ ∑ _a : Fin k, ∑ _b : Fin k, 2 * C / (Fintype.card V : ℝ) ^ 2 := by
          refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
          split_ifs with h
          · positivity
          · exact two a b h u v
      _ = 2 * C / N ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hV]
          field_simp
  · have e : energy (edge Leg) (push f) ≤
        unif (Lists blk V) (fun x => f x * f x) / Fintype.card (Lists blk V) := by
      have h1 : energy (edge Leg) (push f) ≤ ∑ y, push f y * push f y := by
        unfold energy
        rw [sum_filter]
        refine sum_le_sum fun y _ => ?_
        split_ifs
        · rw [sq]
        · exact mul_self_nonneg _
      refine h1.trans (le_of_eq ?_)
      rw [push_sum, unif_apply, unif_apply]
      simp only [push_glue]
      rw [div_right_comm]
      congr 1
      rw [sum_div]
      exact sum_congr rfl fun x _ => by ring
    have h2 : ((Fintype.card V).descFactorial k : ℝ) ≤ Fintype.card (Lists blk V) := by
      exact_mod_cast card_lists_ge
    have h3 : 0 ≤ unif (Lists blk V) (fun x => f x * f x) / Fintype.card (Lists blk V) := by
      refine div_nonneg ?_ L0.le
      rw [unif_apply]
      exact div_nonneg (sum_nonneg fun x _ => mul_self_nonneg _) L0.le
    calc ((Fintype.card V).descFactorial k : ℝ) * energy (edge Leg) (push f)
        ≤ Fintype.card (Lists blk V) *
          (unif (Lists blk V) (fun x => f x * f x) / Fintype.card (Lists blk V)) :=
          mul_le_mul h2 e (sum_nonneg fun y _ => sq_nonneg _) L0.le
      _ = _ := by field_simp

end DenseMatchings

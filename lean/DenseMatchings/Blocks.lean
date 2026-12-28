import DenseMatchings.Rate
import Coupling

/-! Independent ordered lists on the blocks of `Fin k`, and the edge law of a density. -/
noncomputable section
open Finset
namespace DenseMatchings

/-- uniform average on a finite type -/
def unif (Ω : Type*) [Fintype Ω] : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun h := (∑ x, h x) / Fintype.card Ω
  map_add' f h := by simp only [Pi.add_apply, sum_add_distrib, add_div]
  map_smul' c h := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply, mul_div_assoc]

theorem unif_apply {Ω : Type*} [Fintype Ω] (h : Ω → ℝ) :
    unif Ω h = (∑ x, h x) / Fintype.card Ω := rfl

theorem unif_mono {Ω : Type*} [Fintype Ω] : Monotone (unif Ω) := fun _ _ h =>
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem unif_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] : unif Ω 1 = 1 := by
  simp [unif_apply]

section product
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*} [∀ i, Fintype (A i)]
  [∀ i, Nonempty (A i)]

omit [∀ i, Nonempty (A i)] in
theorem unif_prod (f : ∀ i, A i → ℝ) :
    unif (∀ i, A i) (fun x => ∏ i, f i (x i)) = ∏ i, unif (A i) (f i) := by
  simp only [unif_apply, prod_div_distrib, Fintype.card_pi, Nat.cast_prod, Fintype.prod_sum]

theorem unif_coord (i : I) (φ : A i → ℝ) :
    unif (∀ i, A i) (fun x => φ (x i)) = unif (A i) φ := by
  have := unif_prod (Function.update (fun l (_ : A l) => (1 : ℝ)) i φ)
  rw [Fintype.prod_eq_single i (fun l hl => by
    rw [Function.update_of_ne hl]; exact unif_one), Function.update_self] at this
  rw [← this]
  congr 1
  funext x
  rw [Fintype.prod_eq_single i (fun l hl => by rw [Function.update_of_ne hl]),
    Function.update_self]

theorem unif_pair {i j : I} (h : i ≠ j) (φ : A i → ℝ) (ψ : A j → ℝ) :
    unif (∀ i, A i) (fun x => φ (x i) * ψ (x j)) = unif (A i) φ * unif (A j) ψ := by
  have := unif_prod (Function.update (Function.update (fun l (_ : A l) => (1 : ℝ)) i φ) j ψ)
  rw [Fintype.prod_eq_mul i j h (fun l hl => by
    rw [Function.update_of_ne hl.2, Function.update_of_ne hl.1]; exact unif_one),
    Function.update_self, Function.update_of_ne h, Function.update_self] at this
  rw [← this]
  congr 1
  funext x
  rw [Fintype.prod_eq_mul i j h (fun l hl => by
    rw [Function.update_of_ne hl.2, Function.update_of_ne hl.1]),
    Function.update_self, Function.update_of_ne h, Function.update_self]

end product

/-- Each value of a coordinate of a random injection is equally likely. -/
theorem unif_embedding {B V : Type*} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V]
    [Nonempty (B ↪ V)] (b : B) (v : V) :
    unif (B ↪ V) (fun s => if s b = v then 1 else 0) = 1 / Fintype.card V := by
  have same (v' : V) : unif (B ↪ V) (fun s => if s b = v then 1 else 0) =
      unif (B ↪ V) (fun s => if s b = v' then 1 else 0) := by
    rw [unif_apply, unif_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl B) (Equiv.swap v v')) _ _ fun s => ?_
    have : (Equiv.embeddingCongr (Equiv.refl B) (Equiv.swap v v') s) b =
        Equiv.swap v v' (s b) := rfl
    rw [this]
    have e : (Equiv.swap v v' (s b) = v') ↔ s b = v := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    simp only [e]
  have total : ∑ v' : V, unif (B ↪ V) (fun s => if s b = v' then 1 else 0) = 1 := by
    rw [← map_sum]
    refine Eq.trans ?_ (unif_one (Ω := B ↪ V))
    congr 1
    funext s
    simp
  simp only [← same, sum_const, card_univ, nsmul_eq_mul] at total
  have V0 : (Fintype.card V : ℝ) ≠ 0 := by
    rintro h; rw [h, zero_mul] at total; exact zero_ne_one total
  field_simp
  linarith

variable {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ} (blk : Fin k → Fin r)

/-- positions of a block -/
abbrev Fib (i : Fin r) := {a : Fin k // blk a = i}

/-- independent injective lists on the blocks -/
abbrev Lists (V : Type) := ∀ i : Fin r, Fib blk i ↪ V

variable {blk}

/-- the word formed by the lists -/
def glue (x : Lists blk V) : Fin k → V := fun a => x (blk a) ⟨a, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem glue_apply (x : Lists blk V) {i : Fin r} (a : Fib blk i) : glue x a = x i a := by
  obtain ⟨a, rfl⟩ := a; rfl

omit [Fintype V] [DecidableEq V] in
theorem glue_injective : Function.Injective (glue (blk := blk) (V := V)) := by
  intro x x' h
  funext i
  ext a
  rw [← glue_apply x a, ← glue_apply x' a, h]

/-- restriction of an injective word to the blocks -/
def cut (y : Fin k ↪ V) : Lists blk V := fun _ => (Function.Embedding.subtype _).trans y

omit [Fintype V] [DecidableEq V] in
theorem glue_cut (y : Fin k ↪ V) : glue (blk := blk) (cut y) = y := rfl

omit [DecidableEq V] in
theorem card_lists_ge : (Fintype.card V).descFactorial k ≤ Fintype.card (Lists blk V) := by
  have := Fintype.card_le_of_injective (cut (blk := blk) (V := V)) (fun y y' h => by
    have := congrArg glue h
    rw [glue_cut, glue_cut] at this
    exact DFunLike.coe_injective this)
  simpa [Fintype.card_embedding_eq] using this

/-- the vertex set of a legal word, empty for other words -/
def edge (Leg : (Fin k → V) → Prop) [DecidablePred Leg] (y : Fin k → V) : Finset V :=
  if Leg y then univ.image y else ∅

/-- image law of a density on lists -/
def push (f : Lists blk V → ℝ) (y : Fin k → V) : ℝ :=
  ∑ x, if glue x = y then f x / Fintype.card (Lists blk V) else 0

theorem push_sum (f : Lists blk V → ℝ) (φ : (Fin k → V) → ℝ) :
    ∑ y, push f y * φ y = unif (Lists blk V) (fun x => f x * φ (glue x)) := by
  unfold push
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm, unif_apply, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq univ (glue x) (fun y => f x / Fintype.card (Lists blk V) * φ y)]
  simp only [mem_univ, ite_true]
  ring

theorem push_glue (f : Lists blk V → ℝ) (x : Lists blk V) :
    push f (glue x) = f x / Fintype.card (Lists blk V) := by
  unfold push
  simp [glue_injective.eq_iff]

theorem push_nonneg {f : Lists blk V → ℝ} (h : 0 ≤ f) : 0 ≤ push f := fun y =>
  sum_nonneg fun x _ => by
    split_ifs
    · exact div_nonneg (h x) (Nat.cast_nonneg _)
    · exact le_rfl

theorem push_illegal {Leg : (Fin k → V) → Prop} {f : Lists blk V → ℝ}
    (h : ∀ x, ¬Leg (glue x) → f x = 0) {y : Fin k → V} (hy : ¬Leg y) : push f y = 0 :=
  sum_eq_zero fun x _ => by
    split_ifs with e
    · rw [h x (e ▸ hy), zero_div]
    · rfl

theorem card_two {a b : Fin k} (hab : a ≠ b) (u v : V) :
    ((univ.filter fun y : Fin k → V => y a = u ∧ y b = v).card : ℝ) * Fintype.card V ^ 2 =
      Fintype.card V ^ k := by
  have e : (univ.filter fun y : Fin k → V => y a = u ∧ y b = v) =
      Fintype.piFinset (fun c => if c = a then {u} else if c = b then {v} else univ) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨rfl, rfl⟩ c
      split_ifs with h1 h2
      · simp [h1]
      · simp [h2]
      · exact mem_univ _
    · intro h
      refine ⟨by simpa using h a, ?_⟩
      have := h b
      simpa [hab.symm] using this
  rw [e, Fintype.card_piFinset]
  have c (c : Fin k) : ((if c = a then {u} else if c = b then {v} else univ : Finset V).card) =
      if c = a then 1 else if c = b then 1 else Fintype.card V := by
    split_ifs <;> simp
  simp only [c]
  have p : (∏ c : Fin k, if c = a then 1 else if c = b then 1 else Fintype.card V) =
      Fintype.card V ^ (k - 2) := by
    rw [prod_ite, prod_ite, prod_const_one, prod_const_one, one_mul, one_mul, prod_const]
    congr 1
    have : (univ.filter fun c : Fin k => ¬c = a).filter (fun c => ¬c = b) = univ \ {a, b} := by
      ext c; simp
    rw [this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hab]
  rw [p, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_pow, ← pow_add]
  have : 2 ≤ k := by
    have h1 := a.2; have h2 := b.2
    have : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
    omega
  rw [Nat.sub_add_cancel this]

theorem falling_half {n k : ℕ} (h : 2 * k ^ 2 ≤ n) (hn : 0 < n) :
    (n : ℝ) ^ k ≤ 2 * n.descFactorial k := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have kn : k ≤ n := by nlinarith [Nat.zero_le k, Nat.le_self_pow (two_ne_zero) k]
  have h1 : (n - k : ℝ) ^ k ≤ n.descFactorial k := by
    have := Nat.pow_sub_le_descFactorial n k
    have h2 : ((n + 1 - k : ℕ) : ℝ) ^ k ≤ n.descFactorial k := by exact_mod_cast this
    refine le_trans (pow_le_pow_left₀ ?_ ?_ k) h2
    · rw [sub_nonneg]; exact_mod_cast kn
    · rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have h3 : 1 - (k : ℝ) * (k / n) ≤ (1 - k / n) ^ k := by
    have := one_add_mul_le_pow (a := -((k : ℝ) / n)) (by
      have : (k : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact_mod_cast kn
      linarith) k
    calc 1 - (k : ℝ) * (k / n) = 1 + k * -((k : ℝ) / n) := by ring
      _ ≤ _ := this
      _ = _ := by rw [← sub_eq_add_neg]
  have h4 : (k : ℝ) * (k / n) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ n0]
    have : ((2 * k ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h
    push_cast at this
    nlinarith
  have h5 : (n - k : ℝ) ^ k = n ^ k * (1 - k / n) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  rw [h5] at h1
  have : (n : ℝ) ^ k * (1 / 2) ≤ n ^ k * (1 - k / n) ^ k :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end DenseMatchings

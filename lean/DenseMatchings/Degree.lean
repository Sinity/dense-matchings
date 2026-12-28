import DenseMatchings.Strict

/-! From degrees of vertex sets to numbers of legal words with prescribed letters. -/
noncomputable section
open Finset
open scoped Classical
namespace DenseMatchings

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

/-- an ordered edge -/
def Edge (E : Finset (Finset V)) (y : Fin k → V) : Prop :=
  Function.Injective y ∧ univ.image y ∈ E

/-- legal words that agree with `f` on `B` -/
def extensions (Leg : (Fin k → V) → Prop) (B : Finset (Fin k)) (f : Fin k → V) :
    Finset (Fin k → V) :=
  univ.filter fun y => Leg y ∧ ∀ a ∈ B, y a = f a

theorem extensions_ge (E : Finset (Finset V)) (uni : ∀ A ∈ E, A.card = k) (B : Finset (Fin k))
    (f : Fin k → V) (hf : Set.InjOn f B) :
    (E.filter fun A => B.image f ⊆ A).card * (k - B.card).factorial ≤
      (extensions (Edge E) B f).card := by
  let P (A : Finset V) := {a : Fin k // a ∉ B} ≃ {v : V // v ∈ A \ B.image f}
  have cP (A : Finset V) (hA : A ∈ E.filter fun A => B.image f ⊆ A) :
      Fintype.card (P A) = (k - B.card).factorial := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hA
    have e1 : Fintype.card {a : Fin k // a ∉ B} = k - B.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    have e2 : Fintype.card {v : V // v ∈ A \ B.image f} = k - B.card := by
      rw [Fintype.card_coe, card_sdiff_of_subset h2, uni A h1, card_image_of_injOn hf]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (e1.trans e2.symm)), e1]
  let y (A : Finset V) (τ : P A) (a : Fin k) : V := if h : a ∈ B then f a else (τ ⟨a, h⟩).1
  have yB (A τ a) (h : a ∈ B) : y A τ a = f a := dite_eq_left h
  have yC (A τ a) (h : a ∉ B) : y A τ a = (τ ⟨a, h⟩).1 := dite_eq_right h
  have yinj (A : Finset V) (τ : P A) : Function.Injective (y A τ) := by
    intro a b hab
    by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
    · rw [yB A τ a ha, yB A τ b hb] at hab; exact hf ha hb hab
    · rw [yB A τ a ha, yC A τ b hb] at hab
      exact absurd (mem_image_of_mem f ha) (hab ▸ (mem_sdiff.mp (τ ⟨b, hb⟩).2).2)
    · rw [yC A τ a ha, yB A τ b hb] at hab
      exact absurd (mem_image_of_mem f hb) (hab ▸ (mem_sdiff.mp (τ ⟨a, ha⟩).2).2)
    · rw [yC A τ a ha, yC A τ b hb] at hab
      exact congrArg Subtype.val (τ.injective (Subtype.ext hab))
  have yim (A : Finset V) (hA : A ∈ E.filter fun A => B.image f ⊆ A) (τ : P A) :
      univ.image (y A τ) = A := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hA
    refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hv
      by_cases ha : a ∈ B
      · rw [yB A τ a ha]; exact h2 (mem_image_of_mem f ha)
      · rw [yC A τ a ha]; exact (mem_sdiff.mp (τ ⟨a, ha⟩).2).1
    · rw [card_image_of_injective _ (yinj A τ), card_univ, Fintype.card_fin, uni A h1]
  calc (E.filter fun A => B.image f ⊆ A).card * (k - B.card).factorial
      = ((E.filter fun A => B.image f ⊆ A).sigma fun A => (univ : Finset (P A))).card := by
        rw [card_sigma, sum_congr rfl fun A hA => by rw [card_univ, cP A hA], sum_const,
          smul_eq_mul]
    _ ≤ _ := by
        refine card_le_card_of_injOn (fun p => y p.1 p.2) (fun p hp => ?_) ?_
        · have hA := (mem_sigma.mp hp).1
          refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ⟨yinj _ _, ?_⟩, fun a ha => yB _ _ a ha⟩)
          rw [yim _ hA]
          exact (mem_filter.mp hA).1
        · rintro ⟨A, τ⟩ hp ⟨A', τ'⟩ hp' h
          simp only at h
          have hA : A = A' := by
            rw [← yim A (mem_sigma.mp hp).1 τ, ← yim A' (mem_sigma.mp hp').1 τ', h]
          subst hA
          congr 1
          ext ⟨a, ha⟩
          have := congrFun h a
          rwa [yC _ _ a ha, yC _ _ a ha] at this

/-- Degree conditions on `d` letters pass to fewer letters. -/
theorem extensions_deg (E : Finset (Finset V)) (uni : ∀ A ∈ E, A.card = k) {p : ℝ} {d : ℕ}
    (hd : d ≤ k) (hn : k ≤ Fintype.card V)
    (deg : ∀ S : Finset V, S.card = d → p * ((Fintype.card V - d).choose (k - d) : ℕ) ≤
      (E.filter fun A => S ⊆ A).card) (j : ℕ) :
    ∀ (c : ℕ) (B : Finset (Fin k)) (f : Fin k → V), c + j = d → B.card = c → Set.InjOn f B →
      p * ((Fintype.card V - c).descFactorial (k - c) : ℕ) ≤ (extensions (Edge E) B f).card := by
  induction j with
  | zero =>
      intro c B f hc hB hf
      obtain rfl : c = d := by omega
      have h1 := deg (B.image f) (by rw [card_image_of_injOn hf, hB])
      have h2 := (Nat.cast_le (α := ℝ)).mpr (extensions_ge E uni B f hf)
      push_cast at h2
      refine le_trans ?_ h2
      rw [Nat.descFactorial_eq_factorial_mul_choose, hB]
      push_cast
      have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (k - c).factorial)
      linarith
  | succ j ih =>
      intro c B f hc hB hf
      obtain ⟨a, ha⟩ : ∃ a, a ∉ B := by
        by_contra q
        push Not at q
        have : B = univ := eq_univ_of_forall q
        rw [this, card_univ, Fintype.card_fin] at hB
        omega
      have split : (extensions (Edge E) B f).card =
          ∑ v : V, (extensions (Edge E) (insert a B) (Function.update f a v)).card := by
        rw [card_eq_sum_card_fiberwise (f := fun y : Fin k → V => y a) (t := univ)
          (fun _ _ => mem_coe.mpr (mem_univ _))]
        refine sum_congr rfl fun v _ => congrArg card ?_
        ext y
        simp only [extensions, mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp,
          Function.update_self]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, h3, fun b hb => ?_⟩
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hb ha)]; exact h2 b hb
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨h1, fun b hb => ?_⟩, h2⟩
          have := h3 b hb
          rwa [Function.update_of_ne (ne_of_mem_of_not_mem hb ha)] at this
      have each (v : V) (hv : v ∉ B.image f) :
          p * ((Fintype.card V - (c + 1)).descFactorial (k - (c + 1)) : ℕ) ≤
            (extensions (Edge E) (insert a B) (Function.update f a v)).card := by
        refine ih (c + 1) _ _ (by omega) (by rw [card_insert_of_notMem ha, hB]) ?_
        intro b mb b' mb' h
        rcases mem_insert.mp (mem_coe.mp mb) with rfl | hb <;>
          rcases mem_insert.mp (mem_coe.mp mb') with rfl | hb'
        · rfl
        · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hb' ha)] at h
          exact absurd (mem_image_of_mem f hb') (h ▸ hv)
        · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hb ha)] at h
          exact absurd (mem_image_of_mem f hb) (h ▸ hv)
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hb ha),
            Function.update_of_ne (ne_of_mem_of_not_mem hb' ha)] at h
          exact hf hb hb' h
      rw [split]
      push_cast
      have cc : ((B.image f)ᶜ.card : ℝ) = (Fintype.card V - c : ℕ) := by
        rw [card_compl, card_image_of_injOn hf, hB]
      have fac : (Fintype.card V - c).descFactorial (k - c) =
          (Fintype.card V - c) * (Fintype.card V - (c + 1)).descFactorial (k - (c + 1)) := by
        obtain ⟨m, hm⟩ : ∃ m, Fintype.card V - c = m + 1 := ⟨Fintype.card V - c - 1, by omega⟩
        obtain ⟨l, hl⟩ : ∃ l, k - c = l + 1 := ⟨k - c - 1, by omega⟩
        rw [hm, hl, Nat.succ_descFactorial_succ]
        have e1 : Fintype.card V - (c + 1) = m := by omega
        have e2 : k - (c + 1) = l := by omega
        rw [e1, e2]
      calc p * ((Fintype.card V - c).descFactorial (k - c) : ℕ)
          = ∑ _v ∈ (B.image f)ᶜ,
              p * ((Fintype.card V - (c + 1)).descFactorial (k - (c + 1)) : ℕ) := by
            rw [sum_const, nsmul_eq_mul, cc, fac]; push_cast; ring
        _ ≤ ∑ v ∈ (B.image f)ᶜ,
              ((extensions (Edge E) (insert a B) (Function.update f a v)).card : ℝ) :=
            sum_le_sum fun v hv => each v (mem_compl.mp hv)
        _ ≤ _ := sum_le_univ_sum_of_nonneg fun v => Nat.cast_nonneg _

theorem falling_ge {n k c : ℕ} (hc : c ≤ k) (hn : k ≤ n) (n0 : 0 < n) :
    (1 - (k : ℝ) ^ 2 / n) * (n : ℝ) ^ (k - c) ≤ (n - c).descFactorial (k - c) := by
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have kn : (k : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n - k : ℝ) ^ (k - c) ≤ (n - c).descFactorial (k - c) := by
    have h0 := (Nat.cast_le (α := ℝ)).mpr (Nat.pow_sub_le_descFactorial (n - c) (k - c))
    have e : n - c + 1 - (k - c) = n - k + 1 := by omega
    rw [e] at h0
    push_cast at h0
    refine le_trans (pow_le_pow_left₀ (by linarith) ?_ _) h0
    rw [Nat.cast_sub hn]; linarith
  refine le_trans ?_ h1
  have h2 : (n - k : ℝ) ^ (k - c) = (1 - k / n) ^ (k - c) * n ^ (k - c) := by
    rw [← mul_pow]; congr 1; field_simp
  rw [h2]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have q : (k : ℝ) / n ≤ 1 := by rwa [div_le_one n0']
  have := one_add_mul_le_pow (a := -((k : ℝ) / n)) (by linarith) (k - c)
  have h3 : ((k - c : ℕ) : ℝ) * (k / n) ≤ k ^ 2 / n := by
    have : ((k - c : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k c
    calc ((k - c : ℕ) : ℝ) * (k / n) ≤ k * (k / n) := by gcongr
      _ = _ := by ring
  rw [← sub_eq_add_neg] at this
  linarith

/-- words with prescribed letters, one more letter in `Z` -/
theorem extensions_hit (B : Finset (Fin k)) (f : Fin k → V) [Nonempty V] (a : Fin k) (ha : a ∉ B)
    (Z : Finset V) :
    ((univ.filter fun y : Fin k → V => (∀ b ∈ B, y b = f b) ∧ y a ∈ Z).card : ℝ) =
      Z.card / Fintype.card V * (Fintype.card V : ℝ) ^ (k - B.card) := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have e : (univ.filter fun y : Fin k → V => (∀ b ∈ B, y b = f b) ∧ y a ∈ Z) =
      Fintype.piFinset fun b => if b ∈ B then {f b} else if b = a then Z else univ := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ b
      split_ifs with q1 q2
      · exact mem_singleton.mpr (h1 b q1)
      · rw [q2]; exact h2
      · exact mem_univ _
    · intro h
      refine ⟨fun b hb => by simpa [hb] using h b, by simpa [ha] using h a⟩
  rw [e, Fintype.card_piFinset]
  have c (b : Fin k) : ((if b ∈ B then {f b} else if b = a then Z else univ : Finset V)).card =
      if b ∈ B then 1 else if b = a then Z.card else Fintype.card V := by
    split_ifs <;> simp
  simp only [c]
  rw [prod_ite, prod_const_one, one_mul, filter_not, filter_mem_eq_inter, univ_inter]
  have am : a ∈ univ \ B := by simp [ha]
  rw [← mul_prod_erase _ _ am, ite_eq_left rfl]
  have : ∏ x ∈ (univ \ B).erase a, (if x = a then Z.card else Fintype.card V) =
      Fintype.card V ^ (k - B.card - 1) := by
    rw [prod_congr rfl fun x hx => ite_eq_right (ne_of_mem_erase hx), prod_const,
      card_erase_of_mem am, card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin]
  rw [this]
  have pos : 0 < k - B.card := by
    have : 0 < (univ \ B).card := card_pos.mpr ⟨a, am⟩
    rwa [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin] at this
  obtain ⟨m, hm⟩ : ∃ m, k - B.card = m + 1 := ⟨k - B.card - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel, pow_succ]
  push_cast
  field_simp

end DenseMatchings

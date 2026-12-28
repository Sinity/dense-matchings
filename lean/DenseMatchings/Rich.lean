import DenseMatchings.Good

/-! Families of legal blocks that contain many absorbing blocks for every word. -/
noncomputable section
open Finset
open scoped Classical
namespace DenseMatchings

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {k : ℕ} [NeZero k]
variable (Leg : (Fin k → V) → Prop)

/-- number of words with a fixed first letter -/
def slice (V : Type*) [Fintype V] (k : ℕ) : ℝ := (Fintype.card V : ℝ) ^ k / Fintype.card V

theorem card_first (v : V) :
    ((univ.filter fun y : Fin k → V => y 0 = v).card : ℝ) = slice V k := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h := unif_eq (P := Fin k) (V := V) 0 v
  rw [unif_apply, sum_boole] at h
  have t : (Fintype.card (Fin k → V) : ℝ) = (Fintype.card V : ℝ) ^ k := by simp
  rw [t, div_eq_iff (by positivity)] at h
  rw [h, slice]; ring

/-- words legal with either of two first letters -/
theorem both_legal {δ : ℝ}
    (deg : ∀ v, δ * slice V k ≤ (univ.filter fun y : Fin k → V => Leg y ∧ y 0 = v).card)
    (v t : V) : (2 * δ - 1) * slice V k ≤
      (univ.filter fun y : Fin k → V => y 0 = v ∧ Leg y ∧ Leg (Function.update y 0 t)).card := by
  set A := univ.filter fun y : Fin k → V => Leg y ∧ y 0 = v with hA
  set B := univ.filter fun y : Fin k → V => y 0 = v ∧ Leg (Function.update y 0 t) with hB
  have cB : B.card = (univ.filter fun y : Fin k → V => Leg y ∧ y 0 = t).card := by
    refine card_bij (fun y _ => Function.update y 0 t) (fun y hy => ?_) (fun y hy y' hy' h => ?_)
      fun y hy => ?_
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.2, by simp⟩
    · have h1 := (mem_filter.mp hy).2.1
      have h2 := (mem_filter.mp hy').2.1
      funext a
      by_cases ha : a = 0
      · subst ha; rw [h1, h2]
      · have := congrFun h a
        simpa [ha] using this
    · have hy := (mem_filter.mp hy).2
      refine ⟨Function.update y 0 v, mem_filter.mpr ⟨mem_univ _, by simp, ?_⟩, ?_⟩
      · rw [Function.update_idem, ← hy.2, Function.update_eq_self]; exact hy.1
      · rw [Function.update_idem, ← hy.2, Function.update_eq_self]
  have hU : ((A ∪ B).card : ℝ) ≤ slice V k := by
    rw [← card_first (k := k) v]
    norm_cast
    refine card_le_card fun y hy => ?_
    rcases mem_union.mp hy with h | h
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
  have hI : (A ∩ B).card ≤ (univ.filter fun y : Fin k → V =>
      y 0 = v ∧ Leg y ∧ Leg (Function.update y 0 t)).card := by
    refine card_le_card fun y hy => ?_
    have h1 := (mem_filter.mp (mem_inter.mp hy).1).2
    have h2 := (mem_filter.mp (mem_inter.mp hy).2).2
    exact mem_filter.mpr ⟨mem_univ _, h1.2, h1.1, h2.2⟩
  have hs : ((A ∪ B).card : ℝ) + (A ∩ B).card = A.card + B.card := by
    exact_mod_cast card_union_add_card_inter A B
  have a := deg v
  have b := deg t
  rw [← cB] at b
  have hI' := (Nat.cast_le (α := ℝ)).mpr hI
  linarith

theorem legal_words {δ : ℝ}
    (deg : ∀ v, δ * slice V k ≤ (univ.filter fun y : Fin k → V => Leg y ∧ y 0 = v).card) :
    δ * (Fintype.card V : ℝ) ^ k ≤ (univ.filter fun y : Fin k → V => Leg y).card := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have e : (univ.filter fun y : Fin k → V => Leg y).card =
      ∑ v : V, (univ.filter fun y : Fin k → V => Leg y ∧ y 0 = v).card := by
    rw [card_eq_sum_card_fiberwise (f := fun y : Fin k → V => y 0) (t := univ)
      (fun _ _ => mem_coe.mpr (mem_univ _))]
    refine sum_congr rfl fun v _ => ?_
    rw [filter_filter]
  rw [e]
  push_cast
  calc δ * (Fintype.card V : ℝ) ^ k = ∑ _v : V, δ * slice V k := by
        rw [sum_const, card_univ, nsmul_eq_mul, slice]; field_simp
    _ ≤ _ := sum_le_sum fun v _ => deg v

/-- density of absorbing legal blocks -/
def dens (k : ℕ) (δ : ℝ) : ℝ := (2 * δ - 1) ^ k / 2

theorem absorb_count {δ : ℝ} (hδ : 1 / 2 ≤ δ)
    (deg : ∀ v, δ * slice V k ≤ (univ.filter fun y : Fin k → V => Leg y ∧ y 0 = v).card)
    (t : Fin k → V) : dens k δ * (Fintype.card V : ℝ) ^ (k * k) ≤
      (univ.filter fun β : Fin k → Fin k → V => (∀ l, Leg (β l)) ∧ Absorbs Leg β t).card := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have s0 : 0 ≤ slice V k := by unfold slice; positivity
  let F (v : Fin k → V) : Finset (Fin k → Fin k → V) := Fintype.piFinset fun l =>
    univ.filter fun y : Fin k → V => y 0 = v l ∧ Leg y ∧ Leg (Function.update y 0 (t l))
  have cF (v : Fin k → V) : ((2 * δ - 1) * slice V k) ^ k ≤ (F v).card := by
    rw [Fintype.card_piFinset]
    push_cast
    calc ((2 * δ - 1) * slice V k) ^ k = ∏ _l : Fin k, (2 * δ - 1) * slice V k := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => mul_nonneg (by linarith) s0)
        fun l _ => both_legal Leg deg (v l) (t l)
  have inj : ((univ.filter fun v : Fin k → V => Leg v).sigma F).card ≤
      (univ.filter fun β : Fin k → Fin k → V => (∀ l, Leg (β l)) ∧ Absorbs Leg β t).card := by
    refine card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_sigma.mp hp
      have h2 := Fintype.mem_piFinset.mp h2
      have h3 (l) := (mem_filter.mp (h2 l)).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, fun l => (h3 l).2.1, ?_, fun l => (h3 l).2.2⟩)
      have : (fun l => p.2 l 0) = p.1 := funext fun l => (h3 l).1
      rw [this]
      exact (mem_filter.mp h1).2
    · rintro ⟨v, β⟩ hp ⟨v', β'⟩ hp' h
      simp only at h
      subst h
      have h1 := Fintype.mem_piFinset.mp (mem_sigma.mp (mem_coe.mp hp)).2
      have h2 := Fintype.mem_piFinset.mp (mem_sigma.mp (mem_coe.mp hp')).2
      have : v = v' := funext fun l =>
        ((mem_filter.mp (h1 l)).2.1).symm.trans (mem_filter.mp (h2 l)).2.1
      rw [this]
  have lw := legal_words Leg deg
  have q0 : 0 ≤ ((2 * δ - 1) * slice V k) ^ k := pow_nonneg (mul_nonneg (by linarith) s0) _
  calc dens k δ * (Fintype.card V : ℝ) ^ (k * k)
      = (1 / 2 * (Fintype.card V : ℝ) ^ k) * ((2 * δ - 1) * slice V k) ^ k := by
        rw [dens, slice, pow_mul, mul_pow, div_pow]
        field_simp
    _ ≤ (univ.filter fun y : Fin k → V => Leg y).card * ((2 * δ - 1) * slice V k) ^ k := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ lw) q0
        exact mul_le_mul_of_nonneg_right hδ (by positivity)
    _ = ∑ _v ∈ univ.filter fun v : Fin k → V => Leg v, ((2 * δ - 1) * slice V k) ^ k := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ univ.filter fun v : Fin k → V => Leg v, ((F v).card : ℝ) :=
        sum_le_sum fun v _ => cF v
    _ = (((univ.filter fun v : Fin k → V => Leg v).sigma F).card : ℝ) := by
        rw [card_sigma]; push_cast; rfl
    _ ≤ _ := by exact_mod_cast inj

/-- the set of vertices of a legal injective block -/
def blockSet (β : Fin k → Fin k → V) : Finset V :=
  if (∀ l, Leg (β l)) ∧ Function.Injective (Function.uncurry β) then
    univ.image (Function.uncurry β) else ∅

omit [Fintype V] [Nonempty V] [NeZero k] in
theorem blockSet_card (β : Fin k → Fin k → V) : (blockSet Leg β).card ≤ k * k := by
  unfold blockSet
  split_ifs
  · exact card_image_le.trans (by simp)
  · simp

omit [Fintype V] [Nonempty V] [NeZero k] in
theorem blockSet_nonempty {β : Fin k → Fin k → V} (h : (blockSet Leg β).Nonempty) :
    (∀ l, Leg (β l)) ∧ Function.Injective (Function.uncurry β) := by
  by_contra q
  unfold blockSet at h
  rw [ite_eq_right q] at h
  exact not_nonempty_empty h

/-- loss from repeated vertices and from a forbidden set of size `B` -/
def loss (n k B : ℕ) : ℝ := ((k * k : ℕ) ^ 2 + (k * k : ℕ) * B) * ((n : ℝ) ^ (k * k) / n)

theorem block_choices (U : Finset V) {B : ℕ} (hU : Uᶜ.card ≤ B) :
    (univ.filter fun β : Fin k → Fin k → V => ∀ l, Leg (β l)).card - loss (Fintype.card V) k B ≤
      (univ.filter fun β : Fin k → Fin k → V => (blockSet Leg β).Nonempty ∧
        blockSet Leg β ⊆ U).card := by
  have col := collisions (P := Fin k × Fin k) U
  have cP : Fintype.card (Fin k × Fin k) = k * k := by simp
  rw [cP] at col
  have col' : ((univ.filter fun β : Fin k → Fin k → V =>
      ¬(Function.Injective (Function.uncurry β) ∧ ∀ p, Function.uncurry β p ∈ U)).card : ℝ) ≤
      loss (Fintype.card V) k B := by
    have e : (univ.filter fun β : Fin k → Fin k → V =>
        ¬(Function.Injective (Function.uncurry β) ∧ ∀ p, Function.uncurry β p ∈ U)).card =
        (univ.filter fun f : Fin k × Fin k → V => ¬(Function.Injective f ∧ ∀ p, f p ∈ U)).card := by
      refine card_bij (fun β _ => Function.uncurry β) (fun β hβ => ?_) (fun β _ β' _ h => ?_)
        fun f hf => ?_
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hβ).2⟩
      · exact Function.uncurry_injective h
      · refine ⟨Function.curry f, mem_filter.mpr ⟨mem_univ _, ?_⟩, Function.uncurry_curry f⟩
        rw [Function.uncurry_curry]; exact (mem_filter.mp hf).2
    rw [e]
    refine col.trans ?_
    unfold loss
    have : (Uᶜ.card : ℝ) ≤ B := by exact_mod_cast hU
    gcongr
  have sub : (univ.filter fun β : Fin k → Fin k → V => ∀ l, Leg (β l)) ⊆
      (univ.filter fun β : Fin k → Fin k → V => (blockSet Leg β).Nonempty ∧ blockSet Leg β ⊆ U) ∪
      (univ.filter fun β : Fin k → Fin k → V =>
        ¬(Function.Injective (Function.uncurry β) ∧ ∀ p, Function.uncurry β p ∈ U)) := by
    intro β hβ
    have hL := (mem_filter.mp hβ).2
    rw [mem_union]
    by_cases q : Function.Injective (Function.uncurry β) ∧ ∀ p, Function.uncurry β p ∈ U
    · left
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      unfold blockSet
      rw [ite_eq_left ⟨hL, q.1⟩]
      refine ⟨univ_nonempty.image _, fun v hv => ?_⟩
      obtain ⟨p, _, rfl⟩ := mem_image.mp hv
      exact q.2 p
    · right; exact mem_filter.mpr ⟨mem_univ _, q⟩
  have := (card_le_card sub).trans (card_union_le _ _)
  have := (Nat.cast_le (α := ℝ)).mpr this
  push_cast at this
  linarith

/-- families of blocks with at least `R` absorbing members for every word -/
def Families (q R : ℕ) : Finset ((Fin q × Fin k) × Fin k ↪ V) :=
  univ.filter fun b => (∀ ρ, Leg (row b ρ)) ∧ ∀ t : Fin k → V,
    R ≤ (univ.filter fun j => Absorbs Leg (fun l => row b (j, l)) t).card

theorem families_ge (q R : ℕ) {m₀ c : ℝ} (m0 : 0 ≤ m₀)
    (h0 : m₀ ≤ (univ.filter fun β : Fin k → Fin k → V => ∀ l, Leg (β l)).card -
      loss (Fintype.card V) k (k * k * q))
    (hc : ∀ t : Fin k → V, c ≤
      (univ.filter fun β : Fin k → Fin k → V => (∀ l, Leg (β l)) ∧ Absorbs Leg β t).card) :
    m₀ ^ q - (Fintype.card V : ℝ) ^ k * (Real.exp R *
      ((univ.filter fun β : Fin k → Fin k → V => ∀ l, Leg (β l)).card - c / 2) ^ q) ≤
      (Families Leg q R).card := by
  set L := univ.filter fun β : Fin k → Fin k → V => ∀ l, Leg (β l) with hL
  let D := univ.filter fun c : Fin q → Fin k → Fin k → V =>
    Seq (blockSet Leg) univ (List.ofFn c)
  let E (t : Fin k → V) := univ.filter fun c : Fin q → Fin k → Fin k → V =>
    (∀ j, ∀ l, Leg (c j l)) ∧ (univ.filter fun j => Absorbs Leg (c j) t).card < R
  have hD : m₀ ^ q ≤ D.card := by
    have := greedy (blockSet Leg) (blockSet_card Leg) m0
      (fun U hU => h0.trans (block_choices Leg U hU)) q univ (by simp)
    rwa [ex_ofFn, sum_boole] at this
  have hE (t : Fin k → V) : ((E t).card : ℝ) ≤ Real.exp R * (L.card - c / 2) ^ q := by
    refine (few_hits (fun β : Fin k → Fin k → V => ∀ l, Leg (β l))
      (fun β => Absorbs Leg β t) q R).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ q) (Real.exp_pos _).le
    · have : (univ.filter fun β : Fin k → Fin k → V => (∀ l, Leg (β l)) ∧ Absorbs Leg β t).card ≤
          L.card := card_le_card fun β hβ =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hβ).2.1⟩
      have := (Nat.cast_le (α := ℝ)).mpr this
      have h1 : (0 : ℝ) ≤ (univ.filter fun β : Fin k → Fin k → V =>
        (∀ l, Leg (β l)) ∧ Absorbs Leg β t).card := Nat.cast_nonneg _
      linarith
    · have := hc t
      linarith
  have sub : D ⊆ (Families Leg q R).image (fun b j l a => b ((j, l), a)) ∪ univ.biUnion E := by
    intro c hc
    have hs := (seq_ofFn _ _ _).mp (mem_filter.mp hc).2
    have good (j) := blockSet_nonempty Leg (hs.1 j).1
    rw [mem_union]
    by_cases hq : ∀ t : Fin k → V, R ≤ (univ.filter fun j => Absorbs Leg (c j) t).card
    · left
      have key : Function.Injective fun p : (Fin q × Fin k) × Fin k => c p.1.1 p.1.2 p.2 := by
        rintro ⟨⟨i, l⟩, a⟩ ⟨⟨j, l'⟩, b⟩ e
        simp only at e
        by_cases ij : i = j
        · subst ij
          have := (good i).2 (a₁ := (l, a)) (a₂ := (l', b)) e
          simp only [Prod.mk.injEq] at this
          rw [this.1, this.2]
        · have := hs.2 i j ij
          unfold blockSet at this
          rw [ite_eq_left (good i), ite_eq_left (good j)] at this
          exact absurd e (disjoint_iff_ne.mp this _
            (mem_image_of_mem (Function.uncurry (c i)) (mem_univ (l, a))) _
            (mem_image_of_mem (Function.uncurry (c j)) (mem_univ (l', b))))
      refine mem_image.mpr ⟨⟨_, key⟩, mem_filter.mpr ⟨mem_univ _, fun ρ => ?_, fun t => ?_⟩, rfl⟩
      · exact (good ρ.1).1 ρ.2
      · exact hq t
    · right
      push Not at hq
      obtain ⟨t, ht⟩ := hq
      exact mem_biUnion.mpr ⟨t, mem_univ _, mem_filter.mpr ⟨mem_univ _, fun j => (good j).1, ht⟩⟩
  have c1 := (card_le_card sub).trans (card_union_le _ _)
  have c2 : (univ.biUnion E).card ≤ ∑ t, (E t).card := card_biUnion_le
  have c3 : ((∑ t, (E t).card : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ k *
      (Real.exp R * (L.card - c / 2) ^ q) := by
    push_cast
    refine (sum_le_sum fun t _ => hE t).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]; simp
  have c4 := (Nat.cast_le (α := ℝ)).mpr
    (c1.trans (Nat.add_le_add (card_image_le (s := Families Leg q R)) c2))
  push_cast at c4 c3
  linarith

end DenseMatchings

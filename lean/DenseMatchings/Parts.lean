import DenseMatchings.Swap
import DenseMatchings.Blocks

/-! Assembly of a legal arrangement from blocks, main rows and leftover rows. -/
noncomputable section
open Finset
open scoped Classical
namespace DenseMatchings

theorem seq_ofFn {V α : Type*} [DecidableEq V] (S : α → Finset V) {T : ℕ} :
    ∀ (U : Finset V) (e : Fin T → α),
    Seq S U (List.ofFn e) ↔ (∀ i, (S (e i)).Nonempty ∧ S (e i) ⊆ U) ∧
      ∀ i j, i ≠ j → Disjoint (S (e i)) (S (e j)) := by
  induction T with
  | zero => intro U e; simp [Seq]
  | succ T ih =>
      intro U e
      rw [List.ofFn_succ]
      change (S (e 0)).Nonempty ∧ S (e 0) ⊆ U ∧ Seq S (U \ S (e 0)) _ ↔ _
      rw [ih]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        have h5 (i : Fin T) : Disjoint (S (e 0)) (S (e i.succ)) :=
          (disjoint_sdiff.mono_right (h3 i).2)
        refine ⟨Fin.cases ⟨h1, h2⟩ fun i => ⟨(h3 i).1, (h3 i).2.trans sdiff_subset⟩, ?_⟩
        refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ => h5 j) fun i =>
          Fin.cases (fun _ => (h5 i).symm) fun j h => h4 i j fun q => h (q ▸ rfl)
      · rintro ⟨h1, h2⟩
        refine ⟨(h1 0).1, (h1 0).2, fun i => ⟨(h1 i.succ).1, ?_⟩, fun i j h => h2 _ _ fun q =>
          h (Fin.succ_injective _ q)⟩
        rw [subset_sdiff]
        exact ⟨(h1 i.succ).2, h2 _ _ (Fin.succ_ne_zero i)⟩

section rows
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Disjoint legal words are legal main rows. -/
theorem seq_le_rows (Leg : (Fin k → V) → Prop) [DecidablePred Leg]
    (inj : ∀ y, Leg y → Function.Injective y) (T : ℕ) :
    Ex (fun _ : Fin k → V => 1) T (fun e => if Seq (edge Leg) univ e then 1 else 0) ≤
      ((univ.filter fun x : Fin T × Fin k ↪ V => ∀ i, Leg (row x i)).card : ℝ) := by
  rw [ex_ofFn, sum_boole]
  norm_cast
  refine card_le_card_of_surjOn (fun x i a => x (i, a)) fun e he => ?_
  have h : Seq (edge Leg) univ (List.ofFn e) := by simpa using he
  rw [seq_ofFn] at h
  have legal (i : Fin T) : Leg (e i) := by
    have := (h.1 i).1
    by_contra q
    simp [edge, q] at this
  have key : Function.Injective fun p : Fin T × Fin k => e p.1 p.2 := by
    rintro ⟨i, a⟩ ⟨j, b⟩ q
    simp only at q
    by_cases ij : i = j
    · subst ij
      rw [inj _ (legal i) q]
    · have := h.2 i j ij
      simp only [edge, legal i, legal j, ite_true] at this
      exact absurd q (disjoint_iff_ne.mp this _ (mem_image_of_mem _ (mem_univ a)) _
        (mem_image_of_mem _ (mem_univ b)))
  exact ⟨⟨_, key⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, legal⟩), rfl⟩

end rows

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- vertices outside `Z` -/
abbrev Out (Z : Finset V) := {v : V // v ∉ Z}

theorem card_out (Z : Finset V) : Fintype.card (Out Z) = Fintype.card V - Z.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- the range of an embedding -/
def rng {A : Type*} [Fintype A] (f : A ↪ V) : Finset V := univ.map f

omit [Fintype V] [DecidableEq V] in
theorem card_rng {A : Type*} [Fintype A] (f : A ↪ V) : (rng f).card = Fintype.card A := by
  rw [rng, card_map, card_univ]

/-- an embedding of a sum from an embedding and one that avoids its range -/
def join {A B : Type*} [Fintype A] (f : A ↪ V) (g : B ↪ Out (rng f)) : A ⊕ B ↪ V :=
  ⟨Sum.elim f fun b => (g b).1, by
    rintro (a | b) (a' | b') h
    · exact congrArg _ (f.injective h)
    · exact absurd (mem_map_of_mem f (mem_univ a)) (by
        have := (g b').2
        simp only [Sum.elim_inl, Sum.elim_inr] at h
        rw [h]; exact this)
    · exact absurd (mem_map_of_mem f (mem_univ a')) (by
        have := (g b).2
        simp only [Sum.elim_inl, Sum.elim_inr] at h
        rw [← h]; exact this)
    · exact congrArg _ (g.injective (Subtype.ext h))⟩

theorem card_join {A B : Type*} [Fintype A] [Fintype B] (G : Finset (A ↪ V))
    (Q : (A ⊕ B ↪ V) → Prop) (M : ℕ)
    (h : ∀ f ∈ G, M ≤ (univ.filter fun g : B ↪ Out (rng f) => Q (join f g)).card) :
    G.card * M ≤ (univ.filter Q).card := by
  calc G.card * M ≤ ∑ f ∈ G, (univ.filter fun g : B ↪ Out (rng f) => Q (join f g)).card := by
        rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ h
    _ = (G.sigma fun f => univ.filter fun g : B ↪ Out (rng f) => Q (join f g)).card :=
        (card_sigma _ _).symm
    _ ≤ _ := by
        refine card_le_card_of_injOn (fun p => join p.1 p.2) (fun p hp => ?_) ?_
        · have := (mem_sigma.mp hp).2
          simpa using this
        · rintro ⟨f, g⟩ _ ⟨f', g'⟩ _ e
          have e1 : f = f' := by
            ext a
            exact congrArg (fun x : A ⊕ B ↪ V => x (Sum.inl a)) e
          subst e1
          have e2 : g = g' := by
            ext b
            exact congrArg (fun x : A ⊕ B ↪ V => x (Sum.inr b)) e
          rw [e2]

variable {k : ℕ} [NeZero k] {q T s : ℕ}

/-- regrouping of the positions -/
def regroup (q T s k : ℕ) :
    Rows q T s k × Fin k ≃ ((Fin q × Fin k) × Fin k) ⊕ ((Fin T × Fin k) ⊕ (Fin s × Fin k)) :=
  (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumProdDistrib _ _ _))

omit [NeZero k] in
theorem card_rest (b : (Fin q × Fin k) × Fin k ↪ V) (t : Fin T × Fin k ↪ Out (rng b)) :
    Fintype.card (Fin s × Fin k ↪ Out (rng t)) =
      (Fintype.card V - q * k * k - T * k).descFactorial (s * k) := by
  rw [Fintype.card_embedding_eq, card_out, card_rng, card_out, card_rng]
  simp

/-- Legal arrangements from good blocks and legal main rows outside them. -/
theorem legal_count (Leg : (Fin k → V) → Prop) (R M : ℕ)
    (G : Finset ((Fin q × Fin k) × Fin k ↪ V))
    (hG : ∀ b ∈ G, (∀ ρ, Leg (row b ρ)) ∧ ∀ t : Fin k → V,
      R + s ≤ (univ.filter fun j => Absorbs Leg (fun l => row b (j, l)) t).card)
    (hM : ∀ b ∈ G, M ≤ (univ.filter fun x : Fin T × Fin k ↪ Out (rng b) =>
      ∀ i, Leg fun a => (row x i a).1).card) :
    R ^ s * (G.card * (M * (Fintype.card V - q * k * k - T * k).descFactorial (s * k))) ≤
      q ^ s * (univ.filter fun x : Rows q T s k × Fin k ↪ V => ∀ ρ, Leg (row x ρ)).card := by
  refine le_trans (Nat.mul_le_mul_left _ ?_) (settled_all Leg R)
  let Q (x : ((Fin q × Fin k) × Fin k) ⊕ ((Fin T × Fin k) ⊕ (Fin s × Fin k)) ↪ V) : Prop :=
    Settled Leg R s ((regroup q T s k).toEmbedding.trans x)
  have step : G.card * (M * (Fintype.card V - q * k * k - T * k).descFactorial (s * k)) ≤
      (univ.filter Q).card := by
    refine card_join G Q _ fun b hb => ?_
    set G' := univ.filter fun x : Fin T × Fin k ↪ Out (rng b) => ∀ i, Leg fun a => (row x i a).1
      with hG'
    refine le_trans (Nat.mul_le_mul_right _ (hM b hb)) ?_
    refine card_join G' (fun y => Q (join b y)) _ fun t ht => ?_
    have all (g : Fin s × Fin k ↪ Out (rng t)) : Q (join b (join t g)) := by
      refine ⟨fun i => ?_, fun j l => ?_, fun i hi => ?_, fun y => ?_⟩
      · exact (mem_filter.mp ht).2 i
      · exact (hG b hb).1 (j, l)
      · exact absurd i.2 (by omega)
      · exact (hG b hb).2 y
    rw [← card_rest b t, ← card_univ]
    exact card_le_card fun g _ => mem_filter.mpr ⟨mem_univ _, all g⟩
  refine step.trans ?_
  refine card_le_card_of_injOn (fun x => (regroup q T s k).toEmbedding.trans x) (fun x hx => ?_) ?_
  · have := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, this⟩
  · intro x _ x' _ h
    ext p
    have := congrArg (fun e : Rows q T s k × Fin k ↪ V => e ((regroup q T s k).symm p)) h
    simpa using this

end DenseMatchings

import DenseMatchings.Degree
import DenseMatchings.Lower

/-! Degree conditions outside small sets, and the flat laws they supply in the strict range. -/
noncomputable section
open Finset
open scoped Classical
namespace DenseMatchings

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

/-- number of legal words outside `Z` with prescribed letters -/
theorem induced_ge (E : Finset (Finset V)) (uni : ∀ A ∈ E, A.card = k) {p α x : ℝ} {d : ℕ}
    (hd : d ≤ k) (hn : k ≤ Fintype.card V) [Nonempty V] (p1 : p ≤ 1)
    (deg : ∀ S : Finset V, S.card = d → p * ((Fintype.card V - d).choose (k - d) : ℕ) ≤
      (E.filter fun A => S ⊆ A).card) (Z : Finset V) (hZ : (Z.card : ℝ) ≤ α * Fintype.card V)
    (hx : (k : ℝ) ^ 2 / Fintype.card V + k * α ≤ x) (px : 0 ≤ p - x)
    (B : Finset (Fin k)) (hB : B.card ≤ d) (f : Fin k → Out Z) (hf : Set.InjOn f B) :
    (p - x) * (Fintype.card (Out Z) : ℝ) ^ (k - B.card) ≤
      (extensions (restrict (Edge E) Z) B f).card := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have α0 : 0 ≤ α := by
    have : 0 ≤ α * Fintype.card V := (Nat.cast_nonneg _).trans hZ
    exact nonneg_of_mul_nonneg_left this n0
  have x0 : 0 ≤ x := le_trans (by positivity) hx
  have p0 : 0 ≤ p := by linarith
  set g : Fin k → V := fun a => (f a).1 with hg
  have hg' : Set.InjOn g B := fun a ha b hb h => hf ha hb (Subtype.ext h)
  have big := extensions_deg E uni hd hn deg (d - B.card) B.card B g (by omega) rfl hg'
  have pw := falling_ge (n := Fintype.card V) (c := B.card) (hB.trans hd) hn Fintype.card_pos
  have le1 : (p - (k : ℝ) ^ 2 / Fintype.card V) * (Fintype.card V : ℝ) ^ (k - B.card) ≤
      (extensions (Edge E) B g).card := by
    refine le_trans ?_ big
    refine le_trans ?_ (mul_le_mul_of_nonneg_left pw p0)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ (k : ℝ) ^ 2 / Fintype.card V := by positivity
    nlinarith
  have sub : extensions (Edge E) B g ⊆
      (extensions (restrict (Edge E) Z) B f).image (fun y a => (y a).1) ∪
        (univ \ B).biUnion fun a => univ.filter fun y : Fin k → V =>
          (∀ b ∈ B, y b = g b) ∧ y a ∈ Z := by
    intro y hy
    obtain ⟨h1, h2⟩ := (mem_filter.mp hy).2
    rw [mem_union]
    by_cases q : ∀ a, y a ∉ Z
    · left
      refine mem_image.mpr ⟨fun a => ⟨y a, q a⟩, mem_filter.mpr ⟨mem_univ _, h1, fun a ha => ?_⟩,
        rfl⟩
      exact Subtype.ext (h2 a ha)
    · right
      push Not at q
      obtain ⟨a, ha⟩ := q
      refine mem_biUnion.mpr ⟨a, mem_sdiff.mpr ⟨mem_univ _, fun aB => ?_⟩,
        mem_filter.mpr ⟨mem_univ _, h2, ha⟩⟩
      rw [h2 a aB] at ha
      exact (f a).2 ha
  have c1 := (card_le_card sub).trans (card_union_le _ _)
  have c2 : ((univ \ B).biUnion fun a => univ.filter fun y : Fin k → V =>
      (∀ b ∈ B, y b = g b) ∧ y a ∈ Z).card ≤ ∑ a ∈ univ \ B,
        (univ.filter fun y : Fin k → V => (∀ b ∈ B, y b = g b) ∧ y a ∈ Z).card := card_biUnion_le
  have c3 : ((∑ a ∈ univ \ B, (univ.filter fun y : Fin k → V =>
      (∀ b ∈ B, y b = g b) ∧ y a ∈ Z).card : ℕ) : ℝ) ≤
        k * α * (Fintype.card V : ℝ) ^ (k - B.card) := by
    push_cast
    have : (Z.card : ℝ) / Fintype.card V ≤ α := by rwa [div_le_iff₀ n0]
    calc ∑ a ∈ univ \ B, ((univ.filter fun y : Fin k → V =>
          (∀ b ∈ B, y b = g b) ∧ y a ∈ Z).card : ℝ)
        = ∑ _a ∈ univ \ B, Z.card / Fintype.card V * (Fintype.card V : ℝ) ^ (k - B.card) :=
          sum_congr rfl fun a ha => extensions_hit B g a (mem_sdiff.mp ha).2 Z
      _ = ((univ \ B).card : ℝ) * (Z.card / Fintype.card V * (Fintype.card V : ℝ) ^ (k - B.card)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ k * (α * (Fintype.card V : ℝ) ^ (k - B.card)) := by
          have : ((univ \ B).card : ℝ) ≤ k := by
            have := card_le_univ (univ \ B)
            rw [Fintype.card_fin] at this
            exact_mod_cast this
          gcongr
      _ = _ := by ring
  have c4 := (Nat.cast_le (α := ℝ)).mpr
    (c1.trans (Nat.add_le_add (card_image_le (s := extensions (restrict (Edge E) Z) B f)) c2))
  push_cast at c4 c3
  have n' : (Fintype.card (Out Z) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Fintype.card_subtype_le _
  calc (p - x) * (Fintype.card (Out Z) : ℝ) ^ (k - B.card)
      ≤ (p - x) * (Fintype.card V : ℝ) ^ (k - B.card) := by gcongr
    _ ≤ (p - ((k : ℝ) ^ 2 / Fintype.card V + k * α)) * (Fintype.card V : ℝ) ^ (k - B.card) := by
        gcongr
    _ ≤ _ := by linarith

theorem Flat.mono {V α : Type*} [DecidableEq V] [Fintype α] {S : α → Finset V} {w : α → ℝ} {k : ℕ}
    {N η D η' D' : ℝ} (h : Flat S w k N η D) (hN : 0 < N) (h1 : η ≤ η') (h2 : D ≤ D') :
    Flat S w k N η' D' where
  nonneg := h.nonneg
  one := h.one
  size := h.size
  single v := (h.single v).trans (by gcongr)
  pair u v huv := (h.pair u v huv).trans (by gcongr)

theorem fib_deg {r d : ℕ} {blk : Fin k → Fin r} (hb : ∀ i, Fintype.card (Fib blk i) ≤ d)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (Leg : (Fin k → W) → Prop) {p : ℝ}
    (h : ∀ (B : Finset (Fin k)), B.card ≤ d → ∀ f : Fin k → W, Set.InjOn f B →
      p * (Fintype.card W : ℝ) ^ (k - B.card) ≤ (extensions Leg B f).card)
    (i : Fin r) (s : Fib blk i ↪ W) :
    p * (Fintype.card W : ℝ) ^ (k - Fintype.card (Fib blk i)) ≤
      (univ.filter fun y : Fin k → W => Leg y ∧ ∀ a : Fib blk i, y a = s a).card := by
  set B : Finset (Fin k) := univ.filter fun a => blk a = i with hB
  have cB : B.card = Fintype.card (Fib blk i) := (Fintype.card_subtype _).symm
  let f : Fin k → W := fun a => if q : blk a = i then s ⟨a, q⟩ else Classical.arbitrary W
  have fB (a : Fib blk i) : f a = s a := dite_eq_left a.2
  have := h B (by rw [cB]; exact hb i) f fun a ha b hb' e => by
    have ha := (mem_filter.mp (mem_coe.mp ha)).2
    have hb' := (mem_filter.mp (mem_coe.mp hb')).2
    have e' : s ⟨a, ha⟩ = s ⟨b, hb'⟩ := by rw [← fB ⟨a, ha⟩, ← fB ⟨b, hb'⟩]; exact e
    exact congrArg Subtype.val (s.injective e')
  rw [cB] at this
  refine this.trans (le_of_eq ?_)
  congr 2
  ext y
  simp only [extensions, mem_filter, mem_univ, true_and, hB]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a => (h2 a a.2).trans (fB a)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a ha => (h2 ⟨a, ha⟩).trans (fB ⟨a, ha⟩).symm⟩

theorem supply_strict {r d : ℕ} {blk : Fin k → Fin r} (hb : ∀ i, Fintype.card (Fib blk i) ≤ d)
    (k0 : 0 < k) (hd : d ≤ k)
    (E : Finset (Finset V)) (uni : ∀ A ∈ E, A.card = k) {p ρ α x : ℝ} (p1 : p ≤ 1) (ρ1 : ρ ≤ 1)
    (pρ : p ≤ ρ)
    (deg : ∀ S : Finset V, S.card = d → p * ((Fintype.card V - d).choose (k - d) : ℕ) ≤
      (E.filter fun A => S ⊆ A).card)
    (den : ρ * ((Fintype.card V).choose k : ℕ) ≤ E.card)
    (large : 4 * k ^ 2 ≤ Fintype.card V) (hα : α ≤ 1 / 2)
    (hx : (k : ℝ) ^ 2 / Fintype.card V + k * α ≤ x) (px : 0 < p - x)
    (small : r * (1 - (p - x)) < 1) :
    Supply (Edge (k := k) E) α 0 (2 * (r / (p - x))) (cost r (p - x) (ρ - x)) := by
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
  refine strict_law (blk := blk) (fun y hy a b h => hy.1 (congrArg Subtype.val h)) k0 N0 hc l' px
    small (fib_deg hb _ fun B hB f hf => ?_) ?_
  · exact induced_ge E uni hd kn p1 deg Z hZ hx px.le B hB f hf
  · have := induced_ge E uni (d := 0) (p := ρ) (Nat.zero_le k) kn ρ1 (fun S hS => by
      have : S = ∅ := card_eq_zero.mp hS
      subst this
      simpa using den) Z hZ hx (by linarith) ∅ (by simp)
      (fun _ => Classical.arbitrary _) (by simp)
    simpa [extensions] using this

/-- degree of the first letter -/
theorem first_deg [NeZero k] (E : Finset (Finset V)) (uni : ∀ A ∈ E, A.card = k) {p x : ℝ} {d : ℕ}
    (hd : d ≤ k) (d1 : 1 ≤ d) (hn : k ≤ Fintype.card V) [Nonempty V] (p1 : p ≤ 1)
    (deg : ∀ S : Finset V, S.card = d → p * ((Fintype.card V - d).choose (k - d) : ℕ) ≤
      (E.filter fun A => S ⊆ A).card)
    (hx : (k : ℝ) ^ 2 / Fintype.card V ≤ x) (px : 0 ≤ p - x) (v : V) :
    (p - x) * slice V k ≤ (univ.filter fun y : Fin k → V => Edge E y ∧ y 0 = v).card := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have x0 : 0 ≤ x := le_trans (by positivity) hx
  have p0 : 0 ≤ p := by linarith
  have big := extensions_deg E uni hd hn deg (d - 1) 1 {0} (fun _ => v) (by omega)
    (card_singleton _) (by simp)
  have k1 : 1 ≤ k := d1.trans hd
  have pw := falling_ge (n := Fintype.card V) (c := 1) k1 hn Fintype.card_pos
  have e : slice V k = (Fintype.card V : ℝ) ^ (k - 1) := by
    unfold slice
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; field_simp
  have e2 : extensions (Edge E) {0} (fun _ => v) =
      univ.filter fun y : Fin k → V => Edge E y ∧ y 0 = v := by
    ext y; simp [extensions]
  rw [← e2, e]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left pw p0) big)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : 0 ≤ (k : ℝ) ^ 2 / Fintype.card V := by positivity
  nlinarith

end DenseMatchings

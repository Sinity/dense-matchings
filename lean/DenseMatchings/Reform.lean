import DenseMatchings.Statement
import DenseMatchings.Supply

/-! The normalized number of perfect matchings is the proportion of legal arrangements. -/
noncomputable section
open Finset
open scoped Classical
namespace DenseMatchings

variable {V : Type} [Fintype V] [DecidableEq V] {k N : ℕ}

/-- every vertex lies in exactly one member -/
def Perfect (M : Finset (Finset V)) : Prop := ∀ v, ∃! A, A ∈ M ∧ v ∈ A

/-- the partition formed by the rows -/
def parts (x : Fin N × Fin k ↪ V) : Finset (Finset V) :=
  univ.image fun i => univ.image (row x i)

omit [DecidableEq V] in
theorem arr_bijective (hV : Fintype.card V = k * N) (x : Fin N × Fin k ↪ V) :
    Function.Bijective x := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨x.injective, by simp [hV, mul_comm]⟩

theorem parts_perfect (hV : Fintype.card V = k * N) (x : Fin N × Fin k ↪ V) :
    Perfect (parts x) := by
  intro v
  obtain ⟨⟨i, a⟩, rfl⟩ := (arr_bijective hV x).2 v
  refine ⟨univ.image (row x i), ⟨mem_image_of_mem _ (mem_univ i),
    mem_image.mpr ⟨a, mem_univ _, rfl⟩⟩, ?_⟩
  rintro A ⟨hA, hv⟩
  obtain ⟨j, _, rfl⟩ := mem_image.mp hA
  obtain ⟨b, _, hb⟩ := mem_image.mp hv
  have := x.injective (show x (j, b) = x (i, a) from hb)
  rw [(Prod.mk.inj this).1]

omit [Fintype V] in
theorem parts_edge (E : Finset (Finset V)) (x : Fin N × Fin k ↪ V) :
    parts x ⊆ E ↔ ∀ i, Edge E (row x i) := by
  constructor
  · intro h i
    exact ⟨fun a b q => (Prod.mk.inj (x.injective q)).2, h (mem_image_of_mem _ (mem_univ i))⟩
  · intro h A hA
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    exact (h i).2

theorem perfect_card (k0 : 0 < k) (hV : Fintype.card V = k * N) {M : Finset (Finset V)}
    (h : Perfect M) (uni : ∀ A ∈ M, A.card = k) : M.card = N := by
  have h1 : ∑ A ∈ M, A.card = Fintype.card V * 1 := by
    refine sum_card fun v => ?_
    obtain ⟨A, hA, hu⟩ := h v
    rw [card_eq_one]
    refine ⟨A, eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr hA, fun B hB => ?_⟩⟩
    exact hu B (mem_filter.mp hB)
  rw [sum_congr rfl uni, sum_const, smul_eq_mul, mul_one, hV, mul_comm] at h1
  exact Nat.eq_of_mul_eq_mul_left k0 h1

theorem parts_surj (k0 : 0 < k) (hV : Fintype.card V = k * N) {M : Finset (Finset V)}
    (h : Perfect M) (uni : ∀ A ∈ M, A.card = k) :
    ∃ x : Fin N × Fin k ↪ V, parts x = M := by
  have cM : Fintype.card (Fin N) = Fintype.card {A // A ∈ M} := by
    rw [Fintype.card_fin, Fintype.card_coe, perfect_card k0 hV h uni]
  let e : Fin N ≃ {A // A ∈ M} := Fintype.equivOfCardEq cM
  have cA (A : {A // A ∈ M}) : Fintype.card (Fin k) = Fintype.card {v // v ∈ A.1} := by
    rw [Fintype.card_fin, Fintype.card_coe, uni A A.2]
  let τ (A : {A // A ∈ M}) : Fin k ≃ {v // v ∈ A.1} := Fintype.equivOfCardEq (cA A)
  have inj : Function.Injective fun p : Fin N × Fin k => (τ (e p.1) p.2).1 := by
    rintro ⟨i, a⟩ ⟨j, b⟩ q
    simp only at q
    obtain ⟨A, _, hu⟩ := h (τ (e i) a).1
    have h1 := hu (e i).1 ⟨(e i).2, (τ (e i) a).2⟩
    have h2 := hu (e j).1 ⟨(e j).2, by rw [q]; exact (τ (e j) b).2⟩
    have ij : i = j := e.injective (Subtype.ext (h1.trans h2.symm))
    subst ij
    rw [(τ (e i)).injective (Subtype.ext q)]
  refine ⟨⟨_, inj⟩, ?_⟩
  have im (i : Fin N) : univ.image (row (fun p : Fin N × Fin k => (τ (e p.1) p.2).1) i) =
      (e i).1 := by
    ext v
    simp only [mem_image, mem_univ, true_and, row]
    constructor
    · rintro ⟨a, rfl⟩; exact (τ (e i) a).2
    · intro hv
      exact ⟨(τ (e i)).symm ⟨v, hv⟩, by simp⟩
  ext A
  simp only [parts, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact (im i).symm ▸ (e i).2
  · intro hA
    exact ⟨e.symm ⟨A, hA⟩, by rw [show ⇑(⟨_, inj⟩ : Fin N × Fin k ↪ V) =
      fun p : Fin N × Fin k => (τ (e p.1) p.2).1 from rfl, im]; simp⟩

omit [Fintype V] in
theorem parts_map (x : Fin N × Fin k ↪ V) (π : Equiv.Perm V) :
    parts (x.trans π.toEmbedding) = (parts x).image fun A => A.image π := by
  unfold parts
  rw [image_image]
  refine image_congr fun i _ => ?_
  simp only [Function.comp]
  rw [image_image]
  rfl

theorem fibre_le (k0 : 0 < k) (hV : Fintype.card V = k * N) {M M' : Finset (Finset V)}
    (h : Perfect M) (uni : ∀ A ∈ M, A.card = k) (h' : Perfect M') (uni' : ∀ A ∈ M', A.card = k) :
    (univ.filter fun x : Fin N × Fin k ↪ V => parts x = M).card ≤
      (univ.filter fun x : Fin N × Fin k ↪ V => parts x = M').card := by
  obtain ⟨x₀, h₀⟩ := parts_surj k0 hV h uni
  obtain ⟨x₁, h₁⟩ := parts_surj k0 hV h' uni'
  let π : Equiv.Perm V := (Equiv.ofBijective x₀ (arr_bijective hV x₀)).symm.trans
    (Equiv.ofBijective x₁ (arr_bijective hV x₁))
  have hπ : x₀.trans π.toEmbedding = x₁ := by
    ext p
    change Equiv.ofBijective x₁ (arr_bijective hV x₁)
      ((Equiv.ofBijective x₀ (arr_bijective hV x₀)).symm (x₀ p)) = x₁ p
    have : (Equiv.ofBijective x₀ (arr_bijective hV x₀)).symm (x₀ p) = p :=
      (Equiv.ofBijective x₀ (arr_bijective hV x₀)).symm_apply_apply p
    rw [this]; rfl
  refine card_le_card_of_injOn (fun x => x.trans π.toEmbedding) (fun x hx => ?_) ?_
  · have hx := (mem_filter.mp (mem_coe.mp hx)).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    rw [parts_map, hx, ← h₀, ← parts_map, hπ, h₁]
  · intro x _ x' _ q
    ext p
    exact π.injective (congrArg (fun y : Fin N × Fin k ↪ V => y p) q)

/-- `arrangements(E) / n! = Φ(E) / Φ(K)` in integer form -/
theorem arrangements_mul (k0 : 0 < k) (hV : Fintype.card V = k * N) (E K : Finset (Finset V))
    (hE : ∀ A ∈ E, A.card = k) (hK : ∀ A, A ∈ K ↔ A.card = k) :
    arrangements (Edge (k := k) E) N * (K.powerset.filter Perfect).card =
      (E.powerset.filter Perfect).card * (Fintype.card V).factorial := by
  let F (M : Finset (Finset V)) := (univ.filter fun x : Fin N × Fin k ↪ V => parts x = M).card
  have unif {E' : Finset (Finset V)} (h' : ∀ A ∈ E', A.card = k) {M}
      (hM : M ∈ E'.powerset.filter Perfect) : Perfect M ∧ ∀ A ∈ M, A.card = k := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hM
    exact ⟨h2, fun A hA => h' A (mem_powerset.mp h1 hA)⟩
  have total (E' : Finset (Finset V)) : arrangements (Edge (k := k) E') N =
      ∑ M ∈ E'.powerset.filter Perfect, F M := by
    unfold arrangements
    rw [card_eq_sum_card_fiberwise (f := parts) (t := E'.powerset.filter Perfect)]
    · refine sum_congr rfl fun M hM => congrArg card ?_
      ext x
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rw [← parts_edge, h]
      exact mem_powerset.mp (mem_filter.mp hM).1
    · intro x hx
      have hx := (mem_filter.mp (mem_coe.mp hx)).2
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr ((parts_edge E' x).mpr hx),
        parts_perfect hV x⟩)
  have all : arrangements (Edge (k := k) K) N = (Fintype.card V).factorial := by
    unfold arrangements
    rw [filter_true_of_mem, card_univ, Fintype.card_embedding_eq]
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm N k, ← hV,
        Nat.descFactorial_self]
    · intro x _ i
      have inj : Function.Injective (row x i) := fun a b q => (Prod.mk.inj (x.injective q)).2
      exact ⟨inj, (hK _).mpr (by rw [card_image_of_injective _ inj]; simp)⟩
  by_cases ne : (E.powerset.filter Perfect).Nonempty
  · obtain ⟨M₀, hM₀⟩ := ne
    have u₀ := unif hE hM₀
    have const {E' : Finset (Finset V)} (h' : ∀ A ∈ E', A.card = k) :
        arrangements (Edge (k := k) E') N = (E'.powerset.filter Perfect).card * F M₀ := by
      rw [total, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun M hM => ?_
      have u := unif h' hM
      exact le_antisymm (fibre_le k0 hV u.1 u.2 u₀.1 u₀.2) (fibre_le k0 hV u₀.1 u₀.2 u.1 u.2)
    rw [← all, const hE, const fun A hA => (hK A).mp hA]
    ring
  · rw [not_nonempty_iff_eq_empty] at ne
    rw [total, ne]; simp

end DenseMatchings

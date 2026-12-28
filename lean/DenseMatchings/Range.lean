import DenseMatchings.Reform

/-! The lower bound for graphs whose least degree exceeds `1 - 1 / r`. -/
noncomputable section
open Finset
open scoped Classical
namespace DenseMatchings

theorem Supply.mono {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {Leg : (Fin k → V) → Prop}
    {α η D β η' D' β' : ℝ} (h : Supply Leg α η D β) (h1 : η ≤ η') (h2 : D ≤ D') (h3 : β ≤ β') :
    Supply Leg α η' D' β' := by
  intro Z N' hZ N0 hc
  obtain ⟨w, f, e⟩ := h Z N' hZ N0 hc
  exact ⟨w, f.mono N0 h1 h2, e.trans h3⟩

/-- consecutive blocks of `d` positions -/
def blocks {k r d : ℕ} (hr : k ≤ r * d) (a : Fin k) : Fin r :=
  ⟨a / d, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact a.2.trans_le hr)⟩

theorem blocks_card {k r d : ℕ} (hr : k ≤ r * d) (d0 : 0 < d) (i : Fin r) :
    Fintype.card (Fib (blocks hr) i) ≤ d := by
  have : Function.Injective fun a : Fib (blocks hr) i => (⟨a.1 % d, Nat.mod_lt _ d0⟩ : Fin d) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have h1 : (a : ℕ) % d = b % d := congrArg Fin.val h
    have h2 : (a : ℕ) / d = b / d := (congrArg Fin.val ha).trans (congrArg Fin.val hb).symm
    refine Subtype.ext (Fin.ext ?_)
    change (a : ℕ) = b
    rw [← Nat.div_add_mod (a : ℕ) d, ← Nat.div_add_mod (b : ℕ) d, h1, h2]
  simpa using Fintype.card_le_of_injective _ this

theorem inv_cost {r p ρ x : ℝ} (hp : r * (1 - p) < 1) (r1 : 1 ≤ r) (hρ : ρ ≤ 1)
    (hx : x < 1 - r * (1 - p)) :
    0 < cost r (p - x) (ρ - x) ∧
      1 / cost r (p - x) (ρ - x) =
        p + (1 - r * (1 - p)) * (ρ - p) / (1 - r * (ρ - p)) - x / (1 - r * (ρ - p)) := by
  have D : 0 < 1 - r * (ρ - p) := by
    have := mul_le_mul_of_nonneg_left (show ρ - p ≤ 1 - p by linarith) (show 0 ≤ r by linarith)
    linarith
  have D' : 0 < 1 - r * (1 - (p - x)) + (r - 1) * (1 - (ρ - x)) := by
    have e : 1 - r * (1 - (p - x)) + (r - 1) * (1 - (ρ - x)) =
        1 - r * (1 - p) - x + (r - 1) * (1 - ρ) := by ring
    have := mul_nonneg (show 0 ≤ r - 1 by linarith) (show 0 ≤ 1 - ρ by linarith)
    rw [e]; linarith
  have e : 1 - r * (1 - (p - x)) + r * (1 - (ρ - x)) = 1 - r * (ρ - p) := by ring
  unfold cost
  rw [e]
  refine ⟨div_pos D D', ?_⟩
  rw [one_div_div]
  field_simp
  ring

/-- The strict range: a lower bound in terms of arrangements. -/
theorem lower_strict {k d r : ℕ} [NeZero k] (hd : 1 ≤ d) (hdk : d ≤ k) (hr : k ≤ r * d)
    (r2 : 2 ≤ r) {p ε : ℝ} (hp : r * (1 - p) < 1) (p1 : p ≤ 1) (ε0 : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Finset V)) (N : ℕ) (ρ : ℝ),
      N₀ ≤ N → Fintype.card V = k * N → (∀ A ∈ E, A.card = k) →
      (∀ S : Finset V, S.card = d → p * ((Fintype.card V - d).choose (k - d) : ℕ) ≤
        (E.filter fun A => S ⊆ A).card) →
      p ≤ ρ → ρ ≤ 1 → ρ * ((Fintype.card V).choose k : ℕ) ≤ E.card →
      ∃ t : ℝ, 0 ≤ t ∧ p + (1 - r * (1 - p)) * (ρ - p) / (1 - r * (ρ - p)) - ε ≤ t ∧
        t ^ N * (Fintype.card V).factorial ≤ arrangements (Edge (k := k) E) N := by
  have k0 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  have r2' : (2 : ℝ) ≤ r := by exact_mod_cast r2
  have r0 : (0 : ℝ) < r := by linarith
  set c := 1 - r * (1 - p) with hc
  have c0 : 0 < c := by linarith
  have c1 : c ≤ 1 := by
    have : 0 ≤ r * (1 - p) := mul_nonneg r0.le (by linarith)
    linarith
  set x := min (c / (2 * r)) (c * ε / 2) with hx
  have x0 : 0 < x := by positivity
  have x1 : r * x ≤ c / 2 := by
    have : x ≤ c / (2 * r) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have x2 : x ≤ c * ε / 2 := min_le_right _ _
  have xc : x < c := by
    have : x ≤ r * x := le_mul_of_one_le_left x0.le (by linarith)
    linarith
  have small : r * (1 - (p - x)) < 1 := by
    have : r * (1 - (p - x)) = r * (1 - p) + r * x := by ring
    linarith
  set δ := 1 / 2 + c / (2 * r) with δe
  have δ0 : 1 / 2 < δ := by
    have : 0 < c / (2 * r) := by positivity
    linarith
  have hδ : δ ≤ p - x := by
    have h1 : c / (2 * r) * (2 * r) = c := div_mul_cancel₀ _ (by positivity)
    have h2 : r * (1 - (p - x)) ≤ 1 - c / 2 := by
      have : r * (1 - (p - x)) = 1 - c + r * x := by rw [hc]; ring
      linarith
    refine le_of_mul_le_mul_left (?_ : r * δ ≤ r * (p - x)) r0
    have h3 : r * δ = r / 2 + c / 2 := by rw [δe]; field_simp
    linarith
  have δ1 : δ ≤ 1 := hδ.trans (by linarith)
  set α := min (x / (2 * k)) (1 / 2) with hα
  have α0 : 0 < α := by positivity
  have α1 : k * α ≤ x / 2 := by
    have : α ≤ x / (2 * k) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set θ := max (1 - ε / 2) (1 / 2) with hθ
  have θ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have θ1 : θ < 1 := max_lt (by linarith) (by norm_num)
  obtain ⟨η, η0, N₁, key⟩ := lower (k := k) (δ := δ) (D := 2 * (r / (p - x))) (θ := θ) (α := α)
    δ0 δ1 (by
      have : 0 < p - x := by linarith
      positivity) θ0 θ1 α0
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (2 * k / x)
  refine ⟨max N₁ (max N₂ (4 * k)), ?_⟩
  intro V _ _ E N ρ hN hV uni deg pρ ρ1 den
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
  have sup := supply_strict (blk := blocks hr) (blocks_card hr hd) k0 hdk E uni p1 ρ1 pρ deg den
    large (min_le_right _ _) (α := α) (x := x) (by linarith) (by linarith) small
  obtain ⟨c0', inv⟩ := inv_cost (r := r) (p := p) (ρ := ρ) (x := x) hp (by linarith) ρ1 xc
  have D : c ≤ 1 - r * (ρ - p) := by
    have := mul_le_mul_of_nonneg_left (show ρ - p ≤ 1 - p by linarith) r0.le
    linarith
  have D0 : 0 < 1 - r * (ρ - p) := c0.trans_le D
  have inv1 : 1 / cost r (p - x) (ρ - x) ≤ 1 := by
    unfold cost
    rw [one_div_div]
    have e : 1 - r * (1 - (p - x)) + r * (1 - (ρ - x)) = 1 - r * (ρ - p) := by ring
    rw [e, div_le_one D0]
    have e2 : 1 - r * (ρ - p) - (1 - r * (1 - (p - x)) + (r - 1) * (1 - (ρ - x))) =
        1 - ρ + x := by ring
    linarith
  have β1 : 1 ≤ cost r (p - x) (ρ - x) := by rwa [div_le_one c0'] at inv1
  have main := key (Edge (k := k) E) N _ (fun y hy => hy.1) n1 hV (fun v => ?_)
    (sup.mono η0.le le_rfl le_rfl) β1
  · refine ⟨θ / cost r (p - x) (ρ - x), by positivity, ?_, main⟩
    have h1 : x / (1 - r * (ρ - p)) ≤ ε / 2 := by
      rw [div_le_iff₀ D0]
      calc x ≤ ε / 2 * c := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left D (by linarith)
    have h2 : 1 - ε / 2 ≤ θ := le_max_left _ _
    have h3 : 0 < 1 / cost r (p - x) (ρ - x) := by positivity
    rw [div_eq_mul_one_div θ]
    have h4 : (1 - ε / 2) * (1 / cost r (p - x) (ρ - x)) ≤ θ * (1 / cost r (p - x) (ρ - x)) :=
      mul_le_mul_of_nonneg_right h2 h3.le
    refine le_trans ?_ h4
    have h5 : 1 / cost r (p - x) (ρ - x) * (ε / 2) ≤ 1 * (ε / 2) :=
      mul_le_mul_of_nonneg_right inv1 (by linarith)
    rw [inv] at h5 ⊢
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_right hδ ?_) (first_deg E uni hdk hd kn p1 deg
      (hx1.trans (by linarith)) (by linarith) v)
    unfold slice; positivity

end DenseMatchings

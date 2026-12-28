import DenseMatchings.Moments

/-! Second moments and Chebyshev bounds for counting functions of the free set. -/
noncomputable section
open Finset
namespace DenseMatchings

variable {V α ι : Type*} [DecidableEq V] [Fintype V] [Fintype α]
variable {S : α → Finset V} {w : α → ℝ}

/-- weight of the members of a family contained in `U` -/
def held (s : Finset ι) (h : ι → ℝ) (R : ι → Finset V) (U : Finset V) : ℝ :=
  ∑ i ∈ s, h i * if R i ⊆ U then 1 else 0

omit [Fintype V] in
theorem held_mono {s : Finset ι} {h : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ h i) (R : ι → Finset V)
    {U U' : Finset V} (hU : U ⊆ U') : held s h R U ≤ held s h R U' := by
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h0 i hi)
  split_ifs with a b
  · exact le_rfl
  · exact absurd (a.trans hU) b
  · exact zero_le_one
  · exact le_rfl

theorem second_moment (hw : 0 ≤ w) (one : ∑ a, w a = 1) {t : ℕ} {φ δ : ℝ} {m : ℕ}
    (p0 : 0 ≤ φ) (p1 : φ ≤ 1)
    (close : ∀ T : Finset V, T.card ≤ 2 * m → |alive S w univ T t - φ ^ T.card| ≤ δ)
    (s : Finset ι) (h : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ h i) (R : ι → Finset V)
    (hR : ∀ i ∈ s, (R i).card = m) (h1 : ∑ i ∈ s, h i ≤ 1) {ω : ℝ}
    (hω : ∑ i ∈ s, ∑ j ∈ s with ¬Disjoint (R i) (R j), h i * h j ≤ ω) :
    Ex w t (fun l => (held s h R (free S univ l) - φ ^ m) ^ 2) ≤
      (1 - ∑ i ∈ s, h i) ^ 2 + 3 * δ + ω := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans (close ∅ (by simp))
  set σ := ∑ i ∈ s, h i with hσ
  have σ0 : 0 ≤ σ := sum_nonneg h0
  have expand : Ex w t (fun l => (held s h R (free S univ l) - φ ^ m) ^ 2) =
      (∑ i ∈ s, ∑ j ∈ s, h i * h j * alive S w univ (R i ∪ R j) t) -
        2 * φ ^ m * (∑ i ∈ s, h i * alive S w univ (R i) t) + φ ^ m * φ ^ m := by
    have c : φ ^ m * φ ^ m = Ex w t (fun _ => φ ^ m * φ ^ m) := by rw [ex_const, one]; simp
    rw [c]
    unfold alive
    simp only [← ex_mul, ← ex_sum, ← ex_sub, ← ex_add]
    refine ex_congr w fun l _ => ?_
    have sq : held s h R (free S univ l) * held s h R (free S univ l) =
        ∑ i ∈ s, ∑ j ∈ s, h i * h j * if R i ∪ R j ⊆ free S univ l then 1 else 0 := by
      unfold held
      rw [sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [union_subset_iff]
      split_ifs <;> simp_all
    rw [← sq]
    unfold held
    ring
  rw [expand]
  have quad : ∑ i ∈ s, ∑ j ∈ s, h i * h j * alive S w univ (R i ∪ R j) t ≤
      σ ^ 2 * (φ ^ m * φ ^ m + δ) + ω := by
    have each (i) (hi : i ∈ s) (j) (hj : j ∈ s) : h i * h j * alive S w univ (R i ∪ R j) t ≤
        h i * h j * (φ ^ m * φ ^ m + δ) + if ¬Disjoint (R i) (R j) then h i * h j else 0 := by
      have hh : 0 ≤ h i * h j := mul_nonneg (h0 i hi) (h0 j hj)
      by_cases dis : Disjoint (R i) (R j)
      · have cu : (R i ∪ R j).card = m + m := by rw [card_union_of_disjoint dis, hR i hi, hR j hj]
        have := (abs_le.mp (close (R i ∪ R j) (by omega))).2
        rw [cu, pow_add] at this
        simp only [dis, not_true_eq_false, ite_false, add_zero]
        exact mul_le_mul_of_nonneg_left (by linarith) hh
      · have := alive_le_one S hw one univ (R i ∪ R j) t
        have q : 0 ≤ φ ^ m * φ ^ m + δ := by positivity
        simp only [dis, not_false_eq_true, ite_true]
        nlinarith [mul_le_mul_of_nonneg_left this hh, mul_nonneg hh q]
    refine (sum_le_sum fun i hi => sum_le_sum fun j hj => each i hi j hj).trans ?_
    simp only [sum_add_distrib, ← sum_filter]
    have : ∑ i ∈ s, ∑ j ∈ s, h i * h j * (φ ^ m * φ ^ m + δ) = σ ^ 2 * (φ ^ m * φ ^ m + δ) := by
      simp only [← sum_mul, ← mul_sum]; rw [hσ]; ring
    rw [this]
    linarith
  have lin : σ * (φ ^ m - δ) ≤ ∑ i ∈ s, h i * alive S w univ (R i) t := by
    rw [hσ, sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h0 i hi)
    have := (abs_le.mp (close (R i) (by rw [hR i hi]; omega))).1
    rw [hR i hi] at this
    linarith
  have f0 : 0 ≤ φ ^ m := by positivity
  have f1 : φ ^ m ≤ 1 := pow_le_one₀ p0 p1
  have lin' := mul_le_mul_of_nonneg_left lin (mul_nonneg zero_le_two f0)
  have s1 : σ ^ 2 * δ ≤ δ := by nlinarith [mul_nonneg σ0 δ0, mul_le_mul_of_nonneg_right h1 δ0]
  have s2 : φ ^ m * (σ * δ) ≤ δ := by
    calc φ ^ m * (σ * δ) ≤ 1 * (1 * δ) :=
          mul_le_mul f1 (mul_le_mul_of_nonneg_right h1 δ0) (by positivity) zero_le_one
      _ = δ := by ring
  have s3 : φ ^ m * φ ^ m * (1 - σ) ^ 2 ≤ (1 - σ) ^ 2 := by
    calc φ ^ m * φ ^ m * (1 - σ) ^ 2 ≤ 1 * (1 - σ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = _ := one_mul _
  nlinarith

/-- Chebyshev -/
theorem chebyshev (hw : 0 ≤ w) {t : ℕ} (X : List α → ℝ) (c : ℝ) {ε B : ℝ} (hε : 0 < ε)
    (h : Ex w t (fun l => (X l - c) ^ 2) ≤ B) :
    Ex w t (fun l => if |X l - c| ≤ ε then 0 else 1) ≤ B / ε ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm, ← ex_mul]
  refine (ex_mono hw fun l _ => ?_).trans h
  split_ifs with a
  · rw [mul_zero]; positivity
  · rw [mul_one, ← sq_abs (X l - c)]
    exact pow_le_pow_left₀ hε.le (not_le.mp a).le 2

variable {k : ℕ} {N η D : ℝ}

/-- probability that a proposal fits into `U` -/
def mass (S : α → Finset V) (w : α → ℝ) (U : Finset V) : ℝ :=
  held (univ.filter fun a => (S a).Nonempty) w S U

omit [Fintype V] in
theorem mass_eq (U : Finset V) :
    mass S w U = ∑ a, w a * if S a ⊆ U ∧ (S a).Nonempty then 1 else 0 := by
  unfold mass held
  rw [sum_filter]
  exact sum_congr rfl fun a _ => by split_ifs <;> simp_all

theorem Flat.total (h : Flat S w k N η D) (hk : 1 ≤ k) (hN : 0 < N)
    (hV : (Fintype.card V : ℝ) = k * N) :
    |1 - ∑ a with (S a).Nonempty, w a| ≤ η := by
  have inc := h.incidence univ
  simp only [inter_univ, card_univ, hV] at inc
  have e : ∑ a, w a * ((S a).card : ℝ) = k * ∑ a with (S a).Nonempty, w a := by
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    rcases h.size a with e | e
    · simp [e]
    · have : (S a).Nonempty := card_pos.mp (by omega)
      rw [ite_eq_left this, e]; ring
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : (k : ℝ) * N / N = k := by field_simp
  have e2 : (k : ℝ) * N * (η / N) = k * η := by field_simp
  rw [e, e1, e2, abs_le] at inc
  rw [abs_le]
  constructor <;> nlinarith [inc.1, inc.2]

theorem Flat.mass_moment (h : Flat S w k N η D) (hk : 1 ≤ k) (hN : 0 < N) (hη1 : η ≤ 1)
    (hV : (Fintype.card V : ℝ) = k * N) {t : ℕ} {φ δ : ℝ} (p0 : 0 ≤ φ) (p1 : φ ≤ 1)
    (close : ∀ T : Finset V, T.card ≤ 2 * k → |alive S w univ T t - φ ^ T.card| ≤ δ) :
    Ex w t (fun l => (mass S w (free S univ l) - φ ^ k) ^ 2) ≤ η ^ 2 + 3 * δ + 2 * k / N := by
  have tot := h.total hk hN hV
  have le1 : ∑ a with (S a).Nonempty, w a ≤ 1 := by
    rw [← h.one]
    exact sum_le_univ_sum_of_nonneg h.nonneg
  have ov : ∑ a ∈ univ.filter (fun a => (S a).Nonempty),
      ∑ b ∈ (univ.filter fun a => (S a).Nonempty) with ¬Disjoint (S a) (S b), w a * w b ≤
        2 * k / N := by
    have each (a : α) : ∑ b ∈ (univ.filter fun a => (S a).Nonempty) with ¬Disjoint (S a) (S b),
        w a * w b ≤ w a * (2 * k / N) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (h.nonneg a)
      have inc := (abs_le.mp (h.incidence (S a))).2
      have ca : ((S a).card : ℝ) ≤ k := by
        rcases h.size a with e | e
        · simp [e]
        · rw [e]
      have lhs : ∑ b ∈ (univ.filter fun a => (S a).Nonempty) with ¬Disjoint (S a) (S b), w b ≤
          ∑ b, w b * ((S b ∩ S a).card : ℝ) := by
        rw [filter_filter, sum_filter]
        refine sum_le_sum fun b _ => ?_
        split_ifs with hb
        · have : 1 ≤ (S b ∩ S a).card := card_pos.mpr (by
            rw [inter_comm]; exact not_disjoint_iff_nonempty_inter.mp hb.2)
          exact le_mul_of_one_le_right (h.nonneg b) (by exact_mod_cast this)
        · exact mul_nonneg (h.nonneg b) (Nat.cast_nonneg _)
      refine lhs.trans ?_
      have x1 : ((S a).card : ℝ) / N ≤ k / N := div_le_div_of_nonneg_right ca hN.le
      have x2 : ((S a).card : ℝ) * (η / N) ≤ k / N := by
        calc ((S a).card : ℝ) * (η / N) ≤ (S a).card * (1 / N) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hη1 hN.le) (Nat.cast_nonneg _)
          _ = (S a).card / N := by ring
          _ ≤ _ := x1
      have : 2 * (k : ℝ) / N = k / N + k / N := by ring
      linarith
    refine (sum_le_sum fun a _ => each a).trans ?_
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) le1
  have := second_moment (S := S) h.nonneg h.one p0 p1 close
    (univ.filter fun a => (S a).Nonempty) w (fun a _ => h.nonneg a) S
    (fun a ha => by
      rcases h.size a with e | e
      · simp [e] at ha
      · exact e) le1 ov
  refine this.trans ?_
  have : (1 - ∑ a with (S a).Nonempty, w a) ^ 2 ≤ η ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) tot 2
  linarith

theorem Flat.size_moment (h : Flat S w k N η D) (hk : 1 ≤ k) [Nonempty V]
    {t : ℕ} {φ δ : ℝ} (p0 : 0 ≤ φ) (p1 : φ ≤ 1)
    (close : ∀ T : Finset V, T.card ≤ 2 * k → |alive S w univ T t - φ ^ T.card| ≤ δ) :
    Ex w t (fun l => (((free S univ l).card : ℝ) / Fintype.card V - φ) ^ 2) ≤
      3 * δ + 1 / Fintype.card V := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have := second_moment (S := S) (m := 1) h.nonneg h.one p0 p1
    (fun T hT => close T (by omega)) (univ : Finset V) (fun _ => 1 / (Fintype.card V : ℝ))
    (fun _ _ => by positivity) (fun v => {v}) (fun _ _ => card_singleton _)
    (by simp [n0.ne']) (ω := 1 / Fintype.card V) (by
      have (v : V) : ∑ u with ¬Disjoint ({v} : Finset V) {u},
          1 / (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ)) =
          1 / (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ)) := by
        have : (univ.filter fun u => ¬Disjoint ({v} : Finset V) {u}) = {v} := by
          ext u; simp [eq_comm]
        rw [this, sum_singleton]
      simp only [this, sum_const, card_univ, nsmul_eq_mul]
      exact le_of_eq (by field_simp))
  have e (U : Finset V) : held univ (fun _ => 1 / (Fintype.card V : ℝ)) (fun v => {v}) U =
      (U.card : ℝ) / Fintype.card V := by
    unfold held
    rw [← mul_sum]
    simp only [singleton_subset_iff, sum_boole]
    rw [filter_mem_eq_inter, univ_inter]; ring
  simp only [e, pow_one] at this
  refine this.trans (le_of_eq ?_)
  simp [n0.ne']

end DenseMatchings

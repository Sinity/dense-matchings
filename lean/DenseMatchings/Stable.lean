import DenseMatchings.Strict

/-! A stability inequality for sums of independent nonnegative functions. -/
noncomputable section
open Finset
open scoped Classical
namespace DenseMatchings

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]

theorem unif_abs {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : |unif Ω f| ≤ unif Ω fun x => |f x| := by
  rw [abs_le, ← map_neg]
  exact ⟨unif_mono fun x => neg_abs_le (f x), unif_mono fun x => le_abs_self (f x)⟩

theorem unif_comm {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] (F : Ω → Λ → ℝ) :
    unif Ω (fun x => unif Λ fun a => F x a) = unif Λ fun a => unif Ω fun x => F x a := by
  simp only [unif_apply, ← sum_div]
  rw [sum_comm, div_right_comm]

theorem unif_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) : unif Ω (fun _ => c) = c := by
  have : (fun _ : Ω => c) = c • (1 : Ω → ℝ) := by funext; simp
  rw [this, map_smul, unif_one, smul_eq_mul, mul_one]

/-- one coordinate may be resampled -/
theorem unif_update [∀ i, Nonempty (A i)] (i : I) (F : (∀ i, A i) → ℝ) :
    unif (A i) (fun a => unif (∀ i, A i) fun x => F (Function.update x i a)) =
      unif (∀ i, A i) F := by
  let σ : A i × (∀ i, A i) → A i × (∀ i, A i) := fun p => (p.2 i, Function.update p.2 i p.1)
  have inv : Function.Involutive σ := fun p => by simp [σ]
  have h : ∑ p : A i × (∀ i, A i), F (Function.update p.2 i p.1) =
      ∑ p : A i × (∀ i, A i), F p.2 :=
    (Equiv.sum_comp inv.toPerm fun p => F p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  have n : (Fintype.card (A i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [unif_apply, ← sum_div]
  rw [h]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- partial sums -/
def tot (S : Finset I) (y : ∀ i, A i → ℝ) (x : ∀ i, A i) : ℝ := ∑ j ∈ S, y j (x j)

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem tot_update {S : Finset I} (y : ∀ i, A i → ℝ) (x : ∀ i, A i) {j : I} (hj : j ∈ S) (a : A j) :
    tot S y (Function.update x j a) = tot S y x - y j (x j) + y j a := by
  unfold tot
  rw [← add_sum_erase _ _ hj, ← add_sum_erase _ (fun j => y j (x j)) hj, Function.update_self]
  have : ∑ l ∈ S.erase j, y l (Function.update x j a l) = ∑ l ∈ S.erase j, y l (x l) :=
    sum_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]
  rw [this]; ring

/-- mean absolute deviation -/
def dev {B : Type} [Fintype B] (y : B → ℝ) : ℝ := unif B fun a => |y a - unif B y|

theorem dev_nonneg {B : Type} [Fintype B] (y : B → ℝ) : 0 ≤ dev y := by
  have := unif_mono (Ω := B) (a := 0) (b := fun a => |y a - unif B y|) fun a => abs_nonneg _
  rwa [map_zero] at this

theorem pair_spread [∀ i, Nonempty (A i)] {S : Finset I} (y : ∀ i, A i → ℝ) {j l : I}
    (hj : j ∈ S) (hl : l ∈ S) (jl : j ≠ l) :
    dev (y j) * dev (y l) ≤
      2 * unif (∀ i, A i) fun x => |tot S y x * (tot S y x - 1)| := by
  let φ : (∀ i, A i) → ℝ := fun x => |tot S y x * (tot S y x - 1)|
  have pt (x : ∀ i, A i) : |y j (x j) - unif (A j) (y j)| * |y l (x l) - unif (A l) (y l)| ≤
      unif (A j) fun a => unif (A l) fun b => 1 / 2 * (φ x +
        φ (Function.update (Function.update x j a) l b) + φ (Function.update x l b) +
          φ (Function.update x j a)) := by
    have e : (y j (x j) - unif (A j) (y j)) * (y l (x l) - unif (A l) (y l)) =
        unif (A j) fun a => unif (A l) fun b =>
          (y j (x j) - y j a) * (y l (x l) - y l b) := by
      have s (B : Type) [Fintype B] [Nonempty B] (c : ℝ) (f : B → ℝ) :
          unif B (fun b => c - f b) = c - unif B f := by
        have : (fun b => c - f b) = (fun _ => c) - f := rfl
        rw [this, map_sub, unif_const]
      have m (B : Type) [Fintype B] (c : ℝ) (f : B → ℝ) :
          unif B (fun b => c * f b) = c * unif B f := by
        have : (fun b => c * f b) = c • f := rfl
        rw [this, map_smul, smul_eq_mul]
      have m' (B : Type) [Fintype B] (c : ℝ) (f : B → ℝ) :
          unif B (fun b => f b * c) = unif B f * c := by
        simp only [mul_comm _ c, m]
      simp only [m, m', s]
    rw [← abs_mul, e]
    refine (unif_abs _).trans (unif_mono fun a => (unif_abs _).trans (unif_mono fun b => ?_))
    have e1 := tot_update y x hj a
    have e2 := tot_update y x hl b
    have e3 := tot_update y (Function.update x j a) hl b
    rw [Function.update_of_ne jl.symm, e1] at e3
    have id : (y j (x j) - y j a) * (y l (x l) - y l b) = 1 / 2 * (tot S y x * (tot S y x - 1) +
        tot S y (Function.update (Function.update x j a) l b) *
          (tot S y (Function.update (Function.update x j a) l b) - 1) -
        tot S y (Function.update x l b) * (tot S y (Function.update x l b) - 1) -
        tot S y (Function.update x j a) * (tot S y (Function.update x j a) - 1)) := by
      rw [e1, e2, e3]; ring
    change |(y j (x j) - y j a) * (y l (x l) - y l b)| ≤ _
    rw [id, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _)
      le_rfl)) le_rfl)
  have h1 := unif_mono (Ω := ∀ i, A i) pt
  have h2 : unif (∀ i, A i) (fun x => |y j (x j) - unif (A j) (y j)| *
      |y l (x l) - unif (A l) (y l)|) = dev (y j) * dev (y l) :=
    unif_pair jl (fun a => |y j a - unif (A j) (y j)|) fun b => |y l b - unif (A l) (y l)|
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  rw [unif_comm]
  have step (a : A j) : unif (∀ i, A i) (fun x => unif (A l) fun b => 1 / 2 * (φ x +
        φ (Function.update (Function.update x j a) l b) + φ (Function.update x l b) +
          φ (Function.update x j a))) =
      unif (∀ i, A i) φ + unif (∀ i, A i) fun x => φ (Function.update x j a) := by
    rw [unif_comm]
    have split (b : A l) : unif (∀ i, A i) (fun x => 1 / 2 * (φ x +
        φ (Function.update (Function.update x j a) l b) + φ (Function.update x l b) +
          φ (Function.update x j a))) = 1 / 2 * (unif (∀ i, A i) φ +
        unif (∀ i, A i) (fun x => φ (Function.update (Function.update x j a) l b)) +
        unif (∀ i, A i) (fun x => φ (Function.update x l b)) +
        unif (∀ i, A i) fun x => φ (Function.update x j a)) := by
      simp only [unif_apply, ← mul_sum, sum_add_distrib]
      ring
    simp only [split]
    have lin : unif (A l) (fun b => 1 / 2 * (unif (∀ i, A i) φ +
        unif (∀ i, A i) (fun x => φ (Function.update (Function.update x j a) l b)) +
        unif (∀ i, A i) (fun x => φ (Function.update x l b)) +
        unif (∀ i, A i) fun x => φ (Function.update x j a))) =
        1 / 2 * (unif (A l) (fun _ => unif (∀ i, A i) φ) +
        unif (A l) (fun b => unif (∀ i, A i)
          (fun x => φ (Function.update (Function.update x j a) l b))) +
        unif (A l) (fun b => unif (∀ i, A i) (fun x => φ (Function.update x l b))) +
        unif (A l) fun _ => unif (∀ i, A i) fun x => φ (Function.update x j a)) := by
      rw [← map_add, ← map_add, ← map_add, ← smul_eq_mul, ← map_smul]
      rfl
    rw [lin, unif_const, unif_const, unif_update l φ]
    have : unif (A l) (fun b => unif (∀ i, A i)
        fun x => φ (Function.update (Function.update x j a) l b)) =
        unif (∀ i, A i) fun x => φ (Function.update x j a) := by
      have := unif_update l fun x => φ (Function.update x j a)
      rw [← this]
      refine congrArg _ (funext fun b => congrArg _ (funext fun x => ?_))
      rw [Function.update_comm jl.symm]
    rw [this]; ring
  simp only [step]
  have : unif (A j) (fun a => unif (∀ i, A i) φ +
      unif (∀ i, A i) fun x => φ (Function.update x j a)) =
      unif (A j) (fun _ => unif (∀ i, A i) φ) +
        unif (A j) fun a => unif (∀ i, A i) fun x => φ (Function.update x j a) := by
    rw [← map_add]; rfl
  rw [this, unif_const, unif_update j φ]
  ring

theorem unif_le {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    unif Ω f ≤ unif Ω g := unif_mono h

theorem unif_nonneg {Ω : Type*} [Fintype Ω] {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ unif Ω f := by
  have := unif_mono (Ω := Ω) (a := 0) (b := f) h
  rwa [map_zero] at this

theorem unif_tot [∀ i, Nonempty (A i)] (S : Finset I) (y : ∀ i, A i → ℝ) :
    unif (∀ i, A i) (tot S y) = ∑ j ∈ S, unif (A j) (y j) := by
  have : tot S y = ∑ j ∈ S, fun x : ∀ i, A i => y j (x j) := by
    funext x; simp [tot]
  rw [this, map_sum]
  exact sum_congr rfl fun j _ => unif_coord j (y j)

/-- the event that a partial sum reaches one -/
def reach (S : Finset I) (y : ∀ i, A i → ℝ) (x : ∀ i, A i) : ℝ := if 1 ≤ tot S y x then 1 else 0

theorem dev_lower [∀ i, Nonempty (A i)] (S : Finset I) (y : ∀ i, A i → ℝ) :
    unif (∀ i, A i) (reach S y) * (1 - ∑ j ∈ S, unif (A j) (y j)) ≤ ∑ j ∈ S, dev (y j) := by
  have e : ∑ j ∈ S, dev (y j) =
      unif (∀ i, A i) fun x => ∑ j ∈ S, |y j (x j) - unif (A j) (y j)| := by
    have : (fun x : ∀ i, A i => ∑ j ∈ S, |y j (x j) - unif (A j) (y j)|) =
        ∑ j ∈ S, fun x : ∀ i, A i => |y j (x j) - unif (A j) (y j)| := by funext x; simp
    rw [this, map_sum]
    exact sum_congr rfl fun j _ => (unif_coord j fun a => |y j a - unif (A j) (y j)|).symm
  have e2 : unif (∀ i, A i) (reach S y) * (1 - ∑ j ∈ S, unif (A j) (y j)) =
      unif (∀ i, A i) fun x => (1 - ∑ j ∈ S, unif (A j) (y j)) * reach S y x := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul]; rfl
  rw [e, e2]
  refine unif_le fun x => ?_
  have h : tot S y x - ∑ j ∈ S, unif (A j) (y j) ≤ ∑ j ∈ S, |y j (x j) - unif (A j) (y j)| := by
    unfold tot
    rw [← sum_sub_distrib]
    exact sum_le_sum fun j _ => le_abs_self _
  unfold reach
  split_ifs with q
  · linarith
  · rw [mul_zero]; exact sum_nonneg fun j _ => abs_nonneg _

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] in
theorem tot_bounds {S : Finset I} {y : ∀ i, A i → ℝ} (y0 : ∀ i a, 0 ≤ y i a)
    (y1 : ∀ i a, y i a ≤ 1) (x : ∀ i, A i) : 0 ≤ tot S y x ∧ tot S y x ≤ S.card := by
  refine ⟨sum_nonneg fun j _ => y0 j _, ?_⟩
  unfold tot
  calc ∑ j ∈ S, y j (x j) ≤ ∑ _j ∈ S, (1 : ℝ) := sum_le_sum fun j _ => y1 j _
    _ = S.card := by simp

theorem defect [∀ i, Nonempty (A i)] {S : Finset I} (S1 : 1 ≤ S.card) {y : ∀ i, A i → ℝ}
    (y0 : ∀ i a, 0 ≤ y i a) (y1 : ∀ i a, y i a ≤ 1) :
    (unif (∀ i, A i) fun x => |tot S y x * (tot S y x - 1)|) ≤
      S.card * (∑ j ∈ S, unif (A j) (y j) - unif (∀ i, A i) (reach S y)) := by
  have e : S.card * (∑ j ∈ S, unif (A j) (y j) - unif (∀ i, A i) (reach S y)) =
      unif (∀ i, A i) fun x => S.card * (tot S y x - reach S y x) := by
    rw [← unif_tot, ← map_sub, ← smul_eq_mul, ← map_smul]; rfl
  rw [e]
  refine unif_le fun x => ?_
  obtain ⟨t0, t1⟩ := tot_bounds (S := S) y0 y1 x
  have s1 : (1 : ℝ) ≤ S.card := by exact_mod_cast S1
  unfold reach
  split_ifs with q
  · rw [abs_of_nonneg (mul_nonneg t0 (by linarith))]
    exact mul_le_mul_of_nonneg_right t1 (by linarith)
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos t0 (by linarith)), sub_zero]
    have h1 : -(tot S y x * (tot S y x - 1)) = tot S y x * (1 - tot S y x) := by ring
    rw [h1]
    calc tot S y x * (1 - tot S y x) ≤ tot S y x * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) t0
      _ = 1 * tot S y x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right s1 t0

/-- the gain -/
def gap (r : ℝ) : ℝ := 1 / (100 * r ^ 6)

theorem stable_unit [∀ i, Nonempty (A i)] (r3 : 3 ≤ Fintype.card I) {y : ∀ i, A i → ℝ}
    (y0 : ∀ i a, 0 ≤ y i a) (y1 : ∀ i a, y i a ≤ 1)
    (h : ∀ i, 1 - 1 / (Fintype.card I : ℝ) - gap (Fintype.card I) ≤
      unif (∀ i, A i) (reach (univ.erase i) y)) :
    1 + gap (Fintype.card I) ≤ ∑ j, unif (A j) (y j) := by
  set r : ℝ := (Fintype.card I : ℝ) with hr
  have r3' : (3 : ℝ) ≤ r := by rw [hr]; exact_mod_cast r3
  have r0 : 0 < r := by linarith
  set γ := gap r with hγ
  have γ0 : 0 < γ := by rw [hγ]; unfold gap; positivity
  have γe : γ * (100 * r ^ 6) = 1 := by rw [hγ]; unfold gap; field_simp
  by_contra q
  push Not at q
  set e := ∑ j, unif (A j) (y j) with he
  have cS (i : I) : ((univ.erase i).card : ℝ) = r - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (by omega), hr]; simp
  have eS (i : I) : ∑ j ∈ univ.erase i, unif (A j) (y j) = e - unif (A i) (y i) := by
    rw [he, ← add_sum_erase univ _ (mem_univ i)]; ring
  set u : I → ℝ := fun i => unif (∀ i, A i) (reach (univ.erase i) y) with hu
  have L0 (i : I) : u i ≤ e - unif (A i) (y i) := by
    rw [← eS, ← unif_tot]
    refine unif_le fun x => ?_
    unfold reach
    split_ifs with q
    · exact q
    · exact (tot_bounds y0 y1 x).1
  have sumE : ∑ i, (e - unif (A i) (y i)) = (r - 1) * e := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hr, ← he]; ring
  have low (s : Finset I) : (s.card : ℝ) * (1 - 1 / r - γ) ≤ ∑ i ∈ s, u i := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => h i
  have re : (r - 1) * e ≤ (r - 1) * (1 + γ) := mul_le_mul_of_nonneg_left q.le (by linarith)
  have ri : r * (1 / r) = 1 := by field_simp
  -- small defect
  have L1 (i : I) : e - unif (A i) (y i) - u i ≤ 2 * r * γ := by
    have h1 : e - unif (A i) (y i) - u i ≤ ∑ i, (e - unif (A i) (y i) - u i) :=
      single_le_sum (f := fun i => e - unif (A i) (y i) - u i)
        (fun j _ => sub_nonneg.mpr (L0 j)) (mem_univ i)
    rw [sum_sub_distrib, sumE] at h1
    have h2 := low univ
    rw [card_univ, ← hr] at h2
    have h3 : r * (1 - 1 / r - γ) = r - 1 - r * γ := by rw [mul_sub, mul_sub, ri]; ring
    linarith
  -- means stay below one
  have m1 (i : I) : 1 / (2 * r) ≤ 1 - (e - unif (A i) (y i)) := by
    have h1 := low (univ.erase i)
    rw [cS] at h1
    have h2 : ∑ j ∈ univ.erase i, u j ≤ ∑ j ∈ univ.erase i, (e - unif (A j) (y j)) :=
      sum_le_sum fun j _ => L0 j
    rw [← add_sum_erase univ _ (mem_univ i)] at sumE
    have h3 : (r - 1) * (1 - 1 / r - γ) = r - 2 + 1 / r - (r - 1) * γ := by
      have : (r - 1) * (1 - 1 / r - γ) = r - 1 - (r * (1 / r) - 1 / r) - (r - 1) * γ := by ring
      rw [this, ri]; ring
    have h4 : 1 / (2 * r) = 1 / r / 2 := by field_simp
    have h5 : 2 * r * γ ≤ 1 / r / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      have : 2 * r * γ * (r * 2) ≤ γ * (100 * r ^ 6) := by
        have h6 : r ^ 2 ≤ r ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h7 := mul_le_mul_of_nonneg_left h6 γ0.le
        have h8 : 0 ≤ γ * r ^ 6 := by positivity
        linarith
      linarith
    rw [h4]; linarith
  have u2 (i : I) : 1 / 2 ≤ u i := by
    have h1 := h i
    have h2 : 1 / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3'
    have h3 : γ ≤ 1 / 100 := by
      have : (1 : ℝ) ≤ r ^ 6 := one_le_pow₀ (by linarith)
      have := mul_le_mul_of_nonneg_left this γ0.le
      linarith
    change _ ≤ u i at h1
    linarith
  -- a coordinate with large deviation away from any given one
  have wide (i : I) : ∃ j, j ≠ i ∧ 1 / (4 * r ^ 2) ≤ dev (y j) := by
    by_contra c
    push Not at c
    have h1 := dev_lower (univ.erase i) y
    rw [eS] at h1
    have h2 : 1 / 2 * (1 / (2 * r)) ≤ u i * (1 - (e - unif (A i) (y i))) :=
      mul_le_mul (u2 i) (m1 i) (by positivity) (by linarith [u2 i])
    have h3 : ∑ j ∈ univ.erase i, dev (y j) ≤ ∑ _j ∈ univ.erase i, 1 / (4 * r ^ 2) :=
      sum_le_sum fun j hj => (c j (ne_of_mem_erase hj)).le
    rw [sum_const, nsmul_eq_mul, cS] at h3
    have h4 : (r - 1) * (1 / (4 * r ^ 2)) = 1 / 2 * (1 / (2 * r)) - 1 / (4 * r ^ 2) := by
      field_simp; ring
    have h5 : 0 < 1 / (4 * r ^ 2) := by positivity
    linarith
  have ne : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j, -, hj⟩ := wide (Classical.arbitrary I)
  obtain ⟨l, lj, hl⟩ := wide j
  obtain ⟨i, ij, il⟩ : ∃ i, i ≠ j ∧ i ≠ l := by
    by_contra c
    push Not at c
    have : (univ : Finset I) ⊆ {j, l} := fun i _ => by
      by_cases q : i = j
      · simp [q]
      · simp [c i q]
    have := (card_le_card this).trans card_le_two
    rw [card_univ] at this
    omega
  have h1 := pair_spread (S := univ.erase i) y (mem_erase.mpr ⟨ij.symm, mem_univ j⟩)
    (mem_erase.mpr ⟨il.symm, mem_univ l⟩) lj.symm
  have h2 := defect (S := univ.erase i) (by
    rw [card_erase_of_mem (mem_univ i), card_univ]; omega) y0 y1
  rw [cS, eS] at h2
  have h3 : (r - 1) * (e - unif (A i) (y i) - u i) ≤ r * (2 * r * γ) :=
    mul_le_mul (by linarith) (L1 i) (sub_nonneg.mpr (L0 i)) r0.le
  have h4 : 1 / (4 * r ^ 2) * (1 / (4 * r ^ 2)) ≤ dev (y j) * dev (y l) :=
    mul_le_mul hj hl (by positivity) (dev_nonneg _)
  have h5 : 1 / (4 * r ^ 2) * (1 / (4 * r ^ 2)) ≤ 4 * r ^ 2 * γ := by
    refine h4.trans (h1.trans ?_)
    have : (unif (∀ i, A i) fun x => |tot (univ.erase i) y x * (tot (univ.erase i) y x - 1)|) ≤
        r * (2 * r * γ) := h2.trans h3
    linarith
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)] at h5
  have h6 : 4 * r ^ 2 * γ * (4 * r ^ 2 * (4 * r ^ 2)) = 64 / 100 * (γ * (100 * r ^ 6)) := by ring
  rw [h6, γe] at h5
  norm_num at h5

/-- If independent nonnegative terms have all sums without one term at least one with probability
nearly `1 - 1 / r`, then their total mean exceeds one by a fixed amount. -/
theorem stable [∀ i, Nonempty (A i)] (r3 : 3 ≤ Fintype.card I) {y : ∀ i, A i → ℝ}
    (y0 : ∀ i a, 0 ≤ y i a)
    (h : ∀ i, 1 - 1 / (Fintype.card I : ℝ) - gap (Fintype.card I) ≤
      unif (∀ i, A i) (reach (univ.erase i) y)) :
    1 + gap (Fintype.card I) ≤ ∑ j, unif (A j) (y j) := by
  refine (stable_unit (y := fun i a => min (y i a) 1) r3 (fun i a => le_min (y0 i a) zero_le_one)
    (fun i a => min_le_right _ _) fun i => (h i).trans (unif_le fun x => ?_)).trans
      (sum_le_sum fun j _ => unif_le fun a => min_le_left _ _)
  unfold reach
  split_ifs with q1 q2 q2
  · exact le_rfl
  · exfalso
    apply q2
    by_cases big : ∃ j ∈ univ.erase i, 1 ≤ y j (x j)
    · obtain ⟨j, hj, h1⟩ := big
      have := single_le_sum (f := fun j => min (y j (x j)) 1)
        (fun l _ => le_min (y0 l _) zero_le_one) hj
      refine le_trans ?_ this
      simp only [min_eq_right h1, le_refl]
    · push Not at big
      refine q1.trans (le_of_eq (sum_congr rfl fun j hj => ?_))
      exact (min_eq_left (big j hj).le).symm
  · exact zero_le_one
  · exact le_rfl

end DenseMatchings

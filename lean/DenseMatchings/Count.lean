import DenseMatchings.Fill

/-! Lower bound for the number of sequences of disjoint letters under a flat law. -/
noncomputable section
open Finset
namespace DenseMatchings

variable {V α : Type*} [DecidableEq V] [Fintype V] [Fintype α]
variable {S : α → Finset V} {w : α → ℝ}

omit [Fintype V] [Fintype α] in
theorem acc_snoc (S : α → Finset V) (l : List α) (a : α) : ∀ U, acc S U (l ++ [a]) =
    acc S U l ++ if (S a).Nonempty ∧ S a ⊆ free S U l then [a] else [] := by
  induction l with
  | nil =>
      intro U
      change (if (S a).Nonempty ∧ S a ⊆ U then [a] else []) =
        if (S a).Nonempty ∧ S a ⊆ U then [a] else []
      rfl
  | cons b l ih =>
      intro U
      rw [List.cons_append, acc, acc]
      split_ifs with h h' h'
      · have st : step S U b = U \ S b := by unfold step; exact ite_eq_left h.2
        rw [free_cons, st] at h'
        rw [ih, ite_eq_left h', List.cons_append]
      · have st : step S U b = U \ S b := by unfold step; exact ite_eq_left h.2
        rw [free_cons, st] at h'
        rw [ih, ite_eq_right h', List.cons_append]
      · rw [free_cons, step_eq h] at h'
        rw [ih, ite_eq_left h']
      · rw [free_cons, step_eq h] at h'
        rw [ih, ite_eq_right h']

/-- energy of the law on nonempty letters -/
def energy (S : α → Finset V) (w : α → ℝ) : ℝ := ∑ a with (S a).Nonempty, w a ^ 2

theorem expected_energy (one : ∑ a, w a = 1) {k : ℕ} {N τ : ℝ}
    (size : ∀ a, S a = ∅ ∨ (S a).card = k) (M : ℕ)
    (close : ∀ s < M, ∀ T : Finset V, T.card ≤ 2 * k →
      |alive S w univ T s - level k N s ^ T.card| ≤ τ) :
    Ex w M (fun l => ((acc S univ l).map w).sum) ≤
      energy S w * ∑ s ∈ range M, (level k N s ^ k + τ) := by
  induction M with
  | zero => simp [Ex, acc]
  | succ M ih =>
      have ih := ih fun s hs => close s (by omega)
      have e : Ex w (M + 1) (fun l => ((acc S univ l).map w).sum) =
          Ex w M (fun l => ((acc S univ l).map w).sum) +
            ∑ a with (S a).Nonempty, w a ^ 2 * alive S w univ (S a) M := by
        rw [ex_snoc]
        unfold alive
        simp only [← ex_mul, ← ex_sum, ← ex_add]
        refine ex_congr w fun l _ => ?_
        have (a : α) : w a * ((acc S univ (l ++ [a])).map w).sum =
            w a * ((acc S univ l).map w).sum +
              if (S a).Nonempty then w a ^ 2 * (if S a ⊆ free S univ l then 1 else 0) else 0 := by
          rw [acc_snoc]
          split_ifs <;> simp_all
          ring
        simp only [this, sum_add_distrib, ← sum_mul, one, one_mul, ← sum_filter]
      rw [e, sum_range_succ, mul_add]
      refine add_le_add ih ?_
      unfold energy
      rw [sum_mul]
      refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have ca : (S a).card = k := (size a).resolve_left (by simpa [ne_empty_iff_nonempty] using ha)
      have := (abs_le.mp (close M (by omega) (S a) (by omega))).2
      rw [ca] at this
      linarith

theorem pow_shift {x y a : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (a0 : 0 ≤ a)
    (h : x ≤ y + a) (k : ℕ) : x ^ k ≤ y ^ k + k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
      have yk : y ^ k ≤ 1 := pow_le_one₀ y0 y1
      have yk0 : 0 ≤ y ^ k := by positivity
      have ka : 0 ≤ (k : ℝ) * a := by positivity
      calc x ^ (k + 1) = x * x ^ k := by ring
        _ ≤ x * (y ^ k + k * a) := mul_le_mul_of_nonneg_left ih x0
        _ = x * y ^ k + x * (k * a) := by ring
        _ ≤ (y + a) * y ^ k + 1 * (k * a) :=
            add_le_add (mul_le_mul_of_nonneg_right h yk0) (mul_le_mul_of_nonneg_right x1 ka)
        _ = y ^ (k + 1) + a * y ^ k + k * a := by ring
        _ ≤ y ^ (k + 1) + a * 1 + k * a := by
            have := mul_le_mul_of_nonneg_left yk a0
            linarith
        _ = _ := by push_cast; ring

theorem grid {g m s : ℕ} (hm : 0 < m) (h : s ≤ g * m) :
    ∃ i i', i ≤ g ∧ i' ≤ g ∧ i * m ≤ s ∧ s ≤ i' * m ∧ i' * m ≤ i * m + m ∧ i ≤ i' := by
  rcases h.eq_or_lt with h | h
  · exact ⟨g, g, le_rfl, le_rfl, h.ge, h.le, by omega, le_rfl⟩
  · have h1 : s / m < g := (Nat.div_lt_iff_lt_mul hm).mpr h
    refine ⟨s / m, s / m + 1, h1.le, h1, Nat.div_mul_le_self s m, ?_, by rw [add_mul, one_mul],
      by omega⟩
    rw [add_mul, one_mul, mul_comm]
    exact (Nat.lt_mul_div_succ s hm).le.trans (by rw [mul_add, mul_one])

/-- the free set and its mass follow the model at all grid times -/
def OnGrid (S : α → Finset V) (w : α → ℝ) (k : ℕ) (N ε : ℝ) (g m : ℕ) (l : List α) : Prop :=
  ∀ i ≤ g, |mass S w (free S univ (l.take (i * m))) - level k N (i * m) ^ k| ≤ ε ∧
    |((free S univ (l.take (i * m))).card : ℝ) / Fintype.card V - level k N (i * m)| ≤ ε

theorem heavy_of_grid [Nonempty V] {k : ℕ} {N ε ε' δ : ℝ} {g m T : ℕ} (hk : 1 ≤ k) (hN : 1 < N)
    (hw : 0 ≤ w) (size : ∀ a, S a = ∅ ∨ (S a).card = k)
    (hV : (Fintype.card V : ℝ) = k * N) (hm : 0 < m) (hε : 0 ≤ ε)
    (h1 : k * (m / N + ε) + ε ≤ ε') (h2 : level k N (g * m) + ε ≤ δ) (hT : (T : ℝ) ≤ (1 - δ) * N)
    {l : List α} (hl : l.length = g * m) (good : OnGrid S w k N ε g m l) :
    ((acc S univ l).take T).length = T ∧
    Heavy S w (fun u => ((u : ℝ) / Fintype.card V) ^ k - ε') univ ((acc S univ l).take T) := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have N0 : 0 < N := by linarith
  have len : T ≤ (acc S univ l).length := by
    have e := (good g le_rfl).2
    rw [← hl, List.take_length, hl] at e
    have c := card_free size (acc S univ l) univ (seq_acc S l univ)
    rw [free_acc, card_univ] at c
    have c' : ((free S univ l).card : ℝ) + k * (acc S univ l).length = k * N := by
      rw [← hV]; exact_mod_cast c
    have e' := (abs_le.mp e).2
    have : ((free S univ l).card : ℝ) ≤ δ * (k * N) := by
      rw [← hV, ← div_le_iff₀ n0]; linarith
    have q : (k : ℝ) * T ≤ k * (acc S univ l).length := by
      nlinarith [mul_le_mul_of_nonneg_left hT k0.le]
    exact_mod_cast le_of_mul_le_mul_left q k0
  refine ⟨by rw [List.length_take]; omega, heavy_of _ _ (seq_take S _ _ T (seq_acc S l univ)) ?_⟩
  intro j hj
  rw [List.length_take] at hj
  rw [List.take_take, min_eq_left (by omega)]
  obtain ⟨s, hs, e⟩ := free_acc_take S l univ j
  rw [e]
  rw [hl] at hs
  obtain ⟨i, i', ig, ig', a1, a2, a3, a4⟩ := grid hm hs
  set U := free S univ (l.take s) with hU
  have s1 : free S univ (l.take (i' * m)) ⊆ U := free_take_anti S univ l a2
  have s2 : U ⊆ free S univ (l.take (i * m)) := free_take_anti S univ l a1
  have m1 : mass S w (free S univ (l.take (i' * m))) ≤ mass S w U :=
    held_mono (fun a _ => hw a) S s1
  have m2 := (abs_le.mp (good i' ig').1).1
  have m3 := (abs_le.mp (good i ig).2).2
  have m4 : (U.card : ℝ) / Fintype.card V ≤
      ((free S univ (l.take (i * m))).card : ℝ) / Fintype.card V :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card s2) n0.le
  have m5 : level k N (i * m) ≤ level k N (i' * m) + m / N :=
    (level_lip hk hN (i * m) m).trans (add_le_add (level_anti hk hN a3) le_rfl)
  have u1 : (U.card : ℝ) / Fintype.card V ≤ 1 := by
    rw [div_le_one n0]; exact_mod_cast card_le_univ U
  have lv := level_mem hk hN (i' * m)
  have := pow_shift (a := m / N + ε) (by positivity) u1 lv.1.le lv.2 (by positivity)
    (by linarith) k
  change ((U.card : ℝ) / Fintype.card V) ^ k - ε' ≤ mass S w U
  linarith

open Classical in
theorem count_core [Nonempty V] {k : ℕ} {N η D ε ε' δ τ ζ : ℝ} {g m T : ℕ}
    (h : Flat S w k N η D) (hk : 1 ≤ k) (hN : 1 < N) (hη : η < 1)
    (hV : (Fintype.card V : ℝ) = k * N) (hm : 0 < m) (hε : 0 < ε) (hζ : 0 < ζ) (hτ : 0 ≤ τ)
    (h1 : k * (m / N + ε) + ε ≤ ε') (h2 : level k N (g * m) + ε ≤ δ) (hT : (T : ℝ) ≤ (1 - δ) * N)
    (T1 : 1 ≤ T)
    (pos : ∀ j < T, ε' < (((Fintype.card V - k * j : ℕ) : ℝ) / Fintype.card V) ^ k)
    (close : ∀ s ≤ g * m, ∀ T : Finset V, T.card ≤ 2 * k →
      |alive S w univ T s - level k N s ^ T.card| ≤ τ) :
    (1 - (g + 1) * ((η ^ 2 + 3 * τ + 2 * k / N) / ε ^ 2 + (3 * τ + 1 / Fintype.card V) / ε ^ 2) -
        (N + (g * m : ℕ) * τ) / ((1 + ζ) * N)) *
      ∏ j ∈ range T, ((((Fintype.card V - k * j : ℕ) : ℝ) / Fintype.card V) ^ k - ε') ≤
    Ex (fun _ : α => 1) T (fun e => if Seq S univ e then 1 else 0) *
      ((1 + ζ) * energy S w * N / T) ^ T := by
  have hw := h.nonneg
  have N0 : 0 < N := by linarith
  have T0 : (0 : ℝ) < T := by exact_mod_cast T1
  set b := energy S w with hb
  have b0 : 0 < b := by
    refine lt_of_le_of_ne (sum_nonneg fun a _ => sq_nonneg _) fun z => ?_
    have z' := (sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (w a))).mp z.symm
    have : ∑ a with (S a).Nonempty, w a = 0 :=
      sum_eq_zero fun a ha => by simpa using z' a ha
    have q := h.total hk N0 hV
    rw [this, sub_zero, abs_one] at q
    linarith
  set c := (1 + ζ) * b * N / T with hc
  have c0 : 0 < c := by positivity
  set M := g * m with hM
  let A (l : List α) (i : ℕ) : ℝ :=
    (if |mass S w (free S univ (l.take (i * m))) - level k N (i * m) ^ k| ≤ ε then 0 else 1) +
    (if |((free S univ (l.take (i * m))).card : ℝ) / Fintype.card V - level k N (i * m)| ≤ ε
      then 0 else 1)
  let B (l : List α) : ℝ :=
    if ((acc S univ l).map w).sum ≤ (1 + ζ) * b * N then 0 else 1
  have lower : 1 - (g + 1) * ((η ^ 2 + 3 * τ + 2 * k / N) / ε ^ 2 +
      (3 * τ + 1 / Fintype.card V) / ε ^ 2) - (N + (M : ℕ) * τ) / ((1 + ζ) * N) ≤
      Ex w M (fun l => 1 - ∑ i ∈ range (g + 1), A l i - B l) := by
    have a1 : Ex w M (fun l => ∑ i ∈ range (g + 1), A l i) ≤
        (g + 1) * ((η ^ 2 + 3 * τ + 2 * k / N) / ε ^ 2 +
          (3 * τ + 1 / Fintype.card V) / ε ^ 2) := by
      rw [ex_sum]
      refine (sum_le_card_nsmul _ _ _ fun i hi => ?_).trans (le_of_eq (by
        rw [card_range, nsmul_eq_mul]; push_cast; rfl))
      have im : i * m ≤ M := Nat.mul_le_mul_right m (by simpa [Nat.lt_succ_iff] using hi)
      have lv := level_mem hk hN (i * m)
      simp only [A, ex_add]
      refine add_le_add ?_ ?_
      · rw [ex_take w h.one im (fun l => if |mass S w (free S univ l) - level k N (i * m) ^ k| ≤ ε
          then 0 else 1)]
        exact chebyshev hw _ _ hε
          (h.mass_moment hk N0 hη.le hV lv.1.le lv.2 (close _ im))
      · rw [ex_take w h.one im (fun l => if |((free S univ l).card : ℝ) / Fintype.card V -
          level k N (i * m)| ≤ ε then 0 else 1)]
        exact chebyshev hw _ _ hε (h.size_moment hk lv.1.le lv.2 (close _ im))
    have a2 : Ex w M B ≤ (N + (M : ℕ) * τ) / ((1 + ζ) * N) := by
      have m1 : Ex w M B ≤ Ex w M (fun l => 1 / ((1 + ζ) * b * N) * ((acc S univ l).map w).sum) := by
        refine ex_mono hw fun l _ => ?_
        have s0 : 0 ≤ ((acc S univ l).map w).sum :=
          List.sum_nonneg (by simpa using fun a _ => hw a)
        simp only [B]
        split_ifs with q
        · positivity
        · rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
          exact (not_le.mp q).le
      have m2 := expected_energy h.one h.size M fun s hs => close s hs.le
      have m3 : ∑ s ∈ range M, (level k N s ^ k + τ) ≤ N + M * τ := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        have := level_sum k N M
        rw [← sum_div, div_eq_iff N0.ne'] at this
        have lv := level_mem hk hN M
        nlinarith
      rw [ex_mul] at m1
      refine m1.trans ((mul_le_mul_of_nonneg_left (m2.trans
        (mul_le_mul_of_nonneg_left m3 b0.le)) (by positivity)).trans (le_of_eq ?_))
      rw [← hb]
      field_simp
    have e : Ex w M (fun l => 1 - ∑ i ∈ range (g + 1), A l i - B l) =
        1 - Ex w M (fun l => ∑ i ∈ range (g + 1), A l i) - Ex w M B := by
      rw [ex_sub, ex_sub, ex_const, h.one]; simp
    rw [e]
    linarith
  set P := ∏ j ∈ range T, ((((Fintype.card V - k * j : ℕ) : ℝ) / Fintype.card V) ^ k - ε') with hP
  have P0 : 0 < P := prod_pos fun j hj => sub_pos.mpr (pos j (by simpa using hj))
  let Q (e : List α) : Prop :=
    Heavy S w (fun u => ((u : ℝ) / Fintype.card V) ^ k - ε') univ e ∧ (e.map w).sum ≤ c * T
  have A0 (l i) : 0 ≤ A l i := by
    simp only [A]; split_ifs <;> norm_num
  have upper : Ex w M (fun l => 1 - ∑ i ∈ range (g + 1), A l i - B l) ≤
      Ex w M (fun l => Ex (fun _ : α => 1) T (fun e =>
        (if Q e then 1 else 0) * if e <+: acc S univ l then 1 else 0)) := by
    refine ex_mono hw fun l hl => ?_
    have nn : ∀ e : List α, (0 : ℝ) ≤
        (if Q e then 1 else 0) * if e <+: acc S univ l then 1 else 0 := by
      intro e; split_ifs <;> norm_num
    by_cases good : OnGrid S w k N ε g m l ∧ ((acc S univ l).map w).sum ≤ (1 + ζ) * b * N
    · have hv := heavy_of_grid hk hN hw h.size hV hm hε.le h1 h2 hT hl good.1
      have su : (((acc S univ l).take T).map w).sum ≤ c * T := by
        have : c * T = (1 + ζ) * b * N := by rw [hc]; field_simp
        rw [this]
        refine le_trans ?_ good.2
        conv_rhs => rw [← List.take_append_drop T (acc S univ l), List.map_append, List.sum_append]
        refine le_add_of_nonneg_right (List.sum_nonneg fun x hx => ?_)
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        exact hw a
      have := le_count nn _ hv.1
      refine le_trans ?_ this
      have q : Q ((acc S univ l).take T) := ⟨hv.2, su⟩
      rw [ite_eq_left q, ite_eq_left (List.take_prefix _ _), mul_one]
      have b1 : 0 ≤ B l := by simp only [B]; split_ifs <;> norm_num
      have := sum_nonneg fun i (_ : i ∈ range (g + 1)) => A0 l i
      linarith
    · refine le_trans ?_ (ex_nonneg (fun _ => zero_le_one) fun e _ => nn e)
      rcases not_and_or.mp good with q | q
      · unfold OnGrid at q
        push Not at q
        obtain ⟨i, ig, q⟩ := q
        have one : 1 ≤ A l i := by
          simp only [A]
          by_cases r : |mass S w (free S univ (l.take (i * m))) - level k N (i * m) ^ k| ≤ ε
          · rw [ite_eq_left r, ite_eq_right (not_le.mpr (q r))]; norm_num
          · rw [ite_eq_right r]; split_ifs <;> norm_num
        have := single_le_sum (f := A l) (fun i _ => A0 l i)
          (mem_range.mpr (Nat.lt_succ_of_le ig))
        have b1 : 0 ≤ B l := by simp only [B]; split_ifs <;> norm_num
        linarith
      · have : B l = 1 := ite_eq_right q
        have := sum_nonneg fun i (_ : i ∈ range (g + 1)) => A0 l i
        linarith
  rw [ex_comm] at upper
  have each : Ex (fun _ : α => 1) T (fun e => Ex w M (fun l =>
        (if Q e then 1 else 0) * if e <+: acc S univ l then 1 else 0)) ≤
      Ex (fun _ : α => 1) T (fun e => (c ^ T / P) * if Seq S univ e then 1 else 0) := by
    refine ex_mono (fun _ => zero_le_one) fun e he => ?_
    rw [ex_mul]
    by_cases q : Q e
    · rw [ite_eq_left q, one_mul, ite_eq_left (Heavy.seq _ _ q.1), mul_one]
      refine (prefix_le hw h.one M univ e).trans ?_
      have := bound_le hw h.size e univ q.1 (by
        intro j hj
        rw [card_univ]
        exact sub_pos.mpr (pos j (he ▸ hj)))
      rw [card_univ, he] at this
      rw [le_div_iff₀ P0]
      refine this.trans ?_
      have := prod_le_pow hw c0 e (by rw [he]; exact q.2)
      rwa [he] at this
    · rw [ite_eq_right q, zero_mul]
      refine mul_nonneg (by positivity) ?_
      split_ifs <;> norm_num
  rw [ex_mul] at each
  have fin := (lower.trans upper).trans each
  rw [div_mul_eq_mul_div, le_div_iff₀ P0] at fin
  rw [mul_comm (Ex _ _ _)]
  exact fin

end DenseMatchings

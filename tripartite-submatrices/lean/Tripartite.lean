/-
Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0

Which submatrices of the incidence matrix detect `r`-partite hypergraphs?

A hypergraph is given by an incidence relation `H v e` between a type `V` of vertices and a type `E` of edges. `Hypergraph r H`
says that it is finite, has no repeated edges and is `r`-uniform: every edge has exactly `r` vertices. It is `r`-partite if the
vertices can be divided into `r` classes such that every edge has exactly one vertex in each class.

* `no_square_condition`: for `r ≥ 3` no property of square submatrices of the incidence matrix characterises the `r`-partite
  hypergraphs among the `r`-uniform hypergraphs. `no_determinant_condition` is the case of subdeterminants.
* `no_determinant_condition_beyond`: conditions on subdeterminants also fail for hypergraphs that contain an arbitrary given
  `r`-partite hypergraph as a component.
* `partite_iff`: an `r`-uniform hypergraph is `r`-partite if and only if every submatrix with `p` rows and `q` columns,
  `p ≤ r ⌊q/2⌋ + 1`, also occurs in the incidence matrix of an `r`-partite hypergraph.
* `partite_sharp`: here `r ⌊q/2⌋ + 1` cannot be replaced by `r ⌊q/2⌋`.

Lean core library only.
-/

namespace Hyper

/-- Finitely many elements. -/
def Small (V : Type) : Prop := ∃ l : List V, ∀ v, v ∈ l

def Inj {A B : Type} (f : A → B) : Prop := ∀ a b, f a = f b → a = b

variable {V E : Type}

/-- Every edge has exactly `r` vertices. A hypergraph is given by its incidence relation `H v e`. -/
def Uniform (r : Nat) (H : V → E → Prop) : Prop :=
  ∀ e, ∃ f : Fin r → V, Inj f ∧ ∀ v, H v e ↔ ∃ t, f t = v

/-- A finite `r`-uniform hypergraph without repeated edges. -/
structure Hypergraph (r : Nat) (H : V → E → Prop) : Prop where
  vertices : Small V
  edges : Small E
  simple : ∀ e e', (∀ v, H v e ↔ H v e') → e = e'
  uniform : Uniform r H

/-- The vertices can be divided into `r` classes such that every edge contains exactly one vertex of each class. -/
def Partite (r : Nat) (H : V → E → Prop) : Prop :=
  ∃ c : V → Fin r, ∀ e t, ∃ v, (H v e ∧ c v = t) ∧ ∀ w, H w e ∧ c w = t → w = v

open Classical in
/-- The incidence matrix. -/
noncomputable def matrix (H : V → E → Prop) (v : V) (e : E) : Int := if H v e then 1 else 0

/-! ### Sums -/

/-- The sum of `f i` over all `i`. -/
def sum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + sum n (fun i => f i.succ)

open Classical in
/-- One if `P` holds, otherwise zero. -/
noncomputable def ind (P : Prop) : Nat := if P then 1 else 0

theorem ind_one {P : Prop} (h : P) : ind P = 1 := ite_eq_left h
theorem ind_zero {P : Prop} (h : ¬ P) : ind P = 0 := ite_eq_right h
theorem ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> omega

theorem sum_add : ∀ (n : Nat) (f g : Fin n → Nat), sum n (fun i => f i + g i) = sum n f + sum n g
  | 0, _, _ => rfl
  | n + 1, _, _ => by simp only [sum, sum_add n]; omega

theorem sum_const (c : Nat) : ∀ n : Nat, sum n (fun _ => c) = n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by simp only [sum, sum_const c n, Nat.succ_mul]; omega

theorem sum_swap : ∀ (n m : Nat) (f : Fin n → Fin m → Nat),
    sum n (fun i => sum m (f i)) = sum m (fun j => sum n (fun i => f i j))
  | 0, m, f => by simp only [sum, sum_const, Nat.mul_zero]
  | n + 1, m, f => by simp only [sum, sum_swap n m, sum_add]

theorem sum_mono : ∀ (n : Nat) (f g : Fin n → Nat), (∀ i, f i ≤ g i) → sum n f ≤ sum n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, _, _, h => Nat.add_le_add (h 0) (sum_mono n _ _ fun i => h i.succ)

theorem sum_tight : ∀ (n : Nat) (f g : Fin n → Nat), (∀ i, f i ≤ g i) → sum n g ≤ sum n f → ∀ i, f i = g i
  | 0, _, _, _, _ => fun i => i.elim0
  | n + 1, f, g, h, e => by
    have h1 := h 0
    have h2 := sum_mono n _ _ fun i => h i.succ
    simp only [sum] at e
    intro i
    refine Fin.cases (by omega) (fun i => ?_) i
    exact sum_tight n _ _ (fun i => h i.succ) (by omega) i

theorem le_sum : ∀ (n : Nat) (f : Fin n → Nat) (i : Fin n), f i ≤ sum n f
  | 0, _, i => i.elim0
  | n + 1, f, i => by
    refine Fin.cases (Nat.le_add_right _ _) (fun i => ?_) i
    exact Nat.le_trans (le_sum n (fun i => f i.succ) i) (Nat.le_add_left _ _)

theorem sum_zero (n : Nat) (f : Fin n → Nat) (h : ∀ i, f i = 0) : sum n f = 0 := by
  rw [show f = fun _ => 0 from funext h, sum_const, Nat.mul_zero]

/-- A sum with at most one term different from zero. -/
theorem sum_single : ∀ (n : Nat) (f : Fin n → Nat) (i : Fin n), (∀ i', i' ≠ i → f i' = 0) → sum n f = f i
  | 0, _, i, _ => i.elim0
  | n + 1, f, i, h => by
    revert h
    refine Fin.cases (fun h => ?_) (fun i h => ?_) i
    · simp only [sum, sum_zero n (fun i => f i.succ) (fun i => h i.succ (Fin.succ_ne_zero i)), Nat.add_zero]
    · have := sum_single n (fun i => f i.succ) i fun i' hi => h i'.succ fun e => hi (Fin.succ_inj.1 e)
      simp only [sum, h 0 (fun e => Fin.succ_ne_zero i e.symm), this, Nat.zero_add]

theorem sum_ind_eq (n : Nat) (i : Fin n) : sum n (fun j => ind (i = j)) = 1 := by
  rw [sum_single n _ i fun j h => ind_zero fun e => h e.symm]; exact ind_one rfl

/-- At most one index satisfies `P`. -/
theorem sum_ind_le (n : Nat) (P : Fin n → Prop) (h : ∀ i j, P i → P j → i = j) : sum n (fun i => ind (P i)) ≤ 1 := by
  by_cases hP : ∃ i, P i
  · obtain ⟨i, hi⟩ := hP
    rw [sum_single n _ i fun j hj => ind_zero fun e => hj (h j i e hi)]; exact ind_le _
  · rw [sum_zero n _ fun i => ind_zero fun e => hP ⟨i, e⟩]; exact Nat.zero_le 1

theorem inj_le {m n : Nat} (f : Fin m → Fin n) (h : Inj f) : m ≤ n := by
  have h1 : sum m (fun i => sum n fun j => ind (f i = j)) = m := by
    rw [show (fun i => sum n fun j => ind (f i = j)) = fun _ => 1 from funext fun i => sum_ind_eq n (f i), sum_const,
      Nat.mul_one]
  have h2 := sum_mono n (fun j => sum m fun i => ind (f i = j)) (fun _ => 1) fun j =>
    sum_ind_le m _ fun i i' e e' => h i i' (e.trans e'.symm)
  rw [sum_swap] at h1
  rw [sum_const] at h2
  omega

/-- An injective map of a finite set to itself is surjective. -/
theorem inj_surj {n : Nat} (f : Fin n → Fin n) (h : Inj f) (t : Fin n) : ∃ s, f s = t := by
  refine Classical.byContradiction fun hn => ?_
  have h1 : sum n (fun i => sum n fun j => ind (f i = j)) = n := by
    rw [show (fun i => sum n fun j => ind (f i = j)) = fun _ => 1 from funext fun i => sum_ind_eq n (f i), sum_const,
      Nat.mul_one]
  rw [sum_swap] at h1
  have h2 := sum_tight n (fun j => sum n fun i => ind (f i = j)) (fun _ => 1)
    (fun j => sum_ind_le n _ fun i i' e e' => h i i' (e.trans e'.symm)) (by rw [sum_const, h1]; omega) t
  have h3 : sum n (fun i => ind (f i = t)) = 0 := sum_zero n _ fun i => ind_zero fun e => hn ⟨i, e⟩
  simp only [h3] at h2
  omega

/-! ### Completing a coloured part -/

/-- The chosen rows and columns, with new vertices `(e, t)` where the colour `t` is missing in the column `e`. -/
def fill {p q r : Nat} (M : Fin p → Fin q → Prop) (c : Fin p → Fin r) : Sum (Fin p) (Fin q × Fin r) → Fin q → Prop
  | .inl i, j => M i j
  | .inr (j', t), j => j' = j ∧ ¬ ∃ i, M i j ∧ c i = t

theorem fill_partite {p q r : Nat} (M : Fin p → Fin q → Prop) (c : Fin p → Fin r)
    (h : ∀ j i i', M i j → M i' j → c i = c i' → i = i') : Partite r (fill M c) := by
  refine ⟨fun v => match v with | .inl i => c i | .inr (_, t) => t, fun j t => ?_⟩
  by_cases ht : ∃ i, M i j ∧ c i = t
  · obtain ⟨i, h1, h2⟩ := ht
    refine ⟨.inl i, ⟨h1, h2⟩, ?_⟩
    rintro (i' | ⟨j', t'⟩) ⟨h3, h4⟩
    · exact congrArg _ (h j i' i h3 h1 (h4.trans h2.symm))
    · have h4 : t' = t := h4
      subst h4; exact absurd ⟨i, h1, h2⟩ h3.2
  · refine ⟨.inr (j, t), ⟨⟨rfl, ht⟩, rfl⟩, ?_⟩
    rintro (i' | ⟨j', t'⟩) ⟨h3, h4⟩
    · exact absurd ⟨i', h3, h4⟩ ht
    · have h4 : t' = t := h4
      have h5 : j' = j := h3.1
      subst h4 h5; rfl

theorem uniform_of_partite {r : Nat} {H : V → E → Prop} (h : Partite r H) : Uniform r H := by
  obtain ⟨c, h⟩ := h
  intro e
  have h' := fun t => Classical.choose_spec (h e t)
  refine ⟨fun t => Classical.choose (h e t), fun s t hst => ?_, fun v => ⟨fun hv => ⟨c v, ?_⟩, ?_⟩⟩
  · have hst : Classical.choose (h e s) = Classical.choose (h e t) := hst
    rw [← (h' s).1.2, ← (h' t).1.2, hst]
  · exact ((h' (c v)).2 v ⟨hv, rfl⟩).symm
  · rintro ⟨t, rfl⟩; exact (h' t).1.1

theorem small_fin (n : Nat) : Small (Fin n) := ⟨List.finRange n, List.mem_finRange⟩

theorem small_sum {A B : Type} (ha : Small A) (hb : Small B) : Small (Sum A B) := by
  obtain ⟨l, hl⟩ := ha; obtain ⟨m, hm⟩ := hb
  refine ⟨l.map .inl ++ m.map .inr, ?_⟩
  rintro (a | b)
  · exact List.mem_append_left _ (List.mem_map_of_mem (hl a))
  · exact List.mem_append_right _ (List.mem_map_of_mem (hm b))

theorem small_prod {A B : Type} (ha : Small A) (hb : Small B) : Small (A × B) := by
  obtain ⟨l, hl⟩ := ha; obtain ⟨m, hm⟩ := hb
  refine ⟨l.flatMap fun a => m.map fun b => (a, b), ?_⟩
  rintro ⟨a, b⟩
  exact List.mem_flatMap.2 ⟨a, hl a, List.mem_map_of_mem (hm b)⟩

/-- The array `M` with `p` rows and `q` columns (`M i j` says that the entry is one) is a submatrix of the incidence matrix of
some `r`-uniform `r`-partite hypergraph. -/
def Occurs (r : Nat) {p q : Nat} (M : Fin p → Fin q → Prop) : Prop :=
  ∃ (V E : Type) (H : V → E → Prop) (a : Fin p → V) (b : Fin q → E), Hypergraph r H ∧ Partite r H ∧
    Inj a ∧ Inj b ∧ ∀ i j, H (a i) (b j) ↔ M i j

/-- The rows can be coloured such that the ones of every column have different colours. -/
def Colourable (r : Nat) {p q : Nat} (M : Fin p → Fin q → Prop) : Prop :=
  ∃ c : Fin p → Fin r, ∀ j i i', M i j → M i' j → c i = c i' → i = i'

theorem colourable_of_occurs {r p q : Nat} {M : Fin p → Fin q → Prop} : Occurs r M → Colourable r M := by
  rintro ⟨V, E, H, a, b, _, ⟨c, hc⟩, ha, _, h⟩
  refine ⟨fun i => c (a i), fun j i i' h1 h2 e => ha i i' ?_⟩
  obtain ⟨v, _, hv⟩ := hc (b j) (c (a i))
  exact (hv (a i) ⟨(h i j).2 h1, rfl⟩).trans (hv (a i') ⟨(h i' j).2 h2, e.symm⟩).symm

/-- A coloured matrix occurs, if any two equal columns that contain all colours are the same column. -/
theorem complete {p q r : Nat} (M : Fin p → Fin q → Prop) (c : Fin p → Fin r)
    (h : ∀ j i i', M i j → M i' j → c i = c i' → i = i')
    (h' : ∀ j j', (∀ t, ∃ i, M i j ∧ c i = t) → (∀ i, M i j ↔ M i j') → j = j') : Occurs r M := by
  refine ⟨_, _, fill M c, .inl, id, ⟨small_sum (small_fin p) (small_prod (small_fin q) (small_fin r)), small_fin q, ?_,
    uniform_of_partite (fill_partite M c h)⟩, fill_partite M c h, fun _ _ h => Sum.inl.inj h, fun _ _ h => h,
    fun _ _ => Iff.rfl⟩
  intro j j' e
  by_cases full : ∀ t, ∃ i, M i j ∧ c i = t
  · exact h' j j' full fun i => e (.inl i)
  · obtain ⟨t, ht⟩ := Classical.not_forall.1 full
    exact ((e (.inr (j, t))).1 ⟨rfl, ht⟩).1

/-- An edge has no other vertices than `r` given ones. -/
theorem no_others {r : Nat} {H : V → E → Prop} (hu : Uniform r H) (e : E) (u : Fin r → V) (h : Inj u) (h' : ∀ t, H (u t) e)
    (v : V) (hv : H v e) : ∃ t, u t = v := by
  obtain ⟨f, _, hf⟩ := hu e
  have g := fun t => (hf (u t)).1 (h' t)
  obtain ⟨s, rfl⟩ := (hf v).1 hv
  obtain ⟨t, ht⟩ := inj_surj (fun t => Classical.choose (g t)) (fun t t' e => h t t' (by
    rw [← Classical.choose_spec (g t), ← Classical.choose_spec (g t')]; exact congrArg f e)) s
  exact ⟨t, by rw [← Classical.choose_spec (g t)]; exact congrArg f ht⟩

/-- A submatrix of a hypergraph occurs in an `r`-partite hypergraph if and only if it can be coloured. -/
theorem occurs_iff {r p q : Nat} {H : V → E → Prop} (hH : Hypergraph r H) (a : Fin p → V) (b : Fin q → E) (ha : Inj a)
    (hb : Inj b) : Occurs r (fun i j => H (a i) (b j)) ↔ Colourable r (fun i j => H (a i) (b j)) := by
  refine ⟨colourable_of_occurs, fun ⟨c, hc⟩ => complete _ c hc fun j j' full same => hb j j' (hH.simple _ _ fun v => ?_)⟩
  have hu : Inj fun t => a (Classical.choose (full t)) := fun t t' e => by
    rw [← (Classical.choose_spec (full t)).2, ← (Classical.choose_spec (full t')).2, ha _ _ e]
  have h1 := fun t => (Classical.choose_spec (full t)).1
  constructor
  · intro hv
    obtain ⟨t, rfl⟩ := no_others hH.uniform (b j) _ hu h1 v hv
    exact (same _).1 (h1 t)
  · intro hv
    obtain ⟨t, rfl⟩ := no_others hH.uniform (b j') _ hu (fun t => (same _).1 (h1 t)) v hv
    exact h1 t

/-- All rows but `i`, numbered. -/
def skip {p : Nat} (i : Fin (p + 1)) (x : Fin p) : Fin (p + 1) :=
  if x.val < i.val then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩

theorem skip_inj {p : Nat} (i : Fin (p + 1)) : Inj (skip i) := by
  intro x y h
  have h : (skip i x).val = (skip i y).val := congrArg Fin.val h
  unfold skip at h
  refine Fin.ext ?_
  split at h <;> split at h <;> simp only [] at h <;> omega

theorem skip_ne {p : Nat} (i : Fin (p + 1)) (x : Fin p) : skip i x ≠ i := by
  intro hx
  have hx : (skip i x).val = i.val := congrArg Fin.val hx
  unfold skip at hx
  split at hx <;> simp only [] at hx <;> omega

theorem skip_surj {p : Nat} (i i' : Fin (p + 1)) (h : i' ≠ i) : ∃ x, skip i x = i' := by
  have h : i'.val ≠ i.val := fun e => h (Fin.ext e)
  by_cases h1 : i'.val < i.val
  · exact ⟨⟨i'.val, by omega⟩, by simp only [skip, h1, ite_true]⟩
  · refine ⟨⟨i'.val - 1, by omega⟩, ?_⟩
    have h2 : ¬ i'.val - 1 < i.val := by omega
    simp only [skip, h2, ite_false]; exact Fin.ext (by show i'.val - 1 + 1 = i'.val; omega)

/-! ### The small example -/

/-- The vertices are `0, …, r`, and the three edges consist of all vertices but `0`, all but `1`, and all but `2`. -/
def K (r : Nat) (v : Fin (r + 1)) (e : Fin 3) : Prop := v.val ≠ e.val

theorem K_uniform (r : Nat) (hr : 2 ≤ r) : Uniform r (K r) := by
  intro e
  refine ⟨skip ⟨e.val, by omega⟩, skip_inj _, fun v => ⟨fun h => skip_surj _ v fun h' => h (congrArg Fin.val h'), ?_⟩⟩
  rintro ⟨t, rfl⟩ h
  exact skip_ne _ t (Fin.ext h)

theorem K_hypergraph (r : Nat) (hr : 2 ≤ r) : Hypergraph r (K r) := by
  refine ⟨small_fin _, small_fin _, fun e e' h => ?_, K_uniform r hr⟩
  have := h ⟨e.val, by omega⟩
  simp only [K, ne_eq, not_true_eq_false, false_iff, Classical.not_not] at this
  exact Fin.ext this

/-- Any two of the `r + 1` vertices lie in a common edge. -/
theorem K_not_partite (r : Nat) : ¬ Partite r (K r) := by
  rintro ⟨c, h⟩
  have := inj_le c fun v w hvw => by
    have : ∃ e : Fin 3, K r v e ∧ K r w e := by
      unfold K
      by_cases h0 : v.val ≠ 0 ∧ w.val ≠ 0
      · exact ⟨0, h0⟩
      · by_cases h1 : v.val ≠ 1 ∧ w.val ≠ 1
        · exact ⟨1, h1⟩
        · refine ⟨2, ?_, ?_⟩ <;> show _ ≠ 2 <;> omega
    obtain ⟨e, h1, h2⟩ := this
    obtain ⟨u, _, hu⟩ := h e (c v)
    exact (hu v ⟨h1, rfl⟩).trans (hu w ⟨h2, hvw.symm⟩).symm
  omega

/-- A square submatrix has at most three columns, so it has at most `r` rows, which can have different colours. -/
theorem K_square (r : Nat) (hr : 3 ≤ r) {q : Nat} (a : Fin q → Fin (r + 1)) (b : Fin q → Fin 3) (ha : Inj a) (hb : Inj b) :
    Occurs r (fun i j => K r (a i) (b j)) := by
  have hq := inj_le b hb
  exact (occurs_iff (K_hypergraph r (by omega)) a b ha hb).2 ⟨fun i => ⟨i.val, by omega⟩, fun _ _ _ _ _ e => Fin.ext (Fin.mk.inj e)⟩

theorem matrix_congr {V' E' : Type} {p q : Nat} {H : V → E → Prop} {H' : V' → E' → Prop} {a : Fin p → V} {b : Fin q → E}
    {a' : Fin p → V'} {b' : Fin q → E'} (h : ∀ i j, H (a i) (b j) ↔ H' (a' i) (b' j)) :
    (fun i j => matrix H (a i) (b j)) = fun i j => matrix H' (a' i) (b' j) :=
  funext fun i => funext fun j => by
    unfold matrix
    by_cases x : H' (a' i) (b' j)
    · rw [ite_eq_left x, ite_eq_left ((h i j).2 x)]
    · rw [ite_eq_right x, ite_eq_right fun y => x ((h i j).1 y)]

/-- **No property of square submatrices characterises `r`-partite hypergraphs**, if `r ≥ 3`. Here `P q M` is an arbitrary
property of square integer matrices `M` of order `q`. -/
theorem no_square_condition (r : Nat) (hr : 3 ≤ r) (P : (q : Nat) → (Fin q → Fin q → Int) → Prop) :
    ¬ ∀ (V E : Type) (H : V → E → Prop), Hypergraph r H →
      (Partite r H ↔ ∀ (q : Nat) (a : Fin q → V) (b : Fin q → E), Inj a → Inj b → P q (fun i j => matrix H (a i) (b j))) := by
  intro h
  refine K_not_partite r ((h _ _ (K r) (K_hypergraph r (by omega))).2 fun q a b ha hb => ?_)
  obtain ⟨V, E, H, a', b', hH, hp, ha', hb', e⟩ := K_square r hr a b ha hb
  have := (h V E H hH).1 hp q a' b' ha' hb'
  rwa [matrix_congr e] at this

/-! ### Determinants -/

/-- The determinant, by expansion along the first row. -/
def det : (q : Nat) → (Fin q → Fin q → Int) → Int
  | 0, _ => 1
  | q + 1, M => (List.finRange (q + 1)).foldl
      (fun s j => s + (if j.val % 2 = 0 then 1 else -1) * M 0 j * det q (fun i j' => M i.succ (skip j j'))) 0

/-- Every subdeterminant of order `q` of the incidence matrix lies in `D q`. Total unimodularity is the case where `D q`
consists of `0`, `1` and `-1`. -/
def Satisfies (D : Nat → Int → Prop) (H : V → E → Prop) : Prop :=
  ∀ (q : Nat) (a : Fin q → V) (b : Fin q → E), Inj a → Inj b → D q (det q (fun i j => matrix H (a i) (b j)))

/-- **No condition on the values of the subdeterminants characterises tripartite hypergraphs.** -/
theorem no_determinant_condition (D : Nat → Int → Prop) :
    ¬ ∀ (V E : Type) (H : V → E → Prop), Hypergraph 3 H → (Partite 3 H ↔ Satisfies D H) :=
  no_square_condition 3 (Nat.le_refl 3) fun q M => D q (det q M)

/-- The determinant from the question is `-2`. -/
example : det 3 (fun i j => if i.val + j.val = 2 then 0 else 1) = -2 := by decide

/-! ### Determinants of large hypergraphs -/

theorem sum_skip : ∀ (q : Nat) (f : Fin (q + 1) → Nat) (j : Fin (q + 1)), sum (q + 1) f = f j + sum q (fun j' => f (skip j j'))
  | 0, f, j => by rw [show j = 0 from Fin.ext (by omega)]; rfl
  | q + 1, f, j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · have h1 := sum_skip q (fun i => f i.succ) j
      have h2 : (fun j' : Fin q => f (skip j.succ j'.succ)) = fun j' => f (skip j j').succ := by
        funext j'
        refine congrArg f (Fin.ext ?_)
        by_cases h : j'.val < j.val
        · have h' : j'.val + 1 < j.val + 1 := by omega
          simp only [skip, Fin.val_succ, h, h', ite_true]
        · have h' : ¬ j'.val + 1 < j.val + 1 := by omega
          simp only [skip, Fin.val_succ, h, h', ite_false]
      have h3 : skip j.succ (0 : Fin (q + 1)) = 0 := by
        simp only [skip, Fin.val_succ, Fin.val_zero, Nat.succ_pos, ite_true]; rfl
      show f 0 + sum (q + 1) (fun i => f i.succ) = f j.succ + (f (skip j.succ 0) + sum q (fun j' => f (skip j.succ j'.succ)))
      rw [h1, h2, h3]; omega

theorem foldl_zero {A : Type} (g : A → Int) : ∀ (l : List A), (∀ x, g x = 0) → l.foldl (fun s x => s + g x) 0 = 0
  | [], _ => rfl
  | x :: l, h => by rw [List.foldl_cons, h x, Int.add_zero]; exact foldl_zero g l h

/-- If the rows in `R` have zeros outside the columns in `C`, and `R` is larger than `C`, then the determinant is zero. -/
theorem det_zero : ∀ (q : Nat) (M : Fin q → Fin q → Int) (R C : Fin q → Prop), (∀ i j, R i → ¬ C j → M i j = 0) →
    sum q (fun j => ind (C j)) < sum q (fun i => ind (R i)) → det q M = 0
  | 0, _, _, _, _, h => absurd h (Nat.lt_irrefl 0)
  | q + 1, M, R, C, hM, h => by
    refine foldl_zero _ _ fun j => ?_
    have h1 : sum (q + 1) (fun j => ind (C j)) = _ := sum_skip q (fun j => ind (C j)) j
    have h2 : sum (q + 1) (fun i => ind (R i)) = ind (R 0) + sum q (fun i => ind (R i.succ)) := rfl
    have minor : sum q (fun j' => ind (C (skip j j'))) < sum q (fun i => ind (R i.succ)) →
        det q (fun i j' => M i.succ (skip j j')) = 0 :=
      det_zero q _ (fun i => R i.succ) (fun j' => C (skip j j')) fun i j' => hM i.succ (skip j j')
    by_cases hR : R 0
    · by_cases hC : C j
      · rw [ind_one hR] at h2; rw [ind_one hC] at h1
        rw [minor (by omega), Int.mul_zero]
      · rw [hM 0 j hR hC, Int.mul_zero, Int.zero_mul]
    · rw [ind_zero hR] at h2
      rw [minor (by omega), Int.mul_zero]

/-- The disjoint union of two hypergraphs. -/
def join {V' E' : Type} (H : V → E → Prop) (H' : V' → E' → Prop) : Sum V V' → Sum E E' → Prop
  | .inl v, .inl e => H v e
  | .inr v, .inr e => H' v e
  | _, _ => False

theorem join_uniform {r : Nat} {V' E' : Type} {H : V → E → Prop} {H' : V' → E' → Prop} (h : Uniform r H)
    (h' : Uniform r H') : Uniform r (join H H') := by
  rintro (e | e)
  · obtain ⟨f, h1, h2⟩ := h e
    refine ⟨fun t => .inl (f t), fun s t e => h1 s t (Sum.inl.inj e), ?_⟩
    rintro (v | v)
    · exact (h2 v).trans ⟨fun ⟨t, ht⟩ => ⟨t, congrArg _ ht⟩, fun ⟨t, ht⟩ => ⟨t, Sum.inl.inj ht⟩⟩
    · exact ⟨fun h => h.elim, fun ⟨t, ht⟩ => by cases ht⟩
  · obtain ⟨f, h1, h2⟩ := h' e
    refine ⟨fun t => .inr (f t), fun s t e => h1 s t (Sum.inr.inj e), ?_⟩
    rintro (v | v)
    · exact ⟨fun h => h.elim, fun ⟨t, ht⟩ => by cases ht⟩
    · exact (h2 v).trans ⟨fun ⟨t, ht⟩ => ⟨t, congrArg _ ht⟩, fun ⟨t, ht⟩ => ⟨t, Sum.inr.inj ht⟩⟩

theorem join_hypergraph {r : Nat} (hr : 1 ≤ r) {V' E' : Type} {H : V → E → Prop} {H' : V' → E' → Prop} (h : Hypergraph r H)
    (h' : Hypergraph r H') : Hypergraph r (join H H') := by
  refine ⟨small_sum h.vertices h'.vertices, small_sum h.edges h'.edges, ?_, join_uniform h.uniform h'.uniform⟩
  rintro (e | e) (e' | e') same
  · exact congrArg _ (h.simple e e' fun v => same (.inl v))
  · obtain ⟨f, _, hf⟩ := h.uniform e
    exact ((same (.inl (f ⟨0, hr⟩))).1 ((hf _).2 ⟨_, rfl⟩)).elim
  · obtain ⟨f, _, hf⟩ := h'.uniform e
    exact ((same (.inr (f ⟨0, hr⟩))).1 ((hf _).2 ⟨_, rfl⟩)).elim
  · exact congrArg _ (h'.simple e e' fun v => same (.inr v))

theorem join_partite {r : Nat} {V' E' : Type} {H : V → E → Prop} {H' : V' → E' → Prop} (h : Partite r (join H H')) :
    Partite r H := by
  obtain ⟨c, h⟩ := h
  refine ⟨fun v => c (.inl v), fun e t => ?_⟩
  obtain ⟨v, ⟨h1, h2⟩, h3⟩ := h (.inl e) t
  match v, h1, h2, h3 with
  | .inl v, h1, h2, h3 => exact ⟨v, ⟨h1, h2⟩, fun w hw => Sum.inl.inj (h3 (.inl w) hw)⟩

/-- The elements of a set with at most `r` elements can be given different colours. -/
theorem spread {r : Nat} (hr : 0 < r) : ∀ (p : Nat) (R : Fin p → Prop), sum p (fun i => ind (R i)) ≤ r →
    ∃ c : Fin p → Fin r, ∀ i i', R i → R i' → c i = c i' → i = i' := by
  have main : ∀ (p : Nat) (R : Fin p → Prop), ∃ c : Fin p → Nat, (∀ i, R i → c i < sum p (fun i => ind (R i))) ∧
      ∀ i i', R i → R i' → c i = c i' → i = i' := by
    intro p
    induction p with
    | zero => intro R; exact ⟨fun _ => 0, fun i => i.elim0, fun i => i.elim0⟩
    | succ p ih =>
      intro R
      obtain ⟨c, h1, h2⟩ := ih fun i => R i.succ
      have e : sum (p + 1) (fun i => ind (R i)) = ind (R 0) + sum p (fun i => ind (R i.succ)) := rfl
      refine ⟨Fin.cases (sum p (fun i => ind (R i.succ))) c, fun i => ?_, fun i i' => ?_⟩
      · refine Fin.cases (fun h => ?_) (fun i h => ?_) i
        · rw [e, ind_one h]; show sum p _ < _; omega
        · have := h1 i h; rw [e]; show c i < _; omega
      · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun i' => ?_) i'
        · exact fun _ _ _ => rfl
        · intro _ h (e : sum p _ = c i'); have := h1 i' h; omega
        · intro h _ (e : c i = sum p _); have := h1 i h; omega
        · intro h h' (e : c i = c i'); exact congrArg _ (h2 i i' h h' e)
  intro p R h
  obtain ⟨c, h1, h2⟩ := main p R
  refine ⟨fun i => ⟨c i % r, Nat.mod_lt _ hr⟩, fun i i' hi hi' e => h2 i i' hi hi' ?_⟩
  have e : c i % r = c i' % r := congrArg Fin.val e
  have := h1 i hi; have := h1 i' hi'
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e

/-- **Conditions on subdeterminants fail for large hypergraphs as well.** Let `T` be any `r`-partite hypergraph, `r ≥ 3`. The
disjoint union of `T` and the small example `K r` is not `r`-partite, but it satisfies every condition on the values of
subdeterminants that all `r`-partite hypergraphs satisfy. -/
theorem no_determinant_condition_beyond (r : Nat) (hr : 3 ≤ r) {V' E' : Type} (T : V' → E' → Prop) (hh : Hypergraph r T)
    (hT : Partite r T) : Hypergraph r (join (K r) T) ∧ ¬ Partite r (join (K r) T) ∧ ∀ D : Nat → Int → Prop,
      (∀ (V E : Type) (H : V → E → Prop), Hypergraph r H → Partite r H → Satisfies D H) → Satisfies D (join (K r) T) := by
  have hj := join_hypergraph (by omega) (K_hypergraph r (by omega)) hh
  refine ⟨hj, fun h => K_not_partite r (join_partite h), fun D hD q a b ha hb => ?_⟩
  -- the values that occur in `r`-partite hypergraphs are allowed
  have key : ∀ M : Fin q → Fin q → Prop, Occurs r M → D q (det q fun i j => matrix M i j) := by
    rintro M ⟨V, E, H, a, b, h1, h2, h5, h6, h7⟩
    have := hD V E H h1 h2 q a b h5 h6
    rwa [matrix_congr (H' := M) (a' := id) (b' := id) h7] at this
  by_cases h0 : det q (fun i j => matrix (join (K r) T) (a i) (b j)) = 0
  · -- the value zero occurs
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact absurd (show (1 : Int) = 0 from h0) (by decide)
    · have := key (fun _ _ => False) (complete _ (fun _ => ⟨0, by omega⟩) (fun _ _ _ h => h.elim) fun j _ full _ => by
        obtain ⟨_, h, _⟩ := full ⟨0, by omega⟩; exact h.elim)
      rw [det_zero q (fun i j => matrix (fun _ _ => False) i j) (fun _ => True) (fun _ => False)
        (fun i j _ _ => ite_eq_right id)
        (by rw [sum_zero q _ fun _ => ind_zero id, show (fun _ : Fin q => ind True) = fun _ => 1 from
          funext fun _ => ind_one trivial, sum_const]; omega)] at this
      rw [h0]; exact this
  · refine key (fun i j => join (K r) T (a i) (b j)) ((occurs_iff hj a b ha hb).2 ?_)
    -- the part in the example has at most three columns, so at most three rows
    have h1 : sum q (fun j => ind (∃ e, b j = .inl e)) ≤ 3 := by
      have h1 := sum_mono q (fun j => ind (∃ e, b j = .inl e)) (fun j => sum 3 fun e => ind (b j = .inl e)) fun j => by
        by_cases h : ∃ e, b j = .inl e
        · obtain ⟨e, h⟩ := h
          have := le_sum 3 (fun e => ind (b j = .inl e)) e
          simp only [ind_one h] at this
          rw [ind_one ⟨e, h⟩]; exact this
        · rw [ind_zero h]; exact Nat.zero_le _
      have h2 := sum_mono 3 (fun e => sum q fun j => ind (b j = .inl e)) (fun _ => 1) fun e =>
        sum_ind_le q _ fun j j' h1 h2 => hb j j' (h1.trans h2.symm)
      rw [sum_swap] at h1
      rw [sum_const] at h2
      omega
    have h2 : sum q (fun i => ind (∃ v, a i = .inl v)) ≤ r := by
      refine Classical.byContradiction fun h => h0 ?_
      refine det_zero q _ (fun i => ∃ v, a i = .inl v) (fun j => ∃ e, b j = .inl e) ?_ (by omega)
      rintro i j ⟨v, hv⟩ hj
      refine ite_eq_right ?_
      rw [hv]
      match hb' : b j with
      | .inl e => exact absurd ⟨e, hb'⟩ hj
      | .inr e => exact id
    obtain ⟨c, hc⟩ := spread (by omega) q _ h2
    obtain ⟨c', hc'⟩ := hT
    refine ⟨fun i => match a i with | .inl _ => c i | .inr v => c' v, fun j i i' h1 h2 e => ?_⟩
    match hi : a i, hi' : a i', hj : b j with
    | .inl v, .inl v', _ =>
      simp only [hi, hi'] at e
      exact hc i i' ⟨v, hi⟩ ⟨v', hi'⟩ e
    | .inr v, .inr v', .inr e0 =>
      simp only [hi, hi', hj] at e h1 h2
      obtain ⟨u, _, hu⟩ := hc' e0 (c' v)
      exact ha i i' (by rw [hi, hi', hu v ⟨h1, rfl⟩, hu v' ⟨h2, e.symm⟩])
    | .inl v, .inr v', .inl _ => simp only [hi', hj] at h2; exact h2.elim
    | .inl v, .inr v', .inr _ => simp only [hi, hj] at h1; exact h1.elim
    | .inr v, .inl v', .inl _ => simp only [hi, hj] at h1; exact h1.elim
    | .inr v, .inl v', .inr _ => simp only [hi', hj] at h2; exact h2.elim
    | .inr v, .inr v', .inl _ => simp only [hi, hj] at h1; exact h1.elim

/-! ### The large examples -/

/-- Vertices of the large examples: `a j t` for `j < k`, `t < r - 1`, further `x 0, …, x k`, and `z t` for `t < r - 2`. In the
paper the vertices `a j t` form the bundle `B (j + 1)`, and `x j` is `s j`. -/
inductive Vtx (r k : Nat) where
  | a (j : Fin k) (t : Fin (r - 1))
  | x (j : Fin (k + 1))
  | z (t : Fin (r - 2))

/-- Edges of the large examples: `pair j s` for `j < k` and `s = 0, 1`, and `last`. In the paper `pair j 0`, `pair j 1` and `last`
are `e (2 j + 1)`, `e (2 j + 2)` and `e 0`. -/
inductive Edge (k : Nat) where
  | pair (j : Fin k) (s : Fin 2)
  | last

/-- The edge `pair j s` consists of all `a j t` and `x (j + s)`. The edge `last` consists of `x 0`, `x k` and all `z t`. -/
def F (r k : Nat) : Vtx r k → Edge k → Prop
  | .a i _, .pair j _ => i.val = j.val
  | .x i, .pair j s => i.val = j.val + s.val
  | .z _, .pair _ _ => False
  | .a _ _, .last => False
  | .x i, .last => i.val = 0 ∨ i.val = k
  | .z _, .last => True

theorem F_uniform (r k : Nat) (hr : 2 ≤ r) (hk : 1 ≤ k) : Uniform r (F r k) := by
  rintro (⟨j, s⟩ | _)
  · refine ⟨fun t => if h : t.val < r - 1 then .a j ⟨t, h⟩ else .x ⟨j.val + s.val, by omega⟩, ?_, ?_⟩
    · intro t t' h
      by_cases h1 : t.val < r - 1 <;> by_cases h2 : t'.val < r - 1 <;> simp [h1, h2] at h
      · exact Fin.ext h
      · exact Fin.ext (by omega)
    · rintro (⟨i, t⟩ | i | t)
      · constructor
        · intro h; exact ⟨⟨t, by omega⟩, by simpa using (Fin.ext h).symm⟩
        · rintro ⟨t', h⟩
          by_cases h1 : t'.val < r - 1 <;> simp [h1] at h
          exact (congrArg Fin.val h.1).symm
      · constructor
        · intro h; exact ⟨⟨r - 1, by omega⟩, by simp only [Nat.lt_irrefl, dite_false]; exact congrArg _ (Fin.ext h.symm)⟩
        · rintro ⟨t', h⟩
          by_cases h1 : t'.val < r - 1 <;> simp [h1] at h
          exact (congrArg Fin.val h).symm
      · constructor
        · intro h; exact h.elim
        · rintro ⟨t', h⟩
          by_cases h1 : t'.val < r - 1 <;> simp [h1] at h
  · refine ⟨fun t => if h : t.val < r - 2 then .z ⟨t, h⟩ else if t.val = r - 2 then .x ⟨0, by omega⟩ else .x ⟨k, by omega⟩, ?_, ?_⟩
    · intro t t' h
      by_cases h1 : t.val < r - 2 <;> by_cases h2 : t'.val < r - 2 <;> by_cases h3 : t.val = r - 2 <;>
        by_cases h4 : t'.val = r - 2 <;> simp [h1, h2, h3, h4] at h <;> exact Fin.ext (by omega)
    · rintro (⟨i, t⟩ | i | t)
      · constructor
        · intro h; exact h.elim
        · rintro ⟨t', h⟩
          by_cases h1 : t'.val < r - 2 <;> by_cases h2 : t'.val = r - 2 <;> simp [h1, h2] at h
      · constructor
        · rintro (h | h)
          · exact ⟨⟨r - 2, by omega⟩, by simp only [Nat.lt_irrefl, dite_false, ite_true]; exact congrArg _ (Fin.ext h.symm)⟩
          · refine ⟨⟨r - 1, by omega⟩, ?_⟩
            have h1 : ¬ r - 1 < r - 2 := by omega
            have h2 : ¬ r - 1 = r - 2 := by omega
            simp only [h1, h2, dite_false, ite_false]; exact congrArg _ (Fin.ext h.symm)
        · rintro ⟨t', h⟩
          by_cases h1 : t'.val < r - 2
          · simp [h1] at h
          · by_cases h2 : t'.val = r - 2
            · simp only [dite_eq_right h1, ite_eq_left h2] at h
              exact Or.inl (congrArg (fun v => match v with | Vtx.x j => j.val | _ => 0) h).symm
            · simp only [dite_eq_right h1, ite_eq_right h2] at h
              exact Or.inr (congrArg (fun v => match v with | Vtx.x j => j.val | _ => 0) h).symm
      · exact ⟨fun _ => ⟨⟨t, by omega⟩, by simp⟩, fun _ => trivial⟩

theorem F_simple (r k : Nat) (hr : 2 ≤ r) (e e' : Edge k) (h : ∀ v, F r k v e ↔ F r k v e') : e = e' := by
  match e, e', h with
  | .pair j s, .pair j' s', h =>
    have h1 : j.val = j'.val := (h (.a j ⟨0, by omega⟩)).1 rfl
    have h2 : j.val + s.val = j'.val + s'.val := (h (.x ⟨j.val + s.val, by omega⟩)).1 rfl
    rw [show j = j' from Fin.ext h1, show s = s' from Fin.ext (by omega)]
  | .pair j _, .last, h => exact ((h (.a j ⟨0, by omega⟩)).1 rfl).elim
  | .last, .pair j _, h => exact ((h (.a j ⟨0, by omega⟩)).2 rfl).elim
  | .last, .last, _ => rfl

theorem F_not_partite (r k : Nat) (hk : 1 ≤ k) : ¬ Partite r (F r k) := by
  rintro ⟨c, h⟩
  have step : ∀ j (hj : j < k), c (.x ⟨j, by omega⟩) = c (.x ⟨j + 1, by omega⟩) := by
    intro j hj
    obtain ⟨v, ⟨h1, h2⟩, _⟩ := h (.pair ⟨j, hj⟩ 0) (c (.x ⟨j + 1, by omega⟩))
    obtain ⟨u, _, h4⟩ := h (.pair ⟨j, hj⟩ 1) (c (.x ⟨j + 1, by omega⟩))
    have h5 := h4 (.x ⟨j + 1, by omega⟩) ⟨rfl, rfl⟩
    match v, h1, h2 with
    | .a i t, h1, h2 =>
      have h6 := h4 (.a i t) ⟨h1, h2⟩
      rw [← h5] at h6; cases h6
    | .x i, h1, h2 =>
      have : i = ⟨j, by omega⟩ := Fin.ext h1
      rw [← h2, this]
  have all : ∀ j (hj : j ≤ k), c (.x ⟨j, by omega⟩) = c (.x ⟨0, by omega⟩) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [← step j (by omega)]; exact ih (by omega)
  obtain ⟨u, _, h1⟩ := h .last (c (.x ⟨0, by omega⟩))
  have h2 := h1 (.x ⟨0, by omega⟩) ⟨Or.inl rfl, rfl⟩
  have h3 := h1 (.x ⟨k, by omega⟩) ⟨Or.inr rfl, all k (Nat.le_refl k)⟩
  rw [← h2] at h3
  have : k = 0 := congrArg (fun v => match v with | Vtx.x j => j.val | _ => 0) h3
  omega

/-! ### Colouring the large examples without one row or column -/

/-- The colours, as numbers. The rows `x 0, …, x i` get the last colour, the other rows `x j` the first one. -/
def shadeN (r k i s : Nat) : Vtx r k → Nat
  | .a j t => if j.val < i ∨ (j.val = i ∧ s ≤ t.val) then t.val else t.val + 1
  | .x j => if j.val ≤ i then r - 1 else 0
  | .z t => t.val + 1

theorem shadeN_lt (r k i s : Nat) (hr : 2 ≤ r) (v : Vtx r k) : shadeN r k i s v < r := by
  rcases v with ⟨j, t⟩ | j | t
  · have := t.isLt; simp only [shadeN]; split <;> omega
  · simp only [shadeN]; split <;> omega
  · have := t.isLt; simp only [shadeN]; omega

theorem a_ext {r k : Nat} {j j' : Fin k} {t t' : Fin (r - 1)} (h : j.val = j'.val) (h' : t.val = t'.val) :
    (Vtx.a j t : Vtx r k) = .a j' t' := by rw [Fin.ext h, Fin.ext h']

theorem x_ext {r k : Nat} {j j' : Fin (k + 1)} (h : j.val = j'.val) : (Vtx.x j : Vtx r k) = .x j' := by rw [Fin.ext h]

theorem z_ext {r k : Nat} {t t' : Fin (r - 2)} (h : t.val = t'.val) : (Vtx.z t : Vtx r k) = .z t' := by rw [Fin.ext h]

/-- Two rows of one column that are present have different colours, if the column or one of the critical rows is missing. -/
theorem shadeN_inj (r k i s : Nat) (hr : 2 ≤ r) (hs : s ≤ r - 1) (S : Vtx r k → Prop) (C : Edge k → Prop)
    (h1 : C .last → i < k)
    (h2 : ∀ j t x : Nat, ∀ (hj : j < k) (ht : t < r - 1) (hx : x < k + 1), j = i → s = 0 → t = 0 → x = i + 1 →
      C (.pair ⟨j, hj⟩ 1) → S (.x ⟨x, hx⟩) → ¬ S (.a ⟨j, hj⟩ ⟨t, ht⟩))
    (h3 : ∀ j x : Nat, ∀ (hj : j < k) (hx : x < k + 1), j = i → s = r - 1 → x = i → C (.pair ⟨j, hj⟩ 0) → ¬ S (.x ⟨x, hx⟩))
    (h4 : ∀ j t : Nat, ∀ (hj : j < k) (ht : t < r - 1), j = i → t = s → 0 < s → ¬ S (.a ⟨j, hj⟩ ⟨t, ht⟩)) :
    ∀ e u v, C e → S u → S v → F r k u e → F r k v e → shadeN r k i s u = shadeN r k i s v → u = v := by
  -- the mixed case of a row `a` and a row `x`
  have mixed : ∀ (j : Fin k) (σ : Fin 2) (j' : Fin k) (t : Fin (r - 1)) (y : Fin (k + 1)), C (.pair j σ) →
      S (.a j' t) → S (.x y) → j'.val = j.val → y.val = j.val + σ.val →
      shadeN r k i s (.a j' t) ≠ shadeN r k i s (.x y) := by
    intro j σ j' t y hC ha hx e1 e2 hc
    have ht := t.isLt
    have hσ := σ.isLt
    obtain rfl : j' = j := Fin.ext e1
    simp only [shadeN] at hc
    by_cases c1 : j'.val < i ∨ (j'.val = i ∧ s ≤ t.val) <;> by_cases c2 : y.val ≤ i <;>
      simp only [c1, c2, ite_true, ite_false] at hc
    · omega
    · -- `t = 0`, `s = 0`, `y = i + 1`
      have hσ1 : σ = 1 := Fin.ext (by show σ.val = 1; omega)
      subst hσ1
      exact h2 j'.val t.val y.val j'.isLt t.isLt y.isLt (by omega) (by omega) (by omega) (by omega) hC hx ha
    · -- `t = r - 2`, `s = r - 1`, `y = i`
      have hσ0 : σ = 0 := Fin.ext (by show σ.val = 0; omega)
      subst hσ0
      exact h3 j'.val y.val j'.isLt y.isLt (by omega) (by omega) (by omega) hC hx
    · omega
  rintro (⟨j, σ⟩ | _) (⟨j1, t1⟩ | y1 | t1) (⟨j2, t2⟩ | y2 | t2) hC hu hv e1 e2 hc
  · have e1 : j1.val = j.val := e1
    have e2 : j2.val = j.val := e2
    refine a_ext (e1.trans e2.symm) (Classical.byContradiction fun hne => ?_)
    simp only [shadeN] at hc
    by_cases c1 : j1.val < i ∨ (j1.val = i ∧ s ≤ t1.val) <;> by_cases c2 : j2.val < i ∨ (j2.val = i ∧ s ≤ t2.val) <;>
      simp only [c1, c2, ite_true, ite_false] at hc
    · omega
    · exact h4 j1.val t1.val j1.isLt t1.isLt (by omega) (by omega) (by omega) hu
    · exact h4 j2.val t2.val j2.isLt t2.isLt (by omega) (by omega) (by omega) hv
    · omega
  · exact absurd hc (mixed j σ j1 t1 y2 hC hu hv e1 e2)
  · exact e2.elim
  · exact absurd hc.symm (mixed j σ j2 t2 y1 hC hv hu e2 e1)
  · exact x_ext (Eq.trans e1 (Eq.symm e2))
  · exact e2.elim
  · exact e1.elim
  · exact e1.elim
  · exact e1.elim
  · exact e1.elim
  · exact e1.elim
  · exact e1.elim
  · exact e2.elim
  · have hi := h1 hC
    have e1 : y1.val = 0 ∨ y1.val = k := e1
    have e2 : y2.val = 0 ∨ y2.val = k := e2
    refine x_ext (Classical.byContradiction fun hne => ?_)
    simp only [shadeN] at hc
    by_cases c1 : y1.val ≤ i <;> by_cases c2 : y2.val ≤ i <;> simp only [c1, c2, ite_true, ite_false] at hc <;> omega
  · have ht := t2.isLt
    simp only [shadeN] at hc
    split at hc <;> omega
  · exact e2.elim
  · have ht := t1.isLt
    simp only [shadeN] at hc
    split at hc <;> omega
  · exact z_ext (Nat.succ.inj hc)

theorem small_vtx (r k : Nat) : Small (Vtx r k) := by
  obtain ⟨l1, h1⟩ := small_prod (small_fin k) (small_fin (r - 1))
  obtain ⟨l2, h2⟩ := small_fin (k + 1)
  obtain ⟨l3, h3⟩ := small_fin (r - 2)
  refine ⟨l1.map (fun x => .a x.1 x.2) ++ (l2.map .x ++ l3.map .z), ?_⟩
  rintro (⟨j, t⟩ | j | t)
  · exact List.mem_append_left _ (List.mem_map_of_mem (f := fun x : Fin k × Fin (r - 1) => Vtx.a x.1 x.2) (h1 (j, t)))
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (h2 j)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (h3 t)))

theorem small_edge (k : Nat) : Small (Edge k) := by
  obtain ⟨l, h⟩ := small_prod (small_fin k) (small_fin 2)
  refine ⟨.last :: l.map (fun x => .pair x.1 x.2), ?_⟩
  rintro (⟨j, s⟩ | _)
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x : Fin k × Fin 2 => Edge.pair x.1 x.2) (h (j, s)))
  · exact List.mem_cons_self

/-! ### The submatrices of the large examples -/

theorem F_hypergraph (r k : Nat) (hr : 2 ≤ r) (hk : 1 ≤ k) : Hypergraph r (F r k) :=
  ⟨small_vtx r k, small_edge k, F_simple r k hr, F_uniform r k hr hk⟩

/-- The rows `a j t` and `x j`, numbered. -/
def row (r k : Nat) (n : Fin (k * r + 1)) : Vtx r k :=
  if h : n.val < k * r then
    if h' : n.val % r < r - 1 then .a ⟨n.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm k r ▸ h)⟩ ⟨n.val % r, h'⟩
    else .x ⟨n.val / r, Nat.lt_succ_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_comm k r ▸ h))⟩
  else .x ⟨k, Nat.lt_succ_self k⟩

theorem row_inj (r k : Nat) (hr : 2 ≤ r) : Inj (row r k) := by
  intro n m h
  have hn := n.isLt
  have hm := m.isLt
  have dn := Nat.div_add_mod n.val r
  have dm := Nat.div_add_mod m.val r
  have ln := Nat.mod_lt n.val (show 0 < r by omega)
  have lm := Nat.mod_lt m.val (show 0 < r by omega)
  by_cases h1 : n.val < k * r <;> by_cases h2 : m.val < k * r
  · have qn : n.val / r < k := Nat.div_lt_of_lt_mul (Nat.mul_comm k r ▸ h1)
    have qm : m.val / r < k := Nat.div_lt_of_lt_mul (Nat.mul_comm k r ▸ h2)
    by_cases h3 : n.val % r < r - 1 <;> by_cases h4 : m.val % r < r - 1 <;>
      simp only [row, h1, h2, h3, h4, dite_true, dite_false] at h
    · injection h with e1 e2
      have e1 : n.val / r = m.val / r := congrArg Fin.val e1
      have e2 : n.val % r = m.val % r := congrArg Fin.val e2
      rw [e1, e2] at dn; exact Fin.ext (dn.symm.trans dm)
    · cases h
    · cases h
    · injection h with e1
      have e1 : n.val / r = m.val / r := congrArg Fin.val e1
      have e2 : n.val % r = m.val % r := by omega
      rw [e1, e2] at dn; exact Fin.ext (dn.symm.trans dm)
  · have qn : n.val / r < k := Nat.div_lt_of_lt_mul (Nat.mul_comm k r ▸ h1)
    by_cases h3 : n.val % r < r - 1 <;> simp only [row, h1, h2, h3, dite_true, dite_false] at h
    · cases h
    · injection h with e1
      have e1 : n.val / r = k := congrArg Fin.val e1
      omega
  · have qm : m.val / r < k := Nat.div_lt_of_lt_mul (Nat.mul_comm k r ▸ h2)
    by_cases h3 : m.val % r < r - 1 <;> simp only [row, h1, h2, h3, dite_true, dite_false] at h
    · cases h
    · injection h with e1
      have e1 : k = m.val / r := congrArg Fin.val e1
      omega
  · exact Fin.ext (by omega)

theorem row_ne_z (r k : Nat) (n : Fin (k * r + 1)) (t : Fin (r - 2)) : row r k n ≠ .z t := by
  unfold row
  split
  · split <;> exact fun h => by cases h
  · exact fun h => by cases h

/-- The columns, numbered. -/
def col (k : Nat) (n : Fin (2 * k + 1)) : Edge k :=
  if h : n.val < 2 * k then .pair ⟨n.val / 2, by omega⟩ ⟨n.val % 2, by omega⟩ else .last

theorem col_inj (k : Nat) : Inj (col k) := by
  intro n m h
  have hn := n.isLt
  have hm := m.isLt
  by_cases h1 : n.val < 2 * k <;> by_cases h2 : m.val < 2 * k <;> simp only [col, h1, h2, dite_true, dite_false] at h
  · injection h with e1 e2
    have e1 : n.val / 2 = m.val / 2 := congrArg Fin.val e1
    have e2 : n.val % 2 = m.val % 2 := congrArg Fin.val e2
    exact Fin.ext (by omega)
  · cases h
  · cases h
  · exact Fin.ext (by omega)

/-- The inverse of `col`. -/
def colNo {k : Nat} : Edge k → Fin (2 * k + 1)
  | .pair j s => ⟨2 * j.val + s.val, by omega⟩
  | .last => ⟨2 * k, by omega⟩

theorem colNo_inj (k : Nat) : Inj (colNo (k := k)) := by
  rintro (⟨j, s⟩ | _) (⟨j', s'⟩ | _) h
  · have h : 2 * j.val + s.val = 2 * j'.val + s'.val := congrArg Fin.val h
    rw [show j = j' from Fin.ext (by omega), show s = s' from Fin.ext (by omega)]
  · have h : 2 * j.val + s.val = 2 * k := congrArg Fin.val h
    omega
  · have h : 2 * k = 2 * j'.val + s'.val := congrArg Fin.val h
    omega
  · rfl

/-- If all the values `g n` are values of `f`, then `f` has at least as many arguments as the injective map `g`. -/
theorem le_of_cover {A : Type} {m n : Nat} (g : Fin m → A) (hg : Inj g) (f : Fin n → A) (h : ∀ i, ∃ j, f j = g i) :
    m ≤ n :=
  inj_le (fun i => Classical.choose (h i)) fun i i' e => hg i i' (by
    have h1 := Classical.choose_spec (h i)
    have h2 := Classical.choose_spec (h i')
    have e : Classical.choose (h i) = Classical.choose (h i') := e
    rw [← h1, ← h2, e])

/-- A submatrix of `F r k` without some row `a j t` or `x j`, or without some column, occurs in an `r`-partite hypergraph. -/
theorem F_occurs (r k : Nat) (hr : 2 ≤ r) (hk : 1 ≤ k) {p q : Nat} (a : Fin p → Vtx r k) (b : Fin q → Edge k) (ha : Inj a)
    (hb : Inj b) (h : p < k * r + 1 ∨ q < 2 * k + 1) : Occurs r (fun i j => F r k (a i) (b j)) := by
  rw [occurs_iff (F_hypergraph r k hr hk) a b ha hb]
  -- it is enough to find the parameters of the colouring
  have go : ∀ i s : Nat, s ≤ r - 1 → ((∃ m, b m = .last) → i < k) →
      (∀ j t x : Nat, ∀ (hj : j < k) (ht : t < r - 1) (hx : x < k + 1), j = i → s = 0 → t = 0 → x = i + 1 →
        (∃ m, b m = .pair ⟨j, hj⟩ 1) → (∃ n, a n = .x ⟨x, hx⟩) → ¬ ∃ n, a n = .a ⟨j, hj⟩ ⟨t, ht⟩) →
      (∀ j x : Nat, ∀ (hj : j < k) (hx : x < k + 1), j = i → s = r - 1 → x = i → (∃ m, b m = .pair ⟨j, hj⟩ 0) →
        ¬ ∃ n, a n = .x ⟨x, hx⟩) →
      (∀ j t : Nat, ∀ (hj : j < k) (ht : t < r - 1), j = i → t = s → 0 < s → ¬ ∃ n, a n = .a ⟨j, hj⟩ ⟨t, ht⟩) →
      Colourable r (fun i j => F r k (a i) (b j)) := by
    intro i s hs h1 h2 h3 h4
    refine ⟨fun n => ⟨shadeN r k i s (a n), shadeN_lt r k i s hr (a n)⟩, fun j n n' e1 e2 e => ha n n' ?_⟩
    exact shadeN_inj r k i s hr hs (fun v => ∃ n, a n = v) (fun e => ∃ m, b m = e) h1 h2 h3 h4 (b j) (a n) (a n')
      ⟨j, rfl⟩ ⟨n, rfl⟩ ⟨n', rfl⟩ e1 e2 (congrArg Fin.val e)
  by_cases c1 : ∃ m, b m = .last
  · by_cases c2 : ∀ j s, ∃ m, b m = .pair j s
    · -- all columns are present, so a row is missing
      have hq : 2 * k + 1 ≤ q := le_of_cover (col k) (col_inj k) b fun n => by
        unfold col; split
        · exact c2 _ _
        · exact c1
      have hp : ¬ ∀ n, ∃ m, a m = row r k n := fun hc => by
        have := le_of_cover (row r k) (row_inj r k hr) a hc
        omega
      obtain ⟨n, hn⟩ := Classical.not_forall.1 hp
      match hv : row r k n with
      | .a j t =>
        rw [hv] at hn
        refine go j.val t.val (by omega) (fun _ => j.isLt) ?_ ?_ ?_
        · rintro j' t' x hj ht hx rfl e0 rfl _ _ _ hS
          exact hn (by rw [show t = ⟨0, ht⟩ from Fin.ext e0]; exact hS)
        · intro j' x hj hx _ e; exact absurd e (by omega)
        · rintro j' t' hj ht rfl rfl _ hS; exact hn hS
      | .x j =>
        rw [hv] at hn
        by_cases hj : j.val < k
        · refine go j.val (r - 1) (Nat.le_refl _) (fun _ => hj) ?_ ?_ ?_
          · intro j' t' x _ _ _ _ e; exact absurd e (by omega)
          · rintro j' x hj hx rfl _ rfl _ hS; exact hn hS
          · intro j' t' hj ht _ e; exact absurd e (by omega)
        · refine go (k - 1) 0 (Nat.zero_le _) (fun _ => by omega) ?_ ?_ ?_
          · intro j' t' x _ _ hx _ _ _ e _ hS
            exact absurd hS (by rw [show (⟨x, hx⟩ : Fin (k + 1)) = j from Fin.ext (by show x = j.val; omega)]; exact hn)
          · intro j' x hj hx _ e; exact absurd e (by omega)
          · intro j' t' hj ht _ _ e; exact absurd e (Nat.lt_irrefl 0)
      | .z t => exact absurd hv (row_ne_z r k n t)
    · -- a column `pair j s` is missing
      obtain ⟨j, hj⟩ := Classical.not_forall.1 c2
      obtain ⟨s, hs⟩ := Classical.not_forall.1 hj
      by_cases h0 : s = 0
      · subst h0
        refine go j.val (r - 1) (Nat.le_refl _) (fun _ => j.isLt) ?_ ?_ ?_
        · intro j' t' x _ _ _ _ e; exact absurd e (by omega)
        · rintro j' x hj hx rfl _ rfl hC; exact absurd hC hs
        · intro j' t' hj ht _ e; exact absurd e (by omega)
      · have h1 : s = 1 := Fin.ext (by have := s.isLt; have : s.val ≠ 0 := fun e => h0 (Fin.ext e); show s.val = 1; omega)
        subst h1
        refine go j.val 0 (Nat.zero_le _) (fun _ => j.isLt) ?_ ?_ ?_
        · rintro j' t' x hj ht hx rfl _ _ _ hC; exact absurd hC hs
        · intro j' x hj hx _ e; exact absurd e (by omega)
        · intro j' t' hj ht _ _ e; exact absurd e (Nat.lt_irrefl 0)
  · -- the column `last` is missing
    refine go k 0 (Nat.zero_le _) (fun e => absurd e c1) ?_ ?_ ?_
    · intro j' t' x hj _ _ e; exact absurd e (by omega)
    · intro j' x hj hx _ e; exact absurd e (by omega)
    · intro j' t' hj ht _ _ e; exact absurd e (Nat.lt_irrefl 0)

/-! ### The shapes that are needed -/

/-- The colouring `c` gives different colours to the ones of every column, apart from the row `i`. -/
def But (r : Nat) {p q : Nat} (M : Fin p → Fin q → Prop) (i : Fin p) (c : Fin p → Fin r) : Prop :=
  ∀ j i1 i2, i1 ≠ i → i2 ≠ i → M i1 j → M i2 j → c i1 = c i2 → i1 = i2

/-- The number of rows of colour `g`, other than row `i`, with a one in column `j`. -/
noncomputable def used {r p q : Nat} (M : Fin p → Fin q → Prop) (i : Fin p) (c : Fin p → Fin r) (g : Fin r) (j : Fin q) : Nat :=
  sum p fun i' => ind (i' ≠ i ∧ M i' j ∧ c i' = g)

section
variable {r p q : Nat} {M : Fin p → Fin q → Prop} {i : Fin p} {c : Fin p → Fin r}

theorem used_le (h : But r M i c) (g : Fin r) (j : Fin q) : used M i c g j ≤ 1 :=
  sum_ind_le p _ fun i1 i2 h1 h2 => h j i1 i2 h1.1 h2.1 h1.2.1 h2.2.1 (h1.2.2.trans h2.2.2.symm)

theorem used_sum (j : Fin q) : sum r (fun g => used M i c g j) + ind (M i j) = sum p (fun i' => ind (M i' j)) := by
  have h1 : ind (M i j) = sum p (fun i' => ind (i' = i ∧ M i' j)) := by
    rw [sum_single p _ i fun i' h => ind_zero fun e => h e.1]
    by_cases h : M i j
    · rw [ind_one h, ind_one ⟨rfl, h⟩]
    · rw [ind_zero h, ind_zero fun e => h e.2]
  simp only [used]
  rw [sum_swap, h1, ← sum_add]
  refine congrArg _ (funext fun i' => ?_)
  by_cases e : i' = i
  · rw [sum_zero r _ fun g => ind_zero fun e' => e'.1 e, Nat.zero_add]
    by_cases h : M i' j
    · rw [ind_one h, ind_one ⟨e, h⟩]
    · rw [ind_zero h, ind_zero fun e => h e.2]
  · rw [ind_zero (P := i' = i ∧ M i' j) fun e' => e e'.1, Nat.add_zero]
    by_cases h : M i' j
    · rw [ind_one h, sum_single r _ (c i') fun g hg => ind_zero fun e' => hg e'.2.2.symm]
      exact ind_one ⟨e, h, rfl⟩
    · rw [ind_zero h]; exact sum_zero r _ fun g => ind_zero fun e' => h e'.2.1

/-- If the rest is coloured and the whole matrix cannot be coloured, then every colour is used in some column of row `i`. -/
theorem all_used (h : But r M i c) (hM : ¬ Colourable r M) (g : Fin r) : ∃ j, M i j ∧ used M i c g j = 1 := by
  refine Classical.byContradiction fun hn => hM ?_
  have free : ∀ j i', M i j → i' ≠ i → M i' j → c i' ≠ g := by
    intro j i' h1 h2 h3 h4
    refine hn ⟨j, h1, Nat.le_antisymm (used_le h g j) ?_⟩
    have := le_sum p (fun i' => ind (i' ≠ i ∧ M i' j ∧ c i' = g)) i'
    simp only [ind_one (show i' ≠ i ∧ M i' j ∧ c i' = g from ⟨h2, h3, h4⟩)] at this
    exact this
  refine ⟨fun i' => if i' = i then g else c i', fun j i1 i2 h1 h2 e => ?_⟩
  by_cases e1 : i1 = i <;> by_cases e2 : i2 = i <;> simp only [e1, e2, ite_true, ite_false] at e
  · rw [e1, e2]
  · subst e1; exact absurd e.symm (free j i2 h1 e2 h2)
  · subst e2; exact absurd e (free j i1 h2 e1 h1)
  · exact h j i1 i2 e1 e2 h1 h2 e
end

theorem two_le {n : Nat} {P : Fin n → Prop} {i j : Fin n} (hi : P i) (hj : P j) (hij : i ≠ j) :
    2 ≤ sum n (fun i => ind (P i)) := by
  have h1 := sum_mono n (fun m => ind (i = m) + ind (j = m)) (fun m => ind (P m)) fun m => by
    show ind (i = m) + ind (j = m) ≤ ind (P m)
    by_cases h1 : i = m
    · subst h1; rw [ind_one rfl, ind_zero (P := j = i) fun e => hij e.symm, ind_one hi]; exact Nat.le_refl 1
    · by_cases h2 : j = m
      · subst h2; rw [ind_zero h1, ind_one rfl, ind_one hj]; exact Nat.le_refl 1
      · rw [ind_zero h1, ind_zero h2]; exact Nat.zero_le _
  rw [sum_add, sum_ind_eq, sum_ind_eq] at h1
  exact h1

/-- If a matrix with more than `r ⌊q/2⌋ + 1` rows cannot be coloured, then a row can be deleted such that this remains true. -/
theorem removable {r p q : Nat} (hr : 1 ≤ r) (M : Fin p → Fin q → Prop) (hc : ∀ j, sum p (fun i => ind (M i j)) ≤ r)
    (h2 : r * (q / 2) + 1 < p) (hM : ¬ Colourable r M) : ∃ i, ¬ ∃ c, But r M i c := by
  refine Classical.byContradiction fun hn => ?_
  have H : ∀ i, ∃ c, But r M i c := fun i => Classical.byContradiction fun h => hn ⟨i, h⟩
  -- every row has at least two ones
  have rows : ∀ i, 2 ≤ sum q (fun j => ind (M i j)) := by
    intro i
    obtain ⟨c, h⟩ := H i
    refine Classical.byContradiction fun hlt => ?_
    obtain ⟨j0, hj0, _⟩ := all_used h hM ⟨0, by omega⟩
    have all : ∀ g, used M i c g j0 = 1 := by
      intro g
      obtain ⟨j, hj, hu⟩ := all_used h hM g
      by_cases e : j = j0
      · rw [← e]; exact hu
      · exact absurd (two_le hj hj0 e) hlt
    have h3 := used_sum (M := M) (i := i) (c := c) j0
    simp only [all, sum_const, ind_one hj0] at h3
    have := hc j0
    omega
  -- colour all rows but one; every colour is used at most `⌊q/2⌋` times
  obtain ⟨i, c, h⟩ : ∃ i c, But r M i c := ⟨⟨0, by omega⟩, H _⟩
  have few : ∀ g, sum p (fun i' => ind (i' ≠ i ∧ c i' = g)) ≤ q / 2 := by
    intro g
    have h1 := sum_mono p (fun i' => ind (i' ≠ i ∧ c i' = g) + ind (i' ≠ i ∧ c i' = g))
      (fun i' => sum q fun j => ind (i' ≠ i ∧ M i' j ∧ c i' = g)) fun i' => by
        by_cases e : i' ≠ i ∧ c i' = g
        · rw [ind_one e]
          refine Nat.le_trans (rows i') (sum_mono q _ _ fun j => ?_)
          by_cases e' : M i' j
          · rw [ind_one e', ind_one ⟨e.1, e', e.2⟩]; exact Nat.le_refl 1
          · rw [ind_zero e']; exact Nat.zero_le _
        · rw [ind_zero e]; exact Nat.zero_le _
    have h2 := sum_mono q (fun j => used M i c g j) (fun _ => 1) fun j => used_le h g j
    simp only [used] at h2
    rw [sum_add, sum_swap] at h1
    rw [sum_const] at h2
    omega
  have h3 := sum_mono r _ _ few
  have h4 : sum r (fun g => sum p fun i' => ind (i' ≠ i ∧ c i' = g)) + 1 = p := by
    have : sum p (fun _ => 1) = p := by rw [sum_const, Nat.mul_one]
    rw [sum_swap, ← sum_ind_eq p i, ← sum_add]
    refine Eq.trans (congrArg _ (funext fun i' => ?_)) this
    by_cases e : i' = i
    · rw [sum_zero r _ fun g => ind_zero fun x => x.1 e, ind_one e.symm]
    · rw [ind_zero fun x => e x.symm, sum_single r _ (c i') fun g hg => ind_zero fun x => hg x.2.symm]
      rw [ind_one ⟨e, rfl⟩]
  rw [sum_const] at h3
  omega

theorem column_le {r p : Nat} {H : V → E → Prop} (hu : Uniform r H) (a : Fin p → V) (ha : Inj a) (e : E) :
    sum p (fun i => ind (H (a i) e)) ≤ r := by
  obtain ⟨f, _, hf⟩ := hu e
  have h1 := sum_mono p (fun i => ind (H (a i) e)) (fun i => sum r fun t => ind (f t = a i)) fun i => by
    by_cases h : H (a i) e
    · obtain ⟨t, ht⟩ := (hf _).1 h
      have := le_sum r (fun t => ind (f t = a i)) t
      simp only [ind_one ht] at this
      rw [ind_one h]; exact this
    · rw [ind_zero h]; exact Nat.zero_le _
  have h2 := sum_mono r (fun t => sum p fun i => ind (f t = a i)) (fun _ => 1) fun t =>
    sum_ind_le p _ fun i i' e e' => ha i i' (e.symm.trans e')
  rw [sum_swap] at h1
  rw [sum_const] at h2
  omega

/-- If some rows of the incidence matrix cannot be coloured, then this holds for at most `r ⌊q/2⌋ + 1` rows. -/
theorem shrink {r q : Nat} (hr : 1 ≤ r) {H : V → E → Prop} (hu : Uniform r H) (b : Fin q → E) : ∀ (p : Nat) (a : Fin p → V),
    Inj a → ¬ Colourable r (fun i j => H (a i) (b j)) →
    ∃ (p' : Nat) (a' : Fin p' → V), Inj a' ∧ p' ≤ r * (q / 2) + 1 ∧ ¬ Colourable r (fun i j => H (a' i) (b j))
  | 0, _, _, h => absurd ⟨fun i => i.elim0, fun _ i => i.elim0⟩ h
  | p + 1, a, ha, h => by
    by_cases hp : p + 1 ≤ r * (q / 2) + 1
    · exact ⟨p + 1, a, ha, hp, h⟩
    · obtain ⟨i, hi⟩ := removable hr _ (fun j => column_le hu a ha (b j)) (by omega) h
      refine shrink hr hu b p (fun x => a (skip i x)) (fun x y e => skip_inj i x y (ha _ _ e)) fun hc => hi ?_
      obtain ⟨c, hc⟩ := hc
      have pre : ∀ i', ∃ g : Fin r, ∀ x, skip i x = i' → c x = g := by
        intro i'
        by_cases e : i' = i
        · exact ⟨⟨0, by omega⟩, fun x hx => absurd (hx.trans e) (skip_ne i x)⟩
        · obtain ⟨x, hx⟩ := skip_surj i i' e
          exact ⟨c x, fun y hy => congrArg c (skip_inj i y x (hy.trans hx.symm))⟩
      refine ⟨fun i' => Classical.choose (pre i'), fun j i1 i2 e1 e2 h1 h2 e => ?_⟩
      obtain ⟨x1, rfl⟩ := skip_surj i i1 e1
      obtain ⟨x2, rfl⟩ := skip_surj i i2 e2
      have g1 := Classical.choose_spec (pre (skip i x1)) x1 rfl
      have g2 := Classical.choose_spec (pre (skip i x2)) x2 rfl
      exact congrArg _ (hc j x1 x2 h1 h2 (g1.trans (Eq.trans e g2.symm)))

theorem numbering {A : Type} : ∀ l : List A, ∃ (n : Nat) (a : Fin n → A), Inj a ∧ ∀ v, v ∈ l → ∃ i, a i = v
  | [] => ⟨0, fun i => i.elim0, fun i => i.elim0, fun _ h => absurd h List.not_mem_nil⟩
  | x :: l => by
    obtain ⟨n, a, ha, hl⟩ := numbering l
    by_cases hx : ∃ i, a i = x
    · refine ⟨n, a, ha, fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hx
      · exact hl v hv
    · refine ⟨n + 1, Fin.cases x a, ?_, fun v hv => ?_⟩
      · intro i i'
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun i' => ?_) i'
        · exact fun _ => rfl
        · intro (e : x = a i'); exact absurd ⟨i', e.symm⟩ hx
        · intro (e : a i = x); exact absurd ⟨i, e⟩ hx
        · intro (e : a i = a i'); exact congrArg _ (ha i i' e)
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨0, rfl⟩
        · obtain ⟨i, hi⟩ := hl v hv; exact ⟨i.succ, hi⟩

/-- A colouring of the whole incidence matrix makes the hypergraph partite. -/
theorem partite_of_colourable {r n q : Nat} {H : V → E → Prop} (hu : Uniform r H) (a : Fin n → V) (ha : ∀ v, ∃ i, a i = v)
    (b : Fin q → E) (hb : ∀ e, ∃ j, b j = e) (h : Colourable r (fun i j => H (a i) (b j))) : Partite r H := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun v => c (Classical.choose (ha v)), fun e t => ?_⟩
  have ha' := fun v => Classical.choose_spec (ha v)
  obtain ⟨j, rfl⟩ := hb e
  obtain ⟨f, hf, hv⟩ := hu (b j)
  have inj : Inj fun s => c (Classical.choose (ha (f s))) := by
    intro s s' e
    have here : ∀ s, H (a (Classical.choose (ha (f s)))) (b j) := fun s => by rw [ha']; exact (hv _).2 ⟨s, rfl⟩
    have := hc j _ _ (here s) (here s') e
    exact hf s s' (by rw [← ha' (f s), this, ha'])
  obtain ⟨s, hs⟩ := inj_surj _ inj t
  refine ⟨f s, ⟨(hv _).2 ⟨s, rfl⟩, hs⟩, ?_⟩
  rintro w ⟨h1, h2⟩
  obtain ⟨s', rfl⟩ := (hv w).1 h1
  exact congrArg f (inj s' s (h2.trans hs.symm))

/-! ### Results on the shape -/

/-- **Submatrices with at most `r ⌊q/2⌋ + 1` rows, where `q` is the number of columns, decide.** If an `r`-uniform
hypergraph is not `r`-partite, then one of these submatrices of its incidence matrix does not occur in any `r`-partite
hypergraph. One can take all columns. -/
theorem enough (r : Nat) (hr : 1 ≤ r) (H : V → E → Prop) (hH : Hypergraph r H) (h : ¬ Partite r H) : ∃ (p q : Nat) (a : Fin p → V) (b : Fin q → E), Inj a ∧ Inj b ∧ (∀ e, ∃ j, b j = e) ∧
      p ≤ r * (q / 2) + 1 ∧ ¬ Occurs r (fun i j => H (a i) (b j)) := by
  obtain ⟨l, hl⟩ := hH.vertices
  obtain ⟨m, hm⟩ := hH.edges
  obtain ⟨n, a, ha, ha'⟩ := numbering l
  obtain ⟨q, b, hb, hb'⟩ := numbering m
  obtain ⟨p, a', h1, h2, h3⟩ := shrink hr hH.uniform b n a ha fun hc =>
    h (partite_of_colourable hH.uniform a (fun v => ha' v (hl v)) b (fun e => hb' e (hm e)) hc)
  exact ⟨p, q, a', b, h1, hb, fun e => hb' e (hm e), h2, fun ho => h3 (colourable_of_occurs ho)⟩

/-- **An `r`-uniform hypergraph is `r`-partite if and only if every submatrix with `p` rows and `q` columns,
`p ≤ r ⌊q/2⌋ + 1`, of its incidence matrix occurs in an `r`-partite hypergraph.** -/
theorem partite_iff (r : Nat) (hr : 1 ≤ r) (H : V → E → Prop) (hH : Hypergraph r H) :
    Partite r H ↔ ∀ (p q : Nat) (a : Fin p → V) (b : Fin q → E), Inj a → Inj b → p ≤ r * (q / 2) + 1 →
      Occurs r (fun i j => H (a i) (b j)) := by
  constructor
  · exact fun h p q a b ha hb _ => ⟨V, E, H, a, b, hH, h, ha, hb, fun _ _ => Iff.rfl⟩
  · intro h
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨p, q, a, b, ha, hb, _, h1, h2⟩ := enough r hr H hH hn
    exact h2 (h p q a b ha hb h1)

/-- **The bound `r ⌊q/2⌋ + 1` cannot be replaced by `r ⌊q/2⌋`**, even if all submatrices with at most `N` rows or at most `N`
columns are used as well. -/
theorem partite_sharp (r : Nat) (hr : 2 ≤ r) (N : Nat) : ∃ (V E : Type) (H : V → E → Prop), Hypergraph r H ∧
    ¬ Partite r H ∧ ∀ (p q : Nat) (a : Fin p → V) (b : Fin q → E), Inj a → Inj b →
      p ≤ r * (q / 2) ∨ p ≤ N ∨ q ≤ N → Occurs r (fun i j => H (a i) (b j)) := by
  refine ⟨Vtx r (N + 1), Edge (N + 1), F r (N + 1), F_hypergraph r _ hr (by omega),
    F_not_partite r _ (by omega), fun p q a b ha hb h => F_occurs r _ hr (by omega) a b ha hb ?_⟩
  have hq : q ≤ 2 * (N + 1) + 1 := inj_le (fun j => colNo (b j)) fun j j' e => hb j j' (colNo_inj _ _ _ e)
  rcases h with h | h | h
  · left
    have h1 : r * (q / 2) ≤ r * (N + 1) := Nat.mul_le_mul_left r (by omega)
    rw [Nat.mul_comm r (N + 1)] at h1
    omega
  · left
    have : N + 1 ≤ (N + 1) * r := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · right; omega

/-- **No property of submatrices with at most `r ⌊q/2⌋` rows, at most `N` rows or at most `N` columns characterises
`r`-partite hypergraphs.** -/
theorem no_condition (r : Nat) (hr : 2 ≤ r) (N : Nat) (P : (p q : Nat) → (Fin p → Fin q → Int) → Prop) :
    ¬ ∀ (V E : Type) (H : V → E → Prop), Hypergraph r H →
      (Partite r H ↔ ∀ (p q : Nat) (a : Fin p → V) (b : Fin q → E), Inj a → Inj b →
        p ≤ r * (q / 2) ∨ p ≤ N ∨ q ≤ N → P p q (fun i j => matrix H (a i) (b j))) := by
  intro h
  obtain ⟨V, E, F, hF, hn, ho⟩ := partite_sharp r hr N
  refine hn ((h V E F hF).2 fun p q a b ha hb hpq => ?_)
  obtain ⟨V', E', H, a', b', hH, hp, ha', hb', e⟩ := ho p q a b ha hb hpq
  have := (h V' E' H hH).1 hp p q a' b' ha' hb' hpq
  rwa [matrix_congr e] at this

#print axioms K_not_partite
#print axioms K_square
#print axioms no_square_condition
#print axioms no_determinant_condition
#print axioms no_determinant_condition_beyond
#print axioms enough
#print axioms partite_iff
#print axioms partite_sharp
#print axioms no_condition
end Hyper

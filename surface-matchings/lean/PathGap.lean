import Std

/-!
# Consecutive minors of the complement of a path

Following the path lemma in Sinity, *Dense bipartite graphs with exactly
2^n perfect matchings*. AI-assisted formalization. Rows are indexed from
zero here, so row r forbids r and r+1. All counts use integers to allow
signed rook expansions.
-/

namespace PathGap

abbrev Cols := List Nat

def fact : Nat → Int
  | 0 => 1
  | n+1 => (n+1 : Nat) * fact n

/-- Fill n consecutive constrained rows, starting at r. Any remaining rows
are unrestricted and contribute the factorial at the leaf. The column list
is duplicate-free in every application. -/
def perm (r : Nat) (n : Nat) (C : Cols) : Int :=
  match n with
  | 0 => fact C.length
  | k+1 => (C.map fun c =>
      if c = r ∨ c = r+1 then 0 else perm (r+1) k (C.erase c)).sum

def p (m i : Nat) : Int := perm 0 m ((List.range (m+1)).erase i)

/-- One unrestricted row follows the q−1 constrained rows. -/
def gap (q : Nat) : Int := perm 0 (q-1) (List.range q)

private def hit (j : Nat) (f : Cols → Int) (C : Cols) : Int :=
  if j ∈ C then f (C.erase j) else 0

/-- Sum over possible placements of one unrestricted row. -/
private def free (f : Cols → Int) (C : Cols) : Int :=
  (C.map fun c => f (C.erase c)).sum

private def rook (r : Nat) (n : Nat) (C : Cols) : Int :=
  match n with
  | 0 => fact C.length
  | k+1 =>
    let f := rook (r+1) k
    f C - hit r f C - hit (r+1) f C

private theorem sum_sub (C : Cols) (f g : Nat → Int) :
    (C.map fun c => f c - g c).sum = (C.map f).sum - (C.map g).sum := by
  induction C with
  | nil => simp
  | cons c C ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem free_sub (f g : Cols → Int) (C : Cols) :
    free (fun D => f D - g D) C = free f C - free g C :=
  sum_sub C (fun c => f (C.erase c)) (fun c => g (C.erase c))


private theorem sum_skip (C : Cols) (h : C.Nodup) (j : Nat) (f : Nat → Int) :
    (C.map fun c => if c = j then 0 else f c).sum =
      ((C.erase j).map f).sum := by
  induction C with
  | nil => simp
  | cons c C ih =>
    obtain ⟨hc, hd⟩ := List.nodup_cons.mp h
    by_cases e : c = j
    · subst c
      simp [ih hd, List.erase_of_not_mem hc]
    · simp [e, ih hd]

private theorem sum_only (C : Cols) (h : C.Nodup) (j : Nat) (f : Nat → Int) :
    (C.map fun c => if c = j then f c else 0).sum =
      if j ∈ C then f j else 0 := by
  induction C with
  | nil => simp
  | cons c C ih =>
    obtain ⟨hc, hd⟩ := List.nodup_cons.mp h
    by_cases e : c = j
    · subst c
      simp [ih hd, hc]
    · simp [Ne.symm e, e, ih hd]

private theorem free_hit (C : Cols) (h : C.Nodup) (j : Nat) (f : Cols → Int) :
    free (hit j f) C = hit j (free f) C := by
  unfold free hit
  by_cases hj : j ∈ C
  · simp only [ite_eq_left hj]
    rw [← sum_skip C h j (fun c => f ((C.erase j).erase c))]
    congr 1
    apply List.map_congr_left
    intro c hc
    by_cases e : c = j
    · subst c
      simp [h.not_mem_erase]
    · rw [ite_eq_right e, ite_eq_left ((List.mem_erase_of_ne (Ne.symm e)).mpr hj),
          List.erase_comm]
  · rw [ite_eq_right hj]
    have hz : ∀ c, j ∉ C.erase c := fun _ h' => hj (List.mem_of_mem_erase h')
    simp only [hz, ↓reduceIte]
    simpa using sum_sub C (fun _ => 0) (fun _ => 0)

private theorem free_fact (C : Cols) (hne : 0 < C.length) :
    free (fun D => fact D.length) C = fact C.length := by
  unfold free
  have aux (D : Cols) (hd : ∀ c ∈ D, c ∈ C) :
      (D.map fun c => fact (C.erase c).length).sum =
        (D.length : Int) * fact (C.length-1) := by
    induction D with
    | nil => simp
    | cons c D ih =>
      rw [List.map_cons, List.sum_cons, List.length_erase_of_mem (hd c (by simp)),
        ih (fun x hx => hd x (by simp [hx]))]
      simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, Int.add_mul,
        Int.one_mul]
      omega
  rw [aux C (fun _ x => x)]
  cases C with
  | nil => simp at hne
  | cons c C => simp [fact]

-- At least one spare column is essential for the unrestricted row.
private theorem free_rook (C : Cols) (h : C.Nodup) (r n : Nat) (hn : n < C.length) :
    free (rook r n) C = rook r n C := by
  induction n generalizing r C with
  | zero => exact free_fact C hn
  | succ n ih =>
    change free (fun D => rook (r+1) n D - hit r (rook (r+1) n) D -
      hit (r+1) (rook (r+1) n) D) C = _
    rw [free_sub, free_sub, free_hit C h, free_hit C h, ih C h _ (by omega)]
    have hh (j : Nat) : hit j (free (rook (r+1) n)) C = hit j (rook (r+1) n) C := by
      unfold hit
      split
      · apply ih _ (h.erase _)
        rw [List.length_erase_of_mem (by assumption)]
        omega
      · rfl
    rw [hh, hh]
    rfl


/-- Inclusion-exclusion, derived from the row expansion. -/
private theorem perm_rook (C : Cols) (h : C.Nodup) (r n : Nat) (hn : n ≤ C.length) :
    perm r n C = rook r n C := by
  induction n generalizing r C with
  | zero => rfl
  | succ n ih =>
    let f := rook (r+1) n
    let g := fun c => f (C.erase c)
    rw [perm]
    refine Eq.trans (b := (C.map fun c => g c - (if c = r then g c else 0) -
      (if c = r+1 then g c else 0)).sum) ?_ ?_
    · congr 1
      apply List.map_congr_left
      intro c hc
      rw [ih _ (h.erase _) _ (by rw [List.length_erase_of_mem hc]; omega)]
      change (if _ then (0 : Int) else g c) = _
      split <;> split <;> split <;> omega
    · rw [sum_sub C (fun c => g c - (if c = r then g c else 0))
            (fun c => if c = r+1 then g c else 0),
          sum_sub C g (fun c => if c = r then g c else 0),
          sum_only C h, sum_only C h]
      exact congrArg (fun x => x - hit r f C - hit (r+1) f C)
        (free_rook C h (r+1) n hn)


private theorem sum_nonneg (C : Cols) (f : Nat → Int) (h : ∀ c ∈ C, 0 ≤ f c) :
    0 ≤ (C.map f).sum := by
  induction C with
  | nil => simp
  | cons c C ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Int.add_nonneg (h c (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem sum_pos (C : Cols) (f : Nat → Int) (h : ∀ c ∈ C, 0 ≤ f c)
    (j : Nat) (hj : j ∈ C) (hp : 0 < f j) : 0 < (C.map f).sum := by
  induction C with
  | nil => simp at hj
  | cons c C ih =>
    have ht : ∀ x ∈ C, 0 ≤ f x := fun x hx => h x (by simp [hx])
    have := h c (by simp)
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hj with e | e
    · subst c
      have := sum_nonneg C f ht
      omega
    · have := ih ht e
      omega

private theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Int.mul_pos (by omega) ih

theorem perm_nonneg (r n : Nat) (C : Cols) : 0 ≤ perm r n C := by
  induction n generalizing r C with
  | zero => exact Int.le_of_lt (fact_pos _)
  | succ n ih =>
    rw [perm]
    apply sum_nonneg
    intro c _
    split
    · exact Int.le_refl _
    · apply ih

/-- Use column j+2 in every row j except the last, then use x. -/
private theorem shift_pos (r n x : Nat) (C : Cols) (hx : x ∈ C)
    (low : x < r+2) (last : x < r+n)
    (hi : ∀ j, r+2 ≤ j → j ≤ r+n+1 → j ∈ C) :
    0 < perm r (n+1) C := by
  induction n generalizing r C with
  | zero =>
    rw [perm]
    refine sum_pos _ _ (fun c _ => ?_) x hx ?_
    · split
      · exact Int.le_refl _
      · apply perm_nonneg
    rw [ite_eq_right (by omega)]
    exact fact_pos _
  | succ n ih =>
    rw [perm]
    refine sum_pos _ _ (fun c _ => ?_) (r+2) (hi _ (by omega) (by omega)) ?_
    · split
      · exact Int.le_refl _
      · apply perm_nonneg
    rw [ite_eq_right (by omega)]
    apply ih _ _ ((List.mem_erase_of_ne (by omega)).mpr hx) (by omega) (by omega)
    intro j hj hj'
    exact (List.mem_erase_of_ne (by omega)).mpr (hi _ (by omega) (by omega))

theorem p_zero_pos (m : Nat) (hm : 3 ≤ m) : 0 < p m 0 := by
  unfold p
  cases m with
  | zero => omega
  | succ n =>
    apply shift_pos 0 n 1 _
    · simp
    · omega
    · omega
    · intro j hj hj2
      exact (List.mem_erase_of_ne (by omega)).mpr (List.mem_range.mpr (by omega))

theorem gap_pos (q : Nat) (hq : q = 1 ∨ 3 ≤ q) : 0 < gap q := by
  rcases hq with rfl | hq
  · decide
  unfold gap
  rw [show q-1 = q-2+1 by omega]
  apply shift_pos 0 (q-2) 0 _ <;> simp <;> intros <;> omega

theorem gap_one : gap 1 = 1 := by decide
theorem gap_three : gap 3 = 1 := by decide


/-- F_a acting on a terminal weight f. Taking a rook changes the sign
and consumes one available column. -/
def path : Nat → (Nat → Int) → Nat → Int
  | 0, f, s => f s
  | 1, f, s => f s
  | a+2, f, s => path (a+1) f s - path a f (s-1)

/-- Consume a run of n rows. The last column of the run is present
when t=1, absent when t=0 (for a nonempty run). The first column may
already have been used. Further rows have known value f whenever
columns from r+n+t onwards are unchanged. -/
private theorem segment (n b t : Nat) (ht : t ≤ 1) (f : Nat → Int)
    (r : Nat) (C : Cols) (hd : C.Nodup)
    (mid : ∀ j, r < j → j ≤ r+n → (j ∈ C ↔ j < r+n+t))
    (tail : ∀ D : Cols, D.Nodup → (∀ j, r+n+t ≤ j → (j ∈ D ↔ j ∈ C)) →
      rook (r+n) b D = f D.length) :
    rook r (n+b) C =
      path (if r ∈ C then 2*n+t else 2*n+t-1) f C.length := by
  induction n generalizing r C with
  | zero =>
    simp only [Nat.add_zero] at tail
    rw [Nat.zero_add, tail C hd (fun _ _ => Iff.rfl)]
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl <;> split <;> rfl
  | succ n ih =>
    let k := 2*n+t
    have next (D : Cols) (hD : D.Nodup)
        (eq : ∀ j, r+1 ≤ j → (j = r+1 → k = 0) → (j ∈ D ↔ j ∈ C)) :
        rook (r+1) (n+b) D =
          path (if r+1 ∈ D then k else k-1) f D.length := by
      apply ih _ D hD
      · intro j hj hj'
        rw [eq j (by omega) (by omega), mid j (by omega) (by omega)]
        omega
      · intro E he heq
        rw [show r+1+n = r+(n+1) by omega]
        apply tail E he
        intro j hj
        exact (heq j (by omega)).trans (eq j (by omega) (by unfold k; omega))
    have h1 : r+1 ∈ C ↔ 0 < k := by
      rw [mid _ (by omega) (by omega)]
      unfold k
      omega
    have erased (j : Nat) (hj : j ≤ r+1) (hm : j ∈ C) :
        rook (r+1) (n+b) (C.erase j) =
          path (if r+1 ∈ C.erase j then k else k-1) f (C.length-1) := by
      have pos : j = r+1 → 0 < k := fun e => h1.mp (e ▸ hm)
      rw [next _ (hd.erase j) (fun x hx hh => List.mem_erase_of_ne (by omega)),
        List.length_erase_of_mem hm]
    let g := rook (r+1) (n+b)
    have A : g C - hit (r+1) g C = path (k+1) f C.length := by
      unfold hit g
      rw [next C hd (fun _ _ _ => Iff.rfl)]
      by_cases h : r+1 ∈ C
      · rw [ite_eq_left h, ite_eq_left h, erased _ (by omega) h,
            ite_eq_right (show r+1 ∉ C.erase (r+1) from hd.not_mem_erase)]
        have hk := h1.mp h
        generalize k = a at hk ⊢
        cases a with
        | zero => omega
        | succ a => rfl
      · have := mt h1.mpr h
        rw [ite_eq_right h, ite_eq_right h, show k = 0 by omega]
        simp [path]
    have B : hit r g C = if r ∈ C then path k f (C.length-1) else 0 := by
      unfold hit g
      split
      next h =>
        rw [erased _ (by omega) h]
        simp only [List.mem_erase_of_ne (show r+1 ≠ r by omega)]
        split
        · rfl
        · have := mt h1.mpr (by assumption)
          rw [show k = 0 by omega]
      · rfl
    rw [Nat.succ_add, rook]
    change g C - hit r g C - hit (r+1) g C = _
    have swap (a b c : Int) : a - b - c = a - c - b := by omega
    rw [swap, A, B, show 2*(n+1)+t = k+2 by unfold k; omega]
    split
    · rfl
    · simp


private theorem fullEnd (n r : Nat) (C : Cols) (hd : C.Nodup)
    (mid : ∀ j, r < j → j ≤ r+n → j ∈ C) :
    rook r n C = path (if r ∈ C then 2*n+1 else 2*n) fact C.length := by
  exact segment n 0 1 (by decide) fact r C hd
    (fun j hj hj' => iff_of_true (mid j hj hj') (by omega)) (fun _ _ _ => rfl)

/-- The residual board has a single forbidden path on 2q−1 vertices. -/
theorem gap_path (q : Nat) (hq : 0 < q) :
    gap q = path (2*q-1) fact q := by
  have hd := List.nodup_range (n := q)
  unfold gap
  rw [perm_rook _ hd _ _ (by simp), fullEnd _ _ _ hd,
      ite_eq_left (List.mem_range.mpr hq), List.length_range,
      show 2*(q-1)+1 = 2*q-1 by omega]
  intro j _ hj
  exact List.mem_range.mpr (by omega)

/-- The deleted column splits the forbidden path into two even paths. -/
theorem p_path (m i : Nat) (hi : i ≤ m) :
    p m i = path (2*i) (path (2*(m-i)) fact) m := by
  let C := (List.range (m+1)).erase i
  have hd : C.Nodup := List.nodup_range.erase _
  have missing : i ∉ C := List.nodup_range.not_mem_erase
  have mem (j : Nat) (hj : j ≤ m) (hne : j ≠ i) : j ∈ C :=
    (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (by omega))
  have len : C.length = m := by
    unfold C
    rw [List.length_erase_of_mem (List.mem_range.mpr (by omega))]
    simp
  have H := segment i (m-i) 0 (by decide) (path (2*(m-i)) fact) 0 C hd
  have middle : ∀ j, 0 < j → j ≤ 0+i → (j ∈ C ↔ j < 0+i+0) := by
    intro j _ hj
    by_cases e : j = i
    · subst j
      simp [missing]
    exact iff_of_true (mem j (by omega) e) (by omega)
  specialize H middle
  have idx : (if 0 ∈ C then 2*i+0 else 2*i+0-1) = 2*i := by
    split
    · rfl
    next h =>
      have : i = 0 := by
        apply Classical.byContradiction
        intro hn
        exact h (mem 0 (by omega) (by omega))
      simp [this]
  rw [Nat.add_sub_of_le hi, idx, len] at H
  unfold p
  rw [perm_rook _ hd _ _ (by omega)]
  apply H
  intro D hD heq
  have miss : 0+i ∉ D := by
    simp only [Nat.zero_add] at heq ⊢
    exact mt (heq i (by omega)).mp missing
  rw [fullEnd _ _ _ hD, ite_eq_right miss]
  intro j hj hj'
  exact (heq j (by omega)).mpr (mem j (by omega) (by omega))


private def pair (a b s : Nat) := path a (path b fact) s

private theorem left_rec (a b s : Nat) :
    pair (a+2) b s = pair (a+1) b s - pair a b (s-1) := by
  unfold pair
  rw [path]

private theorem right_rec (a b s : Nat) :
    pair a (b+2) s = pair a (b+1) s - pair a b (s-1) := by
  match a with
  | 0 | 1 =>
    change path (b+2) fact s = _
    rw [path]
    rfl
  | a+2 =>
    rw [left_rec, left_rec a (b+1), left_rec a b, right_rec (a+1) b s,
        right_rec a b (s-1)]
    omega

-- Here b is the length of the longer path minus four.
private def delta (a b s : Nat) :=
  pair (a+2) (b+2) s - pair a (b+4) s

private theorem cancel (a b s : Nat) :
    delta a b s = pair (a+1) (b+2) s - pair a (b+3) s := by
  unfold delta
  rw [left_rec, right_rec a (b+2)]
  rw [show b+2+1 = b+3 by rfl]
  omega

/-- Each simultaneous one-vertex reduction consumes one column.
The sign is positive because the rook expansion is already signed. -/
private theorem slide (a b s : Nat) :
    delta (a+1) (b+1) s = delta a b (s-1) := by
  rw [cancel, cancel a b, left_rec, right_rec (a+1) (b+2)]
  rw [show b+1+2 = b+3 by rfl, show b+2+1 = b+3 by rfl]
  omega

private theorem telescope (a b s : Nat) :
    delta a (b+a) s = path (b+1) fact (s-(a+1)) := by
  induction a generalizing s with
  | zero =>
    rw [cancel, Nat.add_zero, right_rec 0 (b+1)]
    change path (b+2) fact s - (path (b+2) fact s - path (b+1) fact (s-1)) = _
    omega
  | succ a ih =>
    rw [← Nat.add_assoc, slide, ih, show s-1-(a+1) = s-(a+1+1) by omega]

/-- Consecutive deletion identity. Evenness is unnecessary here. -/
theorem difference (m i : Nat) (hi : 2*i+2 ≤ m) :
    p m (i+1) - p m i = gap (m-2*i-1) := by
  let q := m-2*i-1
  rw [p_path m (i+1) (by omega), p_path m i (by omega), gap_path _ (by omega)]
  have H := telescope (2*i) (2*q-2) m
  unfold delta pair at H
  rw [show 2*q-2+2*i+2 = 2*(m-(i+1)) by unfold q; omega,
      show 2*q-2+2*i+4 = 2*(m-i) by unfold q; omega,
      show 2*q-2+1 = 2*q-1 by unfold q; omega,
      show m-(2*i+1) = q by unfold q; omega] at H
  rw [show 2*(i+1) = 2*i+2 by omega]
  exact H

theorem increasing (h i : Nat) (hi : i < h) : p (2*h) i < p (2*h) (i+1) := by
  have H := difference (2*h) i (by omega)
  have := gap_pos (2*h-2*i-1) (by omega)
  omega

theorem final_gap (h : Nat) (hh : 0 < h) :
    p (2*h) h - p (2*h) (h-1) = 1 := by
  have H := difference (2*h) (h-1) (by omega)
  rwa [show h-1+1 = h by omega, show 2*h-2*(h-1)-1 = 1 by omega, gap_one] at H


/-- Binomial coefficients by Pascal's rule, with zero outside the triangle. -/
def choose : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n (k+1) + choose n k

private def term (a s k : Nat) : Int :=
  (-1)^k * choose (a-k) k * fact (s-k)

private theorem pascal (a s k : Nat) :
    term (a+2) s (k+1) = term (a+1) s (k+1) - term a (s-1) k := by
  unfold term
  rw [Int.pow_succ, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub,
      show s-(k+1) = s-1-k by omega]
  by_cases hk : k ≤ a
  · rw [show a+1-k = a-k+1 by omega, choose, Int.mul_add, Int.add_mul,
        Int.mul_neg, Int.mul_one]
    simp only [Int.neg_mul]
    omega
  · have z : choose 0 k = 0 := by cases k <;> first | omega | rfl
    simp [show a+1-k = 0 by omega, show a-k = 0 by omega, z, choose]

private def series (a s N : Nat) := ((List.range N).map (term a s)).sum

private theorem extend (a s N : Nat) :
    series a s (N+1) = series a s N + term a s N := by
  simp [series, List.range_succ]

private theorem series_step (a s N : Nat) :
    series (a+2) s (N+1) = series (a+1) s (N+1) - series a (s-1) N := by
  induction N with
  | zero => simp [series, term, choose]
  | succ N ih =>
    rw [extend, extend (a+1), extend a, ih, pascal]
    omega

private theorem small (a s N : Nat) (ha : a ≤ 1) :
    series a s (N+1) = fact s := by
  induction N with
  | zero => simp [series, term, choose]
  | succ N ih =>
    rw [extend, ih]
    simp [term, show a-(N+1) = 0 by omega, choose]

-- N terms suffice once all possible matching sizes are below N.
private theorem expansion (a s N : Nat) (hn : a < 2*N) :
    path a fact s = series a s N := by
  match N with
  | 0 => omega
  | N+1 =>
    match a with
    | 0 => exact (small 0 s N (by decide)).symm
    | 1 => exact (small 1 s N (by decide)).symm
    | a+2 =>
      rw [series_step, path, expansion (a+1) s (N+1) (by omega),
          expansion a (s-1) N (by omega)]
termination_by structural a

/-- The alternating sum in the path gap lemma. -/
def gapSum (q : Nat) : Int :=
  ((List.range q).map fun k =>
    (-1)^k * choose (2*q-1-k) k * fact (q-k)).sum

theorem gap_sum (q : Nat) (hq : 0 < q) : gap q = gapSum q := by
  rw [gap_path q hq, expansion _ _ q (by omega)]
  rfl

theorem gap_identity (m i : Nat) (hi : 2*i+2 ≤ m) :
    p m (i+1) - p m i = gapSum (m-2*i-1) := by
  rw [difference m i hi, gap_sum _ (by omega)]

-- The excluded order q=2 really has zero gap.
example : gap 2 = 0 := by decide

end PathGap

#print axioms PathGap.perm_nonneg
#print axioms PathGap.p_zero_pos
#print axioms PathGap.gap_pos
#print axioms PathGap.gap_one
#print axioms PathGap.gap_three
#print axioms PathGap.gap_path
#print axioms PathGap.p_path
#print axioms PathGap.difference
#print axioms PathGap.increasing
#print axioms PathGap.final_gap
#print axioms PathGap.gap_sum
#print axioms PathGap.gap_identity

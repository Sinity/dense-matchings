import PathGap

/-!
Factorial estimates for the path lemma in Sinity, *Dense bipartite graphs
with exactly 2^n perfect matchings*. AI-assisted formalization.
Three consecutive rows already admit a completion on any three columns.
-/

namespace PathGap

private theorem sum_upper (C : Cols) (f : Nat → Int) (b : Int)
    (h : ∀ c ∈ C, f c ≤ b) : (C.map f).sum ≤ (C.length : Int) * b := by
  induction C with
  | nil => simp
  | cons c C ih =>
    have := ih fun x hx => h x (by simp [hx])
    have := h c (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem perm_upper (r n : Nat) (C : Cols) : perm r n C ≤ fact C.length := by
  induction n generalizing r C with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [perm]
    cases C with
    | nil => simp [fact]
    | cons x xs =>
      rw [List.length_cons, fact]
      apply sum_upper (x :: xs)
      intro c hc
      have e : ((x :: xs).erase c).length = xs.length := by
        rw [List.length_erase_of_mem hc]; simp
      have hu := ih (r+1) ((x :: xs).erase c)
      rw [e] at hu
      have := perm_nonneg (r+1) n ((x :: xs).erase c)
      split <;> omega

theorem p_upper (m i : Nat) (hi : i ≤ m) : p m i ≤ fact m := by
  have h := perm_upper 0 m ((List.range (m+1)).erase i)
  rw [List.length_erase_of_mem (List.mem_range.mpr (by omega)), List.length_range,
    Nat.add_sub_cancel] at h
  exact h

theorem gap_upper (q : Nat) : gap q ≤ fact q := by
  simpa only [gap, List.length_range] using perm_upper 0 (q-1) (List.range q)

theorem gap_zero : gap 0 = 1 := by decide
theorem gap_two : gap 2 = 0 := by decide

private theorem sum_lower (C D : Cols) (f : Nat → Int) (b : Int)
    (hs : D.Sublist C) (hn : ∀ c, 0 ≤ f c) (hb : ∀ c ∈ D, b ≤ f c) :
    (D.length : Int) * b ≤ (C.map f).sum := by
  induction hs with
  | slnil => simp
  | cons c _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have := hn c
    have := ih hb
    omega
  | cons_cons c _ ih =>
    have := ih fun x hx => hb x (by simp [hx])
    have := hb c (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

private theorem row_lower (r n : Nat) (C D : Cols) (b : Int)
    (hs : D.Sublist C) (ha : r ∉ D) (hb : r+1 ∉ D)
    (h : ∀ c ∈ D, b ≤ perm (r+1) n (C.erase c)) :
    (D.length : Int) * b ≤ perm r (n+1) C := by
  rw [perm]
  apply sum_lower _ _ _ _ hs
  · intro c
    split
    · exact Int.le_refl _
    · apply perm_nonneg
  · intro c hc
    split
    · rename_i e
      rcases e with rfl | e
      · contradiction
      · exact absurd (e ▸ hc) hb
    · exact h c hc

private def allowed (r : Nat) (C : Cols) := (C.erase r).erase (r+1)

private theorem available (r : Nat) (C : Cols) (hd : C.Nodup) :
    (allowed r C).Sublist C ∧ r ∉ allowed r C ∧ r+1 ∉ allowed r C ∧
    C.length - 2 ≤ (allowed r C).length := by
  unfold allowed
  refine ⟨List.erase_sublist.trans List.erase_sublist, fun h =>
    hd.not_mem_erase (List.mem_of_mem_erase h), (hd.erase r).not_mem_erase, ?_⟩
  rw [List.length_erase, List.length_erase]
  split <;> split <;> omega

/-- Prefer r+2. Its removal eliminates a forbidden column in the next rows. -/
private theorem step_one (r n : Nat) (C : Cols) (hd : C.Nodup)
    (hp : 0 < (allowed r C).length)
    (h : ∀ D : Cols, D.Sublist C → D.Nodup → D.length = C.length - 1 → r+2 ∉ D →
      1 ≤ perm (r+1) n D) : 1 ≤ perm r (n+1) C := by
  obtain ⟨hs, ha, hb, _⟩ := available r C hd
  have pick : ∃ c ∈ allowed r C, r+2 ∉ C.erase c := by
    by_cases he : r+2 ∈ C
    · exact ⟨r+2, (List.mem_erase_of_ne (by omega)).mpr
        ((List.mem_erase_of_ne (by omega)).mpr he), hd.not_mem_erase⟩
    obtain ⟨c,hc⟩ := List.exists_mem_of_length_pos hp
    exact ⟨c,hc,fun e => he (List.mem_of_mem_erase e)⟩
  obtain ⟨c,hc,he⟩ := pick
  have hm := hs.subset hc
  have a : r ≠ c := by intro e; exact ha (e.symm ▸ hc)
  have b : r+1 ≠ c := by intro e; exact hb (e.symm ▸ hc)
  apply row_lower r n C [c] 1 (List.singleton_sublist.mpr hm) (by simp [a]) (by simp [b])
  simp only [List.mem_singleton, forall_eq]
  exact h _ List.erase_sublist (hd.erase c) (List.length_erase_of_mem hm) he

private theorem three (r n : Nat) (C : Cols) (hd : C.Nodup)
    (hl : C.length = 3) (hn : n ≤ 3) : 1 ≤ perm r n C := by
  cases n with
  | zero => rw [perm, hl]; decide
  | succ n =>
    apply step_one r n C hd (by have := (available r C hd).2.2.2; omega)
    intro D _ dd dl de
    rw [hl] at dl
    cases n with
    | zero => rw [perm, dl]; decide
    | succ n =>
      apply step_one (r+1) n D dd
      · unfold allowed
        rw [List.erase_of_not_mem (show r+1+1 ∉ D.erase (r+1) from
          fun h => de (List.mem_of_mem_erase h)), List.length_erase]
        split <;> omega
      intro E es ed el ee
      have e1 : E.length = 1 := by omega
      cases n with
      | zero => rw [perm, e1]; decide
      | succ n =>
        have nz : n = 0 := by omega
        subst n
        apply step_one (r+2) 0 E ed
        · unfold allowed
          rw [List.erase_of_not_mem (show r+2 ∉ E from fun h => de (es.subset h)),
              List.erase_of_not_mem ee, e1]
          decide
        intro F _ _ fl _
        rw [perm, fl, e1]
        decide

/-- Arbitrary residual columns, with any number of trailing free rows. -/
theorem perm_lower (r n : Nat) (C : Cols) (hd : C.Nodup)
    (hl : 3 ≤ C.length) (hn : n ≤ C.length) :
    fact (C.length - 2) ≤ perm r n C := by
  induction n generalizing r C with
  | zero =>
    rw [perm]
    generalize C.length = k at *
    have mono (j : Nat) : fact j ≤ fact (j+1) := by
      have h : 0 ≤ fact j := by
        simpa [perm] using perm_nonneg 0 0 (List.range j)
      rw [fact]
      simpa using Int.mul_le_mul_of_nonneg_right
        (show (1 : Int) ≤ ↑(j+1 : Nat) by omega) h
    exact Int.le_trans (mono (k-2)) (by
      have := mono (k-2+1)
      rwa [show k-2+1+1 = k by omega] at this)
  | succ n ih =>
    by_cases he : C.length = 3
    · rw [he]
      exact three r _ C hd he (by omega)
    obtain ⟨hs, ha, hb, hc⟩ := available r C hd
    have h : 0 ≤ fact (C.length-3) := by
      simpa [perm] using perm_nonneg 0 0 (List.range (C.length-3))
    rw [show C.length-2 = C.length-3+1 by omega, fact]
    refine Int.le_trans (Int.mul_le_mul_of_nonneg_right
      (show (↑(C.length-3+1) : Int) ≤ ↑(allowed r C).length by omega) h)
      (row_lower _ _ _ _ _ hs ha hb ?_)
    intro c hm
    have e := List.length_erase_of_mem (hs.subset hm)
    have := ih (r+1) (C.erase c) (hd.erase c) (by omega) (by omega)
    rw [e] at this
    exact this

theorem fact_le_p (m i : Nat) (hm : 3 ≤ m) (hi : i ≤ m) :
    fact (m-2) ≤ p m i := by
  have e : ((List.range (m+1)).erase i).length = m := by
    rw [List.length_erase_of_mem (List.mem_range.mpr (by omega)), List.length_range,
      Nat.add_sub_cancel]
  have h := perm_lower 0 m _ (List.nodup_range.erase i) (by rw [e]; omega) (by rw [e]; omega)
  rw [e] at h
  exact h

theorem fact_le_gap (q : Nat) (hq : 3 ≤ q) : fact (q-2) ≤ gap q := by
  simpa only [gap, List.length_range] using perm_lower 0 (q-1) (List.range q)
    List.nodup_range (by simpa using hq) (by rw [List.length_range]; omega)

theorem p_lower (m i : Nat) (hm : 4 ≤ m) (hi : i ≤ m) :
    2 * p m i ≥ fact (m-2) := by
  have := fact_le_p m i (by omega) hi
  have hn : 0 ≤ p m i := perm_nonneg _ _ _
  omega

theorem gap_lower (q : Nat) (hq : 3 ≤ q) : 2 * gap q ≥ fact (q-2) := by
  have := fact_le_gap q hq
  have hn := gap_pos q (.inr hq)
  omega

end PathGap

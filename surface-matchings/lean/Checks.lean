import Prescribed

/-! Boundary and statement checks for the finite dense realization. -/

open Dense Powers GraphRecord BlockJoin Weights

-- Check minimality by kernel reduction on the strictly smaller indices.
private theorem threshold {N s : Nat} (hs : 0 < s) (h : N ≤ (PathGap.fact s).toNat)
    (lt : ∀ i : Fin s, 0 < i.val → (PathGap.fact i.val).toNat < N) : Threshold N s := by
  refine ⟨hs,h,fun k hk he => Nat.le_of_not_gt fun hks => ?_⟩
  exact Nat.not_lt_of_ge he (lt ⟨k,hks⟩ hk)

example : Threshold 1 1 := threshold (by decide) (by decide) (by decide)
example : Threshold 2 2 := threshold (by decide) (by decide) (by decide)
example : bits 0 = 0 ∧ bits 1 = 1 ∧ bits 2 = 2 := by decide
example : Count (fun e : Fin 0 × Fin 1 => graph 0 2 allowed [2] (.inl e.1) (.inl e.2)) 0 :=
  rectangle 0 2 [2]
example : HasPermanent (graph 0 2 allowed [2]) 2 := one_weight 2 2 allowed
example : Count (fun e : Fin 4 × Fin 5 => graph 4 0 allowed [] (.inl e.1) (.inl e.2)) 12 :=
  rectangle 4 0 []

-- At 9! the empty rectangle suffices. The next two windows use m=4,
-- first with m+6=s and then m+7=s. The next even size is 6.
example : Threshold 362880 9 := threshold (by decide) (by decide) (by decide)
example : HasPermanent (graph 0 (bits 362880) allowed [362880]) 362880 := by
  simpa only [Nat.mod_eq_of_lt (fits_bits 362880)] using
    one_weight (bits 362880) 362880 allowed
example : ∃ h, h = 2 ∧ cost (p h) (p h) (ds h) < 362881 ∧ 362881 / p h ≤ 10^9 := by
  have hs : Threshold 362881 10 := threshold (by decide) (by decide) (by decide)
  obtain ⟨h,_,_,_,hc,hq⟩ := affordable hs (by decide)
  exact ⟨h,by omega,hc,hq⟩
example : ∃ h, h = 2 ∧ cost (p h) (p h) (ds h) < 3628801 ∧ 3628801 / p h ≤ 11^9 := by
  have hs : Threshold 3628801 11 := threshold (by decide) (by decide) (by decide)
  obtain ⟨h,_,_,_,hc,hq⟩ := affordable hs (by decide)
  exact ⟨h,by omega,hc,hq⟩

example : ∃ h, h = 3 ∧ cost (p h) (p h) (ds h) < 39916801 ∧ 39916801 / p h ≤ 12^9 := by
  have hs : Threshold 39916801 12 := threshold (by decide) (by decide) (by decide)
  obtain ⟨h,_,_,_,hc,hq⟩ := affordable hs (by decide)
  exact ⟨h,by omega,hc,hq⟩

-- A loose factorial bound is allowed.
example : ∃ (t E : Nat) (R C : Type) (G : Graph R C), Realizes G 2 t E ∧
    0 < t ∧ t ≤ 11 + 1 + 9*bits 11 ∧ t*t-E ≤ (18*bits 11+3)*t :=
  prescribed (by decide) (by decide) (by decide)

-- Expose the graph interpretation and the printed constants. Even the
-- floor of the binary logarithm works. No externally supplied threshold.
example (N : Nat) (hn : 0 < N) :
    ∃ (s t E : Nat) (R C : Type) (G : Graph R C),
      0 < s ∧ N ≤ (PathGap.fact s).toNat ∧
      (∀ k, 0 < k → N ≤ (PathGap.fact k).toNat → s ≤ k) ∧
      Count (fun _ : R => True) t ∧ Count (fun _ : C => True) t ∧
      HasPermanent G N ∧ Count (fun e : R × C => G e.1 e.2) E ∧
      Count (fun e : R × C => ¬ G e.1 e.2) (t*t-E) ∧ E ≤ t*t ∧
      s ≤ t ∧ t ≤ s + 22*s.log2 ∧ t*t-E ≤ (41*s.log2)*t := by
  obtain ⟨s,t,E,R,C,G,hs,hg,lo,hi,miss⟩ := dense_realization N hn
  exact ⟨s,t,E,R,C,G,hs.pos,hs.covers,hs.least,hg.rows,hg.cols,hg.permanent,
    hg.edges,hg.missing,hg.capacity,lo,by omega,
    Nat.le_trans miss (Nat.mul_le_mul_right _ (by omega))⟩

#print Dense.Threshold
#print Dense.Realizes
#check Dense.prescribed
#check Dense.dense_realization

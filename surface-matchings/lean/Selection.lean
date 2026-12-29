import GraphRecord
import Reserve

/-!
# Choosing a block for every positive permanent

AI-assisted proof for Section 4 of Sinity, *Prescribed permanents and
perfect matchings on surfaces*. A fixed window below the least factorial
index suffices. We need no maximality or monotonicity of the reserve.
-/

namespace Dense

open Powers GraphRecord BlockJoin Weights

/-- Least *positive* index with factorial at least N. -/
structure Threshold (N s : Nat) : Prop where
  pos : 0 < s
  covers : N ≤ (PathGap.fact s).toNat
  least : ∀ k, 0 < k → N ≤ (PathGap.fact k).toNat → s ≤ k

theorem threshold_of_bound {N b : Nat} (hb : 0 < b) (h : N ≤ (PathGap.fact b).toNat) :
    ∃ s, Threshold N s ∧ s ≤ b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases smaller : ∃ k, 0 < k ∧ N ≤ (PathGap.fact k).toNat ∧ k < b
    · obtain ⟨k,hk,hN,lt⟩ := smaller
      obtain ⟨s,hs,le⟩ := ih k lt hk hN
      exact ⟨s,hs,by omega⟩
    · refine ⟨b,⟨hb,h,?_⟩,Nat.le_refl _⟩
      exact fun k hk hN => Nat.le_of_not_gt fun lt => smaller ⟨k,hk,hN,lt⟩

theorem threshold_exists {N : Nat} (hn : 0 < N) : ∃ s, Threshold N s := by
  have fac : ∀ n : Nat, (n : Int) ≤ PathGap.fact n ∧ 0 < PathGap.fact n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [PathGap.fact]
      have ht := Int.mul_le_mul_of_nonneg_left (show 1 ≤ PathGap.fact n by omega)
        (show 0 ≤ ((n+1 : Nat) : Int) by omega)
      rw [Int.mul_one] at ht
      omega
  obtain ⟨s,hs,_⟩ := threshold_of_bound hn (show N ≤ (PathGap.fact N).toNat by
    have := fac N
    omega)
  exact ⟨s,hs⟩

theorem bits_mono {a b : Nat} (le : a ≤ b) : bits a ≤ bits b := by
  by_cases z : a = 0
  · simp [bits,z]
  have lt := (Nat.log2_lt z).mpr (Nat.lt_of_le_of_lt le (fits_bits b))
  simpa [bits,z] using Nat.succ_le_of_lt lt

theorem bits_le_nine {M s : Nat} (bound : M ≤ s^9) : bits M ≤ 9 * bits s := by
  by_cases z : M = 0
  · simp [bits,z]
  have lt := Nat.lt_of_le_of_lt bound (Nat.pow_lt_pow_left (fits_bits s) (by decide : 9 ≠ 0))
  rw [← Nat.pow_mul, Nat.mul_comm (bits s)] at lt
  have := (Nat.log2_lt z).mpr lt
  simpa [bits,z] using Nat.succ_le_of_lt this

/-- Rounding (s−6)/2 down gives an even size m with m+5 strictly
below the threshold, and the denominator estimate still applies. -/
theorem affordable {N s : Nat} (hs : Threshold N s) (large : 10 ≤ s) :
    ∃ h, 2 ≤ h ∧ 2*h+6 ≤ s ∧ s ≤ 2*h+7 ∧
      cost (p h) (p h) (ds h) < N ∧ N / p h ≤ s^9 := by
  let h := (s-6)/2
  have hh : 2 ≤ h := by omega
  have strict : (PathGap.fact (2*h+5)).toNat < N := by
    apply Nat.lt_of_not_ge
    intro he
    have := hs.least (2*h+5) (by omega) he
    omega
  exact ⟨h,hh,by omega,by omega,
    Nat.lt_of_le_of_lt (Reserve.cost_le_fact h hh) strict,
    Reserve.weight_le h s N hh (by omega) (by omega) hs.covers⟩

/-- The selected graph, with the actual bit width and the empty rectangle
available at small thresholds. All matching relations are counted. -/
theorem selectGraph {N s : Nat} (hs : Threshold N s) :
    ∃ (m M : Nat) (ws : List Nat), m < s ∧ M ≤ s^9 ∧ bits M ≤ 9*bits s ∧
      ws.max? = some M ∧ HasPermanent (graph m (bits M) allowed ws) N := by
  by_cases large : 10 ≤ s
  · obtain ⟨h,hh,lo,_,hc,hq⟩ := affordable hs large
    obtain ⟨ws,M,_,hm,hb,_,nd,len,mem⟩ := BlockJoin.realize h N hh (by omega)
    rw [Int.toNat_natCast] at hb
    have le := Nat.le_trans hb hq
    exact ⟨2*h,M,ws,by omega,le,bits_le_nine le,hm,
      GraphRecord.hasPermanent nd (by omega) mem⟩
  · have small : ∀ i : Fin 10, 0 < i.val → (PathGap.fact i.val).toNat ≤ i.val^9 := by
      decide
    have le := Nat.le_trans hs.covers (small ⟨s,by omega⟩ hs.pos)
    have perm := one_weight (bits N) N allowed
    rw [Nat.mod_eq_of_lt (fits_bits N)] at perm
    exact ⟨0,N,[N],hs.pos,le,bits_le_nine le,rfl,perm⟩

#print axioms threshold_of_bound
#print axioms threshold_exists
#print axioms bits_mono
#print axioms bits_le_nine
#print axioms affordable
#print axioms selectGraph

end Dense

import Std

namespace Weights

/-- Spare row, then rows assigned to columns L, ..., 1 in that order. -/
abbrev State := Nat × List Nat

def fits : Nat → List Nat → Prop
  | 0, [] => True
  | n+1, b :: bs => b ≤ n+1 ∧ fits n bs
  | _, _ => False

def valid (n : Nat) (s : State) :=
  (s.1 :: s.2).Perm (List.range (n+1)) ∧ fits n s.2

def keep (k : Nat) (s : State) : State := (s.1, k :: s.2)
def replace (k : Nat) (s : State) : State := (k, s.1 :: s.2)

def states : Nat → List State
  | 0 => [(0, [])]
  | n+1 => (states n).map (keep (n+1)) ++ (states n).map (replace (n+1))

theorem fits_lt {n : Nat} {bs : List Nat} (h : fits n bs) :
    ∀ x ∈ bs, x < n+1 := by
  induction n generalizing bs with
  | zero => cases bs <;> simp_all [fits]
  | succ n ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      rw [fits] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.lt_succ_of_le h.1
      · exact Nat.lt_succ_of_lt (ih h.2 x hx)

theorem spare_lt {n : Nat} {s : State} (h : valid n s) : s.1 < n+1 :=
  List.mem_range.mp (h.1.subset (by simp))

theorem mem_states (n : Nat) (s : State) : s ∈ states n ↔ valid n s := by
  induction n generalizing s with
  | zero =>
    rcases s with ⟨a,bs⟩
    simp [states, valid, List.range_succ, List.perm_singleton]
    rintro rfl rfl
    trivial
  | succ n ih =>
    have step : (List.range (n+2)).Perm ((n+1) :: List.range (n+1)) := by
      rw [List.range_succ]
      exact List.perm_append_comm
    rw [states, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨⟨a,bs⟩, hm, rfl⟩ | ⟨⟨a,bs⟩, hm, rfl⟩)
      · obtain ⟨hp,hf⟩ := (ih _).mp hm
        exact ⟨(List.Perm.swap _ _ _).trans ((hp.cons _).trans step.symm),
          by simp [keep, fits, show fits n bs from hf]⟩
      · have hv := (ih _).mp hm
        exact ⟨(hv.1.cons _).trans step.symm, by
          change fits (n+1) (a :: bs)
          rw [fits]
          exact ⟨Nat.le_of_lt (spare_lt hv), hv.2⟩⟩
    · rcases s with ⟨a, _ | ⟨b,bs⟩⟩
      · simp [valid, fits]
      rintro ⟨hp,hf⟩
      change fits (n+1) (b :: bs) at hf
      rw [fits] at hf
      have ht : (a :: b :: bs).Perm ((n+1) :: List.range (n+1)) := hp.trans step
      have hm := ht.symm.subset (List.mem_cons_self (a := n+1))
      rcases List.mem_cons.mp hm with ha | hm
      · subst a
        exact Or.inr ⟨(b,bs), (ih _).mpr ⟨ht.cons_inv,hf.2⟩, rfl⟩
      rcases List.mem_cons.mp hm with hb | hm
      · subst b
        exact Or.inl ⟨(a,bs), (ih _).mpr
          ⟨((List.Perm.swap _ _ _).trans ht).cons_inv,hf.2⟩, rfl⟩
      · exact False.elim (Nat.lt_irrefl _ (fits_lt hf.2 _ hm))

theorem unique_states (n : Nat) : (states n).Nodup := by
  induction n with
  | zero => simp [states]
  | succ n ih =>
    rw [states, List.nodup_append]
    refine ⟨List.Pairwise.map _ ?_ ih, List.Pairwise.map _ ?_ ih, ?_⟩
    · rintro ⟨a,x⟩ ⟨b,y⟩ h e
      exact h (by simpa [keep] using e)
    · rintro ⟨a,x⟩ ⟨b,y⟩ h e
      exact h (by simpa [replace] using e)
    · intro x hx y hy
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
      exact fun he => Nat.ne_of_lt (spare_lt ((mem_states _ _).mp hs)) (congrArg Prod.fst he)

def edge (w : Nat) : State → Bool
  | (0, _) => false
  | (a+1, _) => w.testBit a

def extensions (L w : Nat) := (states L).filter (edge w)

theorem size_states (n : Nat) : (states n).length = 2^n := by
  induction n <;> simp_all [states, Nat.pow_succ, Nat.mul_two]

theorem size_extensions (L w : Nat) : (extensions L w).length = w % 2^L := by
  unfold extensions
  rw [← List.countP_eq_length_filter]
  induction L with
  | zero => simp [states, edge, Nat.mod_one]
  | succ n ih =>
    rw [states, List.countP_append, List.countP_map, List.countP_map]
    have hk : edge w ∘ keep (n+1) = edge w := by
      funext s
      rcases s with ⟨_ | a,bs⟩ <;> rfl
    rw [hk, ih, Nat.pow_succ, Nat.mod_mul]
    by_cases h : w / 2^n % 2 = 1
    · rw [List.countP_eq_length.mpr (by
        intro s _
        simp [Function.comp, replace, edge, Nat.testBit_eq_decide_div_mod_eq, h])]
      simp [size_states, h]
    · rw [List.countP_eq_zero.mpr (by
        intro s _
        simp [Function.comp, replace, edge, Nat.testBit_eq_decide_div_mod_eq, h])]
      simp [show w / 2^n % 2 = 0 by omega]

#print axioms mem_states
#print axioms unique_states
#print axioms size_extensions
end Weights

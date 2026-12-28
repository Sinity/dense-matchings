import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Aharoni et al., Conjecture 1.10. The main result is Rainbow.rainbow.
The proof uses finite support reduction in place of the optimization in
the paper. First resolve the residual square, whose four functions give
the weights by colour. The blocking condition is local to the two diagonals. -/
namespace Rainbow
open Finset
variable {ι : Type*} [Fintype ι]

def Blocked (x y : ι → ℝ) : Prop :=
  ∀ i j, 0 < x i → 0 < y j → i = j

theorem pair (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (cap : ∀ i, x i + y i ≤ 1) (block : Blocked x y)
    (lo : (∑ i, x i) - (∑ i, y i) ≤ 1)
    (hi : (∑ i, y i) - (∑ i, x i) ≤ 1) :
    (∑ i, x i) + (∑ i, y i) ≤ 1 := by
  classical
  by_cases X : ∃ i, 0 < x i
  · obtain ⟨i, xi⟩ := X
    by_cases Y : ∃ j, 0 < y j
    · obtain ⟨j, yj⟩ := Y
      have e := block i j xi yj
      subst j
      have sx : (∑ k, x k) = x i := by
        apply sum_eq_single_of_mem i (mem_univ i)
        intro k _ h
        exact le_antisymm (le_of_not_gt fun p => h (block k i p yj)) (hx k)
      have sy : (∑ k, y k) = y i := by
        apply sum_eq_single_of_mem i (mem_univ i)
        intro k _ h
        exact le_antisymm (le_of_not_gt fun p => h (block i k xi p).symm) (hy k)
      rw [sx, sy]
      exact cap i
    · have h : (∑ i, y i) = 0 := sum_eq_zero fun i _ =>
        le_antisymm (le_of_not_gt fun p => Y ⟨i, p⟩) (hy i)
      linarith
  · have h : (∑ i, x i) = 0 := sum_eq_zero fun i _ =>
      le_antisymm (le_of_not_gt fun p => X ⟨i, p⟩) (hx i)
    linarith

theorem square (x y z w : ι → ℝ) (a m : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i)
    (cap : ∀ i, x i + y i + z i + w i ≤ 1)
    (slack : m - 2*a ≤ 1) (large : 4*a - m > 2)
    (mass : 4*a - m ≤ (∑ i, x i) + (∑ i, y i) + (∑ i, z i) + (∑ i, w i))
    (top : 3*a - m ≤ (∑ i, x i) + (∑ i, y i) ∧ (∑ i, x i) + (∑ i, y i) ≤ a)
    (left : 3*a - m ≤ (∑ i, x i) + (∑ i, z i) ∧ (∑ i, x i) + (∑ i, z i) ≤ a)
    (right : 3*a - m ≤ (∑ i, y i) + (∑ i, w i) ∧ (∑ i, y i) + (∑ i, w i) ≤ a) :
    ¬ (Blocked x w ∧ Blocked y z) := by
  rintro ⟨b, c⟩
  have p := pair x w hx hw (fun i => by linarith [cap i, hy i, hz i]) b
    (by linarith [top.2, right.1]) (by linarith [top.1, right.2])
  have q := pair y z hy hz (fun i => by linarith [cap i, hx i, hw i]) c
    (by linarith [top.2, left.1]) (by linarith [top.1, left.2])
  linarith
end Rainbow

namespace Rainbow

/-- After normalization, an integral third side above the binomial threshold
gives both strict margins, including the exceptional four-row case. -/
theorem margins (n k : ℕ) (hn : 4 ≤ n) (hk : n * (n - 1) / 2 < k)
    (a : ℝ) (total : (k : ℝ) ≤ n * a) :
    (n : ℝ) - 1 < 2*a ∧ (n : ℝ) + 1 < 3*a := by
  have step : n * (n-1) + 2 ≤ 2*k := by
    have even : 2 ∣ n * (n-1) := by
      rcases Nat.even_or_odd n with h|h
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
      · obtain ⟨j,hj⟩ := h
        exact dvd_mul_of_dvd_right (show 2 ∣ n-1 from ⟨j, by omega⟩) _
    omega
  have h : (n : ℝ) * ((n : ℝ)-1) + 2 ≤ 2*(k : ℝ) := by
    have e : (n : ℝ) * ((n-1 : ℕ) : ℝ) + 2 ≤ 2*(k : ℝ) := by exact_mod_cast step
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at e
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have first : (n : ℝ)-1 < 2*a := by
    by_contra! hbad
    nlinarith [mul_le_mul_of_nonneg_left hbad (show (0:ℝ) ≤ n by linarith)]
  refine ⟨first, ?_⟩
  rcases eq_or_lt_of_le hn with e|e
  · subst n
    norm_num at *
    linarith
  · have h5 : (5 : ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
    linarith

/-- Support rank, the active-colour capacity and the mass on uncovered
rows imply the two-cell regime. No claim here about obtaining the LP vertex. -/
theorem terminal (n s m : ℕ) (a : ℝ) (hn : 4 ≤ n)
    (first : (n : ℝ)-1 < 2*a) (second : (n : ℝ)+1 < 3*a)
    (rank : s+m ≤ 2*n-2) (active : 2*a ≤ m)
    (uncovered : ((n : ℝ)-s)*a ≤ m) :
    s+2=n ∧ m=n ∧ (m : ℝ)-2*a < 1 ∧ 4*a-(m : ℝ)>2 ∧ 3*a > m := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hm : n ≤ m := by
    by_contra! h
    have le : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
    linarith
  have eq : s+2=n := by
    by_contra ne
    have h3 : (s:ℝ)+3 ≤ n := by exact_mod_cast (show s+3 ≤ n by omega)
    have r : (s:ℝ)+m+2 ≤ 2*n := by exact_mod_cast (show s+m+2 ≤ 2*n by omega)
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (n:ℝ)-s-3 by linarith)
      (show 0 ≤ a-1 by linarith)]
  have me : m=n := by omega
  subst m
  exact ⟨eq,rfl,by linarith,by linarith,by linarith⟩
end Rainbow

namespace Rainbow
open Finset
variable {E J : Type} [Fintype E] [Fintype J]

/-- Minimize the number of positive entries, subject to keeping a fixed
measurement vector and at least the original total. A nonnegative null
direction is excluded. No optimization theorem is required. -/
theorem thin (v : E → J → ℝ) (x : E → ℝ) (pos : ∀ i, 0 < x i)
    (bounded : ∀ d : E → ℝ, (∀ i, 0 ≤ d i) → (∑ i, d i • v i) = 0 → ∀ i, d i = 0)
    (many : Fintype.card J < Fintype.card E) :
    ∃ y : E → ℝ, (∀ i, 0 ≤ y i) ∧ (∃ i, y i = 0) ∧
      (∑ i, y i • v i) = (∑ i, x i • v i) ∧ (∑ i, x i) ≤ ∑ i, y i := by
  classical
  have dep : ¬ LinearIndependent ℝ v := by
    intro h
    have le := h.fintype_card_le_finrank
    rw [Module.finrank_pi] at le
    exact many.not_ge le
  obtain ⟨d,hd,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  have direction : ∃ g : E → ℝ, (∑ j, g j • v j) = 0 ∧ g i ≠ 0 ∧ (∑ j, g j) ≤ 0 := by
    rcases le_total (∑ j, d j) 0 with h|h
    · exact ⟨d,hd,hi,h⟩
    · exact ⟨fun j => -d j, by simp [neg_smul,sum_neg_distrib,hd],
        neg_ne_zero.mpr hi, by simpa [sum_neg_distrib] using h⟩
  obtain ⟨g,hg,hgi,gs⟩ := direction
  have hp : ∃ j, 0 < g j := by
    by_contra! h
    have z := bounded (fun j => -g j) (fun j => neg_nonneg.mpr (h j))
      (by simp [neg_smul,sum_neg_distrib,hg]) i
    exact hgi (neg_eq_zero.mp z)
  obtain ⟨j,hj⟩ := hp
  obtain ⟨k,_,hk⟩ := univ.exists_max_image (fun l => g l / x l) ⟨j,mem_univ j⟩
  let r := g k / x k
  have hr : 0 < r := lt_of_lt_of_le (div_pos hj (pos j)) (hk j (mem_univ j))
  refine ⟨fun l => x l - r⁻¹ * g l, ?_, ⟨k,?_⟩, ?_, ?_⟩
  · intro l
    apply sub_nonneg.mpr
    rw [inv_mul_le_iff₀ hr]
    exact (div_le_iff₀ (pos l)).mp (hk l (mem_univ l))
  · have eq : r * x k = g k := div_mul_cancel₀ _ (pos k).ne'
    change x k - r⁻¹ * g k = 0
    rw [← eq, inv_mul_cancel_left₀ hr.ne', sub_self]
  · simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hg, smul_zero, sub_zero]
  · rw [sum_sub_distrib, ← mul_sum]
    linarith [mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hr).le gs]
end Rainbow

namespace Rainbow
open Finset Matrix
variable {I C : Type} [Fintype I] [DecidableEq I]

/-- A lower bound on every assignment is also a lower bound on fractional
assignments. A prohibitive cost can be used outside the support. -/
theorem assignment (M : Matrix I I ℝ) (a : ℝ) (ha : 0 ≤ a)
    (pos : ∀ i j, 0 ≤ M i j) (row : ∀ i, ∑ j, M i j = a)
    (col : ∀ j, ∑ i, M i j = a) (cost : I → I → ℝ)
    (bound : ∀ σ : Equiv.Perm I, 2 ≤ ∑ i, cost i (σ i)) :
    2*a ≤ ∑ i, ∑ j, M i j * cost i j := by
  obtain ⟨P,hP,e⟩ := (exists_mem_doublyStochastic_eq_smul_iff ha).mpr ⟨pos,row,col⟩
  obtain ⟨w,hw,one,repr⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP
  have cell (i j : I) : M i j = ∑ σ : Equiv.Perm I, a * w σ * σ.permMatrix ℝ i j := by
    rw [e, ← repr]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_sum, mul_assoc]
  calc
    2*a = ∑ σ : Equiv.Perm I, (a*w σ)*2 := by rw [← sum_mul, ← mul_sum,one]; ring
    _ ≤ ∑ σ : Equiv.Perm I, (a*w σ)*(∑ i, cost i (σ i)) :=
      sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (bound σ) (mul_nonneg ha (hw σ))
    _ = ∑ i, ∑ j, M i j * cost i j := by
      simp only [cell, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm (s := (univ : Finset I))]
      refine sum_congr rfl fun σ _ => ?_
      simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, mul_ite, ite_mul]

/-- In a failed assignment, either a cell is absent (cost two), or two
different rows use the same colour, so each uses a nonprivate colour. -/
theorem blockedCost (allowed : I → I → C → Prop) (cost : I → I → ℝ)
    (nonneg : ∀ i j, 0 ≤ cost i j)
    (missing : ∀ i j, (¬ ∃ c, allowed i j c) → 2 ≤ cost i j)
    (shared : ∀ i j i' j' c, i ≠ i' → allowed i j c → allowed i' j' c → 1 ≤ cost i j)
    (bad : ¬ ∃ (σ : Equiv.Perm I) (f : I → C), Function.Injective f ∧
      ∀ i, allowed i (σ i) (f i)) (σ : Equiv.Perm I) :
    2 ≤ ∑ i, cost i (σ i) := by
  classical
  by_cases h : ∀ i, ∃ c, allowed i (σ i) c
  · choose f hf using h
    have hn : ¬ Function.Injective f := fun hi => bad ⟨σ,f,hi,hf⟩
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,e,ne⟩ := hn
    have hj : allowed j (σ j) (f i) := e.symm ▸ hf j
    have b := shared i (σ i) j (σ j) (f i) ne (hf i) hj
    have c := shared j (σ j) i (σ i) (f i) ne.symm hj (hf i)
    calc
      (2:ℝ) ≤ ∑ k ∈ ({i,j} : Finset I), cost k (σ k) := by
        rw [sum_pair ne]; linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => nonneg _ _
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact (missing i (σ i) (not_exists.mpr hi)).trans
      (single_le_sum (f := fun k => cost k (σ k)) (fun k _ => nonneg _ _) (mem_univ i))
end Rainbow

namespace Rainbow
open Finset
variable {n k : ℕ}
abbrev Array3 (n k : ℕ) := Fin n → Fin n → Fin k → ℝ

def HasMatching (H : Fin n → Fin n → Fin k → Prop) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin k),
    Function.Injective f ∧ ∀ i, H i (σ i) (f i)

def PositivePart (x : Array3 n k) (i j : Fin n) (c : Fin k) := 0 < x i j c

/-- All three weighted degrees are allowed to differ. The condition on
the total rules out the empty hypergraph. -/
structure Balanced (H : Fin n → Fin n → Fin k → Prop)
    (x : Array3 n k) (r s t : ℝ) : Prop where
  nonneg : ∀ i j c, 0 ≤ x i j c
  support : ∀ i j c, 0 < x i j c → H i j c
  total : 0 < ∑ i, ∑ j, ∑ c, x i j c
  row : ∀ i, ∑ j, ∑ c, x i j c = r
  col : ∀ j, ∑ i, ∑ c, x i j c = s
  colour : ∀ c, ∑ i, ∑ j, x i j c = t

theorem normalize {H : Fin n → Fin n → Fin k → Prop} {x : Array3 n k} {r s t : ℝ}
    (b : Balanced H x r s t) :
    ∃ (a : ℝ) (y : Array3 n k), 0 < a ∧ (n : ℝ)*a = k ∧
      Balanced H y a a 1 ∧ ∀ i j c, PositivePart y i j c ↔ PositivePart x i j c := by
  let T := ∑ i, ∑ j, ∑ c, x i j c
  have tr : T = n*r := by simp [T,b.row]
  have ts : T = n*s := by unfold T; rw [sum_comm]; simp [b.col]
  have tt : T = k*t := by
    unfold T
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    simp [b.colour]
  have hp : 0 < T := b.total
  have ht : 0 < t := by
    by_contra! h
    exact hp.not_ge (tt.trans_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) h))
  have hr : 0 < r := by
    by_contra! h
    exact hp.not_ge (tr.trans_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h))
  have hn : (n : ℝ) ≠ 0 := by intro e; rw [tr,e,zero_mul] at hp; exact lt_irrefl _ hp
  have rs : r = s := mul_left_cancel₀ hn (tr.symm.trans ts)
  refine ⟨r/t, fun i j c => x i j c / t, div_pos hr ht, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, ← tr, tt, mul_div_cancel_right₀ _ ht.ne']
  · constructor
    · exact fun i j c => div_nonneg (b.nonneg i j c) ht.le
    · intro i j c h
      exact b.support i j c ((div_pos_iff_of_pos_right ht).mp h)
    · simp only [← sum_div]; exact div_pos hp ht
    · intro i; simp only [← sum_div, b.row]
    · intro j; simp only [← sum_div, b.col, rs]
    · intro c; simp only [← sum_div, b.colour, div_self ht.ne']
  · intro i j c
    exact div_pos_iff_of_pos_right ht

theorem liftMatching {H : Fin n → Fin n → Fin k → Prop} {x : Array3 n k} {r s t : ℝ}
    (b : Balanced H x r s t) (h : HasMatching (PositivePart x)) : HasMatching H := by
  obtain ⟨σ,f,hf,hs⟩ := h
  exact ⟨σ,f,hf,fun i => b.support _ _ _ (hs i)⟩
end Rainbow

namespace Rainbow
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

lemma two_le (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) {i j : I} (ne : i ≠ j) :
    f i + f j ≤ ∑ t, f t := by
  rw [← sum_pair (f := f) ne]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => hf t

/-- Inclusion-exclusion inside the unreserved array. Only the two uncovered
rows and the two uncovered columns need the full margin. -/
theorem corner (u : I → I → ℝ) (a m : ℝ) (pos : ∀ i j, 0 ≤ u i j)
    (budget : ∑ i, ∑ j, u i j ≤ m) {i j k l : I} (ij : i ≠ j) (kl : k ≠ l)
    (rowi : ∑ t, u i t = a) (rowj : ∑ t, u j t = a)
    (colk : ∑ t, u t k = a) (coll : ∑ t, u t l = a) :
    4*a-m ≤ u i k + u i l + u j k + u j l ∧
    (3*a-m ≤ u i k + u i l ∧ u i k + u i l ≤ a) ∧
    (3*a-m ≤ u i k + u j k ∧ u i k + u j k ≤ a) ∧
    (3*a-m ≤ u i l + u j l ∧ u i l + u j l ≤ a) := by
  have loss (r : I) := two_le (u r) (pos r) kl
  have top := loss i
  have bot := loss j
  have left := two_le (fun t => u t k) (fun t => pos t k) ij
  have right := two_le (fun t => u t l) (fun t => pos t l) ij
  have h := two_le (fun r => (∑ t, u r t) - (u r k + u r l))
    (fun r => sub_nonneg.mpr (loss r)) ij
  rw [sum_sub_distrib, sum_add_distrib, colk, coll, rowi, rowj] at h
  refine ⟨by linarith, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
end Rainbow
namespace Rainbow
open Finset
variable {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

noncomputable def load (p : E → I) (x : E → ℝ) (i : I) := ∑ e, if p e = i then x e else 0

lemma load_total (p : E → I) (x : E → ℝ) : ∑ i, load p x i = ∑ e, x e := by
  unfold load
  rw [sum_comm]
  simp

omit [Fintype I] in
lemma le_load (p : E → I) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (e : E) :
    x e ≤ load p x (p e) := by
  unfold load
  simpa using single_le_sum (f := fun u => if p u = p e then x u else 0)
    (fun u _ => by split <;> simp [hx]) (mem_univ e)

def repeated (p : E → C) : Finset C :=
  univ.filter fun c => 2 ≤ (univ.filter fun e => p e = c).card

lemma singleton_colour (p : E → C) {e f : E} (h : p e ∉ repeated p)
    (eq : p e = p f) : e = f := by
  classical
  by_contra ne
  apply h
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have sub : ({e,f} : Finset E) ⊆ univ.filter (fun u => p u = p e) := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl|rfl <;> simp [eq]
  simpa [ne] using card_le_card sub

def singles (p : E → C) : Finset E := univ.filter fun e => p e ∉ repeated p

theorem count_support (p : E → C) :
    (singles p).card + 2*(repeated p).card ≤ Fintype.card E := by
  have h : ∑ c ∈ repeated p, 2 ≤ ∑ c ∈ repeated p, (univ.filter fun e => p e = c).card :=
    sum_le_sum fun c hc => (mem_filter.mp hc).2
  rw [sum_card_fiberwise_eq_card_filter, sum_const, smul_eq_mul] at h
  have eq := card_filter_add_card_filter_not (s := (univ : Finset E)) (fun e => p e ∈ repeated p)
  rw [card_univ] at eq
  unfold singles
  omega

noncomputable def activeWeight (p : E → C) (x : E → ℝ) (e : E) :=
  if p e ∈ repeated p then x e else 0

theorem active_budget (p : E → C) (x : E → ℝ)
    (cap : ∀ c ∈ repeated p, load p x c ≤ 1) :
    ∑ e, activeWeight p x e ≤ (repeated p).card := by
  have h := sum_le_sum cap
  simp only [load, ← sum_filter, sum_fiberwise_eq_sum_filter, sum_const, nsmul_eq_mul,
    mul_one] at h
  simpa only [activeWeight, ← sum_filter] using h

/-- Each row outside the image of the private edges is fully paid for
by repeated colours. This applies to columns as well. -/
theorem uncovered (p : E → C) (r : E → I) (x : E → ℝ) (a : ℝ)
    (pos : ∀ e, 0 ≤ x e) (row : ∀ i, load r x i = a)
    (cap : ∀ c ∈ repeated p, load p x c ≤ 1) :
    ((univ \ (singles p).image r).card : ℝ) * a ≤ (repeated p).card := by
  let U := univ \ (singles p).image r
  have outside : ∀ i ∈ U, load r (activeWeight p x) i = a := by
    intro i hi
    rw [← row i]
    unfold load
    refine sum_congr rfl fun e _ => ?_
    by_cases h : r e = i
    · have act : p e ∈ repeated p := by
        by_contra hn
        exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,hn⟩,h⟩)
      simp [activeWeight,act]
    · simp [h]
  calc
    _ = ∑ i ∈ U, load r (activeWeight p x) i := by
      rw [sum_congr rfl outside]; simp [U]
    _ ≤ ∑ i, load r (activeWeight p x) i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
        unfold load activeWeight
        exact sum_nonneg fun e _ => by split_ifs <;> simp [pos]
    _ ≤ _ := by rw [load_total]; exact active_budget p x cap
end Rainbow

namespace Rainbow
open Finset
variable {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

def Selects (r c : E → I) (p : E → C) : Prop :=
  ∃ (σ : Equiv.Perm I) (f : I → C), Function.Injective f ∧
    ∀ i, ∃ e, r e = i ∧ c e = σ i ∧ p e = f i

noncomputable def grid (r c : E → I) (x : E → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => ∑ e, if r e = i ∧ c e = j then x e else 0

lemma grid_row (r c : E → I) (x : E → ℝ) (i : I) :
    ∑ j, grid r c x i j = load r x i := by
  simp only [grid, Matrix.of_apply, load]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : r e = i <;> simp [h]

lemma grid_col (r c : E → I) (x : E → ℝ) (j : I) :
    ∑ i, grid r c x i j = load c x j := by
  simp only [grid, Matrix.of_apply, load]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : c e = j <;> simp [h]

lemma grid_cost (r c : E → I) (x : E → ℝ) (q : I → I → ℝ) :
    ∑ i, ∑ j, grid r c x i j * q i j = ∑ e, x e * q (r e) (c e) := by
  simp only [grid, Matrix.of_apply, sum_mul]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single_of_mem (r e) (mem_univ _)]
  · simp [ite_mul]
  · intro i _ ne
    simp [Ne.symm ne]

/-- At each cell prefer any private colour over all repeated ones. Thus
the cheapest available choice pays no more than any edge in that cell. -/
theorem budget_lower (r c : E → I) (p : E → C) (x : E → ℝ) (a : ℝ)
    (pos : ∀ e, 0 ≤ x e) (ha : 0 ≤ a)
    (row : ∀ i, load r x i = a) (col : ∀ i, load c x i = a)
    (bad : ¬ Selects r c p) : 2*a ≤ ∑ e, activeWeight p x e := by
  classical
  let cell (i j : I) (e : E) := r e = i ∧ c e = j
  let cheap (i j : I) := ∃ e, cell i j e ∧ p e ∉ repeated p
  let q (i j : I) : ℝ := if cheap i j then 0 else if ∃ e, cell i j e then 1 else 2
  let A (i j : I) (z : C) := ∃ e, cell i j e ∧ p e = z ∧ (cheap i j → z ∉ repeated p)
  have miss (i j : I) (h : ¬ ∃ z, A i j z) : 2 ≤ q i j := by
    have hc : ¬ cheap i j := by
      rintro ⟨e,he,hp⟩
      exact h ⟨p e,e,he,rfl,fun _ => hp⟩
    have hn : ¬ ∃ e, cell i j e := by
      rintro ⟨e,he⟩
      exact h ⟨p e,e,he,rfl,fun h => (hc h).elim⟩
    simp [q,hc,hn]
  have share (i j u v : I) (z : C) (ne : i ≠ u) (h : A i j z) (g : A u v z) :
      1 ≤ q i j := by
    obtain ⟨e,he,rfl,hp⟩ := h
    obtain ⟨f,hf,eq,_⟩ := g
    have nc : ¬ cheap i j := by
      intro t
      have ef := singleton_colour p (hp t) eq.symm
      exact ne (he.1.symm.trans ((congrArg r ef).trans hf.1))
    simp [q,nc,show ∃ e, cell i j e from ⟨e,he⟩]
  have no : ¬ ∃ (σ : Equiv.Perm I) (f : I → C), Function.Injective f ∧
      ∀ i, A i (σ i) (f i) := by
    rintro ⟨σ,f,hf,h⟩
    refine bad ⟨σ,f,hf,fun i => ?_⟩
    obtain ⟨e,he,eq,_⟩ := h i
    exact ⟨e,he.1,he.2,eq⟩
  have gp (i j : I) : 0 ≤ grid r c x i j := by
    simp only [grid, Matrix.of_apply]
    exact sum_nonneg fun e _ => by split <;> simp [pos]
  have h := assignment (grid r c x) a ha gp
    (fun i => (grid_row r c x i).trans (row i))
    (fun j => (grid_col r c x j).trans (col j)) q
    (blockedCost A q (by intros; unfold q; split_ifs <;> norm_num) miss share no)
  rw [grid_cost] at h
  refine h.trans (sum_le_sum fun e _ => ?_)
  have atCell : cell (r e) (c e) e := ⟨rfl,rfl⟩
  have ex : ∃ f, cell (r e) (c e) f := ⟨e,atCell⟩
  by_cases hp : p e ∈ repeated p
  · simp only [activeWeight,ite_eq_left hp,q,ite_eq_left ex]
    split <;> simp [pos]
  · have hc : cheap (r e) (c e) := ⟨e,atCell,hp⟩
    simp [q,hc,activeWeight,hp]
end Rainbow

namespace Rainbow
open Finset
variable {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

abbrev Axis (b : I) := ↥(univ.erase b)
abbrev Tests (b : I) (p : E → C) := Axis b ⊕ Axis b ⊕ ↥(repeated p)

noncomputable def feature (b : I) (r c : E → I) (p : E → C) (e : E) :
    Tests b p → ℝ
  | .inl i => (if r e = i.val then 1 else 0) - (if r e = b then 1 else 0)
  | .inr (.inl j) => (if c e = j.val then 1 else 0) - (if c e = b then 1 else 0)
  | .inr (.inr z) => if p e = z.val then 1 else 0

def Flat (r c : E → I) (x : E → ℝ) (a : ℝ) : Prop :=
  (∀ i, load r x i = a) ∧ (∀ j, load c x j = a)

lemma flat_total (r : E → I) (x : E → ℝ) (a : ℝ) (h : ∀ i, load r x i = a) :
    (∑ e, x e) = Fintype.card I * a := by
  rw [← load_total r]
  simp [h]

lemma measurements (b : I) (r c : E → I) (p : E → C) (x : E → ℝ) (u : C → ℝ) :
    (∑ e, x e • feature b r c p e) =
      (fun t : Tests b p => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
        (fun z : ↥(repeated p) => u z.val)) t) ↔
    Flat r c x (load r x b) ∧ (∀ z ∈ repeated p, load p x z = u z) := by
  constructor
  · intro h
    have row (i : I) : load r x i = load r x b := by
      by_cases hi : i = b
      · rw [hi]
      have g := congrFun h (.inl ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩)
      simpa [sum_apply,feature,mul_sub,mul_ite,sum_sub_distrib,sub_eq_zero,load] using g
    have col (i : I) : load c x i = load c x b := by
      by_cases hi : i = b
      · rw [hi]
      have g := congrFun h (.inr (.inl ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩))
      simpa [sum_apply,feature,mul_sub,mul_ite,sum_sub_distrib,sub_eq_zero,load] using g
    have tot := (flat_total c x _ col).symm.trans (flat_total r x _ row)
    have : Nonempty I := ⟨b⟩
    have eq := mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') tot
    refine ⟨⟨row,fun i => (col i).trans eq⟩,fun z hz => ?_⟩
    have g := congrFun h (.inr (.inr ⟨z,hz⟩))
    simpa [sum_apply,feature,mul_ite,load] using g
  · rintro ⟨⟨hr,hc⟩,hp⟩
    funext t
    rcases t with i | j | z
    · simpa [sum_apply,feature,mul_sub,mul_ite,sum_sub_distrib,sub_eq_zero,load] using hr i.val
    · simpa [sum_apply,feature,mul_sub,mul_ite,sum_sub_distrib,sub_eq_zero,load] using
        (hc j.val).trans (hc b).symm
    · simpa [sum_apply,feature,mul_ite,load] using hp z.val z.property

lemma no_ray (b : I) (r c : E → I) (p : E → C) (bad : ¬ Selects r c p)
    (x : E → ℝ) (pos : ∀ e, 0 ≤ x e) (h : (∑ e, x e • feature b r c p e) = 0) :
    ∀ e, x e = 0 := by
  have zero := (measurements b r c p x (fun _ => 0)).mp (by
    rw [h]; funext t; rcases t with i | j | z <;> rfl)
  obtain ⟨⟨hr,hc⟩,hp⟩ := zero
  have ha : 0 ≤ load r x b := sum_nonneg fun e _ => by split <;> simp [pos]
  have z : ∑ e, activeWeight p x e = 0 := by
    refine sum_eq_zero fun e _ => ?_
    unfold activeWeight
    split
    · next he => exact le_antisymm ((le_load p x pos e).trans (hp _ he).le) (pos e)
    · rfl
  have le := budget_lower r c p x _ pos ha hr hc bad
  intro e
  have g := (le_load r x pos e).trans (hr _).le
  linarith [pos e]

/-- A support-minimal balanced weighting in a counterexample satisfies
the sharp bound on the number of singleton and repeated colours. -/
theorem rank_or_shrink (b : I) (r c : E → I) (p : E → C) (x : E → ℝ) (a : ℝ)
    (pos : ∀ e, 0 < x e) (flat : Flat r c x a) (bad : ¬ Selects r c p) :
    (singles p).card + (repeated p).card ≤ 2 * Fintype.card I - 2 ∨
    ∃ (y : E → ℝ) (d : ℝ), (∀ e, 0 ≤ y e) ∧ (∃ e, y e = 0) ∧ a ≤ d ∧
      Flat r c y d ∧ ∀ z ∈ repeated p, load p y z = load p x z := by
  classical
  by_cases h : Fintype.card E ≤ Fintype.card (Tests b p)
  · left
    have count := count_support p
    simp only [Tests,Axis,Fintype.card_sum,Fintype.card_coe,card_erase_of_mem (mem_univ b),
      card_univ] at h
    omega
  right
  obtain ⟨y,hy,hz,eq,le⟩ := thin _ x pos (no_ray b r c p bad) (lt_of_not_ge h)
  have f : Flat r c x (load r x b) := by rw [flat.1 b]; exact flat
  have g := (measurements b r c p y (load p x)).mp
    (eq.trans ((measurements b r c p x (load p x)).mpr ⟨f,fun _ _ => rfl⟩))
  refine ⟨y,load r y b,hy,hz,?_,g⟩
  have : Nonempty I := ⟨b⟩
  rw [flat_total r x a flat.1,flat_total r y _ g.1.1] at le
  exact le_of_mul_le_mul_left le (Nat.cast_pos.mpr Fintype.card_pos)
end Rainbow

namespace Rainbow
open Finset
variable {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

omit [Fintype I] in
lemma load_restrict (p : E → I) (x : E → ℝ) (U : Finset E)
    (keep : ∀ e, e ∉ U → x e = 0) (i : I) :
    load (fun e : ↥U => p e.val) (fun e => x e.val) i = load p x i := by
  let f (e : E) := if p e = i then x e else 0
  change (∑ e : ↥U, f e.val) = ∑ e, f e
  rw [← sum_subtype U (fun _ => Iff.rfl) f]
  exact sum_subset (subset_univ _) fun e _ h => by simp [f,keep e h]

lemma repeated_mono (p : E → C) (U : Finset E) :
    repeated (fun e : ↥U => p e.val) ⊆ repeated p := by
  intro z hz
  obtain ⟨e,he,f,hf,ne⟩ := one_lt_card.mp (mem_filter.mp hz).2
  exact mem_filter.mpr ⟨mem_univ _,one_lt_card.mpr
    ⟨e.val,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,
      f.val,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩,
      fun eq => ne (Subtype.ext eq)⟩⟩

/-- It is enough to handle supports satisfying the rank bound. On passing
to a smaller support singleton colours automatically lose their capacity
constraint. A newly repeated colour cannot be created by restriction. -/
theorem reduce {G : Type} [Fintype G] (b : I) (a₀ : ℝ)
    (finish : ∀ (F : Type) [Fintype F] (u v : F → I) (q : F → C) (y : F → ℝ) (d : ℝ),
      a₀ ≤ d → (∀ e, 0 < y e) → Flat u v y d →
      (∀ z ∈ repeated q, load q y z ≤ 1) →
      (singles q).card + (repeated q).card ≤ 2 * Fintype.card I - 2 → Selects u v q)
    (r c : G → I) (p : G → C) (x : G → ℝ) (a : ℝ)
    (ha : a₀ ≤ a) (pos : ∀ e, 0 ≤ x e) (flat : Flat r c x a)
    (cap : ∀ z ∈ repeated p, load p x z ≤ 1) : Selects r c p := by
  classical
  by_contra bad
  have move : ∃ (y : G → ℝ) (d : ℝ), (∀ e, 0 ≤ y e) ∧ (∃ e, y e = 0) ∧ a ≤ d ∧
      Flat r c y d ∧ ∀ z ∈ repeated p, load p y z = load p x z := by
    by_cases hz : ∃ e, x e = 0
    · exact ⟨x,a,pos,hz,le_rfl,flat,fun _ _ => rfl⟩
    have hp : ∀ e, 0 < x e := fun e => (pos e).lt_of_ne (fun h => hz ⟨e,h.symm⟩)
    exact (rank_or_shrink b r c p x a hp flat bad).resolve_left
      (fun h => bad (finish G r c p x a ha hp flat cap h))
  obtain ⟨y,d,hy,⟨e,he⟩,ad,⟨hr,hc⟩,eq⟩ := move
  let U := univ.erase e
  have keep : ∀ f, f ∉ U → y f = 0 := by
    intro f h
    have hfe : f = e := by simpa [U] using h
    exact hfe.symm ▸ he
  have small : Fintype.card ↥U < Fintype.card G := by
    rw [Fintype.card_coe,← card_univ]
    exact card_erase_lt_of_mem (mem_univ e)
  have pick := reduce b a₀ finish (fun f : ↥U => r f.val) (fun f => c f.val)
    (fun f => p f.val) (fun f => y f.val) d (ha.trans ad) (fun f => hy f.val)
    ⟨fun i => (load_restrict r y U keep i).trans (hr i),
     fun j => (load_restrict c y U keep j).trans (hc j)⟩
    (fun z hz => by
      have h := repeated_mono p U hz
      rw [load_restrict p y U keep,eq z h]
      exact cap z h)
  obtain ⟨σ,f,hf,g⟩ := pick
  refine bad ⟨σ,f,hf,fun i => ?_⟩
  obtain ⟨u,h⟩ := g i
  exact ⟨u.val,h⟩
termination_by Fintype.card G
decreasing_by exact small
end Rainbow

namespace Rainbow
open Finset
variable {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

def outside (p : E → C) (r : E → I) := univ \ (singles p).image r

lemma cover (r : E → I) (p : E → C) (e f : E)
    (h : outside p r = {r e,r f}) [DecidableEq E] :
    Function.Surjective (fun t : ↥(insert e (insert f (singles p))) => r t.val) := by
  intro i
  by_cases hi : i ∈ (singles p).image r
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact ⟨⟨u,by simp [hu]⟩,rfl⟩
  have g : i ∈ outside p r := mem_sdiff.mpr ⟨mem_univ _,hi⟩
  rw [h,mem_insert,mem_singleton] at g
  rcases g with rfl|rfl
  · exact ⟨⟨e,by simp⟩,rfl⟩
  · exact ⟨⟨f,by simp⟩,rfl⟩

theorem extend_two (r c : E → I) (p : E → C)
    (size : (singles p).card + 2 = Fintype.card I) (e f : E)
    (rows : outside p r = {r e,r f}) (cols : outside p c = {c e,c f})
    (diff : p e ≠ p f) : Selects r c p := by
  classical
  let W := insert e (insert f (singles p))
  have card : Fintype.card ↥W = Fintype.card I := by
    refine le_antisymm ?_ (Fintype.card_le_of_surjective _ (cover r p e f rows))
    rw [Fintype.card_coe]
    have a := card_insert_le e (insert f (singles p))
    have b := card_insert_le f (singles p)
    unfold W
    omega
  let R : ↥W ≃ I := Equiv.ofBijective (fun u => r u.val)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨cover r p e f rows,card⟩)
  let K : ↥W ≃ I := Equiv.ofBijective (fun u => c u.val)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨cover c p e f cols,card⟩)
  have pinj : Function.Injective (fun u : ↥W => p u.val) := by
    intro u v eq
    apply Subtype.ext
    change p u.val = p v.val at eq
    by_cases hu : u.val ∈ singles p
    · exact singleton_colour p (mem_filter.mp hu).2 eq
    by_cases hv : v.val ∈ singles p
    · exact (singleton_colour p (mem_filter.mp hv).2 eq.symm).symm
    have a : u.val = e ∨ u.val = f :=
      (mem_insert.mp u.property).imp_right (fun g => (mem_insert.mp g).resolve_right hu)
    have b : v.val = e ∨ v.val = f :=
      (mem_insert.mp v.property).imp_right (fun g => (mem_insert.mp g).resolve_right hv)
    rcases a with a|a <;> rcases b with b|b <;> rw [a,b] at eq ⊢
    · exact (diff eq).elim
    · exact (diff eq.symm).elim
  exact ⟨R.symm.trans K,fun i => p (R.symm i).val,pinj.comp R.symm.injective,
    fun i => ⟨(R.symm i).val,R.apply_symm_apply i,rfl,rfl⟩⟩
end Rainbow

namespace Rainbow
open Finset
variable {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

noncomputable def piece (p : E → C) (x : E → ℝ) (z : C) (e : E) :=
  if p e = z then activeWeight p x e else 0

lemma active_nonneg (p : E → C) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (e : E) :
    0 ≤ activeWeight p x e := by unfold activeWeight; split <;> simp [hx]

lemma grid_nonneg (r c : E → I) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) (i j : I) :
    0 ≤ grid r c x i j := by
  simp only [grid,Matrix.of_apply]
  exact sum_nonneg fun e _ => by split <;> simp [hx]

lemma piece_sum (r c : E → I) (p : E → C) (x : E → ℝ) (i j : I) :
    ∑ z, grid r c (piece p x z) i j = grid r c (activeWeight p x) i j := by
  simp only [grid,Matrix.of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : r e = i ∧ c e = j <;> simp [h,piece]

lemma piece_cap (r c : E → I) (p : E → C) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (cap : ∀ z ∈ repeated p, load p x z ≤ 1) {i j k l : I} (ij : i ≠ j) (kl : k ≠ l)
    (z : C) :
    grid r c (piece p x z) i k + grid r c (piece p x z) i l +
    grid r c (piece p x z) j k + grid r c (piece p x z) j l ≤ 1 := by
  let w := piece p x z
  have pos (e : E) : 0 ≤ w e := by
    unfold w piece
    split
    · exact active_nonneg p x hx e
    · exact le_rfl
  have bound : ∑ e, w e ≤ 1 := by
    by_cases hz : z ∈ repeated p
    · refine le_trans (sum_le_sum ?_) (cap z hz)
      intro e _
      by_cases h : p e = z <;> simp [w,piece,activeWeight,h,hz]
    · have h : ∀ e, w e = 0 := by
        intro e
        by_cases g : p e = z <;> simp [w,piece,activeWeight,g,hz]
      simp [h]
  have line (u : I) : grid r c w u k + grid r c w u l ≤ load r w u :=
    (two_le (grid r c w u) (grid_nonneg r c w pos u) kl).trans (grid_row r c w u).le
  have g := two_le (load r w) (fun u => by
    unfold load
    exact sum_nonneg fun e _ => by split <;> simp [pos]) ij
  rw [load_total] at g
  rw [add_assoc (_ + _)]
  exact (add_le_add (line i) (line j)).trans (g.trans bound)

lemma piece_edge (r c : E → I) (p : E → C) (x : E → ℝ) (i j : I) (z : C)
    (h : 0 < grid r c (piece p x z) i j) :
    ∃ e, r e = i ∧ c e = j ∧ p e = z := by
  by_contra hn
  have g : grid r c (piece p x z) i j = 0 := by
    simp only [grid,Matrix.of_apply]
    apply sum_eq_zero
    intro e _
    by_cases he : r e = i ∧ c e = j
    · have ne : p e ≠ z := fun eq => hn ⟨e,he.1,he.2,eq⟩
      simp [he,piece,ne]
    · simp [he]
  exact h.ne' g

lemma outside_load (p : E → C) (r : E → I) (x : E → ℝ) (i : I) (hi : i ∈ outside p r) :
    load r (activeWeight p x) i = load r x i := by
  unfold load
  refine sum_congr rfl fun e _ => ?_
  by_cases h : r e = i
  · have act : p e ∈ repeated p := by
      by_contra hn
      exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,hn⟩,h⟩)
    simp [activeWeight,act]
  · simp [h]
end Rainbow

namespace Rainbow
open Finset
variable {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

lemma outside_size (p : E → C) (r : E → I) :
    (Fintype.card I : ℝ) - (singles p).card ≤ (outside p r).card := by
  have g : Fintype.card I ≤ (outside p r).card + (singles p).card := by
    have le : ((singles p).image r).card ≤ (singles p).card := card_image_le
    unfold outside
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  exact sub_le_iff_le_add.mpr (by exact_mod_cast g)

lemma outside_two (p : E → C) (r : E → I) (x : E → ℝ) (a : ℝ)
    (pos : ∀ e, 0 ≤ x e) (row : ∀ i, load r x i = a)
    (cap : ∀ z ∈ repeated p, load p x z ≤ 1) (ha : 0 ≤ a)
    (size : (singles p).card + 2 = Fintype.card I) (g : 3*a > (repeated p).card) :
    ∃ i j, i ≠ j ∧ outside p r = {i,j} := by
  apply card_eq_two.mp
  have up : (outside p r).card < 3 := by
    by_contra! h
    have le : (3:ℝ) ≤ (outside p r).card := by exact_mod_cast h
    exact g.not_ge ((mul_le_mul_of_nonneg_right le ha).trans (uncovered p r x a pos row cap))
  have lo : (2:ℝ) ≤ (outside p r).card := by
    have e : ((singles p).card : ℝ) + 2 = Fintype.card I := by exact_mod_cast size
    linarith [outside_size p r]
  have low : 2 ≤ (outside p r).card := by exact_mod_cast lo
  omega

theorem finish (r c : E → I) (p : E → C) (x : E → ℝ) (a : ℝ)
    (hn : 4 ≤ Fintype.card I) (ha : 0 ≤ a)
    (first : (Fintype.card I : ℝ)-1 < 2*a) (second : (Fintype.card I : ℝ)+1 < 3*a)
    (pos : ∀ e, 0 < x e) (flat : Flat r c x a)
    (cap : ∀ z ∈ repeated p, load p x z ≤ 1)
    (rank : (singles p).card + (repeated p).card ≤ 2 * Fintype.card I - 2) :
    Selects r c p := by
  classical
  by_contra bad
  have hx := fun e => (pos e).le
  have act := (budget_lower r c p x a hx ha flat.1 flat.2 bad).trans (active_budget p x cap)
  have miss := (mul_le_mul_of_nonneg_right (outside_size p r) ha).trans
    (uncovered p r x a hx flat.1 cap)
  obtain ⟨size,_,slack,large,g⟩ := terminal _ _ _ a hn first second rank act miss
  obtain ⟨i,j,ij,rows⟩ := outside_two p r x a hx flat.1 cap ha size g
  obtain ⟨k,l,kl,cols⟩ := outside_two p c x a hx flat.2 cap ha size g
  let u := grid r c (activeWeight p x)
  let w (i j : I) (z : C) := grid r c (piece p x z) i j
  have pw (s t : I) (z : C) : 0 ≤ w s t z := by
    apply grid_nonneg
    intro e
    unfold piece
    split
    · exact active_nonneg p x hx e
    · exact le_rfl
  have row (s : I) (hs : s ∈ outside p r) : (∑ t, u s t) = a :=
    (grid_row r c _ s).trans ((outside_load p r x s hs).trans (flat.1 s))
  have col (t : I) (ht : t ∈ outside p c) : (∑ s, u s t) = a :=
    (grid_col r c _ t).trans ((outside_load p c x t ht).trans (flat.2 t))
  have bu : ∑ s, ∑ t, u s t ≤ (repeated p).card := by
    simp only [u,grid_row,load_total]
    exact active_budget p x cap
  obtain ⟨mass,top,left,right⟩ := corner u a _ (grid_nonneg r c _ (active_nonneg p x hx))
    bu ij kl (row i (by simp [rows])) (row j (by simp [rows]))
    (col k (by simp [cols])) (col l (by simp [cols]))
  have diag (s t : I) (h : outside p c = {s,t}) : Blocked (w i s) (w j t) := by
    intro z z' hz hz'
    obtain ⟨e,re,ce,pe⟩ := piece_edge r c p x i s z hz
    obtain ⟨f,rf,cf,pf⟩ := piece_edge r c p x j t z' hz'
    by_contra ne
    exact bad (extend_two r c p size e f (by rw [re,rf,rows])
      (by rw [ce,cf,h]) (by rw [pe,pf]; exact ne))
  refine square (w i k) (w i l) (w j k) (w j l) a (repeated p).card
    (pw _ _) (pw _ _) (pw _ _) (pw _ _) (piece_cap r c p x hx cap ij kl) slack.le large
    ?_ ?_ ?_ ?_ ⟨diag k l cols,diag l k (cols.trans (pair_comm _ _))⟩
  all_goals simp only [w,piece_sum]; assumption

theorem select (r c : E → I) (p : E → C) (x : E → ℝ) (a : ℝ)
    (hn : 4 ≤ Fintype.card I) (first : (Fintype.card I : ℝ)-1 < 2*a)
    (second : (Fintype.card I : ℝ)+1 < 3*a)
    (pos : ∀ e, 0 ≤ x e) (flat : Flat r c x a) (cap : ∀ z, load p x z ≤ 1) :
    Selects r c p := by
  have h : 0 < Fintype.card I := by omega
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp h
  refine reduce b a ?_ r c p x a le_rfl pos flat (fun z _ => cap z)
  intro F inst u v q y d ad hp hf hc rank
  have nn : (0:ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  exact finish u v q y d hn (by linarith) (by linarith) (by linarith) hp hf hc rank
end Rainbow

namespace Rainbow
open Finset
variable {n k : ℕ}

/-- A capacity version: no requirement that every colour be saturated. -/
theorem capacitated (H : Fin n → Fin n → Fin k → Prop) (x : Array3 n k) (a : ℝ)
    (hn : 4 ≤ n) (first : (n : ℝ)-1 < 2*a) (second : (n : ℝ)+1 < 3*a)
    (pos : ∀ i j z, 0 ≤ x i j z) (supp : ∀ i j z, 0 < x i j z → H i j z)
    (row : ∀ i, ∑ j, ∑ z, x i j z = a) (col : ∀ j, ∑ i, ∑ z, x i j z = a)
    (cap : ∀ z, ∑ i, ∑ j, x i j z ≤ 1) : HasMatching H := by
  classical
  let T := Fin n × Fin n × Fin k
  let r (e : T) := e.1
  let c (e : T) := e.2.1
  let p (e : T) := e.2.2
  let y (e : T) := x (r e) (c e) (p e)
  let U := univ.filter (fun e : T => 0 < y e)
  have keep (e : T) (h : e ∉ U) : y e = 0 := by
    have le : ¬ 0 < y e := fun g => h (mem_filter.mpr ⟨mem_univ _,g⟩)
    exact le_antisymm (not_lt.mp le) (pos _ _ _)
  have hr (i : Fin n) : load r y i = a := by
    unfold load
    rw [Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ _)]
    · simpa [r,y,c,p,Fintype.sum_prod_type] using row i
    · intro j _ ne
      simp [r,ne]
  have hc (j : Fin n) : load c y j = a := by
    unfold load
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simpa [r,y,c,p] using col j
    · intro i _ ne
      simp [c,ne]
  have hp (z : Fin k) : load p y z ≤ 1 := by
    unfold load
    rw [Fintype.sum_prod_type]
    simpa [r,c,p,y,Fintype.sum_prod_type] using cap z
  have g := select (fun e : ↥U => r e.val) (fun e => c e.val) (fun e => p e.val)
    (fun e => y e.val) a (by simpa using hn) (by simpa using first) (by simpa using second)
    (fun e => pos _ _ _)
    ⟨fun i => (load_restrict r y U keep i).trans (hr i),
     fun j => (load_restrict c y U keep j).trans (hc j)⟩
    (fun z => (load_restrict p y U keep z).le.trans (hp z))
  obtain ⟨σ,f,hf,g⟩ := g
  refine ⟨σ,f,hf,fun i => ?_⟩
  obtain ⟨e,he,hc',hp'⟩ := g i
  have edge : H (r e.val) (c e.val) (p e.val) := supp _ _ _ (mem_filter.mp e.property).2
  change r e.val = i at he
  change c e.val = σ i at hc'
  change p e.val = f i at hp'
  rwa [he,hc',hp'] at edge

/-- Aharoni, Berger, Briggs, Segal-Halevi and Zerbib, Conjecture 1.10,
including all larger third sides. Vertices of each part are labelled by Fin. -/
theorem rainbow (n k : ℕ) (hn : 4 ≤ n) (hk : n * (n - 1) / 2 < k)
    (H : Fin n → Fin n → Fin k → Prop) (x : Array3 n k) (r s t : ℝ)
    (b : Balanced H x r s t) : HasMatching H := by
  obtain ⟨a,y,_,total,bal,_⟩ := normalize b
  obtain ⟨first,second⟩ := margins n k hn hk a total.symm.le
  exact capacitated H y a hn first second bal.nonneg bal.support bal.row bal.col
    (fun z => (bal.colour z).le)
end Rainbow

namespace Rainbow
open Finset
theorem capacity_threshold {n k : ℕ} (H : Fin n → Fin n → Fin k → Prop) (x : Array3 n k)
    (a : ℝ) (threshold : (n = 4 ∧ 5/3 < a) ∨ (5 ≤ n ∧ ((n:ℝ)-1)/2 < a))
    (pos : ∀ i j z, 0 ≤ x i j z) (supp : ∀ i j z, 0 < x i j z → H i j z)
    (row : ∀ i, ∑ j, ∑ z, x i j z = a) (col : ∀ j, ∑ i, ∑ z, x i j z = a)
    (cap : ∀ z, ∑ i, ∑ j, x i j z ≤ 1) : HasMatching H := by
  refine capacitated H x a ?_ ?_ ?_ pos supp row col cap
  · rcases threshold with ⟨rfl,_⟩|⟨h,_⟩ <;> omega
  all_goals
    rcases threshold with ⟨rfl,h⟩|⟨hn,h⟩
    · norm_num; linarith
    · have h5 : (5:ℝ) ≤ n := by exact_mod_cast hn
      linarith
end Rainbow

namespace Rainbow
open Finset
variable {n : ℕ}

abbrev Pairs (n : ℕ) := ↥((univ : Finset (Fin n)).powersetCard 2)

lemma pairs_size (n : ℕ) : Fintype.card (Pairs n) = n * (n-1) / 2 := by
  simp [Pairs,card_powersetCard,Nat.choose_two_right]

lemma other (z : Pairs n) {i : Fin n} (hi : i ∈ z.val) :
    ∃ t, t ≠ i ∧ z.val = {i,t} := by
  obtain ⟨u,v,ne,h⟩ := card_eq_two.mp (mem_powersetCard.mp z.property).2
  rw [h,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact ⟨v,ne.symm,h⟩
  · exact ⟨u,ne,h.trans (pair_comm _ _)⟩

lemma degree (i : Fin n) : (univ.filter fun z : Pairs n => i ∈ z.val).card = n-1 := by
  classical
  have eq : (univ.erase i).card = n-1 := by simp
  rw [← eq,eq_comm]
  let pair (t : Fin n) (ht : t ∈ univ.erase i) : Pairs n :=
    ⟨{i,t},mem_powersetCard.mpr ⟨subset_univ _,card_pair_eq_two_iff.mpr (mem_erase.mp ht).1.symm⟩⟩
  refine card_bij pair (fun t ht => by simp [pair]) ?_ ?_
  · intro t ht u hu e
    have mem : t ∈ (pair u hu).val := by rw [← e]; simp [pair]
    simpa [pair,(mem_erase.mp ht).1] using mem
  · intro z hz
    obtain ⟨t,ne,h⟩ := other z (mem_filter.mp hz).2
    exact ⟨t,mem_erase.mpr ⟨ne,mem_univ _⟩,Subtype.ext h.symm⟩

/-- A colour is an unordered pair. Its two entries are diagonal unless
one endpoint is the centre, in which case they are opposite. -/
def star (b i j : Fin n) (z : Pairs n) : Prop :=
  i ∈ z.val ∧ j ∈ z.val ∧ (if b ∈ z.val then i ≠ j else i = j)

lemma star_symm (b i j : Fin n) (z : Pairs n) : star b i j z ↔ star b j i z := by
  unfold star
  split <;> grind

open scoped Classical in
noncomputable def bit (b i j : Fin n) (z : Pairs n) : ℝ := if star b i j z then 1 else 0

lemma bit_line (b i : Fin n) (z : Pairs n) :
    ∑ j, bit b i j z = if i ∈ z.val then 1 else 0 := by
  classical
  by_cases hi : i ∈ z.val
  · obtain ⟨t,ne,h⟩ := other z hi
    by_cases hb : b ∈ z.val
    · rw [sum_eq_single_of_mem t (mem_univ _)]
      · simp [bit,star,hi,hb,ne.symm,show t ∈ z.val by simp [h]]
      · intro j _ hj
        have g : ¬ star b i j z := by
          rintro ⟨_,hj',e⟩
          rw [h,mem_insert,mem_singleton] at hj'
          rw [ite_eq_left hb] at e
          exact e (hj'.resolve_right hj).symm
        simp [bit,g]
    · rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp [bit,star,hi,hb]
      · intro j _ hj
        simp [bit,star,hb,hj.symm]
  · simp [bit,star,hi]

lemma bit_row (b i : Fin n) : ∑ j, ∑ z, bit b i j z = ((n-1 : ℕ) : ℝ) := by
  rw [sum_comm]
  simp only [bit_line,← sum_filter,sum_const,nsmul_eq_mul,mul_one,degree]

lemma bit_colour (b : Fin n) (z : Pairs n) : ∑ i, ∑ j, bit b i j z = 2 := by
  have h := (mem_powersetCard.mp z.property).2
  have f : (univ.filter fun i => i ∈ z.val) = z.val := by ext; simp
  simp only [bit_line,← sum_filter,f,sum_const,nsmul_eq_mul,mul_one,h,Nat.cast_ofNat]

lemma star_pair (b i j : Fin n) (z : Pairs n) (h : star b i j z) (ne : i ≠ j) :
    z.val = {i,j} ∧ (i = b ∨ j = b) := by
  obtain ⟨hi,hj,g⟩ := h
  obtain ⟨t,nt,ht⟩ := other z hi
  rw [ht,mem_insert,mem_singleton] at hj
  have jt := hj.resolve_left ne.symm
  subst t
  refine ⟨ht,?_⟩
  split at g
  · next hb => rw [ht,mem_insert,mem_singleton] at hb; exact hb.imp Eq.symm Eq.symm
  · exact (ne g).elim

lemma no_star (b : Fin n) (σ : Equiv.Perm (Fin n)) (f : Fin n → Pairs n)
    (hf : Function.Injective f) (h : ∀ i, star b i (σ i) (f i)) : False := by
  have ne : b ≠ σ b := by
    have g := h b
    simpa [g.1] using g.2.2
  let i := σ.symm b
  have si : σ i = b := σ.apply_symm_apply b
  have ib : i ≠ b := fun e => ne (si.symm.trans (congrArg σ e))
  have sb : σ b = i := by
    by_contra hn
    have move : σ b ≠ σ (σ b) := fun e => ne (σ.injective e)
    have g := (star_pair b _ _ _ (h (σ b)) move).2.resolve_left ne.symm
    exact hn (σ.injective (g.trans si.symm))
  have g := (star_pair b _ _ _ (h i) (by rwa [si])).1
  have t := (star_pair b _ _ _ (h b) ne).1
  exact ib (hf (Subtype.ext (by rw [g,si,t,sb,pair_comm])))

theorem sharp (n : ℕ) (hn : 4 ≤ n) :
    let k := n*(n-1)/2
    ∃ (H : Fin n → Fin n → Fin k → Prop) (x : Array3 n k),
      Balanced H x (n-1 : ℕ) (n-1 : ℕ) 2 ∧
      (∀ i j z, H i j z ↔ x i j z = 1) ∧ ¬ HasMatching H := by
  classical
  let b : Fin n := ⟨0,by omega⟩
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin (n*(n-1)/2)) =
    Fintype.card (Pairs n) by rw [Fintype.card_fin,pairs_size])
  let H := fun i j z => star b i j (e z)
  let x := fun i j z => bit b i j (e z)
  have row (i : Fin n) : ∑ j, ∑ z, x i j z = ((n-1 : ℕ) : ℝ) := by
    unfold x
    simp only [Equiv.sum_comp e,bit_row]
  refine ⟨H,x,⟨?_,?_,?_,row,?_,fun z => bit_colour b (e z)⟩,?_,?_⟩
  · intros; unfold x bit; split <;> norm_num
  · intro i j z; by_cases h : star b i j (e z) <;> simp [H,x,bit,h]
  · simp only [row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  · intro j
    have sym (i : Fin n) (z : Fin (n*(n-1)/2)) : x i j z = x j i z := by
      simp only [x,bit,star_symm b i j]
    simp_rw [sym]
    exact row j
  · intro i j z; by_cases h : star b i j (e z) <;> simp [H,x,bit,h]
  · rintro ⟨σ,f,hf,g⟩
    exact no_star b σ (e ∘ f) (e.injective.comp hf) g
end Rainbow

namespace Rainbow
open Finset
variable {n k : ℕ}

/-- A matching on a set of at least n−1 rows. -/
def Near (H : Fin n → Fin n → Fin k → Prop) : Prop :=
  ∃ (U : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (f : ↥U → Fin k),
    n ≤ U.card + 1 ∧ Function.Injective f ∧ ∀ i : ↥U, H i.val (σ i.val) (f i)

/-- Add one diagonal colour of total mass one, then discard its entry. -/
theorem near (n k : ℕ) (hn : 4 ≤ n) (hk : n * (n - 1) / 2 ≤ k)
    (H : Fin n → Fin n → Fin k → Prop) (x : Array3 n k) (r s t : ℝ)
    (b : Balanced H x r s t) : Near H := by
  obtain ⟨a,y,ha,_,bal,_⟩ := normalize b
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let d (i j : Fin n) : ℝ := if i = j then 1 / (n:ℝ) else 0
  let z : Array3 n (k+1) := fun i j => Fin.cons (α := fun _ => ℝ) (d i j) (y i j)
  let G (i j : Fin n) : Fin (k+1) → Prop := Fin.cons (α := fun _ => Prop) (i = j) (H i j)
  have row (i : Fin n) : ∑ j, ∑ u, z i j u = 1/(n:ℝ) + a := by
    simp only [z,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum_add_distrib,bal.row]
    simp [d]
  have B : Balanced G z (1/(n:ℝ)+a) (1/(n:ℝ)+a) 1 := by
    constructor
    · intro i j u
      cases u using Fin.cases with
      | zero => simp only [z,Fin.cons_zero,d]; split <;> positivity
      | succ u => simpa only [z,Fin.cons_succ] using bal.nonneg i j u
    · intro i j u
      cases u using Fin.cases with
      | zero =>
        simp only [z,G,Fin.cons_zero,d]
        by_cases eq : i = j <;> simp [eq]
      | succ u => simpa only [z,G,Fin.cons_succ] using bal.support i j u
    · simp only [row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      positivity
    · exact row
    · intro j
      simp only [z,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum_add_distrib,bal.col]
      simp [d]
    · intro u
      cases u using Fin.cases with
      | zero =>
        simp only [z,Fin.cons_zero,d]
        simp [hn'.ne']
      | succ u => simpa only [z,Fin.cons_succ] using bal.colour u
  obtain ⟨σ,f,hf,g⟩ := rainbow n (k+1) hn (by omega) G z _ _ _ B
  let U := univ.filter (fun i => f i ≠ 0)
  have h (i : ↥U) : f i.val ≠ 0 := (mem_filter.mp i.property).2
  let p (i : ↥U) := (f i.val).pred (h i)
  have he (i : ↥U) : (p i).succ = f i.val := Fin.succ_pred _ _
  refine ⟨U,σ,p,?_,?_,?_⟩
  · have one : (univ \ U).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      apply hf
      have ei : f i = 0 := by simpa [U] using (mem_sdiff.mp hi).2
      have ej : f j = 0 := by simpa [U] using (mem_sdiff.mp hj).2
      exact ei.trans ej.symm
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at one
    omega
  · intro i j eq
    exact Subtype.ext (hf ((he i).symm.trans ((congrArg Fin.succ eq).trans (he j))))
  · intro i
    have e := g i.val
    rw [← he i] at e
    simpa only [G,Fin.cons_succ] using e

end Rainbow

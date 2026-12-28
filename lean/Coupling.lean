import Mathlib

/-! Finite soft-penalty coupling for dense matchings, Lemma 2.
Only pairwise independence is needed. The fixed point is obtained by
a maximum principle and finite-dimensional rank-nullity. -/
noncomputable section
open Finset
namespace Coupling

variable {Ω I : Type} [Fintype I] [Nonempty I]
local notation "F" => Ω → ℝ
local notation "r" => (Fintype.card I : ℝ)

/-- Invert a positive sub-stochastic operator. -/
theorem solve [Fintype Ω] [Nonempty Ω] (T : (F) →ₗ[ℝ] (F))
    (mono : Monotone T) (small : ∀ x, T 1 x < 1) :
    ∃ h : F, 0 ≤ h ∧ h = 1 + T h := by
  let L := LinearMap.id (R := ℝ) (M := Ω → ℝ) - T
  have pos (h : F) (hp : 0 ≤ L h) : 0 ≤ h := by
    obtain ⟨x, _, hx⟩ := exists_min_image univ h univ_nonempty
    have hm : h x • (1 : F) ≤ h := fun y => by simpa using hx y (mem_univ y)
    have ht := mono hm x
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at ht
    have hl : 0 ≤ h x - T h x := hp x
    intro y
    change 0 ≤ h y
    by_contra! hy
    have hn := lt_of_le_of_lt (hx y (mem_univ y)) hy
    linarith [mul_lt_mul_of_neg_left (small x) hn]
  have inj : Function.Injective L := by
    intro a b hab
    exact le_antisymm (sub_nonneg.mp (pos (b-a) (by rw [map_sub, hab, sub_self])))
      (sub_nonneg.mp (pos (a-b) (by rw [map_sub, hab, sub_self])))
  obtain ⟨h, hh⟩ := LinearMap.surjective_of_injective inj 1
  refine ⟨h, pos h (by rw [hh]; exact zero_le_one), ?_⟩
  exact sub_eq_iff_eq_add.mp (show h - T h = 1 from hh)

/-- Conditional averages, with their finite probability laws. -/
structure Law (Ω I : Type) where
  E : (Ω → ℝ) →ₗ[ℝ] ℝ
  C : I → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)
  em : Monotone E
  unit : E 1 = 1
  cm : ∀ i, Monotone (C i)
  one : ∀ i, C i 1 = 1
  dual : ∀ i f h, E (f * C i h) = E (C i f * h)
  pull : ∀ i f h, C i (f * C i h) = C i f * C i h
  pair : ∀ i j, i ≠ j → ∀ h, C i (C j h) = E h • 1

variable (P : Law Ω I)
omit [Fintype I] [Nonempty I] in
theorem mean (i : I) (h : F) : P.E (P.C i h) = P.E h := by
  simpa [P.one] using P.dual i 1 h

theorem coupling [Fintype Ω] [Nonempty Ω] (W : F) (B : ℝ)
    (w : 0 ≤ W) (w' : W ≤ 1) (load : ∀ i, P.C i W ≤ B • 1)
    (small : r * B < 1) :
    ∃ g : F, 0 ≤ g ∧ (∀ x, g x ≤ r / (1-B)) ∧
      ∀ f : F, f = (1-W)*g → 0 ≤ f ∧ P.E f = 1 ∧ (∀ i, P.C i f = 1) ∧
      P.E (f*f) ≤ (1-r*B+r*P.E W)/(1-r*B+(r-1)*P.E W) := by
  classical
  have hr : 1 ≤ r := by exact_mod_cast Fintype.card_pos (α := I)
  have b : 0 < 1-B := by
    by_contra! hB
    nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ B by linarith)]
  have cm (i : I) {a : F} (ha : 0 ≤ a) : 0 ≤ P.C i a := by
    simpa using P.cm i ha
  have em {a : F} (ha : 0 ≤ a) : 0 ≤ P.E a := by simpa using P.em ha
  let T : (F) →ₗ[ℝ] (F) := {
    toFun := fun h => ∑ i, P.C i (W*h)
    map_add' := by intros; simp [mul_add, sum_add_distrib]
    map_smul' := by intros; simp [smul_sum] }
  have tm : Monotone T := by
    intro a d had
    exact sum_le_sum fun i _ => P.cm i (mul_le_mul_of_nonneg_left had w)
  have ts (x : Ω) : T 1 x < 1 := by
    change (∑ i, P.C i (W*1)) x < 1
    rw [mul_one, Finset.sum_apply]
    apply lt_of_le_of_lt (b := ∑ _i : I, B)
    · exact sum_le_sum fun i _ => by simpa using load i x
    simpa using small
  obtain ⟨h, hn, he⟩ := solve T tm ts
  let v := W*h
  let u := fun i => P.C i v
  let U := P.E v
  let M := 1+(r-1)*U
  have vn : 0 ≤ v := mul_nonneg w hn
  have un (i : I) : 0 ≤ u i := cm i vn
  have Un : 0 ≤ U := em vn
  have Mp : 0 < M := by unfold M; nlinarith
  have H : h = 1 + ∑ i, u i := he
  have Ubound : (1-r*B)*U ≤ P.E W := by
    have hu (i : I) : P.E (W*u i) ≤ B*U := by
      unfold u
      rw [P.dual]
      simpa [U, smul_mul_assoc] using P.em (mul_le_mul_of_nonneg_right (load i) vn)
    have eq : U = P.E W + ∑ i, P.E (W*u i) := by
      change P.E (W*h) = _
      rw [H, mul_add, mul_one, mul_sum, map_add, map_sum]
    have aux := sum_le_sum (s := univ) (fun i _ => hu i)
    simp only [sum_const, card_univ, nsmul_eq_mul] at aux
    linarith
  let z := (1-W)*h
  have zn : 0 ≤ z := mul_nonneg (sub_nonneg.mpr w') hn
  have marg (i : I) : P.C i z = M • 1 := by
    have eq (j : I) : P.C i (u j) = U • 1 + if i = j then u i - U • 1 else 0 := by
      by_cases hij : i = j
      · subst j
        have idm : P.C i (u i) = u i := by simpa [P.one, u] using P.pull i 1 v
        rw [idm, ite_eq_left rfl]; abel
      · simp [hij, u, P.pair i j hij, U]
    change P.C i ((1-W)*h) = _
    rw [sub_mul, one_mul, map_sub, show P.C i (W*h) = u i from rfl, H,
      map_add, P.one, map_sum, sum_congr rfl (fun j _ => eq j), sum_add_distrib]
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    ext x
    simp [M] <;> ring
  have zm : P.E z = M := by
    let i : I := Classical.arbitrary I
    rw [← mean P i, marg, map_smul, P.unit, smul_eq_mul, mul_one]
  have cap (x : Ω) : (1-B)*h x ≤ r*M := by
    have each (i : I) : (1-B)*(1+u i x) ≤ M := by
      have low : 1 + u i ≤ h := by
        rw [H]
        exact add_le_add le_rfl (single_le_sum (fun j _ => un j) (mem_univ i))
      have aux := P.cm i (mul_le_mul_of_nonneg_left low (sub_nonneg.mpr w')) x
      change P.C i ((1-W)*(1+P.C i v)) x ≤ P.C i z x at aux
      rw [marg, mul_add, mul_one, map_add, P.pull, map_sub, P.one] at aux
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.smul_apply,
        smul_eq_mul, mul_one] at aux
      have lx : P.C i W x ≤ B := by simpa using load i x
      have ux : 0 ≤ P.C i v x := un i x
      unfold u
      nlinarith
    have aux := sum_le_sum (s := univ) (fun i _ => each i)
    rw [← mul_sum, sum_add_distrib, sum_const, sum_const, card_univ,
      nsmul_eq_mul, nsmul_eq_mul, mul_one] at aux
    rw [H, Pi.add_apply, Pi.one_apply, Finset.sum_apply]
    nlinarith
  have moment : P.E (z*z) ≤ M*(1+r*U) := by
    have zh : z ≤ h := by unfold z; rw [sub_mul, one_mul]; exact sub_le_self _ vn
    apply le_trans (P.em (mul_le_mul_of_nonneg_left zh zn))
    have each (i : I) : P.E (z*u i) = M*U := by
      unfold u
      rw [P.dual, marg, smul_mul_assoc, one_mul, map_smul, smul_eq_mul] <;> rfl
    rw [H, mul_add, mul_one, mul_sum, map_add, map_sum, zm,
      sum_congr rfl (fun i _ => each i), sum_const, card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  refine ⟨M⁻¹ • h, smul_nonneg (by positivity) hn, fun x => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
    exact (div_le_div_iff₀ Mp b).mpr (by rw [mul_comm (h x)]; exact cap x)
  intro f hf
  rw [hf, mul_smul_comm]
  change 0 ≤ M⁻¹ • z ∧ P.E (M⁻¹ • z) = 1 ∧ (∀ i, P.C i (M⁻¹ • z) = 1) ∧ _
  refine ⟨smul_nonneg (by positivity) zn, ?_, ?_, ?_⟩
  · rw [map_smul, zm, smul_eq_mul, inv_mul_cancel₀ Mp.ne']
  · intro i
    rw [map_smul, marg, smul_smul, inv_mul_cancel₀ Mp.ne', one_smul]
  change P.E ((M⁻¹ • z)*(M⁻¹ • z)) ≤ _
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    inv_mul_le_iff₀ Mp, inv_mul_le_iff₀ Mp]
  refine moment.trans (mul_le_mul_of_nonneg_left ?_ Mp.le)
  have den : 0 < 1-r*B+(r-1)*P.E W :=
    add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (by linarith) (em w))
  rw [← mul_div_assoc, le_div_iff₀ den]
  unfold M
  linarith

section Fibers
variable {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
variable (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : ∀ i, Ω → A i)

/-- Indicator of a single coordinate value. -/
def cell (i : I) (a : A i) : F := fun x => if X i x = a then 1 else 0

def avg (i : I) : (F) →ₗ[ℝ] (F) where
  toFun h x := E (cell X i (X i x) * h) / E (cell X i (X i x))
  map_add' f g := by ext x; simp [mul_add, add_div]
  map_smul' c f := by ext x; simp [mul_div_assoc]

theorem fibers (em : Monotone E) (unit : E 1 = 1)
    (mass : ∀ i a, 0 < E (cell X i a))
    (ind : ∀ i j, i ≠ j → ∀ a b,
      E (cell X i a * cell X j b) = E (cell X i a) * E (cell X j b))
    [Fintype Ω] [Nonempty Ω] (W : F) (B : ℝ)
    (w : 0 ≤ W) (w' : W ≤ 1)
    (load : ∀ i a, E (cell X i a * W) ≤ B * E (cell X i a))
    (small : r * B < 1) :
    ∃ g : F, 0 ≤ g ∧ (∀ x, g x ≤ r / (1-B)) ∧
      ∀ f : F, f = (1-W)*g → 0 ≤ f ∧ E f = 1 ∧
      (∀ i a, E (cell X i a * f) = E (cell X i a)) ∧
      E (f*f) ≤ (1-r*B+r*E W)/(1-r*B+(r-1)*E W) := by
  have splitE (i : I) (h : F) : ∑ a, E (cell X i a * h) = E h := by
    rw [← map_sum, ← sum_mul]
    have part : ∑ a, cell X i a = 1 := by ext x; simp [Finset.sum_apply, cell]
    rw [part, one_mul]
  have rep (i : I) (h : F) : avg E X i h =
      ∑ a, (E (cell X i a * h) / E (cell X i a)) • cell X i a := by
    ext x
    simp [Finset.sum_apply, avg, cell, mul_ite]
  have preserve (i : I) (a : A i) (h : F) :
      cell X i a * avg E X i h =
      (E (cell X i a * h) / E (cell X i a)) • cell X i a := by
    ext x
    by_cases e : X i x = a <;> simp [avg, cell, e]
  have dual (i : I) (f h : F) :
      E (f * avg E X i h) = E (avg E X i f * h) := by
    rw [rep, rep, mul_sum, sum_mul, map_sum, map_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm f]
    ring
  have pull (i : I) (f h : F) :
      avg E X i (f * avg E X i h) = avg E X i f * avg E X i h := by
    ext x
    let d := cell X i (X i x)
    change E (d * (f * avg E X i h)) / E d = E (d*f) / E d * (E (d*h) / E d)
    rw [mul_comm f (avg E X i h), ← mul_assoc d, preserve i (X i x) h, smul_mul_assoc, map_smul, smul_eq_mul]
    unfold d
    ring
  have pair (i j : I) (ne : i ≠ j) (h : F) : avg E X i (avg E X j h) = E h • 1 := by
    ext x
    let d := cell X i (X i x)
    change E (d * avg E X j h) / E d = E h * 1
    rw [mul_one, div_eq_iff (mass i (X i x)).ne', rep, mul_sum, map_sum,
      ← splitE j h, sum_mul]
    apply sum_congr rfl
    intro a _
    unfold d
    rw [mul_smul_comm, map_smul, smul_eq_mul, ind i j ne]
    have hp := (mass j a).ne'
    field_simp <;> ring
  have cm (i : I) : Monotone (avg E X i) := by
    intro f h le x
    have dn : 0 ≤ cell X i (X i x) := by
      intro y
      by_cases e : X i y = X i x <;> simp [cell, e]
    exact div_le_div_of_nonneg_right (em (mul_le_mul_of_nonneg_left le dn)) (mass i _).le
  have one (i : I) : avg E X i 1 = 1 := by
    ext x
    simp [avg, div_self (mass i (X i x)).ne']
  let Q : Law Ω I := ⟨E, avg E X, em, unit, cm, one, dual, pull, pair⟩
  have ld (i : I) : Q.C i W ≤ B • 1 := by
    intro x
    change E (cell X i (X i x)*W) / E (cell X i (X i x)) ≤ B * 1
    rw [mul_one]
    exact (div_le_iff₀ (mass i _)).mpr (load i _)
  obtain ⟨g, hg, gc, hf⟩ := coupling Q W B w w' ld small
  refine ⟨g, hg, gc, fun f eq => ?_⟩
  obtain ⟨fn, fm, marg, bound⟩ := hf f eq
  refine ⟨fn, fm, ?_, bound⟩
  intro i a
  change ∀ j, avg E X j f = 1 at marg
  have hp := congrArg E (preserve i a f)
  rw [marg, mul_one, map_smul, smul_eq_mul, div_mul_cancel₀ _ (mass i a).ne'] at hp
  exact hp.symm
end Fibers
end Coupling

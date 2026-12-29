import Prescribed

/-!
The matrix statement of the finite dense realization theorem.
AI-assisted formalization under Sinity’s direction.
The permanent below is the sum of products over all bijections of Fin t.
Its definition is independent of graph matching counts and of the construction.
-/

namespace BinaryMatrix
open Powers

abbrev Matrix (t : Nat) := Fin t → Fin t → Bool

variable {t : Nat}

def Bijective (p : Fin t → Fin t) : Prop :=
  (∀ i j, p i = p j → i = j) ∧ ∀ j, ∃ i, p i = j

instance (p : Fin t → Fin t) : Decidable (Bijective p) := by
  unfold Bijective
  infer_instance

private def cons {n : Nat} (j : Fin t) (f : Fin n → Fin t) : Fin (n+1) → Fin t :=
  Fin.cases (motive := fun _ => Fin t) j f

/-- All functions, independently choosing a value for each input. -/
private def maps (t : Nat) : (n : Nat) → List (Fin n → Fin t)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange t).flatMap fun j => (maps t n).map (cons j)

private theorem full (n : Nat) (f : Fin n → Fin t) : f ∈ maps t n := by
  induction n with
  | zero =>
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [maps]
    refine List.mem_flatMap.mpr ⟨f 0, List.mem_finRange _,
      List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp [cons]

private theorem distinct (n : Nat) : (maps t n).Nodup := by
  induction n with
  | zero => simp [maps]
  | succ n ih =>
    rw [maps]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro j _
      apply List.Pairwise.map _ _ ih
      intro f g ne e
      exact ne (funext fun i => by simpa [cons] using congrFun e i.succ)
    · apply List.Pairwise.imp _ (List.nodup_finRange _)
      intro a b ne x hx y hy e
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hy
      exact ne (by simpa [cons] using congrFun e 0)

def permutations (t : Nat) :=
  (maps t t).filter fun p => decide (Bijective p)

theorem permutations_spec (t : Nat) :
    (permutations t).Nodup ∧ ∀ p, p ∈ permutations t ↔ Bijective p :=
  ⟨List.Pairwise.filter _ (distinct _), fun p => by simp [permutations, full]⟩

def permanent (A : Matrix t) : Nat :=
  ((permutations t).map fun p =>
    ((List.finRange t).map fun i => (A i (p i)).toNat).prod).sum

private theorem product (f : Fin t → Bool) (xs : List (Fin t)) :
    (xs.map fun i => (f i).toNat).prod = (xs.all f).toNat := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : f i <;> simp [ih,h]

private theorem sum_bits {α : Type} (f : α → Bool) (xs : List α) :
    (xs.map fun x => (f x).toNat).sum = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : f i <;> simp [ih,h,Nat.add_comm]

/-- Every permutation contributes one or zero, according to its support. -/
theorem supported (A : Matrix t) :
    Count (fun p => Bijective p ∧ ∀ i, A i (p i) = true) (permanent A) := by
  let ok := fun p : Fin t → Fin t => (List.finRange t).all fun i => A i (p i)
  obtain ⟨nd,mem⟩ := permutations_spec t
  refine ⟨(permutations t).filter ok, List.Pairwise.filter _ nd, ?_, ?_⟩
  · rw [← sum_bits]
    unfold permanent
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    exact (product (fun i => A i (p i)) _).symm
  · intro p
    simp [ok,mem,List.all_eq_true,List.mem_finRange]

/-- Two-sided inverse labels obtained simply by indexing a list. -/
structure Labels (X : Type) (t : Nat) where
  atIndex : Fin t → X
  index : X → Fin t
  left : ∀ i, index (atIndex i) = i
  right : ∀ x, atIndex (index x) = x

variable {R C : Type} {G : Graph R C}

theorem labels {X : Type} (h : Count (fun _ : X => True) t) :
    Nonempty (Labels X t) := by
  obtain ⟨xs,nd,rfl,mem⟩ := h
  obtain ⟨index,hx⟩ := Classical.axiomOfChoice (r := fun x i => xs.get i = x)
    (fun x => List.mem_iff_get.mp ((mem x).mpr trivial))
  refine ⟨xs.get,index,fun i => ?_,hx⟩
  exact Fin.ext (nd.eq_of_getElem_eq (index (xs.get i)).isLt i.isLt (hx (xs.get i)))

variable (r : Labels R t) (c : Labels C t) (A : Matrix t)
    (ha : ∀ i j, A i j = true ↔ G (r.atIndex i) (c.atIndex j))

private def relation (p : Fin t → Fin t) : Graph R C :=
  fun x y => c.index y = p (r.index x)

include ha in
theorem permanent_spec : HasPermanent G (permanent A) := by
  apply (supported A).map (relation r c)
  · intro p q _ _ eq
    funext i
    have e : relation r c q (r.atIndex i) (c.atIndex (p i)) := by
      rw [← eq]
      simp [relation,r.left,c.left]
    simpa [relation,r.left,c.left] using e
  intro M
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Classical.axiomOfChoice
      (r := fun i j => M (r.atIndex i) (c.atIndex j)) (fun i => by
        obtain ⟨y,hy⟩ := h.row (r.atIndex i)
        exact ⟨c.index y,(hy _).mpr (c.right y)⟩)
    refine ⟨p,⟨⟨?_,?_⟩,fun i => (ha _ _).mpr (h.sub _ _ (hp i))⟩,?_⟩
    · intro i j e
      have eq := (h.col _).unique (hp i) (show M _ (c.atIndex (p i)) by rw [e]; exact hp j)
      simpa [r.left] using congrArg r.index eq
    · intro j
      obtain ⟨x,hx⟩ := h.col (c.atIndex j)
      have eq := (h.row _).unique (hp (r.index x)) ((hx _).mpr (r.right x))
      exact ⟨r.index x,by simpa [c.left] using congrArg c.index eq⟩
    · funext x y
      apply propext
      have he : M x (c.atIndex (p (r.index x))) := by simpa [r.right] using hp (r.index x)
      constructor
      · intro e
        change c.index y = _ at e
        rwa [← e,c.right] at he
      · intro hy
        simpa [relation,c.left] using congrArg c.index ((h.row x).unique hy he)
  · rintro ⟨p,⟨⟨inj,sur⟩,ok⟩,rfl⟩
    constructor
    · intro x y he
      change c.index y = _ at he
      simpa [← he,r.right,c.right] using (ha _ _).mp (ok (r.index x))
    · intro x
      refine ⟨c.atIndex (p (r.index x)),fun y => ⟨?_,?_⟩⟩
      · intro he
        exact (c.right y).symm.trans (congrArg c.atIndex he)
      · rintro rfl
        exact c.left _
    · intro y
      obtain ⟨i,hi⟩ := sur (c.index y)
      refine ⟨r.atIndex i,fun x => ⟨?_,?_⟩⟩
      · intro he
        exact (r.right x).symm.trans (congrArg r.atIndex (inj _ _ (he.symm.trans hi.symm)))
      · rintro rfl
        simp [relation,r.left,hi]

/-- Reindex a set of cells along the same labels. -/
theorem cells {P : R × C → Prop} {Q : Fin t × Fin t → Prop} {n : Nat}
    (h : Count P n) (eq : ∀ i j, Q (i,j) ↔ P (r.atIndex i,c.atIndex j)) :
    Count Q n := by
  apply h.map (fun x => (r.index x.1,c.index x.2))
  · rintro ⟨x,y⟩ ⟨z,w⟩ _ _ e
    simpa [r.right,c.right] using
      congrArg (fun a => (r.atIndex a.1,c.atIndex a.2)) e
  · rintro ⟨i,j⟩
    rw [eq]
    constructor
    · exact fun he => ⟨_,he,by simp [r.left,c.left]⟩
    · rintro ⟨⟨x,y⟩,he,e⟩
      cases e
      simpa [r.right,c.right] using he

/-- Side labels, the permanent and both cell counts all use one matrix. -/
theorem matrix_of_graph {N E : Nat} (h : Dense.Realizes G N t E) :
    ∃ B : Matrix t, permanent B = N ∧
      Count (fun e : Fin t × Fin t => B e.1 e.2 = true) E ∧
      Count (fun e : Fin t × Fin t => B e.1 e.2 = false) (t*t-E) := by
  classical
  obtain ⟨rows⟩ := labels h.rows
  obtain ⟨cols⟩ := labels h.cols
  let B : Matrix t := fun i j => decide (G (rows.atIndex i) (cols.atIndex j))
  refine ⟨B, Count.unique (permanent_spec rows cols B ?_) h.permanent,
    cells rows cols h.edges ?_, cells rows cols h.missing ?_⟩ <;> simp [B]

def factorial (s : Nat) : Nat := ((List.range s).map Nat.succ).prod

theorem factorial_eq (s : Nat) : (PathGap.fact s).toNat = factorial s := by
  have eq : PathGap.fact s = (factorial s : Int) := by
    induction s with
    | zero => rfl
    | succ k ih =>
      rw [PathGap.fact,ih]
      simp [factorial,List.range_succ,Int.mul_comm]
  rw [eq,Int.toNat_natCast]

/-- Theorem 4.1 in the matrix model. The two powers certify the floor
logarithm without any real arithmetic. The last bound is uniform in s. -/
theorem dense_matrix (N : Nat) (hn : 0 < N) :
    ∃ (s b t E : Nat) (B : Matrix t),
      0 < s ∧ N ≤ factorial s ∧ (∀ k, 0 < k → N ≤ factorial k → s ≤ k) ∧
      2^b ≤ s ∧ s < 2^(b+1) ∧
      permanent B = N ∧
      Count (fun e : Fin t × Fin t => B e.1 e.2 = true) E ∧
      Count (fun e : Fin t × Fin t => B e.1 e.2 = false) (t*t-E) ∧ E ≤ t*t ∧
      s ≤ t ∧ t ≤ s + 18*b ∧ t*t-E ≤ 39*b*t ∧ t*t-E ≤ 741*s*b := by
  obtain ⟨s,t,E,R,C,G,hs,h,lo,hi,miss⟩ := Dense.dense_realization N hn
  obtain ⟨B,p,o,z⟩ := matrix_of_graph h
  have floor := Nat.log2_self_le (Nat.ne_of_gt hs.pos)
  refine ⟨s,s.log2,t,E,B,hs.pos,by rw [← factorial_eq]; exact hs.covers,
    fun k hk he => hs.least k hk (by rwa [factorial_eq]),floor,Nat.lt_log2_self,
    p,o,z,h.capacity,lo,hi,miss,?_⟩
  have bound (b : Nat) : b < 2^b := by
    induction b with
    | zero => decide
    | succ b ih => rw [Nat.pow_succ]; omega
  have := bound s.log2
  calc
    t*t-E ≤ 39*s.log2*t := miss
    _ ≤ 39*s.log2*(19*s) := Nat.mul_le_mul_left _ (by omega)
    _ = 741*s*s.log2 := by
      rw [Nat.mul_comm 39, Nat.mul_assoc, ← Nat.mul_assoc 39,
        Nat.mul_comm s.log2]

#print Bijective
#print permanent
#print factorial
#check dense_matrix
#print axioms permutations_spec
#print axioms supported
#print axioms labels
#print axioms permanent_spec
#print axioms cells
#print axioms matrix_of_graph
#print axioms factorial_eq
#print axioms dense_matrix

end BinaryMatrix

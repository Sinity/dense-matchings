import Block
import Matching

/-!
Perfect matchings of a binary extension of a rectangular graph.
Rows and columns are labelled independently, starting at zero.
The new column with index k is z_(L-k), in the order of the stored list.
The correspondence is on valid records. An arbitrary tuple may contain
extra entries that cannot be observed by looking at graph vertices.

Based on the triangular array in Sinity, *Dense bipartite graphs with
exactly 2^n perfect matchings*. AI-assisted Lean formalization.
-/

namespace GraphRecord

open Powers Weights

abbrev Row (m L : Nat) := Fin m ⊕ Fin (L+1)
abbrev Col (m L : Nat) := Fin (m+1) ⊕ Fin L

/-- Only new rows of positive index can cross. A missing weight supplies
no edges. The weight specifies bits of a simple adjacency relation. -/
def graph (m L : Nat) (A : Nat → Nat → Prop) (ws : List Nat) :
    Graph (Row m L) (Col m L)
  | .inl r, .inl j => A r.val j.val
  | .inl _, .inr _ => False
  | .inr a, .inl j =>
    0 < a.val ∧ ∃ w, ws[j.val]? = some w ∧ w.testBit (a.val - 1) = true
  | .inr a, .inr k => a.val ≤ L - k.val

/-- Read the two lists in their respective directions. The remaining
edge joins the spare row to the deleted column. -/
def encode (m L : Nat) (t : Matching) : Graph (Row m L) (Col m L)
  | .inl r, .inl j => t.2.1[r.val]? = some j.val
  | .inl _, .inr _ => False
  | .inr a, .inl j => a.val = t.2.2.1 ∧ j.val = t.1
  | .inr a, .inr k => t.2.2.2[k.val]? = some a.val

private theorem countSum (p q : Nat) :
    Count (fun _ : Fin p ⊕ Fin q => True) (p + q) := by
  refine ⟨(List.finRange p).map Sum.inl ++ (List.finRange q).map Sum.inr, ?_, by simp, ?_⟩
  · rw [List.nodup_append]
    refine ⟨List.Pairwise.map _ (by simp) (List.nodup_finRange _),
            List.Pairwise.map _ (by simp) (List.nodup_finRange _), ?_⟩
    simp
  · rintro (a | b) <;> simp [List.mem_finRange]

theorem sideCounts (m L : Nat) :
    Count (fun _ : Row m L => True) (m+1+L) ∧
    Count (fun _ : Col m L => True) (m+1+L) :=
  ⟨by rw [show m+1+L = m+(L+1) by omega]; exact countSum _ _, countSum _ _⟩

variable {m L n i a : Nat} {xs : List Nat} {A : Nat → Nat → Prop} {ws : List Nat}

private theorem tail_length (h : (i :: xs).Perm (List.range (n+1))) :
    xs.length = n := by simpa using h.length_eq

private theorem head_lt (h : (i :: xs).Perm (List.range (n+1))) :
    i < n+1 := List.mem_range.mp (h.subset List.mem_cons_self)

private theorem entry (h : (i :: xs).Perm (List.range (n+1))) (k : Fin n) :
    ∃ j : Fin (n+1), ∀ j' : Fin (n+1), xs[k.val]? = some j'.val ↔ j' = j := by
  have hk : k.val < xs.length := by rw [tail_length h]; exact k.isLt
  have hj : xs[k.val] < n+1 :=
    List.mem_range.mp (h.subset (List.mem_cons_of_mem _ (List.getElem_mem hk)))
  refine ⟨⟨xs[k.val],hj⟩, fun j' => ?_⟩
  rw [List.getElem?_eq_getElem hk, Option.some.injEq, Fin.ext_iff]
  exact eq_comm

/-- Each label is either the head or occurs at a unique tail position. -/
private theorem locate (h : (i :: xs).Perm (List.range (n+1))) (j : Fin (n+1)) :
    (j.val = i ∧ ∀ k : Fin n, xs[k.val]? ≠ some j.val) ∨
    (j.val ≠ i ∧ ∃ k : Fin n, ∀ r : Fin n, xs[r.val]? = some j.val ↔ r = k) := by
  obtain ⟨miss,nd⟩ := List.nodup_cons.mp (h.symm.nodup List.nodup_range)
  by_cases e : j.val = i
  · exact .inl ⟨e, fun _ he => miss (e ▸ List.mem_of_getElem? he)⟩
  have hj := h.symm.subset (List.mem_range.mpr j.isLt)
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp ((List.mem_cons.mp hj).resolve_left e)
  have hl := (List.getElem?_eq_some_iff.mp hk).choose
  refine .inr ⟨e, ⟨k,by rw [← tail_length h]; exact hl⟩, fun r => ⟨fun hr => ?_, ?_⟩⟩
  · exact Fin.ext (nd.eq_of_getElem?_eq (by rw [tail_length h]; exact r.isLt)
      (hr.trans hk.symm))
  · rintro rfl
    exact hk

private theorem fits_iff :
    fits n xs ↔ xs.length = n ∧ ∀ k b, xs[k]? = some b → b ≤ n - k := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [fits]
  | succ n ih =>
    cases xs with
    | nil => simp [fits]
    | cons b bs =>
      rw [fits, ih, List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨hb,hl,hr⟩
        refine ⟨hl, ?_⟩
        rintro (_|k) c he
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at he
          exact he ▸ hb
        · simpa only [Nat.succ_sub_succ_eq_sub] using hr k c he
      · rintro ⟨hl,hb⟩
        exact ⟨hb 0 b rfl,hl,fun k c he => by
          simpa only [Nat.succ_sub_succ_eq_sub] using hb (k+1) c he⟩

private theorem bits_iff (ys : List Nat) :
    (∃ w, ws[i]? = some w ∧ edge w (a,ys) = true) ↔
      0 < a ∧ ∃ w, ws[i]? = some w ∧ w.testBit (a-1) = true := by
  cases a <;> simp [edge]

variable {x : List Nat} {s : State}

/-- Every valid record gives a spanning matching using only graph edges. -/
theorem encode_perfect (h : perfect m L A ws i x s) :
    Perfect (graph m L A ws) (encode m L (i,x,s)) := by
  rcases s with ⟨b,ys⟩
  obtain ⟨⟨hx,ha⟩,⟨hy,hf⟩,hw⟩ := h
  change (b :: ys).Perm (List.range (L+1)) at hy
  constructor
  · rintro (r | a) (j | k) he
    · exact ha _ _ he
    · exact False.elim he
    · change a.val = b ∧ j.val = i at he
      simp only [graph, he.1, he.2]
      exact (bits_iff ys).mp hw
    · exact (fits_iff.mp hf).2 _ _ he
  · rintro (r | a)
    · obtain ⟨j,hj⟩ := entry hx r
      refine ⟨.inl j, ?_⟩
      rintro (j' | k) <;> simp [encode,hj]
    · rcases locate hy a with ⟨e,miss⟩ | ⟨e,k,hk⟩
      · refine ⟨.inl ⟨i,head_lt hx⟩, ?_⟩
        rintro (j | k)
        · simp [encode,e,Fin.ext_iff]
        · simpa [encode] using miss k
      · refine ⟨.inr k, ?_⟩
        rintro (j | k') <;> simp [encode,e,hk]
  · rintro (j | k)
    · rcases locate hx j with ⟨e,miss⟩ | ⟨e,r,hr⟩
      · refine ⟨.inr ⟨b,head_lt hy⟩, ?_⟩
        rintro (r | a)
        · simpa [encode] using miss r
        · simp [encode,e,Fin.ext_iff]
      · refine ⟨.inl r, ?_⟩
        rintro (r' | a) <;> simp [encode,e,hr]
    · obtain ⟨a,ha'⟩ := entry hy k
      refine ⟨.inr a, ?_⟩
      rintro (r | a') <;> simp [encode,ha']

private theorem same_tail {j : Nat} {ys : List Nat}
    (h : (i :: xs).Perm (List.range (n+1))) (g : (j :: ys).Perm (List.range (n+1)))
    (e : ∀ (r : Fin n) (c : Fin (n+1)), xs[r.val]? = some c.val → ys[r.val]? = some c.val) :
    xs = ys := by
  refine List.ext_getElem ((tail_length h).trans (tail_length g).symm) ?_
  intro r hr hr'
  have hc : xs[r] < n+1 :=
    List.mem_range.mp (h.subset (List.mem_cons_of_mem _ (List.getElem_mem hr)))
  have he := e ⟨r,by rwa [← tail_length h]⟩ ⟨xs[r],hc⟩ (List.getElem?_eq_getElem hr)
  exact Option.some.inj (he.symm.trans (List.getElem?_eq_getElem hr'))

/-- The crossing fixes both heads. Equality on the two diagonal blocks
then fixes both tails, including their lengths. -/
theorem encode_injective {t u : Matching}
    (ht : perfect m L A ws t.1 t.2.1 t.2.2)
    (hu : perfect m L A ws u.1 u.2.1 u.2.2)
    (e : encode m L t = encode m L u) : t = u := by
  have hc : encode m L u (.inr ⟨t.2.2.1,head_lt ht.2.1.1⟩) (.inl ⟨t.1,head_lt ht.1.1⟩) :=
    e ▸ (show encode m L t _ _ from ⟨rfl,rfl⟩)
  have hx := same_tail ht.1.1 hu.1.1 (fun r j h =>
    show encode m L u (.inl r) (.inl j) from e ▸ h)
  have hy := same_tail ht.2.1.1 hu.2.1.1 (fun k a h =>
    show encode m L u (.inr a) (.inr k) from e ▸ h)
  exact Prod.ext hc.2 (Prod.ext hx (Prod.ext hc.1 hy))

/-- An injection into a set with one more label misses a label.
Prepending any such label gives a permutation by the same length bound. -/
private theorem complete (f : Fin n → Fin (n+1))
    (inj : ∀ r s, f r = f s → r = s) :
    ∃ j : Fin (n+1), (j.val :: List.ofFn (fun r => (f r).val)).Perm
      (List.range (n+1)) := by
  let xs := List.ofFn (fun r => (f r).val)
  have miss : ∃ j : Fin (n+1), j.val ∉ xs := by
    apply Classical.byContradiction
    intro hn
    have sub : List.range (n+1) ⊆ xs := by
      intro c hc
      exact Classical.byContradiction fun he => hn ⟨⟨c,List.mem_range.mp hc⟩,he⟩
    have le := List.nodup_range.length_le_of_subset sub
    simp [xs] at le
    omega
  obtain ⟨j,hj⟩ := miss
  have nd : (j.val :: xs).Nodup := by
    refine List.nodup_cons.mpr ⟨hj, List.nodup_iff_eq_of_getElem_eq.mpr ?_⟩
    intro r s hr hs e
    simp only [xs,List.getElem_ofFn] at e
    exact congrArg Fin.val (inj _ _ (Fin.ext e))
  have sub : (j.val :: xs) ⊆ List.range (n+1) := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_range.mpr j.isLt
    · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hc
      exact List.mem_range.mpr (f k).isLt
  refine ⟨j, (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr ?_⟩
  intro c
  refine ⟨fun h => sub h, fun hc => ?_⟩
  apply Classical.byContradiction
  intro hm
  have sub' : (c :: j.val :: xs) ⊆ List.range (n+1) := by
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · exact hc
    · exact sub h
  have le := (List.nodup_cons.mpr ⟨hm,nd⟩).length_le_of_subset sub'
  simp [xs] at le
  omega

variable {M : Graph (Row m L) (Col m L)}

/-- Read off the old rows and new columns. Both assignments are forced
into their own blocks because old-to-new edges do not exist. -/
private theorem assignments (h : Perfect (graph m L A ws) M) :
    (∃ f : Fin m → Fin (m+1), ∀ r, M (.inl r) (.inl (f r))) ∧
    (∃ g : Fin L → Fin (L+1), ∀ k, M (.inr (g k)) (.inr k)) := by
  constructor
  · apply Classical.axiomOfChoice (r := fun r j => M (.inl r) (.inl j))
    intro r
    obtain ⟨c,hc⟩ := h.row (.inl r)
    have he := (hc c).mpr rfl
    cases c with
    | inl j => exact ⟨j,he⟩
    | inr k => exact False.elim (h.sub _ _ he)
  · apply Classical.axiomOfChoice (r := fun k a => M (.inr a) (.inr k))
    intro k
    obtain ⟨r,hr⟩ := h.col (.inr k)
    have he := (hr r).mpr rfl
    cases r with
    | inl r => exact False.elim (h.sub _ _ he)
    | inr a => exact ⟨a,he⟩

/-- The omitted old column has to be matched. Its partner can be
neither an old row nor one already assigned to a new column. -/
private theorem crossing {f : Fin m → Fin (m+1)} {g : Fin L → Fin (L+1)}
    {j : Fin (m+1)} {b : Fin (L+1)} (h : Perfect (graph m L A ws) M)
    (hf : ∀ r, M (.inl r) (.inl (f r))) (hg : ∀ k, M (.inr (g k)) (.inr k))
    (hx : (j.val :: List.ofFn (fun r => (f r).val)).Perm (List.range (m+1)))
    (hy : (b.val :: List.ofFn (fun k => (g k).val)).Perm (List.range (L+1))) :
    M (.inr b) (.inl j) := by
  obtain ⟨r,hr⟩ := h.col (.inl j)
  have he := (hr r).mpr rfl
  cases r with
  | inl r =>
    have e := Sum.inl.inj ((h.row _).unique (hf r) he)
    exact False.elim ((List.nodup_cons.mp (hx.symm.nodup List.nodup_range)).1
      (List.mem_ofFn.mpr ⟨r,congrArg Fin.val e⟩))
  | inr a =>
    have mem := hy.symm.subset (List.mem_range.mpr a.isLt)
    rcases List.mem_cons.mp mem with e | mem
    · exact Fin.ext e ▸ he
    · obtain ⟨k,ek⟩ := List.mem_ofFn.mp mem
      have hk : M (.inr a) (.inr k) := Fin.ext ek ▸ hg k
      cases (h.row _).unique he hk

private theorem eq_of_sub {G F : Graph (Row m L) (Col m L)}
    (h : Perfect G M) (p : Perfect G F) (sub : ∀ r c, F r c → M r c) : F = M := by
  funext r c
  apply propext
  refine ⟨sub r c, fun he => ?_⟩
  obtain ⟨d,hd⟩ := p.row r
  exact (hd c).mpr ((h.row r).unique he (sub _ _ ((hd d).mpr rfl)))

/-- Every unrestricted perfect matching is represented. No assumption
about the number or location of crossing edges is used. -/
theorem encode_surjective (h : Perfect (graph m L A ws) M) :
    ∃ i x s, perfect m L A ws i x s ∧ encode m L (i,x,s) = M := by
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := assignments h
  obtain ⟨j,hx⟩ := complete f (by
    intro r r' e
    exact Sum.inl.inj ((h.col _).unique (hf r) (e.symm ▸ hf r')))
  obtain ⟨b,hy⟩ := complete g (by
    intro k k' e
    exact Sum.inr.inj ((h.row _).unique (hg k) (e.symm ▸ hg k')))
  have hc := crossing h hf hg hx hy
  let x := List.ofFn fun r => (f r).val
  let ys := List.ofFn fun k => (g k).val
  have hp : perfect m L A ws j.val x (b.val,ys) := by
    refine ⟨⟨hx,?_⟩,⟨hy,fits_iff.mpr ⟨List.length_ofFn,?_⟩⟩,(bits_iff ys).mpr (h.sub _ _ hc)⟩
    · intro r d he
      simp only [x,List.getElem?_ofFn] at he
      split at he
      next hr =>
        cases Option.some.inj he
        exact h.sub _ _ (hf ⟨r,hr⟩)
      · contradiction
    · intro k d he
      change ys[k]? = some d at he
      simp only [ys,List.getElem?_ofFn] at he
      split at he
      next hk =>
        cases Option.some.inj he
        exact h.sub _ _ (hg ⟨k,hk⟩)
      · contradiction
  refine ⟨j.val,x,(b.val,ys),hp,eq_of_sub h (encode_perfect hp) ?_⟩
  rintro (r | a) (c | k) he
  · simp [encode,x,Fin.val_inj,r.isLt] at he
    exact he ▸ hf r
  · exact False.elim he
  · simp [encode,Fin.val_inj] at he
    exact he.1.symm ▸ he.2.symm ▸ hc
  · simp [encode,ys,Fin.val_inj,k.isLt] at he
    exact he ▸ hg k

/-- The unique new-to-old edge in an ordinary perfect matching. -/
theorem single_crossing (h : Perfect (graph m L A ws) M) :
    ∃ (a : Fin (L+1)) (j : Fin (m+1)), ∀ b k, M (.inr b) (.inl k) ↔ b = a ∧ k = j := by
  obtain ⟨i,x,s,hp,rfl⟩ := encode_surjective h
  exact ⟨⟨s.1,head_lt hp.2.1.1⟩,⟨i,head_lt hp.1.1⟩,
    fun b k => by simp [encode,Fin.ext_iff]⟩

theorem perfect_iff :
    Perfect (graph m L A ws) M ↔
      ∃ t : Matching, perfect m L A ws t.1 t.2.1 t.2.2 ∧ encode m L t = M := by
  constructor
  · intro h
    obtain ⟨i,x,s,hp,e⟩ := encode_surjective h
    exact ⟨(i,x,s),hp,e⟩
  · rintro ⟨⟨i,x,s⟩,hp,rfl⟩
    exact encode_perfect hp

/-- Transfer a duplicate-free, exhaustive enumeration of records to
an enumeration of all perfect matching relations of the same length. -/
theorem hasPermanent {xs : List Matching} {N : Nat}
    (nd : xs.Nodup) (len : xs.length = N)
    (mem : ∀ i x s, (i,x,s) ∈ xs ↔ perfect m L A ws i x s) :
    HasPermanent (graph m L A ws) N := by
  have count : Count (fun t : Matching => perfect m L A ws t.1 t.2.1 t.2.2) N :=
    ⟨xs,nd,len,fun t => mem t.1 t.2.1 t.2.2⟩
  exact count.map (encode m L) (fun _ _ => encode_injective) (fun _ => perfect_iff)

/-- Old columns beyond the weight list are still present but have no
new neighbors. -/
theorem no_weight {j : Fin (m+1)} (hj : ws.length ≤ j.val) (b : Fin (L+1)) :
    ¬ graph m L A ws (.inr b) (.inl j) := by
  simp [graph,List.getElem?_eq_none hj]

/-- At width zero only the new row of index zero remains. -/
theorem zero_width (m : Nat) (A : Nat → Nat → Prop) (ws : List Nat) :
    HasPermanent (graph m 0 A ws) 0 := by
  refine ⟨[],by simp,rfl,fun M => iff_of_false (by simp) ?_⟩
  intro h
  obtain ⟨b,j,hc⟩ := single_crossing h
  have hb : 0 < b.val := (h.sub _ _ ((hc b j).mpr ⟨rfl,rfl⟩)).1
  omega

/-- With no old rows and a single weight the low L bits give the
entire permanent, even for an oversized weight. -/
theorem one_weight (L w : Nat) (A : Nat → Nat → Prop) :
    HasPermanent (graph 0 L A [w]) (w % 2^L) := by
  apply hasPermanent (xs := (extensions L w).map fun s => (0,[],s))
  · exact List.Pairwise.map _ (by simp) (List.Pairwise.filter _ (unique_states L))
  · rw [List.length_map, size_extensions]
  · intro i x s
    cases i with
    | zero =>
      cases x <;> simp [perfect,minor,List.range_succ,List.perm_singleton,extensions,mem_states]
    | succ i => simp [perfect]

-- Only column zero has a weight. Column one must still be covered.
example : HasPermanent (graph 1 1 (fun _ _ => True) [1]) 1 := by
  apply hasPermanent (xs := [(0,[1],1,[0])]) (by simp) rfl
  intro i x s
  cases i with
  | succ i => simp [perfect]
  | zero =>
    rw [perfect,minor,← mem_states]
    simp [states,replace,keep,List.range_succ,List.perm_singleton]
    intro _
    constructor
    · rintro rfl
      exact ⟨.inr rfl,rfl⟩
    · rintro ⟨rfl | rfl,he⟩
      · contradiction
      · rfl

#print axioms sideCounts
#print axioms encode_perfect
#print axioms encode_injective
#print axioms encode_surjective
#print axioms single_crossing
#print axioms perfect_iff
#print axioms hasPermanent
#print axioms no_weight
#print axioms zero_width
#print axioms one_weight

end GraphRecord

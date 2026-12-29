import Std

namespace Weights

/-- Successive partial sums, including the initial value. -/
def values (p : Nat) : List Nat → List Nat
  | [] => [p]
  | d :: ds => p :: values (p+d) ds

def cost (p prev : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => ((prev-1)/d)*p + cost (p+d) d ds

def dot (ws ps : List Nat) := (ws.zipWith (· * ·) ps).sum

/-- Carry is the number of copies already received from the left.
At the empty suffix the preceding gap must be one. -/
theorem exchange (ds : List Nat) (p prev carry r : Nat)
    (pos : ∀ d ∈ ds, 0 < d) (last : ds.getLast?.getD prev = 1)
    (hr : r < prev) :
    ∃ ws, ws.length = (values p ds).length ∧
      dot ws (values p ds) = carry*p + cost p prev ds + r := by
  induction ds generalizing p prev carry r with
  | nil =>
    simp at last
    have : r = 0 := by omega
    exact ⟨[carry], by simp [values], by simp [values, dot, cost, this]⟩
  | cons d ds ih =>
    have hd := pos d (by simp)
    have hl : ds.getLast?.getD d = 1 := by
      cases ds with
      | nil => simpa using last
      | cons a t => simpa [List.getLast?_eq_some_getLast] using last
    obtain ⟨ws, hw, he⟩ := ih (p+d) d (r/d) (r%d)
      (fun x hx => pos x (by simp [hx])) hl (Nat.mod_lt r hd)
    let c := (prev-1)/d
    have hc : r/d ≤ c := Nat.div_le_div_right (by omega)
    refine ⟨(carry + (c-r/d)) :: ws, by simp [values, hw], ?_⟩
    change (carry + (c-r/d))*p + dot ws (values (p+d) ds) =
      carry*p + (c*p + cost (p+d) d ds) + r
    rw [he, Nat.add_mul, Nat.mul_add]
    have h := congrArg (· * p) (Nat.sub_add_cancel hc)
    rw [Nat.add_mul] at h
    have hm := Nat.div_add_mod r d
    rw [Nat.mul_comm d] at hm
    omega

theorem bounded {m p : Nat} (hp : m ≤ p) (ds ws : List Nat)
    (hlen : ws.length = (values p ds).length) :
    ∀ w ∈ ws, w*m ≤ dot ws (values p ds) := by
  induction ds generalizing p ws with
  | nil =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa [values] using hlen)
    simpa [dot, values] using Nat.mul_le_mul_left a hp
  | cons d ds ih =>
    cases ws with
    | nil => simp [values] at hlen
    | cons a ws =>
      simp only [values, List.length_cons, Nat.succ.injEq] at hlen
      intro w hw
      change w*m ≤ a*p + dot ws (values (p+d) ds)
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Nat.le_add_right_of_le (Nat.mul_le_mul_left _ hp)
      · exact Nat.le_add_left_of_le (ih (p := p+d) (by omega) ws hlen w hw)

/-- The initial denomination and the positive differences encode p.
The last difference is one. All weights, including their maximum,
are bounded by the floor of N divided by the first denomination. -/
theorem represent (p : Nat) (ds : List Nat) (N : Nat) (hp : 0 < p)
    (pos : ∀ d ∈ ds, 0 < d) (last : ds.getLast? = some 1)
    (hN : cost p p ds ≤ N) :
    ∃ ws, ws.length = (values p ds).length ∧ dot ws (values p ds) = N ∧
      ∀ w ∈ ws, w ≤ N/p := by
  let x := N - cost p p ds
  obtain ⟨ws, hw, he⟩ := exchange ds p p (x/p) (x%p) pos
    (by simp [last]) (Nat.mod_lt x hp)
  have hn : dot ws (values p ds) = N := by
    have hm := Nat.div_add_mod x p
    rw [Nat.mul_comm p] at hm
    omega
  refine ⟨ws, hw, hn, fun w h => (Nat.le_div_iff_mul_le hp).mpr ?_⟩
  exact hn ▸ bounded (Nat.le_refl p) ds ws hw w h

theorem representInt (p : Nat) (ds : List Nat) (N : Int) (hp : 0 < p)
    (pos : ∀ d ∈ ds, 0 < d) (last : ds.getLast? = some 1)
    (hN : (cost p p ds : Int) ≤ N) :
    ∃ ws, ws.length = (values p ds).length ∧ (dot ws (values p ds) : Int) = N ∧
      ∀ w ∈ ws, w ≤ N.toNat/p := by
  obtain ⟨ws, hl, he, hb⟩ := represent p ds N.toNat hp pos last (by omega)
  exact ⟨ws, hl, by omega, hb⟩

example : cost 96 96 [19,1,1] = 2550 := by decide
example : dot [21,8,10,0] (values 96 [19,1,1]) = 4096 := by decide
example : cost 1 1 [1] = 0 := by decide

#print axioms represent
#print axioms representInt
end Weights

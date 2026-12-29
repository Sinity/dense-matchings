import Powers

/-! Specializations at the initial values and the change of construction. -/
open Powers
example : (witness 0).Realizes 1 0 := (all_powers 0).1
example : (witness 1).Realizes 2 1 := (all_powers 1).1
example : (witness 4).Realizes 5 4 := (all_powers 4).1
example : (witness 5).Realizes 5 5 := (all_powers 5).1
example : (witness 6).Realizes 6 6 := (all_powers 6).1
example : (witness 6).Ready := (all_powers 6).2 (by decide)
example (n : Nat) (h : HasPermanent seed n) : n = 32 := Count.unique h seed_count
example {R C : Type} (G : Graph R C) (c : C) (h : HasPermanent G 0) :
    HasPermanent (twin G c) 0 := twin_count c h

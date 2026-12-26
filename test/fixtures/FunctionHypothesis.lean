-- Recursion on `Ac` passes a function as induction hypothesis, and `sumdown` starts it at every number.
inductive Ac : Nat → Prop
  | mk (n : Nat) (h : (m : Nat) → n = m + 1 → Ac m) : Ac n

def ac (n : Nat) : Ac n :=
  Nat.rec (motive := Ac) (Ac.mk 0 (fun _ h => Nat.noConfusion h))
    (fun n ih => Ac.mk (n + 1) (fun m h => @Eq.rec Nat n (fun x _ => Ac x) ih m (congrArg Nat.pred h))) n

noncomputable def down (n : Nat) : Nat :=
  Ac.rec (motive := fun _ _ => Nat)
    (fun n _ ih => Nat.casesOn (motive := fun x => ((y : Nat) → x = y + 1 → Nat) → Nat) n (fun _ => 7)
      (fun k ih => ih k rfl) ih) (ac n)

noncomputable def sumdown (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add (Nat.sub (down k) 7) ih) n

theorem function_hypothesis : Nat.beq (sumdown 8000) 0 = true := by decide +kernel

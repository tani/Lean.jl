-- The recursor needs the constructor in the proof `isZero`, so the kernel unfolds a theorem.
inductive IsZero : Nat → Prop
  | mk (h : True) : IsZero 0

theorem isZero : IsZero 0 := .mk trivial

noncomputable def five (n : Nat) (h : IsZero n) : Nat := IsZero.rec (motive := fun _ _ => Nat) (fun _ => 5) h

theorem unfolds : five 0 isZero = 5 := by decide +kernel

-- The constructor's index is a parameter of this recursor in current Lean.
inductive IndexedProof : Nat → Prop
  | mk (n : Nat) (h : True) : IndexedProof n

theorem kernelWitness : IndexedProof 0 := .mk 0 trivial
noncomputable def five (n : Nat) (h : IndexedProof n) : Nat :=
  IndexedProof.rec (motive := fun _ => Nat) (fun _ => 5) h

theorem unfolds : five 0 kernelWitness = 5 := by decide +kernel

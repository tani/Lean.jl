-- A fixed index does not grant large elimination in the renovated kernel.
inductive FixedIndex : Nat → Prop
  | mk (h : True) : FixedIndex 0

theorem keepProof (h : FixedIndex 0) : True :=
  FixedIndex.rec (motive := fun _ _ => True) (fun h => h) h

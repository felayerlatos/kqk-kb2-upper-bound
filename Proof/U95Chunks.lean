import U95Ledger

namespace OMA.S_oeis_a225551.SolUpper95

/-- A small kernel reduction for each slice, with a structural proof that
the slices cover the whole table. No change to boards or winning rules. -/
theorem chunkJoin95 {α : Type} {xs : List α} {test : α → Bool} {i m : ℕ}
    (head : ((xs.drop i).take m).all test=true)
    (tail : (xs.drop (i+m)).all test=true) :
    (xs.drop i).all test=true := by
  have rest : ((xs.drop i).drop m).all test=true := by
    simpa [List.drop_drop,Nat.add_comm] using tail
  have joined : (((xs.drop i).take m) ++ ((xs.drop i).drop m)).all test=true := by
    simp only [List.all_append,head,rest] <;> rfl
  rwa [List.take_append_drop] at joined

#print axioms chunkJoin95
end OMA.S_oeis_a225551.SolUpper95

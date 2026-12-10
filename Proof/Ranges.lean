import Board
namespace OMA.S_oeis_a225551.TimedHandoff
def Valid (a b : ℕ) := ∀ i, a ≤ i → i < b → leafOK leaf Nleaf i=true
theorem fromRange {a b : ℕ}
    (receipt : (List.range (b-a)).all (fun j => leafOK leaf Nleaf (a+j))=true) : Valid a b := by
  simp only [List.all_eq_true,List.mem_range] at receipt
  intro i lo hi
  have h := receipt (i-a) (by omega)
  rwa [show a+(i-a)=i by omega] at h
theorem joinRanges {a b c : ℕ} (left : Valid a b) (right : Valid b c) : Valid a c := by
  intro i lo hi
  by_cases middle : i < b
  · exact left i lo middle
  · exact right i (by omega) hi
end OMA.S_oeis_a225551.TimedHandoff

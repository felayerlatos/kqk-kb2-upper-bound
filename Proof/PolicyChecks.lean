import Strategy
import Gate
namespace OMA.S_oeis_a225551.AlignedHandoff
set_option maxRecDepth 80000
set_option maxHeartbeats 0
private def Valid (a b : ℕ) := ∀ i, a ≤ i → i < b → certified row count i=true
private theorem fromRange {a b : ℕ} (receipt : (List.range (b-a)).all (fun j => certified row count (a+j))=true) : Valid a b := by
  simp only [List.all_eq_true,List.mem_range] at receipt
  intro i lo hi
  have h := receipt (i-a) (by omega)
  rwa [show a+(i-a)=i by omega] at h
private theorem joinRanges {a b c : ℕ} (l : Valid a b) (r : Valid b c) : Valid a c := by
  intro i lo hi
  by_cases m : i < b
  · exact l i lo m
  · exact r i (by omega) hi
private theorem part0 : Valid 0 12 := fromRange (by decide +kernel)
private theorem part12 : Valid 12 24 := fromRange (by decide +kernel)
private theorem part24 : Valid 24 36 := fromRange (by decide +kernel)
private theorem part36 : Valid 36 48 := fromRange (by decide +kernel)
private theorem part48 : Valid 48 60 := fromRange (by decide +kernel)
private theorem part60 : Valid 60 72 := fromRange (by decide +kernel)
private theorem part72 : Valid 72 84 := fromRange (by decide +kernel)
private theorem part84 : Valid 84 96 := fromRange (by decide +kernel)
private theorem part96 : Valid 96 108 := fromRange (by decide +kernel)
private theorem part108 : Valid 108 120 := fromRange (by decide +kernel)
private theorem part120 : Valid 120 132 := fromRange (by decide +kernel)
private theorem part132 : Valid 132 144 := fromRange (by decide +kernel)
private theorem part144 : Valid 144 156 := fromRange (by decide +kernel)
private theorem part156 : Valid 156 168 := fromRange (by decide +kernel)
private theorem part168 : Valid 168 180 := fromRange (by decide +kernel)
private theorem part180 : Valid 180 192 := fromRange (by decide +kernel)
private theorem part192 : Valid 192 204 := fromRange (by decide +kernel)
private theorem part204 : Valid 204 216 := fromRange (by decide +kernel)
private theorem part216 : Valid 216 228 := fromRange (by decide +kernel)
private theorem part228 : Valid 228 240 := fromRange (by decide +kernel)
private theorem part240 : Valid 240 252 := fromRange (by decide +kernel)
private theorem part252 : Valid 252 264 := fromRange (by decide +kernel)
private theorem part264 : Valid 264 276 := fromRange (by decide +kernel)
private theorem part276 : Valid 276 288 := fromRange (by decide +kernel)
private theorem part288 : Valid 288 300 := fromRange (by decide +kernel)
private theorem part300 : Valid 300 312 := fromRange (by decide +kernel)
private theorem part312 : Valid 312 324 := fromRange (by decide +kernel)
private theorem part324 : Valid 324 335 := fromRange (by decide +kernel)
theorem board_cert : ∀ i < count, certified row count i=true := by
  have h : Valid 0 count := (joinRanges (joinRanges (joinRanges (joinRanges part0 (joinRanges part12 part24)) (joinRanges (joinRanges part36 part48) (joinRanges part60 part72))) (joinRanges (joinRanges part84 (joinRanges part96 part108)) (joinRanges (joinRanges part120 part132) (joinRanges part144 part156)))) (joinRanges (joinRanges (joinRanges part168 (joinRanges part180 part192)) (joinRanges (joinRanges part204 part216) (joinRanges part228 part240))) (joinRanges (joinRanges part252 (joinRanges part264 part276)) (joinRanges (joinRanges part288 part300) (joinRanges part312 part324)))))
  intro i hi;exact h i (by omega) hi
theorem gate_cert : ∀ i < nKinds, gateOK row count (kind i)=true := by
  have h : (List.range nKinds).all (fun i => gateOK row count (kind i))=true := by decide +kernel
  simpa only [List.all_eq_true,List.mem_range] using h
#print axioms board_cert
#print axioms gate_cert
end OMA.S_oeis_a225551.AlignedHandoff

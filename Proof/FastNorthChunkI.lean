import FastNorthSlices
namespace OMA.S_oeis_a225551.NearWestTrial
set_option maxHeartbeats 0
set_option maxRecDepth 16000
theorem deepSliceI : deepNorthSlice 7 (-1)=true := by native_decide
#print axioms deepSliceI
end OMA.S_oeis_a225551.NearWestTrial

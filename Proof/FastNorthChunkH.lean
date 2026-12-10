import FastNorthSlices
namespace OMA.S_oeis_a225551.NearWestTrial
set_option maxHeartbeats 0
set_option maxRecDepth 16000
theorem deepSliceH : deepNorthSlice 7 (-2)=true := by native_decide
#print axioms deepSliceH
end OMA.S_oeis_a225551.NearWestTrial

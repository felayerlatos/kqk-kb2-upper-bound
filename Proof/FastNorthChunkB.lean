import FastNorthSlices
namespace OMA.S_oeis_a225551.NearWestTrial
set_option maxHeartbeats 0
set_option maxRecDepth 16000
theorem deepSliceB : deepNorthSlice 5 (-2)=true := by native_decide
#print axioms deepSliceB
end OMA.S_oeis_a225551.NearWestTrial

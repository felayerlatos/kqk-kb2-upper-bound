import FastNorthSlices
namespace OMA.S_oeis_a225551.NearWestTrial
set_option maxHeartbeats 0
set_option maxRecDepth 16000
theorem deepSliceA : deepNorthSlice 5 (-3)=true := by native_decide
#print axioms deepSliceA
end OMA.S_oeis_a225551.NearWestTrial

import FastNorthSlices
namespace OMA.S_oeis_a225551.NearWestTrial
set_option maxHeartbeats 0
set_option maxRecDepth 16000
theorem deepSliceJ : deepNorthSlice 8 (-1)=true := by native_decide
#print axioms deepSliceJ
end OMA.S_oeis_a225551.NearWestTrial

import FastNorthDeepPacked

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper110

def deepNorthSlice (g p : ℤ) : Bool :=
  ([-4,-3,-2,-1,0,1,2,3,4] : List ℤ).all fun j =>
    ([1,2,3,4,5,6,7,8,9,10] : List ℤ).all fun c =>
      decide (c=-p) || checkNorthChoice (j,g) p c (2*g-2) (selectDeep (j,g) p c)

end OMA.S_oeis_a225551.NearWestTrial

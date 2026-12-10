import KeeperResult
namespace OMA.S_oeis_a225551.SkewPursuit
open KnightRun TimedHandoff KeeperDescent
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
private theorem node0 : Claim (-4,1) (-1,-1) (-1,2) 4 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2290 (by decide +kernel)
private theorem node1 : Claim (-4,0) (-1,-1) (-1,2) 4 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2288 (by decide +kernel)
private theorem node2 : Claim (-3,1) (0,0) (-1,2) 3 := by
  apply play (-1,-1) (-1,2) [(-4,1),(-4,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node0
  · exact node1
theorem root0 : Claim (-3,1) (0,0) (-1,2) 3 := node2
private theorem node3 : Claim (0,-2) (0,0) (2,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3461 (by decide +kernel)
theorem root1 : Claim (0,-2) (0,0) (2,-1) 3 := node3
#print axioms root0
end OMA.S_oeis_a225551.SkewPursuit

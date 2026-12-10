import KeeperResult
namespace OMA.S_oeis_a225551.SquareCrossing
open KnightRun TimedHandoff KeeperDescent
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
private theorem node0 : Claim (-1,0) (1,2) (1,-1) 2 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2935 (by decide +kernel)
private theorem node1 : Claim (-3,0) (1,2) (1,-1) 2 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2881 (by decide +kernel)
private theorem node2 : Claim (-2,1) (1,2) (1,-1) 2 := by
  apply transpose
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 590 (by decide +kernel)
private theorem node3 : Claim (-3,1) (1,2) (1,-1) 2 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2896 (by decide +kernel)
private theorem node4 : Claim (-2,0) (1,2) (1,1) 1 := by
  apply play (1,2) (1,-1) [(-1,0),(-3,0),(-2,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node0
  · exact node1
  · exact node2
  · exact node3
private theorem node5 : Claim (1,-2) (0,1) (-3,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2459 (by decide +kernel)
private theorem node6 : Claim (-1,-2) (0,1) (-3,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2445 (by decide +kernel)
private theorem node7 : Claim (0,-1) (0,1) (-3,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2622 (by decide +kernel)
private theorem node8 : Claim (1,-1) (0,1) (-3,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2460 (by decide +kernel)
private theorem node9 : Claim (0,-2) (0,1) (1,1) 2 := by
  apply play (0,1) (-3,-3) [(1,-2),(-1,-2),(0,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node5
  · exact node6
  · exact node7
  · exact node8
private theorem node10 : Claim (0,-2) (0,1) (-3,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2448 (by decide +kernel)
private theorem node11 : Claim (-2,-1) (0,1) (-3,-3) 3 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2446 (by decide +kernel)
private theorem node12 : Claim (-1,-2) (0,1) (1,1) 2 := by
  apply play (0,1) (-3,-3) [(0,-2),(0,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node10
  · exact node7
  · exact node11
private theorem node13 : Claim (0,-1) (1,2) (1,1) 1 := by
  apply play (0,1) (1,1) [(0,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node9
  · exact node12
private theorem node14 : Claim (-1,-2) (0,1) (-3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 923 (by decide +kernel)
private theorem node15 : Claim (-2,-1) (0,1) (-3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2935 (by decide +kernel)
private theorem node16 : Claim (-2,-3) (0,1) (-3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2933 (by decide +kernel)
private theorem node17 : Claim (-1,-3) (0,1) (-3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2936 (by decide +kernel)
private theorem node18 : Claim (-2,-2) (1,2) (-3,1) 2 := by
  apply play (0,1) (-3,1) [(-1,-2),(-2,-1),(-2,-3),(-1,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node14
  · exact node15
  · exact node16
  · exact node17
private theorem node19 : Claim (0,-1) (1,1) (-3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2958 (by decide +kernel)
private theorem node20 : Claim (-2,-1) (1,1) (-3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2863 (by decide +kernel)
private theorem node21 : Claim (-1,0) (1,2) (-3,1) 2 := by
  apply play (1,1) (-3,1) [(0,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node19
  · exact node20
private theorem node22 : Claim (-2,-2) (0,1) (-3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2934 (by decide +kernel)
private theorem node23 : Claim (0,-1) (0,1) (-3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1838 (by decide +kernel)
private theorem node24 : Claim (0,-3) (0,1) (-3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2955 (by decide +kernel)
private theorem node25 : Claim (-1,-2) (1,2) (-3,1) 2 := by
  apply play (0,1) (-3,1) [(-2,-2),(-1,-3),(0,-1),(0,-3),(-2,-1),(-2,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node22
  · exact node17
  · exact node23
  · exact node24
  · exact node15
  · exact node16
private theorem node26 : Claim (-2,-1) (1,2) (1,1) 1 := by
  apply play (1,2) (-3,1) [(-2,-2),(-1,0),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node18
  · exact node21
  · exact node25
private theorem node27 : Claim (-1,0) (2,2) (1,1) 0 := by
  apply play (1,2) (1,1) [(-2,0),(0,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node4
  · exact node13
  · exact node26
theorem root0 : Claim (-1,0) (2,2) (1,1) 0 := node27
private theorem node28 : Claim (-3,1) (0,0) (0,2) 2 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3494 (by decide +kernel)
private theorem node29 : Claim (-3,0) (0,0) (0,2) 2 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3490 (by decide +kernel)
private theorem node30 : Claim (-2,1) (1,1) (0,2) 1 := by
  apply play (0,0) (0,2) [(-3,1),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node28
  · exact node29
theorem root1 : Claim (-2,1) (1,1) (0,2) 1 := node30
private theorem node31 : Claim (1,-2) (1,1) (-1,-3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2625 (by decide +kernel)
private theorem node32 : Claim (0,-1) (1,1) (2,0) 1 := by
  apply play (1,1) (-1,-3) [(1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node31
theorem root2 : Claim (0,-1) (1,1) (2,0) 1 := node32
#print axioms root0
end OMA.S_oeis_a225551.SquareCrossing

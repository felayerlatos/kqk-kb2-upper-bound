import KeeperBridge
namespace OMA.S_oeis_a225551.KeeperDescent
open KnightRun TimedHandoff
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
private theorem node0 : Claim (-2,-1) (2,1) (1,-2) 1 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2932 (by decide +kernel)
private theorem node1 : Claim (0,0) (2,1) (1,-2) 1 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2959 (by decide +kernel)
private theorem node2 : Claim (-2,0) (2,1) (1,-2) 1 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2957 (by decide +kernel)
private theorem node3 : Claim (-1,-1) (2,1) (1,2) 0 := by
  apply play (2,1) (1,-2) [(-2,-1),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node0
  · exact node1
  · exact node2
theorem exit0 : Claim (-1,-1) (2,1) (1,2) 0 := node3
private theorem node4 : Claim (-2,1) (1,0) (1,2) 1 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3494 (by decide +kernel)
private theorem node5 : Claim (-2,0) (1,0) (1,2) 1 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3490 (by decide +kernel)
private theorem node6 : Claim (-1,1) (2,1) (1,2) 0 := by
  apply play (1,0) (1,2) [(-2,1),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node4
  · exact node5
theorem exit1 : Claim (-1,1) (2,1) (1,2) 0 := node6
private theorem node7 : Claim (-1,-1) (2,1) (1,0) 1 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3463 (by decide +kernel)
private theorem node8 : Claim (0,-3) (2,1) (-1,0) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2897 (by decide +kernel)
private theorem node9 : Claim (1,-1) (2,1) (-1,0) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2930 (by decide +kernel)
private theorem node10 : Claim (1,-3) (2,1) (-1,0) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2927 (by decide +kernel)
private theorem node11 : Claim (0,-2) (2,1) (1,0) 1 := by
  apply play (2,1) (-1,0) [(0,-3),(1,-1),(1,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node8
  · exact node9
  · exact node10
private theorem node12 : Claim (0,-1) (2,1) (1,2) 0 := by
  apply play (2,1) (1,0) [(-1,-1),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node7
  · exact node11
theorem exit2 : Claim (0,-1) (2,1) (1,2) 0 := node12
private theorem node13 : Claim (-1,-2) (1,1) (-3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2931 (by decide +kernel)
private theorem node14 : Claim (-2,-1) (1,1) (-3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2863 (by decide +kernel)
private theorem node15 : Claim (-2,-3) (1,1) (-3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2862 (by decide +kernel)
private theorem node16 : Claim (-1,-3) (1,1) (-3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2879 (by decide +kernel)
private theorem node17 : Claim (-2,-2) (2,1) (-3,1) 2 := by
  apply play (1,1) (-3,1) [(-1,-2),(-2,-1),(-2,-3),(-1,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node13
  · exact node14
  · exact node15
  · exact node16
private theorem node18 : Claim (0,-1) (1,1) (-3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2958 (by decide +kernel)
private theorem node19 : Claim (-1,0) (2,1) (-3,1) 2 := by
  apply play (1,1) (-3,1) [(0,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node18
  · exact node14
private theorem node20 : Claim (-1,-3) (2,1) (-2,0) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1038 (by decide +kernel)
private theorem node21 : Claim (0,-1) (2,1) (-2,0) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3355 (by decide +kernel)
private theorem node22 : Claim (0,-3) (2,1) (-2,0) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3354 (by decide +kernel)
private theorem node23 : Claim (-1,-2) (2,1) (-3,1) 2 := by
  apply play (2,1) (-2,0) [(-1,-3),(0,-1),(0,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node20
  · exact node21
  · exact node22
private theorem node24 : Claim (-2,-1) (2,1) (-3,2) 1 := by
  apply play (2,1) (-3,1) [(-2,-2),(-1,0),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node17
  · exact node19
  · exact node23
private theorem node25 : Claim (-2,0) (1,0) (-3,2) 2 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1773 (by decide +kernel)
private theorem node26 : Claim (-1,1) (2,1) (-3,2) 1 := by
  apply play (1,0) (-3,2) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node25
private theorem node27 : Claim (-1,-2) (2,1) (-2,1) 2 := by
  apply play (2,1) (-2,0) [(-1,-3),(0,-1),(0,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node20
  · exact node21
  · exact node22
private theorem node28 : Claim (0,-1) (2,1) (-1,2) 3 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 591 (by decide +kernel)
private theorem node29 : Claim (1,-1) (2,1) (-1,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2078 (by decide +kernel)
private theorem node30 : Claim (0,0) (2,1) (-2,1) 2 := by
  apply play (2,1) (-1,2) [(0,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node28
  · exact node29
private theorem node31 : Claim (0,-2) (2,1) (-2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2931 (by decide +kernel)
private theorem node32 : Claim (-1,-1) (2,1) (-3,2) 1 := by
  apply play (2,1) (-2,1) [(-1,-2),(0,0),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node27
  · exact node30
  · exact node31
private theorem node33 : Claim (-2,0) (2,1) (1,2) 0 := by
  apply play (2,1) (-3,2) [(-2,-1),(-1,1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node24
  · exact node26
  · exact node32
theorem exit3 : Claim (-2,0) (2,1) (1,2) 0 := node33
private theorem node34 : Claim (-2,3) (1,2) (2,4) 5 := by
  apply transpose
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1400 (by decide +kernel)
private theorem node35 : Claim (-1,2) (1,2) (2,4) 5 := by
  apply transpose
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1404 (by decide +kernel)
private theorem node36 : Claim (-2,2) (1,2) (2,4) 5 := by
  apply transpose
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1398 (by decide +kernel)
private theorem node37 : Claim (-1,3) (1,2) (-2,0) 4 := by
  apply play (1,2) (2,4) [(-2,3),(-1,2),(-2,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node34
  · exact node35
  · exact node36
private theorem node38 : Claim (-1,2) (2,1) (-2,0) 3 := by
  apply play (1,2) (-2,0) [(-1,3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node37
private theorem node39 : Claim (0,1) (2,1) (-3,0) 2 := by
  apply play (2,1) (-2,0) [(-1,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node38
private theorem node40 : Claim (-2,1) (1,1) (-3,3) 4 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1773 (by decide +kernel)
private theorem node41 : Claim (-1,2) (2,1) (-3,3) 3 := by
  apply play (1,1) (-3,3) [(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node40
private theorem node42 : Claim (-1,-1) (1,0) (-2,2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2554 (by decide +kernel)
private theorem node43 : Claim (-1,0) (2,1) (-2,2) 4 := by
  apply play (1,0) (-2,2) [(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node42
private theorem node44 : Claim (0,1) (2,1) (-3,3) 3 := by
  apply play (2,1) (-2,2) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node43
private theorem node45 : Claim (0,2) (2,1) (-3,0) 2 := by
  apply play (2,1) (-3,3) [(-1,2),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node41
  · exact node44
private theorem node46 : Claim (-2,5) (0,2) (-1,2) 5 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2283 (by decide +kernel)
private theorem node47 : Claim (-3,5) (0,2) (-1,2) 5 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2357 (by decide +kernel)
private theorem node48 : Claim (-3,3) (0,2) (-1,2) 5 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 164 (by decide +kernel)
private theorem node49 : Claim (-2,4) (0,2) (-3,0) 4 := by
  apply play (0,2) (-1,2) [(-2,5),(-3,5),(-3,3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node46
  · exact node47
  · exact node48
private theorem node50 : Claim (-2,2) (0,2) (-3,0) 4 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2349 (by decide +kernel)
private theorem node51 : Claim (-1,4) (0,2) (-3,0) 4 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2369 (by decide +kernel)
private theorem node52 : Claim (-2,3) (1,1) (-3,0) 3 := by
  apply play (0,2) (-3,0) [(-2,4),(-2,2),(-1,4)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node49
  · exact node50
  · exact node51
private theorem node53 : Claim (-1,3) (1,1) (-3,0) 3 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2371 (by decide +kernel)
private theorem node54 : Claim (-2,2) (1,2) (-3,0) 4 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 727 (by decide +kernel)
private theorem node55 : Claim (-1,1) (1,1) (-3,0) 3 := by
  apply play (1,2) (-3,0) [(-2,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node54
private theorem node56 : Claim (-2,2) (2,1) (-3,0) 2 := by
  apply play (1,1) (-3,0) [(-2,3),(-1,3),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node52
  · exact node53
  · exact node55
private theorem node57 : Claim (-1,1) (2,1) (-3,-2) 1 := by
  apply play (2,1) (-3,0) [(0,1),(0,2),(-2,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node39
  · exact node45
  · exact node56
private theorem node58 : Claim (-2,1) (1,0) (-3,-1) 5 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3460 (by decide +kernel)
private theorem node59 : Claim (-1,0) (1,0) (-3,3) 4 := by
  apply play (1,0) (-3,-1) [(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node58
private theorem node60 : Claim (-2,0) (0,1) (-3,3) 5 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1772 (by decide +kernel)
private theorem node61 : Claim (-2,1) (1,0) (-3,3) 4 := by
  apply play (0,1) (-3,3) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node60
private theorem node62 : Claim (-2,0) (1,0) (-3,-3) 5 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2448 (by decide +kernel)
private theorem node63 : Claim (-1,0) (1,0) (-3,-3) 5 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2622 (by decide +kernel)
private theorem node64 : Claim (-1,-2) (1,0) (-3,-3) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2446 (by decide +kernel)
private theorem node65 : Claim (-2,-1) (1,0) (-3,3) 4 := by
  apply play (1,0) (-3,-3) [(-2,0),(-1,0),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node62
  · exact node63
  · exact node64
private theorem node66 : Claim (-2,0) (1,0) (-3,-2) 5 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2989 (by decide +kernel)
private theorem node67 : Claim (-1,-1) (1,0) (-3,3) 4 := by
  apply play (1,0) (-3,-2) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node66
private theorem node68 : Claim (-2,0) (2,1) (-3,3) 3 := by
  apply play (1,0) (-3,3) [(-1,0),(-2,1),(-2,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node59
  · exact node61
  · exact node65
  · exact node67
private theorem node69 : Claim (0,-1) (1,1) (-2,2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2078 (by decide +kernel)
private theorem node70 : Claim (-1,0) (1,1) (-2,2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2555 (by decide +kernel)
private theorem node71 : Claim (-1,-2) (1,1) (-2,2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2547 (by decide +kernel)
private theorem node72 : Claim (0,-2) (1,1) (-2,2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1105 (by decide +kernel)
private theorem node73 : Claim (-1,-1) (2,1) (-2,2) 4 := by
  apply play (1,1) (-2,2) [(0,-1),(-1,0),(-1,-2),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node69
  · exact node70
  · exact node71
  · exact node72
private theorem node74 : Claim (-1,0) (2,0) (-2,2) 5 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1793 (by decide +kernel)
private theorem node75 : Claim (0,1) (2,1) (-2,2) 4 := by
  apply play (2,0) (-2,2) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node74
private theorem node76 : Claim (0,-2) (2,1) (-1,1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1970 (by decide +kernel)
private theorem node77 : Claim (1,-2) (2,1) (-1,1) 5 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 590 (by decide +kernel)
private theorem node78 : Claim (0,-1) (2,1) (-2,2) 4 := by
  apply play (2,1) (-1,1) [(0,-2),(1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node76
  · exact node77
private theorem node79 : Claim (-1,0) (2,1) (-3,3) 3 := by
  apply play (2,1) (-2,2) [(-1,-1),(0,1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node73
  · exact node75
  · exact node78
private theorem node80 : Claim (-2,1) (2,1) (-3,4) 2 := by
  apply play (2,1) (-3,3) [(-2,0),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node68
  · exact node41
  · exact node79
private theorem node81 : Claim (-2,2) (1,2) (-3,4) 3 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2651 (by decide +kernel)
private theorem node82 : Claim (-1,3) (2,1) (-3,4) 2 := by
  apply play (1,2) (-3,4) [(-2,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node81
private theorem node83 : Claim (0,1) (2,1) (-3,2) 3 := by
  apply play (2,1) (-2,2) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node43
private theorem node84 : Claim (1,-1) (2,1) (-2,1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2958 (by decide +kernel)
private theorem node85 : Claim (-1,-1) (2,1) (-2,1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2863 (by decide +kernel)
private theorem node86 : Claim (0,0) (2,1) (-3,2) 3 := by
  apply play (2,1) (-2,1) [(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node84
  · exact node85
private theorem node87 : Claim (-2,-1) (1,0) (-3,2) 4 := by
  apply play (1,0) (-3,-3) [(-2,0),(-1,0),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node62
  · exact node63
  · exact node64
private theorem node88 : Claim (-2,1) (1,0) (1,2) 5 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3494 (by decide +kernel)
private theorem node89 : Claim (-2,0) (1,0) (1,2) 5 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3490 (by decide +kernel)
private theorem node90 : Claim (-1,1) (1,0) (-3,2) 4 := by
  apply play (1,0) (1,2) [(-2,1),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node88
  · exact node89
private theorem node91 : Claim (-1,-1) (1,0) (-3,2) 4 := by
  apply play (1,0) (-3,-2) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node66
private theorem node92 : Claim (-2,0) (2,1) (-3,2) 3 := by
  apply play (1,0) (-3,2) [(-2,-1),(-1,1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node87
  · exact node90
  · exact node91
private theorem node93 : Claim (-1,1) (2,1) (-3,4) 2 := by
  apply play (2,1) (-3,2) [(0,1),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node83
  · exact node86
  · exact node92
private theorem node94 : Claim (-2,2) (2,1) (-3,-2) 1 := by
  apply play (2,1) (-3,4) [(-2,1),(-1,3),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node80
  · exact node82
  · exact node93
private theorem node95 : Claim (-3,3) (0,1) (-1,2) 5 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2217 (by decide +kernel)
private theorem node96 : Claim (-2,4) (0,1) (-1,2) 5 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3110 (by decide +kernel)
private theorem node97 : Claim (-2,3) (0,1) (-3,0) 4 := by
  apply play (0,1) (-1,2) [(-3,3),(-2,4)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node95
  · exact node96
private theorem node98 : Claim (-2,3) (0,1) (1,4) 5 := by
  apply transpose
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1292 (by decide +kernel)
private theorem node99 : Claim (-2,2) (0,1) (1,4) 5 := by
  apply transpose
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1285 (by decide +kernel)
private theorem node100 : Claim (-1,3) (0,1) (-3,0) 4 := by
  apply play (0,1) (1,4) [(-2,3),(-2,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node98
  · exact node99
private theorem node101 : Claim (-2,2) (0,1) (-3,-2) 3 := by
  apply play (0,1) (-3,0) [(-2,3),(-1,3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node97
  · exact node100
private theorem node102 : Claim (-2,0) (0,1) (-3,-2) 3 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2391 (by decide +kernel)
private theorem node103 : Claim (-2,1) (1,0) (-3,-2) 2 := by
  apply play (0,1) (-3,-2) [(-2,2),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node101
  · exact node102
private theorem node104 : Claim (-2,0) (1,0) (-3,2) 3 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1773 (by decide +kernel)
private theorem node105 : Claim (-1,1) (1,0) (-3,-2) 2 := by
  apply play (1,0) (-3,2) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node104
private theorem node106 : Claim (-2,0) (1,-1) (-3,-2) 3 := by
  apply transpose
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3460 (by decide +kernel)
private theorem node107 : Claim (-1,-1) (1,0) (-3,-2) 2 := by
  apply play (1,-1) (-3,-2) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node106
private theorem node108 : Claim (-2,0) (2,1) (-3,-2) 1 := by
  apply play (1,0) (-3,-2) [(-2,1),(-1,1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node103
  · exact node105
  · exact node107
private theorem node109 : Claim (-1,0) (1,1) (-2,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2079 (by decide +kernel)
private theorem node110 : Claim (-1,1) (2,1) (-2,3) 3 := by
  apply play (1,1) (-2,3) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node109
private theorem node111 : Claim (0,2) (2,1) (-3,3) 2 := by
  apply play (2,1) (-2,3) [(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node110
private theorem node112 : Claim (-1,-1) (1,0) (-2,2) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2554 (by decide +kernel)
private theorem node113 : Claim (-1,0) (2,1) (-2,2) 3 := by
  apply play (1,0) (-2,2) [(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node112
private theorem node114 : Claim (0,1) (2,1) (-3,3) 2 := by
  apply play (2,1) (-2,2) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node113
private theorem node115 : Claim (-2,1) (0,0) (-3,3) 4 := by
  apply play (0,1) (-3,3) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node60
private theorem node116 : Claim (-2,-2) (0,0) (-3,1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2551 (by decide +kernel)
private theorem node117 : Claim (-1,-2) (0,0) (-3,1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2078 (by decide +kernel)
private theorem node118 : Claim (-2,-1) (0,0) (-3,3) 4 := by
  apply play (0,0) (-3,1) [(-2,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node116
  · exact node117
private theorem node119 : Claim (-2,0) (1,0) (-3,3) 3 := by
  apply play (0,0) (-3,3) [(-2,1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node115
  · exact node118
private theorem node120 : Claim (-1,2) (1,0) (-3,3) 3 := by
  apply play (1,1) (-3,3) [(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node40
private theorem node121 : Claim (-2,-2) (0,-1) (-3,1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2554 (by decide +kernel)
private theorem node122 : Claim (-2,-1) (1,0) (-3,1) 4 := by
  apply play (0,-1) (-3,1) [(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node121
private theorem node123 : Claim (-1,0) (1,0) (-3,3) 3 := by
  apply play (1,0) (-3,1) [(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node122
private theorem node124 : Claim (-2,1) (2,1) (-3,3) 2 := by
  apply play (1,0) (-3,3) [(-2,0),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node119
  · exact node120
  · exact node123
private theorem node125 : Claim (-1,2) (2,1) (-3,-2) 1 := by
  apply play (2,1) (-3,3) [(0,2),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node111
  · exact node114
  · exact node124
private theorem node126 : Claim (-2,1) (2,1) (1,2) 0 := by
  apply play (2,1) (-3,-2) [(-1,1),(-2,2),(-2,0),(-1,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node57
  · exact node94
  · exact node108
  · exact node125
theorem exit4 : Claim (-2,1) (2,1) (1,2) 0 := node126
private theorem node127 : Claim (0,-1) (2,1) (-1,2) 1 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 591 (by decide +kernel)
private theorem node128 : Claim (1,-1) (2,1) (-1,2) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2078 (by decide +kernel)
private theorem node129 : Claim (0,0) (2,1) (1,2) 0 := by
  apply play (2,1) (-1,2) [(0,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node127
  · exact node128
theorem exit5 : Claim (0,0) (2,1) (1,2) 0 := node129
#print axioms exit4
end OMA.S_oeis_a225551.KeeperDescent

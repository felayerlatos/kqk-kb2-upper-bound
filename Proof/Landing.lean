import LandingBase
namespace OMA.S_oeis_a225551.SkewPursuit
open KnightRun TimedHandoff KeeperDescent
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
private theorem node0 : Local (0,0) (-3,0) (1,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1577 (by decide +kernel)
private theorem node1 : Local (-1,2) (-3,0) (1,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1571 (by decide +kernel)
private theorem node2 : Local (-1,0) (-3,0) (1,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1570 (by decide +kernel)
private theorem node3 : Local (0,1) (-3,0) (1,-1) 1 := by
  apply move (-3,0) (1,3) [(0,0),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node0
  · exact node1
  · exact node2
private theorem node4 : Local (-1,0) (-3,0) (2,-1) 0 := by
  apply move (-3,0) (1,-1) [(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node3
private theorem node5 : Local (1,-1) (-3,0) (2,2) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1563 (by decide +kernel)
private theorem node6 : Local (0,1) (-3,0) (2,2) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1227 (by decide +kernel)
private theorem node7 : Local (0,-1) (-3,0) (2,2) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1539 (by decide +kernel)
private theorem node8 : Local (1,0) (-3,0) (2,3) 1 := by
  apply move (-3,0) (2,2) [(1,-1),(0,1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node5
  · exact node6
  · exact node7
private theorem node9 : Local (1,1) (-2,1) (2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node10 : Local (0,2) (-3,0) (2,3) 1 := by
  apply move (-2,1) (2,3) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node9
private theorem node11 : Local (0,-1) (-3,0) (1,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2317 (by decide +kernel)
private theorem node12 : Local (-1,1) (-3,0) (1,2) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1573 (by decide +kernel)
private theorem node13 : Local (-1,-1) (-3,0) (1,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1882 (by decide +kernel)
private theorem node14 : Local (0,0) (-3,0) (2,3) 1 := by
  apply move (-3,0) (1,2) [(0,-1),(-1,1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node11
  · exact node12
  · exact node13
private theorem node15 : Local (1,1) (-3,0) (2,-1) 0 := by
  apply move (-3,0) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node8
  · exact node10
  · exact node14
private theorem node16 : Local (0,1) (-3,0) (2,2) 1 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1227 (by decide +kernel)
private theorem node17 : Local (-1,0) (-3,0) (2,2) 1 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1474 (by decide +kernel)
private theorem node18 : Local (-1,1) (-3,0) (2,-1) 0 := by
  apply move (-3,0) (2,2) [(0,1),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node16
  · exact node17
private theorem p0 : Post (-3,0) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node4
  · exact node15
  · exact node18
private theorem node19 : Local (0,0) (-2,2) (2,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node20 : Local (-2,0) (-2,2) (2,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 33 (by decide +kernel)
private theorem node21 : Local (-1,0) (-3,1) (2,-1) 0 := by
  apply move (-2,2) (2,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node19
  · exact node20
private theorem node22 : Local (1,0) (-3,1) (2,3) 1 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1563 (by decide +kernel)
private theorem node23 : Local (0,2) (-3,1) (2,3) 1 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1227 (by decide +kernel)
private theorem node24 : Local (0,0) (-3,1) (2,3) 1 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1539 (by decide +kernel)
private theorem node25 : Local (1,1) (-3,1) (2,-1) 0 := by
  apply move (-3,1) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node22
  · exact node23
  · exact node24
private theorem node26 : Local (0,1) (-3,1) (2,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node27 : Local (-1,0) (-3,1) (2,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node28 : Local (-1,1) (-3,1) (2,-1) 0 := by
  apply move (-3,1) (2,2) [(0,1),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node26
  · exact node27
private theorem p1 : Post (-3,1) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node21
  · exact node25
  · exact node28
private theorem node29 : Local (-1,0) (-3,2) (2,-1) 0 := by
  apply move (-2,2) (2,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node19
  · exact node20
private theorem node30 : Local (1,0) (-3,2) (2,3) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1885 (by decide +kernel)
private theorem node31 : Local (0,2) (-3,2) (2,3) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node32 : Local (0,0) (-3,2) (2,3) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1880 (by decide +kernel)
private theorem node33 : Local (1,1) (-3,2) (2,-1) 0 := by
  apply move (-3,2) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node30
  · exact node31
  · exact node32
private theorem node34 : Local (0,1) (-3,2) (2,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2303 (by decide +kernel)
private theorem node35 : Local (-1,0) (-3,2) (2,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 183 (by decide +kernel)
private theorem node36 : Local (-2,0) (-3,2) (2,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 182 (by decide +kernel)
private theorem node37 : Local (-1,1) (-3,2) (2,-1) 0 := by
  apply move (-3,2) (2,2) [(0,1),(-1,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node34
  · exact node35
  · exact node36
private theorem p2 : Post (-3,2) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node29
  · exact node33
  · exact node37
private theorem node38 : Local (-1,0) (-3,3) (2,-1) 0 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2781 (by decide +kernel)
private theorem node39 : Local (1,0) (-3,3) (2,3) 1 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1513 (by decide +kernel)
private theorem node40 : Local (0,2) (-3,3) (2,3) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2303 (by decide +kernel)
private theorem node41 : Local (0,0) (-3,3) (2,3) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2302 (by decide +kernel)
private theorem node42 : Local (1,1) (-3,3) (2,-1) 0 := by
  apply move (-3,3) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node39
  · exact node40
  · exact node41
private theorem node43 : Local (-1,1) (-3,3) (2,-1) 0 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2782 (by decide +kernel)
private theorem p3 : Post (-3,3) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node38
  · exact node42
  · exact node43
private theorem node44 : Local (-1,0) (-3,3) (2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1338 (by decide +kernel)
private theorem node45 : Local (1,-1) (-3,3) (2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1339 (by decide +kernel)
private theorem node46 : Local (-1,-1) (-3,3) (2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1337 (by decide +kernel)
private theorem node47 : Local (0,0) (-3,3) (2,-1) 1 := by
  apply move (-3,3) (2,1) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node44
  · exact node45
  · exact node46
private theorem node48 : Local (-3,0) (-3,3) (0,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 306 (by decide +kernel)
private theorem node49 : Local (-1,1) (-3,3) (0,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 141 (by decide +kernel)
private theorem node50 : Local (-3,1) (-3,3) (0,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 140 (by decide +kernel)
private theorem node51 : Local (-2,0) (-3,3) (2,-1) 1 := by
  apply move (-3,3) (0,-1) [(-3,0),(-1,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node48
  · exact node49
  · exact node50
private theorem node52 : Local (-1,0) (-3,3) (-2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2202 (by decide +kernel)
private theorem node53 : Local (0,2) (-3,3) (-2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2216 (by decide +kernel)
private theorem node54 : Local (0,0) (-3,3) (-2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2207 (by decide +kernel)
private theorem node55 : Local (-1,1) (-3,3) (2,-1) 1 := by
  apply move (-3,3) (-2,3) [(-1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node52
  · exact node53
  · exact node54
private theorem node56 : Local (-3,0) (-3,3) (-1,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3131 (by decide +kernel)
private theorem node57 : Local (-2,1) (-3,3) (2,-1) 1 := by
  apply move (-3,3) (-1,-1) [(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node56
private theorem node58 : Local (-1,0) (-3,4) (2,-1) 0 := by
  apply move (-3,3) (2,-1) [(0,0),(-2,0),(-1,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node47
  · exact node51
  · exact node55
  · exact node57
private theorem node59 : Local (1,1) (-2,3) (2,4) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2210 (by decide +kernel)
private theorem node60 : Local (0,3) (-2,3) (2,4) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2208 (by decide +kernel)
private theorem node61 : Local (0,1) (-2,3) (2,4) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1366 (by decide +kernel)
private theorem node62 : Local (1,2) (-2,3) (2,-1) 1 := by
  apply move (-2,3) (2,4) [(1,1),(0,3),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node59
  · exact node60
  · exact node61
private theorem node63 : Local (1,1) (-2,3) (2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1741 (by decide +kernel)
private theorem node64 : Local (-1,1) (-2,3) (2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1802 (by decide +kernel)
private theorem node65 : Local (0,2) (-2,3) (2,-1) 1 := by
  apply move (-2,3) (2,3) [(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node63
  · exact node64
private theorem node66 : Local (0,0) (-2,3) (2,-1) 1 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1054 (by decide +kernel)
private theorem node67 : Local (1,1) (-3,4) (2,-1) 0 := by
  apply move (-2,3) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node62
  · exact node65
  · exact node66
private theorem node68 : Local (-1,0) (-3,3) (2,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2781 (by decide +kernel)
private theorem node69 : Local (1,2) (-3,3) (-2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2339 (by decide +kernel)
private theorem node70 : Local (1,1) (-3,3) (-2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2306 (by decide +kernel)
private theorem node71 : Local (-1,1) (-3,3) (-2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2291 (by decide +kernel)
private theorem node72 : Local (0,2) (-3,3) (2,-1) 1 := by
  apply move (-3,3) (-2,3) [(1,2),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node69
  · exact node70
  · exact node71
private theorem node73 : Local (-1,1) (-3,4) (2,-1) 0 := by
  apply move (-3,3) (2,-1) [(-2,1),(-1,0),(0,2),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node57
  · exact node68
  · exact node72
  · exact node47
  · exact node51
private theorem p4 : Post (-3,4) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node58
  · exact node67
  · exact node73
private theorem node74 : Local (1,0) (-2,0) (2,3) 3 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1577 (by decide +kernel)
private theorem node75 : Local (0,2) (-2,0) (2,3) 3 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1571 (by decide +kernel)
private theorem node76 : Local (0,0) (-2,0) (2,3) 3 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1570 (by decide +kernel)
private theorem node77 : Local (1,1) (-2,0) (2,-1) 2 := by
  apply move (-2,0) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node74
  · exact node75
  · exact node76
private theorem node78 : Local (0,0) (-3,0) (2,-1) 1 := by
  apply move (-2,0) (2,-1) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node77
private theorem node79 : Local (-1,0) (-3,0) (2,2) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1474 (by decide +kernel)
private theorem node80 : Local (-1,1) (-3,0) (2,-1) 1 := by
  apply move (-3,0) (2,2) [(0,1),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node6
  · exact node79
private theorem node81 : Local (-1,0) (-4,0) (2,-1) 0 := by
  apply move (-3,0) (2,-1) [(0,0),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node78
  · exact node80
private theorem node82 : Local (1,0) (-3,1) (2,3) 3 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1563 (by decide +kernel)
private theorem node83 : Local (0,2) (-3,1) (2,3) 3 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1227 (by decide +kernel)
private theorem node84 : Local (0,0) (-3,1) (2,3) 3 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1539 (by decide +kernel)
private theorem node85 : Local (1,1) (-3,1) (2,4) 2 := by
  apply move (-3,1) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node82
  · exact node83
  · exact node84
private theorem node86 : Local (1,2) (-2,2) (2,4) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node87 : Local (0,3) (-3,1) (2,4) 2 := by
  apply move (-2,2) (2,4) [(1,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node86
private theorem node88 : Local (0,0) (-3,1) (1,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2317 (by decide +kernel)
private theorem node89 : Local (-1,2) (-3,1) (1,3) 3 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1573 (by decide +kernel)
private theorem node90 : Local (-1,0) (-3,1) (1,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1882 (by decide +kernel)
private theorem node91 : Local (0,1) (-3,1) (2,4) 2 := by
  apply move (-3,1) (1,3) [(0,0),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node88
  · exact node89
  · exact node90
private theorem node92 : Local (1,2) (-3,1) (2,-1) 1 := by
  apply move (-3,1) (2,4) [(1,1),(0,3),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node85
  · exact node87
  · exact node91
private theorem node93 : Local (-1,2) (-3,1) (2,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1476 (by decide +kernel)
private theorem node94 : Local (1,1) (-3,1) (2,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1565 (by decide +kernel)
private theorem node95 : Local (-1,1) (-3,1) (2,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1474 (by decide +kernel)
private theorem node96 : Local (0,2) (-3,1) (2,-1) 1 := by
  apply move (-3,1) (2,3) [(-1,2),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node93
  · exact node94
  · exact node95
private theorem node97 : Local (0,0) (-3,1) (2,-1) 1 := by
  apply move (-2,0) (2,-1) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node77
private theorem node98 : Local (1,1) (-4,0) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node92
  · exact node96
  · exact node97
private theorem node99 : Local (0,1) (-3,1) (1,-1) 2 := by
  apply move (-3,1) (1,3) [(0,0),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node88
  · exact node89
  · exact node90
private theorem node100 : Local (-1,0) (-3,1) (2,-1) 1 := by
  apply move (-3,1) (1,-1) [(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node99
private theorem node101 : Local (-1,1) (-4,0) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(-1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node100
  · exact node96
  · exact node97
private theorem p5 : Post (-4,0) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node81
  · exact node98
  · exact node101
private theorem node102 : Local (-1,0) (-4,1) (2,-1) 0 := by
  apply move (-3,0) (2,-1) [(0,0),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node78
  · exact node80
private theorem node103 : Local (1,1) (-3,2) (2,4) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1563 (by decide +kernel)
private theorem node104 : Local (0,3) (-3,2) (2,4) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1227 (by decide +kernel)
private theorem node105 : Local (0,1) (-3,2) (2,4) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1539 (by decide +kernel)
private theorem node106 : Local (1,2) (-3,2) (2,-1) 1 := by
  apply move (-3,2) (2,4) [(1,1),(0,3),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node103
  · exact node104
  · exact node105
private theorem node107 : Local (-1,2) (-3,2) (2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node108 : Local (1,1) (-3,2) (2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node109 : Local (-1,1) (-3,2) (2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node110 : Local (0,2) (-3,2) (2,-1) 1 := by
  apply move (-3,2) (2,3) [(-1,2),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node107
  · exact node108
  · exact node109
private theorem node111 : Local (-1,0) (-3,2) (2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2271 (by decide +kernel)
private theorem node112 : Local (1,-1) (-3,2) (2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2281 (by decide +kernel)
private theorem node113 : Local (-1,-1) (-3,2) (2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2270 (by decide +kernel)
private theorem node114 : Local (0,0) (-3,2) (2,-1) 1 := by
  apply move (-3,2) (2,1) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node111
  · exact node112
  · exact node113
private theorem node115 : Local (1,1) (-4,1) (2,-1) 0 := by
  apply move (-3,2) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node106
  · exact node110
  · exact node114
private theorem node116 : Local (-1,1) (-4,1) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(-1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node100
  · exact node96
  · exact node97
private theorem p6 : Post (-4,1) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node102
  · exact node115
  · exact node116
private theorem node117 : Local (0,1) (-3,1) (2,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node118 : Local (-1,0) (-3,1) (2,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node119 : Local (-1,1) (-3,1) (2,-1) 1 := by
  apply move (-3,1) (2,2) [(0,1),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node117
  · exact node118
private theorem node120 : Local (-1,0) (-4,2) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(0,0),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node97
  · exact node119
private theorem node121 : Local (1,1) (-4,2) (2,-1) 0 := by
  apply move (-3,2) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node106
  · exact node110
  · exact node114
private theorem node122 : Local (-1,1) (-4,2) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(-1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node100
  · exact node96
  · exact node97
private theorem p7 : Post (-4,2) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node120
  · exact node121
  · exact node122
private theorem node123 : Local (-1,0) (-3,2) (1,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node124 : Local (-3,0) (-3,2) (1,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 33 (by decide +kernel)
private theorem node125 : Local (-2,0) (-3,2) (2,-1) 1 := by
  apply move (-3,2) (1,-1) [(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node123
  · exact node124
private theorem node126 : Local (0,1) (-3,2) (2,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2303 (by decide +kernel)
private theorem node127 : Local (-1,0) (-3,2) (2,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 183 (by decide +kernel)
private theorem node128 : Local (-2,0) (-3,2) (2,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 182 (by decide +kernel)
private theorem node129 : Local (-1,1) (-3,2) (2,-1) 1 := by
  apply move (-3,2) (2,2) [(0,1),(-1,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node126
  · exact node127
  · exact node128
private theorem node130 : Local (-1,0) (-4,3) (2,-1) 0 := by
  apply move (-3,2) (2,-1) [(0,0),(-2,0),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node114
  · exact node125
  · exact node129
private theorem node131 : Local (1,1) (-4,3) (2,-1) 0 := by
  apply move (-3,2) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node106
  · exact node110
  · exact node114
private theorem node132 : Local (-1,1) (-4,3) (0,4) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2210 (by decide +kernel)
private theorem node133 : Local (-2,3) (-4,3) (0,4) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2208 (by decide +kernel)
private theorem node134 : Local (-2,1) (-4,3) (0,4) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1366 (by decide +kernel)
private theorem node135 : Local (-1,2) (-4,3) (0,-1) 1 := by
  apply move (-4,3) (0,4) [(-1,1),(-2,3),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node132
  · exact node133
  · exact node134
private theorem node136 : Local (-1,1) (-4,3) (0,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1741 (by decide +kernel)
private theorem node137 : Local (-3,1) (-4,3) (0,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1802 (by decide +kernel)
private theorem node138 : Local (-2,2) (-4,3) (0,-1) 1 := by
  apply move (-4,3) (0,3) [(-1,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node136
  · exact node137
private theorem node139 : Local (-2,0) (-4,3) (0,-1) 1 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1054 (by decide +kernel)
private theorem node140 : Local (-1,1) (-4,3) (2,-1) 0 := by
  apply move (-4,3) (0,-1) [(-1,2),(-2,2),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node135
  · exact node138
  · exact node139
private theorem p8 : Post (-4,3) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node130
  · exact node131
  · exact node140
private theorem node141 : Local (0,0) (-2,2) (2,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node142 : Local (-2,0) (-2,2) (2,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 33 (by decide +kernel)
private theorem node143 : Local (-1,0) (-3,2) (2,-1) 2 := by
  apply move (-2,2) (2,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node141
  · exact node142
private theorem node144 : Local (1,0) (-3,2) (2,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1885 (by decide +kernel)
private theorem node145 : Local (0,2) (-3,2) (2,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node146 : Local (0,0) (-3,2) (2,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1880 (by decide +kernel)
private theorem node147 : Local (1,1) (-3,2) (2,-1) 2 := by
  apply move (-3,2) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node144
  · exact node145
  · exact node146
private theorem node148 : Local (0,1) (-3,2) (2,2) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2303 (by decide +kernel)
private theorem node149 : Local (-1,0) (-3,2) (2,2) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 183 (by decide +kernel)
private theorem node150 : Local (-2,0) (-3,2) (2,2) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 182 (by decide +kernel)
private theorem node151 : Local (-1,1) (-3,2) (2,-1) 2 := by
  apply move (-3,2) (2,2) [(0,1),(-1,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node148
  · exact node149
  · exact node150
private theorem node152 : Local (0,0) (-4,3) (2,-1) 1 := by
  apply move (-3,2) (2,-1) [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node143
  · exact node147
  · exact node151
private theorem node153 : Local (-2,0) (-4,2) (0,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node154 : Local (-4,0) (-4,2) (0,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 33 (by decide +kernel)
private theorem node155 : Local (-3,0) (-4,3) (0,-1) 2 := by
  apply move (-4,2) (0,-1) [(-2,0),(-4,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node153
  · exact node154
private theorem node156 : Local (-1,0) (-4,3) (0,3) 3 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1537 (by decide +kernel)
private theorem node157 : Local (-2,2) (-4,3) (0,3) 3 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1486 (by decide +kernel)
private theorem node158 : Local (-2,0) (-4,3) (0,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2206 (by decide +kernel)
private theorem node159 : Local (-1,1) (-4,3) (0,-1) 2 := by
  apply move (-4,3) (0,3) [(-1,0),(-2,2),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node156
  · exact node157
  · exact node158
private theorem node160 : Local (-4,0) (-4,3) (-2,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3131 (by decide +kernel)
private theorem node161 : Local (-3,1) (-4,3) (0,-1) 2 := by
  apply move (-4,3) (-2,-1) [(-4,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node160
private theorem node162 : Local (-2,0) (-4,3) (2,-1) 1 := by
  apply move (-4,3) (0,-1) [(-3,0),(-1,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node155
  · exact node159
  · exact node161
private theorem node163 : Local (-1,2) (-3,2) (2,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node164 : Local (1,1) (-3,2) (2,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node165 : Local (-1,1) (-3,2) (2,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node166 : Local (0,2) (-3,2) (2,-1) 2 := by
  apply move (-3,2) (2,3) [(-1,2),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node163
  · exact node164
  · exact node165
private theorem node167 : Local (-1,0) (-3,2) (2,1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2271 (by decide +kernel)
private theorem node168 : Local (1,-1) (-3,2) (2,1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2281 (by decide +kernel)
private theorem node169 : Local (-1,-1) (-3,2) (2,1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2270 (by decide +kernel)
private theorem node170 : Local (0,0) (-3,2) (2,-1) 2 := by
  apply move (-3,2) (2,1) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node167
  · exact node168
  · exact node169
private theorem node171 : Local (-1,0) (-3,2) (1,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node172 : Local (-3,0) (-3,2) (1,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 33 (by decide +kernel)
private theorem node173 : Local (-2,0) (-3,2) (2,-1) 2 := by
  apply move (-3,2) (1,-1) [(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node171
  · exact node172
private theorem node174 : Local (-1,1) (-4,3) (2,-1) 1 := by
  apply move (-3,2) (2,-1) [(-1,0),(0,2),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node143
  · exact node166
  · exact node170
  · exact node173
private theorem node175 : Local (-1,1) (-4,3) (-2,3) 2 := by
  apply move (-4,3) (0,3) [(-1,0),(-2,2),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node156
  · exact node157
  · exact node158
private theorem node176 : Local (-3,1) (-4,3) (-2,3) 2 := by
  apply move (-4,3) (-2,-1) [(-4,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node160
private theorem node177 : Local (-1,1) (-4,3) (0,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1741 (by decide +kernel)
private theorem node178 : Local (-1,-1) (-4,3) (0,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1740 (by decide +kernel)
private theorem node179 : Local (-2,-1) (-4,3) (0,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2205 (by decide +kernel)
private theorem node180 : Local (-1,0) (-4,3) (-2,3) 2 := by
  apply move (-4,3) (0,3) [(-2,0),(-1,1),(-1,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node158
  · exact node177
  · exact node178
  · exact node179
private theorem node181 : Local (-3,0) (-4,3) (-2,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 424 (by decide +kernel)
private theorem node182 : Local (-2,1) (-4,3) (2,-1) 1 := by
  apply move (-4,3) (-2,3) [(-1,1),(-3,1),(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node175
  · exact node176
  · exact node180
  · exact node181
private theorem node183 : Local (-1,0) (-4,4) (2,-1) 0 := by
  apply move (-4,3) (2,-1) [(0,0),(-2,0),(-1,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node152
  · exact node162
  · exact node174
  · exact node182
private theorem node184 : Local (1,1) (-3,3) (2,4) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1885 (by decide +kernel)
private theorem node185 : Local (0,3) (-3,3) (2,4) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node186 : Local (0,0) (-3,3) (1,3) 3 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1537 (by decide +kernel)
private theorem node187 : Local (-1,2) (-3,3) (1,3) 3 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1486 (by decide +kernel)
private theorem node188 : Local (-1,0) (-3,3) (1,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2206 (by decide +kernel)
private theorem node189 : Local (0,1) (-3,3) (2,4) 2 := by
  apply move (-3,3) (1,3) [(0,0),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node186
  · exact node187
  · exact node188
private theorem node190 : Local (1,2) (-3,3) (2,-1) 1 := by
  apply move (-3,3) (2,4) [(1,1),(0,3),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node184
  · exact node185
  · exact node189
private theorem node191 : Local (1,1) (-4,4) (2,-1) 0 := by
  apply move (-3,3) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node190
  · exact node72
  · exact node47
private theorem node192 : Local (-1,1) (-4,4) (2,-1) 0 := by
  apply move (-3,3) (2,-1) [(-2,1),(-1,0),(0,2),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node57
  · exact node68
  · exact node72
  · exact node47
  · exact node51
private theorem p9 : Post (-4,4) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node183
  · exact node191
  · exact node192
private theorem node193 : Local (0,0) (-2,0) (3,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node194 : Local (2,-1) (-2,0) (3,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node195 : Local (0,-1) (-2,0) (3,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node196 : Local (1,0) (-2,0) (3,-1) 0 := by
  apply move (-2,0) (3,1) [(0,0),(2,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node193
  · exact node194
  · exact node195
private theorem node197 : Local (1,1) (-2,0) (3,2) 1 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1227 (by decide +kernel)
private theorem node198 : Local (0,0) (-2,0) (3,2) 1 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1474 (by decide +kernel)
private theorem node199 : Local (0,1) (-2,0) (3,-1) 0 := by
  apply move (-2,0) (3,2) [(1,1),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node197
  · exact node198
private theorem p10 : Post (-2,0) (3,-1) := by
  apply post [(1,0),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node196
  · exact node199
private theorem node200 : Local (0,0) (-2,1) (3,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1807 (by decide +kernel)
private theorem node201 : Local (2,-1) (-2,1) (3,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1808 (by decide +kernel)
private theorem node202 : Local (0,-1) (-2,1) (3,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 183 (by decide +kernel)
private theorem node203 : Local (1,0) (-2,1) (3,-1) 0 := by
  apply move (-2,1) (3,1) [(0,0),(2,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node200
  · exact node201
  · exact node202
private theorem node204 : Local (1,1) (-2,1) (3,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node205 : Local (0,0) (-2,1) (3,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node206 : Local (0,1) (-2,1) (3,-1) 0 := by
  apply move (-2,1) (3,2) [(1,1),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node204
  · exact node205
private theorem p11 : Post (-2,1) (3,-1) := by
  apply post [(1,0),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node203
  · exact node206
private theorem node207 : Local (0,0) (-2,2) (3,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2271 (by decide +kernel)
private theorem node208 : Local (2,-1) (-2,2) (3,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2281 (by decide +kernel)
private theorem node209 : Local (0,-1) (-2,2) (3,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2270 (by decide +kernel)
private theorem node210 : Local (1,0) (-2,2) (3,-1) 0 := by
  apply move (-2,2) (3,1) [(0,0),(2,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node207
  · exact node208
  · exact node209
private theorem node211 : Local (-1,0) (-2,2) (3,-1) 0 := by
  apply move (-2,2) (2,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node19
  · exact node20
private theorem node212 : Local (1,1) (-2,2) (3,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2303 (by decide +kernel)
private theorem node213 : Local (0,0) (-2,2) (3,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 183 (by decide +kernel)
private theorem node214 : Local (-1,0) (-2,2) (3,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 182 (by decide +kernel)
private theorem node215 : Local (0,1) (-2,2) (3,-1) 0 := by
  apply move (-2,2) (3,2) [(1,1),(0,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node212
  · exact node213
  · exact node214
private theorem p12 : Post (-2,2) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node210
  · exact node211
  · exact node215
private theorem node216 : Local (0,0) (-2,3) (3,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1338 (by decide +kernel)
private theorem node217 : Local (2,-1) (-2,3) (3,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1339 (by decide +kernel)
private theorem node218 : Local (0,-1) (-2,3) (3,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1337 (by decide +kernel)
private theorem node219 : Local (1,0) (-2,3) (3,-1) 0 := by
  apply move (-2,3) (3,1) [(0,0),(2,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node216
  · exact node217
  · exact node218
private theorem node220 : Local (-2,0) (-2,3) (1,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 306 (by decide +kernel)
private theorem node221 : Local (0,1) (-2,3) (1,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 141 (by decide +kernel)
private theorem node222 : Local (-2,1) (-2,3) (1,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 140 (by decide +kernel)
private theorem node223 : Local (-1,0) (-2,3) (3,-1) 0 := by
  apply move (-2,3) (1,-1) [(-2,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node220
  · exact node221
  · exact node222
private theorem node224 : Local (0,1) (-2,3) (3,-1) 0 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2782 (by decide +kernel)
private theorem node225 : Local (-2,0) (-2,3) (0,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3131 (by decide +kernel)
private theorem node226 : Local (-1,1) (-2,3) (3,-1) 0 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node225
private theorem p13 : Post (-2,3) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node219
  · exact node223
  · exact node224
  · exact node226
private theorem node227 : Local (0,0) (-2,3) (3,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2781 (by decide +kernel)
private theorem node228 : Local (2,0) (-2,3) (3,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1513 (by decide +kernel)
private theorem node229 : Local (1,2) (-2,3) (3,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2303 (by decide +kernel)
private theorem node230 : Local (1,0) (-2,3) (3,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2302 (by decide +kernel)
private theorem node231 : Local (2,1) (-2,3) (3,-1) 1 := by
  apply move (-2,3) (3,3) [(2,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node228
  · exact node229
  · exact node230
private theorem node232 : Local (0,0) (-2,3) (-1,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2202 (by decide +kernel)
private theorem node233 : Local (1,2) (-2,3) (-1,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2216 (by decide +kernel)
private theorem node234 : Local (1,0) (-2,3) (-1,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2207 (by decide +kernel)
private theorem node235 : Local (0,1) (-2,3) (3,-1) 1 := by
  apply move (-2,3) (-1,3) [(0,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node232
  · exact node233
  · exact node234
private theorem node236 : Local (1,0) (-2,4) (3,-1) 0 := by
  apply move (-2,3) (3,-1) [(0,0),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node227
  · exact node231
  · exact node235
private theorem node237 : Local (-2,0) (-3,3) (1,1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 179 (by decide +kernel)
private theorem node238 : Local (0,-1) (-3,3) (1,1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 180 (by decide +kernel)
private theorem node239 : Local (-2,-1) (-3,3) (1,1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 177 (by decide +kernel)
private theorem node240 : Local (-1,0) (-3,3) (1,-1) 2 := by
  apply move (-3,3) (1,1) [(-2,0),(0,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node237
  · exact node238
  · exact node239
private theorem node241 : Local (-3,0) (-3,3) (1,-1) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1045 (by decide +kernel)
private theorem node242 : Local (-3,0) (-3,3) (-1,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3131 (by decide +kernel)
private theorem node243 : Local (-2,1) (-3,3) (1,-1) 2 := by
  apply move (-3,3) (-1,-1) [(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node242
private theorem node244 : Local (-3,1) (-3,3) (1,-1) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1046 (by decide +kernel)
private theorem node245 : Local (-2,0) (-2,4) (1,-1) 1 := by
  apply move (-3,3) (1,-1) [(-1,0),(-3,0),(-2,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node240
  · exact node241
  · exact node243
  · exact node244
private theorem node246 : Local (0,1) (-2,4) (1,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2952 (by decide +kernel)
private theorem node247 : Local (-2,0) (-2,3) (-4,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1946 (by decide +kernel)
private theorem node248 : Local (-3,1) (-2,3) (1,-1) 2 := by
  apply move (-2,3) (-4,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node247
private theorem node249 : Local (-2,0) (-2,3) (1,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 306 (by decide +kernel)
private theorem node250 : Local (-1,0) (-2,3) (1,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2950 (by decide +kernel)
private theorem node251 : Local (-3,0) (-2,3) (1,-1) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 924 (by decide +kernel)
private theorem node252 : Local (-2,1) (-2,4) (1,-1) 1 := by
  apply move (-2,3) (1,-1) [(-3,1),(-2,0),(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node248
  · exact node249
  · exact node250
  · exact node251
private theorem node253 : Local (-1,0) (-2,4) (3,-1) 0 := by
  apply move (-2,4) (1,-1) [(-2,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node245
  · exact node246
  · exact node252
private theorem node254 : Local (-2,0) (-2,3) (0,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3131 (by decide +kernel)
private theorem node255 : Local (-1,1) (-2,3) (3,-1) 1 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node254
private theorem node256 : Local (2,2) (-2,3) (-1,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2339 (by decide +kernel)
private theorem node257 : Local (2,1) (-2,3) (-1,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2306 (by decide +kernel)
private theorem node258 : Local (0,1) (-2,3) (-1,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2291 (by decide +kernel)
private theorem node259 : Local (1,2) (-2,3) (3,-1) 1 := by
  apply move (-2,3) (-1,3) [(2,2),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node256
  · exact node257
  · exact node258
private theorem node260 : Local (0,0) (-1,2) (3,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1725 (by decide +kernel)
private theorem node261 : Local (3,1) (-1,2) (0,2) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2339 (by decide +kernel)
private theorem node262 : Local (3,0) (-1,2) (0,2) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2306 (by decide +kernel)
private theorem node263 : Local (1,0) (-1,2) (0,2) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2291 (by decide +kernel)
private theorem node264 : Local (2,1) (-1,2) (3,-1) 2 := by
  apply move (-1,2) (0,2) [(3,1),(3,0),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node261
  · exact node262
  · exact node263
private theorem node265 : Local (1,0) (-2,3) (3,-1) 1 := by
  apply move (-1,2) (3,-1) [(0,0),(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node260
  · exact node264
private theorem node266 : Local (0,1) (-2,3) (1,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 141 (by decide +kernel)
private theorem node267 : Local (-2,1) (-2,3) (1,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 140 (by decide +kernel)
private theorem node268 : Local (-1,0) (-2,3) (3,-1) 1 := by
  apply move (-2,3) (1,-1) [(-2,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node249
  · exact node266
  · exact node267
private theorem node269 : Local (0,1) (-2,4) (3,-1) 0 := by
  apply move (-2,3) (3,-1) [(-1,1),(0,0),(1,2),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node255
  · exact node227
  · exact node259
  · exact node265
  · exact node268
private theorem node270 : Local (-1,1) (-2,4) (1,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3496 (by decide +kernel)
private theorem node271 : Local (-2,1) (-2,4) (1,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3462 (by decide +kernel)
private theorem node272 : Local (-1,2) (-2,4) (-2,-1) 1 := by
  apply move (-2,4) (1,2) [(-1,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node270
  · exact node271
private theorem node273 : Local (-1,1) (-2,4) (1,2) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3496 (by decide +kernel)
private theorem node274 : Local (-2,1) (-2,4) (1,2) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3462 (by decide +kernel)
private theorem node275 : Local (-1,2) (-2,4) (2,3) 2 := by
  apply move (-2,4) (1,2) [(-1,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node273
  · exact node274
private theorem node276 : Local (1,1) (-2,4) (2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 157 (by decide +kernel)
private theorem node277 : Local (-2,1) (-1,3) (2,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3218 (by decide +kernel)
private theorem node278 : Local (0,0) (-1,3) (2,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 11 (by decide +kernel)
private theorem node279 : Local (-2,0) (-1,3) (2,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3216 (by decide +kernel)
private theorem node280 : Local (-1,1) (-2,4) (2,3) 2 := by
  apply move (-1,3) (2,3) [(-2,1),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node277
  · exact node278
  · exact node279
private theorem node281 : Local (0,2) (-2,4) (-2,-1) 1 := by
  apply move (-2,4) (2,3) [(-1,2),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node275
  · exact node276
  · exact node280
private theorem node282 : Local (0,0) (-2,3) (2,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2206 (by decide +kernel)
private theorem node283 : Local (1,1) (-2,3) (2,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1741 (by decide +kernel)
private theorem node284 : Local (1,-1) (-2,3) (2,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1740 (by decide +kernel)
private theorem node285 : Local (0,-1) (-2,3) (2,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2205 (by decide +kernel)
private theorem node286 : Local (1,0) (-2,3) (-2,-1) 2 := by
  apply move (-2,3) (2,3) [(0,0),(1,1),(1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node282
  · exact node283
  · exact node284
  · exact node285
private theorem node287 : Local (1,0) (-2,3) (2,3) 3 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1537 (by decide +kernel)
private theorem node288 : Local (0,2) (-2,3) (2,3) 3 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1486 (by decide +kernel)
private theorem node289 : Local (1,1) (-2,3) (-2,-1) 2 := by
  apply move (-2,3) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node287
  · exact node288
  · exact node282
private theorem node290 : Local (0,0) (-1,3) (-2,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3415 (by decide +kernel)
private theorem node291 : Local (-1,1) (-2,3) (-2,-1) 2 := by
  apply move (-1,3) (-2,-1) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node290
private theorem node292 : Local (0,0) (-2,4) (-2,-1) 1 := by
  apply move (-2,3) (-2,-1) [(1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node286
  · exact node289
  · exact node291
private theorem node293 : Local (-1,1) (-2,4) (3,-1) 0 := by
  apply move (-2,4) (-2,-1) [(-1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node272
  · exact node281
  · exact node292
private theorem p14 : Post (-2,4) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node236
  · exact node253
  · exact node269
  · exact node293
private theorem node294 : Local (1,0) (-1,2) (3,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node295 : Local (-1,0) (-1,2) (3,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 33 (by decide +kernel)
private theorem node296 : Local (0,0) (-2,1) (3,-1) 1 := by
  apply move (-1,2) (3,-1) [(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node294
  · exact node295
private theorem node297 : Local (2,0) (-2,1) (3,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1563 (by decide +kernel)
private theorem node298 : Local (1,2) (-2,1) (3,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1227 (by decide +kernel)
private theorem node299 : Local (1,0) (-2,1) (3,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1539 (by decide +kernel)
private theorem node300 : Local (2,1) (-2,1) (3,-1) 1 := by
  apply move (-2,1) (3,3) [(2,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node297
  · exact node298
  · exact node299
private theorem node301 : Local (1,1) (-2,1) (3,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node302 : Local (0,0) (-2,1) (3,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node303 : Local (0,1) (-2,1) (3,-1) 1 := by
  apply move (-2,1) (3,2) [(1,1),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node301
  · exact node302
private theorem node304 : Local (1,0) (-3,0) (3,-1) 0 := by
  apply move (-2,1) (3,-1) [(0,0),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node296
  · exact node300
  · exact node303
private theorem node305 : Local (-1,0) (-3,0) (3,-1) 0 := by
  apply move (-3,0) (1,-1) [(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node3
private theorem node306 : Local (0,2) (-2,1) (3,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1476 (by decide +kernel)
private theorem node307 : Local (2,1) (-2,1) (3,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1565 (by decide +kernel)
private theorem node308 : Local (0,1) (-2,1) (3,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1474 (by decide +kernel)
private theorem node309 : Local (1,2) (-2,1) (3,-1) 1 := by
  apply move (-2,1) (3,3) [(0,2),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node306
  · exact node307
  · exact node308
private theorem node310 : Local (0,0) (-2,1) (3,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1807 (by decide +kernel)
private theorem node311 : Local (2,-1) (-2,1) (3,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1808 (by decide +kernel)
private theorem node312 : Local (0,-1) (-2,1) (3,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 183 (by decide +kernel)
private theorem node313 : Local (1,0) (-2,1) (3,-1) 1 := by
  apply move (-2,1) (3,1) [(0,0),(2,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node310
  · exact node311
  · exact node312
private theorem node314 : Local (0,1) (-3,0) (3,-1) 0 := by
  apply move (-2,1) (3,-1) [(0,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node296
  · exact node309
  · exact node313
private theorem node315 : Local (0,1) (-3,0) (-1,3) 1 := by
  apply move (-3,0) (1,3) [(0,0),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node0
  · exact node1
  · exact node2
private theorem node316 : Local (1,0) (-3,0) (-3,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1887 (by decide +kernel)
private theorem node317 : Local (-1,0) (-3,0) (-3,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2814 (by decide +kernel)
private theorem node318 : Local (0,-1) (-3,0) (-3,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2211 (by decide +kernel)
private theorem node319 : Local (1,-1) (-3,0) (-3,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1870 (by decide +kernel)
private theorem node320 : Local (0,0) (-3,0) (-1,3) 1 := by
  apply move (-3,0) (-3,1) [(1,0),(-1,0),(0,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node316
  · exact node317
  · exact node318
  · exact node319
private theorem node321 : Local (-1,1) (-3,0) (3,-1) 0 := by
  apply move (-3,0) (-1,3) [(0,1),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node315
  · exact node320
private theorem p15 : Post (-3,0) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node304
  · exact node305
  · exact node314
  · exact node321
private theorem node322 : Local (1,0) (-3,1) (3,-1) 0 := by
  apply move (-2,1) (3,-1) [(0,0),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node296
  · exact node300
  · exact node303
private theorem node323 : Local (0,0) (-3,1) (1,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2317 (by decide +kernel)
private theorem node324 : Local (-1,2) (-3,1) (1,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1573 (by decide +kernel)
private theorem node325 : Local (-1,0) (-3,1) (1,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1882 (by decide +kernel)
private theorem node326 : Local (0,1) (-3,1) (1,-1) 1 := by
  apply move (-3,1) (1,3) [(0,0),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node323
  · exact node324
  · exact node325
private theorem node327 : Local (-1,0) (-3,1) (3,-1) 0 := by
  apply move (-3,1) (1,-1) [(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node326
private theorem node328 : Local (0,1) (-3,1) (3,-1) 0 := by
  apply move (-2,1) (3,-1) [(0,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node296
  · exact node309
  · exact node313
private theorem node329 : Local (-1,1) (-3,1) (0,4) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 200 (by decide +kernel)
private theorem node330 : Local (-2,3) (-3,1) (0,4) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 337 (by decide +kernel)
private theorem node331 : Local (-1,2) (-3,1) (0,-1) 1 := by
  apply move (-3,1) (0,4) [(-1,1),(-2,3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node329
  · exact node330
private theorem node332 : Local (-1,1) (-3,1) (3,-1) 0 := by
  apply move (-3,1) (0,-1) [(-1,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node331
private theorem p16 : Post (-3,1) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node322
  · exact node327
  · exact node328
  · exact node332
private theorem node333 : Local (1,0) (-3,2) (3,-1) 0 := by
  apply move (-2,1) (3,-1) [(0,0),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node296
  · exact node300
  · exact node303
private theorem node334 : Local (-2,0) (-3,2) (1,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1725 (by decide +kernel)
private theorem node335 : Local (1,1) (-3,2) (-2,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2339 (by decide +kernel)
private theorem node336 : Local (1,0) (-3,2) (-2,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2306 (by decide +kernel)
private theorem node337 : Local (-1,0) (-3,2) (-2,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2291 (by decide +kernel)
private theorem node338 : Local (0,1) (-3,2) (1,-1) 1 := by
  apply move (-3,2) (-2,2) [(1,1),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node335
  · exact node336
  · exact node337
private theorem node339 : Local (-1,0) (-3,2) (3,-1) 0 := by
  apply move (-3,2) (1,-1) [(-2,0),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node334
  · exact node338
private theorem node340 : Local (0,1) (-3,2) (3,-1) 0 := by
  apply move (-2,1) (3,-1) [(0,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node296
  · exact node309
  · exact node313
private theorem node341 : Local (-1,1) (-3,2) (0,4) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 199 (by decide +kernel)
private theorem node342 : Local (-1,2) (-3,2) (0,-1) 1 := by
  apply move (-3,2) (0,4) [(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node341
private theorem node343 : Local (-2,0) (-3,2) (0,-1) 1 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1063 (by decide +kernel)
private theorem node344 : Local (-1,1) (-3,2) (3,-1) 0 := by
  apply move (-3,2) (0,-1) [(-1,2),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node342
  · exact node343
private theorem p17 : Post (-3,2) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node333
  · exact node339
  · exact node340
  · exact node344
private theorem node345 : Local (0,0) (-2,2) (3,-1) 1 := by
  apply move (-1,2) (3,-1) [(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node294
  · exact node295
private theorem node346 : Local (2,0) (-2,2) (3,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1885 (by decide +kernel)
private theorem node347 : Local (1,2) (-2,2) (3,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node348 : Local (1,0) (-2,2) (3,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1880 (by decide +kernel)
private theorem node349 : Local (2,1) (-2,2) (3,-1) 1 := by
  apply move (-2,2) (3,3) [(2,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node346
  · exact node347
  · exact node348
private theorem node350 : Local (1,1) (-2,2) (3,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2303 (by decide +kernel)
private theorem node351 : Local (0,0) (-2,2) (3,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 183 (by decide +kernel)
private theorem node352 : Local (-1,0) (-2,2) (3,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 182 (by decide +kernel)
private theorem node353 : Local (0,1) (-2,2) (3,-1) 1 := by
  apply move (-2,2) (3,2) [(1,1),(0,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node350
  · exact node351
  · exact node352
private theorem node354 : Local (1,0) (-3,3) (3,-1) 0 := by
  apply move (-2,2) (3,-1) [(0,0),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node345
  · exact node349
  · exact node353
private theorem node355 : Local (-2,0) (-3,3) (1,-1) 1 := by
  apply move (-3,2) (1,-1) [(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node123
  · exact node124
private theorem node356 : Local (0,0) (-3,3) (1,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1537 (by decide +kernel)
private theorem node357 : Local (-1,2) (-3,3) (1,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1486 (by decide +kernel)
private theorem node358 : Local (-1,0) (-3,3) (1,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2206 (by decide +kernel)
private theorem node359 : Local (0,1) (-3,3) (1,-1) 1 := by
  apply move (-3,3) (1,3) [(0,0),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node356
  · exact node357
  · exact node358
private theorem node360 : Local (-2,1) (-3,3) (1,-1) 1 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1047 (by decide +kernel)
private theorem node361 : Local (-1,0) (-3,3) (3,-1) 0 := by
  apply move (-3,3) (1,-1) [(-2,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node355
  · exact node359
  · exact node360
private theorem node362 : Local (0,1) (-3,3) (1,4) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2210 (by decide +kernel)
private theorem node363 : Local (-1,3) (-3,3) (1,4) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2208 (by decide +kernel)
private theorem node364 : Local (-1,1) (-3,3) (1,4) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1366 (by decide +kernel)
private theorem node365 : Local (0,2) (-3,3) (1,-1) 1 := by
  apply move (-3,3) (1,4) [(0,1),(-1,3),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node362
  · exact node363
  · exact node364
private theorem node366 : Local (0,1) (-3,3) (1,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1741 (by decide +kernel)
private theorem node367 : Local (-2,1) (-3,3) (1,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1802 (by decide +kernel)
private theorem node368 : Local (-1,2) (-3,3) (1,-1) 1 := by
  apply move (-3,3) (1,3) [(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node366
  · exact node367
private theorem node369 : Local (-1,0) (-3,3) (1,-1) 1 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1054 (by decide +kernel)
private theorem node370 : Local (0,1) (-3,3) (3,-1) 0 := by
  apply move (-3,3) (1,-1) [(0,2),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node365
  · exact node368
  · exact node369
private theorem node371 : Local (-1,2) (-3,3) (0,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 995 (by decide +kernel)
private theorem node372 : Local (-2,0) (-3,3) (0,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2950 (by decide +kernel)
private theorem node373 : Local (-1,1) (-3,3) (3,-1) 0 := by
  apply move (-3,3) (0,-1) [(-1,2),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node371
  · exact node372
private theorem p18 : Post (-3,3) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node354
  · exact node361
  · exact node370
  · exact node373
private theorem node374 : Local (1,0) (-3,4) (3,-1) 0 := by
  apply move (-2,3) (3,-1) [(0,0),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node227
  · exact node231
  · exact node235
private theorem node375 : Local (-2,0) (-3,2) (1,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1725 (by decide +kernel)
private theorem node376 : Local (1,1) (-3,2) (-2,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2339 (by decide +kernel)
private theorem node377 : Local (1,0) (-3,2) (-2,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2306 (by decide +kernel)
private theorem node378 : Local (-1,0) (-3,2) (-2,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2291 (by decide +kernel)
private theorem node379 : Local (0,1) (-3,2) (1,-1) 3 := by
  apply move (-3,2) (-2,2) [(1,1),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node376
  · exact node377
  · exact node378
private theorem node380 : Local (-1,0) (-4,3) (1,-1) 2 := by
  apply move (-3,2) (1,-1) [(-2,0),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node375
  · exact node379
private theorem node381 : Local (-4,0) (-4,3) (-1,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 306 (by decide +kernel)
private theorem node382 : Local (-3,0) (-3,3) (-1,-1) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3131 (by decide +kernel)
private theorem node383 : Local (-2,1) (-4,3) (-1,-1) 3 := by
  apply move (-3,3) (-1,-1) [(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node382
private theorem node384 : Local (-3,0) (-4,3) (-5,-1) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3415 (by decide +kernel)
private theorem node385 : Local (-4,1) (-4,3) (-1,-1) 3 := by
  apply move (-4,3) (-5,-1) [(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node384
private theorem node386 : Local (-3,0) (-4,3) (1,-1) 2 := by
  apply move (-4,3) (-1,-1) [(-4,0),(-2,1),(-4,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node381
  · exact node383
  · exact node385
private theorem node387 : Local (-1,0) (-3,2) (1,-1) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node388 : Local (-3,0) (-3,2) (1,-1) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 33 (by decide +kernel)
private theorem node389 : Local (-2,0) (-4,2) (1,-1) 3 := by
  apply move (-3,2) (1,-1) [(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node387
  · exact node388
private theorem node390 : Local (-2,2) (-4,2) (1,3) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node391 : Local (0,1) (-4,2) (1,3) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node392 : Local (-2,1) (-4,2) (1,3) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node393 : Local (-1,2) (-4,2) (1,-1) 3 := by
  apply move (-4,2) (1,3) [(-2,2),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node390
  · exact node391
  · exact node392
private theorem node394 : Local (-2,0) (-4,2) (1,1) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2271 (by decide +kernel)
private theorem node395 : Local (0,-1) (-4,2) (1,1) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2281 (by decide +kernel)
private theorem node396 : Local (-2,-1) (-4,2) (1,1) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2270 (by decide +kernel)
private theorem node397 : Local (-1,0) (-4,2) (1,-1) 3 := by
  apply move (-4,2) (1,1) [(-2,0),(0,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node394
  · exact node395
  · exact node396
private theorem node398 : Local (-2,0) (-4,2) (0,-1) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node399 : Local (-4,0) (-4,2) (0,-1) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 33 (by decide +kernel)
private theorem node400 : Local (-3,0) (-4,2) (1,-1) 3 := by
  apply move (-4,2) (0,-1) [(-2,0),(-4,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node398
  · exact node399
private theorem node401 : Local (-2,1) (-4,3) (1,-1) 2 := by
  apply move (-4,2) (1,-1) [(-2,0),(-1,2),(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node389
  · exact node393
  · exact node397
  · exact node400
private theorem node402 : Local (-3,1) (-4,3) (1,-1) 2 := by
  apply move (-4,3) (-2,-1) [(-4,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node160
private theorem node403 : Local (-2,0) (-3,4) (1,-1) 1 := by
  apply move (-4,3) (1,-1) [(-1,0),(-3,0),(-2,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node380
  · exact node386
  · exact node401
  · exact node402
private theorem node404 : Local (0,2) (-2,2) (1,4) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2316 (by decide +kernel)
private theorem node405 : Local (0,0) (-2,2) (1,4) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 201 (by decide +kernel)
private theorem node406 : Local (-1,0) (-2,2) (1,4) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1249 (by decide +kernel)
private theorem node407 : Local (0,1) (-2,3) (1,4) 3 := by
  apply move (-2,2) (1,4) [(0,2),(0,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node404
  · exact node405
  · exact node406
private theorem node408 : Local (-1,1) (-2,3) (1,4) 3 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 805 (by decide +kernel)
private theorem node409 : Local (0,2) (-2,3) (1,-1) 2 := by
  apply move (-2,3) (1,4) [(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node407
  · exact node408
private theorem node410 : Local (0,1) (-3,4) (1,-1) 1 := by
  apply move (-2,3) (1,-1) [(0,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node409
  · exact node250
private theorem node411 : Local (-2,1) (-3,4) (1,-1) 1 := by
  apply move (-2,3) (1,-1) [(-3,1),(-2,0),(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node248
  · exact node249
  · exact node250
  · exact node251
private theorem node412 : Local (-1,0) (-3,4) (3,-1) 0 := by
  apply move (-3,4) (1,-1) [(-2,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node403
  · exact node410
  · exact node411
private theorem node413 : Local (-2,1) (-3,3) (1,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2042 (by decide +kernel)
private theorem node414 : Local (0,0) (-3,3) (1,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 157 (by decide +kernel)
private theorem node415 : Local (-2,0) (-3,3) (1,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2039 (by decide +kernel)
private theorem node416 : Local (-1,1) (-3,3) (1,4) 3 := by
  apply move (-3,3) (1,2) [(-2,1),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node413
  · exact node414
  · exact node415
private theorem node417 : Local (0,2) (-3,3) (1,4) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2212 (by decide +kernel)
private theorem node418 : Local (0,0) (-3,3) (1,4) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2300 (by decide +kernel)
private theorem node419 : Local (-1,1) (-3,3) (1,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1878 (by decide +kernel)
private theorem node420 : Local (-1,-1) (-3,3) (1,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 151 (by decide +kernel)
private theorem node421 : Local (0,-1) (-3,3) (1,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 156 (by decide +kernel)
private theorem node422 : Local (-1,0) (-3,3) (1,4) 3 := by
  apply move (-3,3) (1,2) [(0,0),(-2,0),(-1,1),(-1,-1),(0,-1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node414
  · exact node415
  · exact node419
  · exact node420
  · exact node421
  · exact node413
private theorem node423 : Local (0,1) (-3,4) (1,4) 2 := by
  apply move (-3,3) (1,4) [(-1,1),(0,2),(0,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node416
  · exact node417
  · exact node418
  · exact node422
private theorem node424 : Local (-1,3) (-3,4) (1,4) 2 := by
  apply move (-3,3) (1,4) [(0,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node417
private theorem node425 : Local (0,1) (-3,3) (1,4) 3 := by
  apply move (-2,2) (1,4) [(0,2),(0,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node404
  · exact node405
  · exact node406
private theorem node426 : Local (-2,-1) (-3,3) (-1,2) 4 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 857 (by decide +kernel)
private theorem node427 : Local (-3,1) (-3,3) (-1,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1989 (by decide +kernel)
private theorem node428 : Local (-3,-1) (-3,3) (-1,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1988 (by decide +kernel)
private theorem node429 : Local (-2,0) (-3,3) (1,4) 3 := by
  apply move (-3,3) (-1,2) [(-2,-1),(-3,1),(-3,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node426
  · exact node427
  · exact node428
private theorem node430 : Local (-1,1) (-3,4) (1,4) 2 := by
  apply move (-3,3) (1,4) [(0,1),(-1,0),(0,2),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node425
  · exact node422
  · exact node417
  · exact node418
  · exact node429
private theorem node431 : Local (0,2) (-3,4) (1,-1) 1 := by
  apply move (-3,4) (1,4) [(0,1),(-1,3),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node423
  · exact node424
  · exact node430
private theorem node432 : Local (-2,1) (-3,4) (0,2) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3496 (by decide +kernel)
private theorem node433 : Local (-3,1) (-3,4) (0,2) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3462 (by decide +kernel)
private theorem node434 : Local (-2,2) (-3,4) (1,3) 2 := by
  apply move (-3,4) (0,2) [(-2,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node432
  · exact node433
private theorem node435 : Local (0,1) (-3,4) (1,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 157 (by decide +kernel)
private theorem node436 : Local (-3,1) (-2,3) (1,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3218 (by decide +kernel)
private theorem node437 : Local (-1,0) (-2,3) (1,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 11 (by decide +kernel)
private theorem node438 : Local (-3,0) (-2,3) (1,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3216 (by decide +kernel)
private theorem node439 : Local (-2,1) (-3,4) (1,3) 2 := by
  apply move (-2,3) (1,3) [(-3,1),(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node436
  · exact node437
  · exact node438
private theorem node440 : Local (-1,2) (-3,4) (1,-1) 1 := by
  apply move (-3,4) (1,3) [(-2,2),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node434
  · exact node435
  · exact node439
private theorem node441 : Local (-1,0) (-3,4) (1,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 502 (by decide +kernel)
private theorem node442 : Local (0,1) (-3,4) (3,-1) 0 := by
  apply move (-3,4) (1,-1) [(0,2),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node431
  · exact node440
  · exact node441
private theorem node443 : Local (-3,1) (-3,3) (0,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1991 (by decide +kernel)
private theorem node444 : Local (-1,0) (-3,3) (0,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 906 (by decide +kernel)
private theorem node445 : Local (-3,0) (-3,3) (0,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3255 (by decide +kernel)
private theorem node446 : Local (-2,1) (-2,4) (0,2) 3 := by
  apply move (-3,3) (0,2) [(-3,1),(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node443
  · exact node444
  · exact node445
private theorem node447 : Local (-2,1) (-3,3) (0,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3497 (by decide +kernel)
private theorem node448 : Local (-4,1) (-3,3) (0,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3142 (by decide +kernel)
private theorem node449 : Local (-4,0) (-3,3) (0,2) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2345 (by decide +kernel)
private theorem node450 : Local (-3,1) (-2,4) (0,2) 3 := by
  apply move (-3,3) (0,2) [(-2,1),(-4,1),(-3,0),(-4,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node447
  · exact node448
  · exact node445
  · exact node449
private theorem node451 : Local (-2,2) (-2,4) (0,-1) 2 := by
  apply move (-2,4) (0,2) [(-2,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node446
  · exact node450
private theorem node452 : Local (-1,1) (-2,4) (0,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1631 (by decide +kernel)
private theorem node453 : Local (-1,2) (-3,4) (0,-1) 1 := by
  apply move (-2,4) (0,-1) [(-2,2),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node451
  · exact node452
private theorem node454 : Local (-3,1) (-3,3) (-5,4) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2150 (by decide +kernel)
private theorem node455 : Local (-4,0) (-3,3) (-5,4) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1896 (by decide +kernel)
private theorem node456 : Local (-3,0) (-3,3) (-5,4) 4 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2103 (by decide +kernel)
private theorem node457 : Local (-4,1) (-3,3) (-1,0) 3 := by
  apply move (-3,3) (-5,4) [(-3,1),(-4,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node454
  · exact node455
  · exact node456
private theorem node458 : Local (-3,1) (-3,4) (-1,0) 2 := by
  apply move (-3,3) (-1,0) [(-4,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node457
private theorem node459 : Local (-2,2) (-3,4) (0,-1) 1 := by
  apply move (-3,4) (-1,0) [(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node458
private theorem node460 : Local (-2,0) (-3,4) (0,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 7 (by decide +kernel)
private theorem node461 : Local (-1,1) (-3,4) (3,-1) 0 := by
  apply move (-3,4) (0,-1) [(-1,2),(-2,2),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node453
  · exact node459
  · exact node460
private theorem p19 : Post (-3,4) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node374
  · exact node412
  · exact node442
  · exact node461
private theorem node462 : Local (2,0) (0,2) (4,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node463 : Local (0,0) (0,2) (4,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 33 (by decide +kernel)
private theorem node464 : Local (1,0) (-1,2) (4,-1) 0 := by
  apply move (0,2) (4,-1) [(2,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node462
  · exact node463
private theorem node465 : Local (-2,0) (-1,2) (1,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3130 (by decide +kernel)
private theorem node466 : Local (-1,0) (-1,2) (4,-1) 0 := by
  apply move (-1,2) (1,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node465
private theorem node467 : Local (2,1) (-1,2) (4,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2303 (by decide +kernel)
private theorem node468 : Local (1,0) (-1,2) (4,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 183 (by decide +kernel)
private theorem node469 : Local (0,0) (-1,2) (4,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 182 (by decide +kernel)
private theorem node470 : Local (1,1) (-1,2) (4,-1) 0 := by
  apply move (-1,2) (4,2) [(2,1),(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node467
  · exact node468
  · exact node469
private theorem p20 : Post (-1,2) (4,-1) := by
  apply post [(1,0),(-1,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node464
  · exact node466
  · exact node470
private theorem node471 : Local (1,0) (-1,3) (4,-1) 0 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2781 (by decide +kernel)
private theorem node472 : Local (0,0) (-1,3) (-3,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1953 (by decide +kernel)
private theorem node473 : Local (0,1) (-1,3) (-3,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1954 (by decide +kernel)
private theorem node474 : Local (-2,1) (-1,3) (-3,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1952 (by decide +kernel)
private theorem node475 : Local (-1,0) (-1,3) (4,-1) 0 := by
  apply move (-1,3) (-3,-1) [(0,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node472
  · exact node473
  · exact node474
private theorem node476 : Local (-1,0) (-1,3) (1,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3131 (by decide +kernel)
private theorem node477 : Local (0,1) (-1,3) (4,-1) 0 := by
  apply move (-1,3) (1,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node476
private theorem node478 : Local (1,1) (-1,3) (4,-1) 0 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2782 (by decide +kernel)
private theorem node479 : Local (-2,0) (-1,3) (0,-1) 1 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 358 (by decide +kernel)
private theorem node480 : Local (-1,1) (-1,3) (4,-1) 0 := by
  apply move (-1,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node479
private theorem p21 : Post (-1,3) (4,-1) := by
  apply post [(1,0),(-1,0),(0,1),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node471
  · exact node475
  · exact node477
  · exact node478
  · exact node480
private theorem node481 : Local (1,0) (-1,3) (4,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1338 (by decide +kernel)
private theorem node482 : Local (3,-1) (-1,3) (4,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1339 (by decide +kernel)
private theorem node483 : Local (1,-1) (-1,3) (4,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1337 (by decide +kernel)
private theorem node484 : Local (2,0) (-1,3) (4,-1) 1 := by
  apply move (-1,3) (4,1) [(1,0),(3,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node481
  · exact node482
  · exact node483
private theorem node485 : Local (-1,0) (-1,3) (2,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 306 (by decide +kernel)
private theorem node486 : Local (1,1) (-1,3) (2,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 141 (by decide +kernel)
private theorem node487 : Local (-1,1) (-1,3) (2,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 140 (by decide +kernel)
private theorem node488 : Local (0,0) (-1,3) (4,-1) 1 := by
  apply move (-1,3) (2,-1) [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node485
  · exact node486
  · exact node487
private theorem node489 : Local (1,0) (-1,3) (0,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2202 (by decide +kernel)
private theorem node490 : Local (2,2) (-1,3) (0,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2216 (by decide +kernel)
private theorem node491 : Local (2,0) (-1,3) (0,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2207 (by decide +kernel)
private theorem node492 : Local (1,1) (-1,3) (4,-1) 1 := by
  apply move (-1,3) (0,3) [(1,0),(2,2),(2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node489
  · exact node490
  · exact node491
private theorem node493 : Local (-1,0) (-1,3) (1,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3131 (by decide +kernel)
private theorem node494 : Local (0,1) (-1,3) (4,-1) 1 := by
  apply move (-1,3) (1,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node493
private theorem node495 : Local (1,0) (-1,4) (4,-1) 0 := by
  apply move (-1,3) (4,-1) [(2,0),(0,0),(1,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node484
  · exact node488
  · exact node492
  · exact node494
private theorem node496 : Local (0,0) (-1,4) (-3,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1919 (by decide +kernel)
private theorem node497 : Local (0,1) (-1,4) (-3,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1921 (by decide +kernel)
private theorem node498 : Local (-2,1) (-1,4) (-3,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3 (by decide +kernel)
private theorem node499 : Local (-1,0) (-1,4) (4,-1) 0 := by
  apply move (-1,4) (-3,-1) [(0,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node496
  · exact node497
  · exact node498
private theorem node500 : Local (0,1) (-1,4) (2,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3496 (by decide +kernel)
private theorem node501 : Local (-1,1) (-1,4) (2,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3462 (by decide +kernel)
private theorem node502 : Local (0,2) (-1,4) (2,1) 1 := by
  apply move (-1,4) (2,2) [(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node500
  · exact node501
private theorem node503 : Local (-1,0) (-2,3) (2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 179 (by decide +kernel)
private theorem node504 : Local (1,-1) (-2,3) (2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 180 (by decide +kernel)
private theorem node505 : Local (-1,-1) (-2,3) (2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 177 (by decide +kernel)
private theorem node506 : Local (0,0) (-1,4) (2,1) 1 := by
  apply move (-2,3) (2,1) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node503
  · exact node504
  · exact node505
private theorem node507 : Local (0,2) (-1,4) (2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3497 (by decide +kernel)
private theorem node508 : Local (-2,2) (-1,4) (2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3142 (by decide +kernel)
private theorem node509 : Local (-1,1) (-1,4) (2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3255 (by decide +kernel)
private theorem node510 : Local (-2,1) (-1,4) (2,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2345 (by decide +kernel)
private theorem node511 : Local (-1,2) (-1,4) (2,1) 1 := by
  apply move (-1,4) (2,3) [(0,2),(-2,2),(-1,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node507
  · exact node508
  · exact node509
  · exact node510
private theorem node512 : Local (0,0) (-1,3) (2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3496 (by decide +kernel)
private theorem node513 : Local (-2,0) (-1,3) (2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2046 (by decide +kernel)
private theorem node514 : Local (-1,-1) (-1,3) (2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1714 (by decide +kernel)
private theorem node515 : Local (-2,-1) (-1,3) (2,1) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 825 (by decide +kernel)
private theorem node516 : Local (-1,0) (-1,4) (2,1) 1 := by
  apply move (-1,3) (2,1) [(0,0),(-2,0),(-1,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node512
  · exact node513
  · exact node514
  · exact node515
private theorem node517 : Local (0,1) (-1,4) (4,-1) 0 := by
  apply move (-1,4) (2,1) [(0,2),(0,0),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node502
  · exact node506
  · exact node511
  · exact node516
private theorem node518 : Local (1,0) (-1,3) (4,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2781 (by decide +kernel)
private theorem node519 : Local (3,2) (-1,3) (0,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2339 (by decide +kernel)
private theorem node520 : Local (3,1) (-1,3) (0,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2306 (by decide +kernel)
private theorem node521 : Local (1,1) (-1,3) (0,3) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2291 (by decide +kernel)
private theorem node522 : Local (2,2) (-1,3) (4,-1) 1 := by
  apply move (-1,3) (0,3) [(3,2),(3,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node519
  · exact node520
  · exact node521
private theorem node523 : Local (1,1) (-1,4) (4,-1) 0 := by
  apply move (-1,3) (4,-1) [(0,1),(1,0),(2,2),(2,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node494
  · exact node518
  · exact node522
  · exact node484
  · exact node488
private theorem node524 : Local (-1,1) (-1,4) (-4,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2074 (by decide +kernel)
private theorem node525 : Local (-1,0) (-1,4) (-4,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2055 (by decide +kernel)
private theorem node526 : Local (-3,0) (-1,4) (-4,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1607 (by decide +kernel)
private theorem node527 : Local (-2,1) (-1,4) (1,2) 1 := by
  apply move (-1,4) (-4,2) [(-1,1),(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node524
  · exact node525
  · exact node526
private theorem node528 : Local (0,0) (-1,4) (1,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 75 (by decide +kernel)
private theorem node529 : Local (-3,0) (-2,3) (1,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2345 (by decide +kernel)
private theorem node530 : Local (-2,1) (-2,3) (1,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1991 (by decide +kernel)
private theorem node531 : Local (-1,1) (-2,3) (1,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3497 (by decide +kernel)
private theorem node532 : Local (-1,-1) (-2,3) (1,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2012 (by decide +kernel)
private theorem node533 : Local (-3,1) (-2,3) (1,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3142 (by decide +kernel)
private theorem node534 : Local (-3,-1) (-2,3) (1,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 135 (by decide +kernel)
private theorem node535 : Local (-2,0) (-1,4) (1,2) 1 := by
  apply move (-2,3) (1,2) [(-3,0),(-2,1),(-1,1),(-1,-1),(-3,1),(-3,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node529
  · exact node530
  · exact node531
  · exact node532
  · exact node533
  · exact node534
private theorem node536 : Local (-1,1) (-1,4) (4,-1) 0 := by
  apply move (-1,4) (1,2) [(-2,1),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node527
  · exact node528
  · exact node535
private theorem p22 : Post (-1,4) (4,-1) := by
  apply post [(1,0),(-1,0),(0,1),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node495
  · exact node499
  · exact node517
  · exact node523
  · exact node536
private theorem node537 : Local (1,0) (-1,0) (4,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node538 : Local (3,-1) (-1,0) (4,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node539 : Local (1,-1) (-1,0) (4,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node540 : Local (2,0) (-1,0) (4,-1) 1 := by
  apply move (-1,0) (4,1) [(1,0),(3,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node537
  · exact node538
  · exact node539
private theorem node541 : Local (2,1) (-1,0) (4,2) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1227 (by decide +kernel)
private theorem node542 : Local (1,0) (-1,0) (4,2) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1474 (by decide +kernel)
private theorem node543 : Local (1,1) (-1,0) (4,-1) 1 := by
  apply move (-1,0) (4,2) [(2,1),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node541
  · exact node542
private theorem node544 : Local (1,0) (-2,0) (4,-1) 0 := by
  apply move (-1,0) (4,-1) [(2,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node540
  · exact node543
private theorem node545 : Local (1,0) (-2,0) (2,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1577 (by decide +kernel)
private theorem node546 : Local (0,2) (-2,0) (2,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1571 (by decide +kernel)
private theorem node547 : Local (0,0) (-2,0) (2,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1570 (by decide +kernel)
private theorem node548 : Local (1,1) (-2,0) (0,3) 1 := by
  apply move (-2,0) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node545
  · exact node546
  · exact node547
private theorem node549 : Local (2,0) (-2,0) (-2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1887 (by decide +kernel)
private theorem node550 : Local (0,0) (-2,0) (-2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2814 (by decide +kernel)
private theorem node551 : Local (1,-1) (-2,0) (-2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2211 (by decide +kernel)
private theorem node552 : Local (2,-1) (-2,0) (-2,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1870 (by decide +kernel)
private theorem node553 : Local (1,0) (-2,0) (0,3) 1 := by
  apply move (-2,0) (-2,1) [(2,0),(0,0),(1,-1),(2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node549
  · exact node550
  · exact node551
  · exact node552
private theorem node554 : Local (0,1) (-2,0) (4,-1) 0 := by
  apply move (-2,0) (0,3) [(1,1),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node548
  · exact node553
private theorem node555 : Local (2,0) (0,2) (4,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node556 : Local (0,0) (0,2) (4,-1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 33 (by decide +kernel)
private theorem node557 : Local (1,0) (-1,1) (4,-1) 1 := by
  apply move (0,2) (4,-1) [(2,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node555
  · exact node556
private theorem node558 : Local (1,2) (-1,1) (4,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1476 (by decide +kernel)
private theorem node559 : Local (3,1) (-1,1) (4,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1565 (by decide +kernel)
private theorem node560 : Local (1,1) (-1,1) (4,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1474 (by decide +kernel)
private theorem node561 : Local (2,2) (-1,1) (4,-1) 1 := by
  apply move (-1,1) (4,3) [(1,2),(3,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node558
  · exact node559
  · exact node560
private theorem node562 : Local (1,0) (-1,1) (4,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1807 (by decide +kernel)
private theorem node563 : Local (3,-1) (-1,1) (4,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1808 (by decide +kernel)
private theorem node564 : Local (1,-1) (-1,1) (4,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 183 (by decide +kernel)
private theorem node565 : Local (2,0) (-1,1) (4,-1) 1 := by
  apply move (-1,1) (4,1) [(1,0),(3,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node562
  · exact node563
  · exact node564
private theorem node566 : Local (1,1) (-2,0) (4,-1) 0 := by
  apply move (-1,1) (4,-1) [(1,0),(2,2),(2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node557
  · exact node561
  · exact node565
private theorem p23 : Post (-2,0) (4,-1) := by
  apply post [(1,0),(0,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node544
  · exact node554
  · exact node566
private theorem node567 : Local (1,0) (-2,1) (4,-1) 0 := by
  apply move (-1,0) (4,-1) [(2,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node540
  · exact node543
private theorem node568 : Local (0,1) (-2,1) (1,4) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 200 (by decide +kernel)
private theorem node569 : Local (-1,3) (-2,1) (1,4) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 337 (by decide +kernel)
private theorem node570 : Local (0,2) (-2,1) (1,-1) 1 := by
  apply move (-2,1) (1,4) [(0,1),(-1,3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node568
  · exact node569
private theorem node571 : Local (0,1) (-2,1) (4,-1) 0 := by
  apply move (-2,1) (1,-1) [(0,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node570
private theorem node572 : Local (1,1) (-2,1) (4,-1) 0 := by
  apply move (-1,1) (4,-1) [(1,0),(2,2),(2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node557
  · exact node561
  · exact node565
private theorem p24 : Post (-2,1) (4,-1) := by
  apply post [(1,0),(0,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node567
  · exact node571
  · exact node572
private theorem node573 : Local (2,0) (-2,2) (4,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2749 (by decide +kernel)
private theorem node574 : Local (0,0) (-2,2) (4,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2745 (by decide +kernel)
private theorem node575 : Local (1,-1) (-2,2) (4,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2747 (by decide +kernel)
private theorem node576 : Local (0,-1) (-2,2) (4,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2740 (by decide +kernel)
private theorem node577 : Local (1,0) (-2,2) (4,-1) 0 := by
  apply move (-2,2) (4,1) [(2,0),(0,0),(1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node573
  · exact node574
  · exact node575
  · exact node576
private theorem node578 : Local (-1,0) (-2,2) (4,-1) 0 := by
  apply move (-2,2) (2,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node19
  · exact node20
private theorem node579 : Local (0,2) (-2,2) (2,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2820 (by decide +kernel)
private theorem node580 : Local (0,0) (-2,2) (2,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1878 (by decide +kernel)
private theorem node581 : Local (-1,0) (-2,2) (2,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2042 (by decide +kernel)
private theorem node582 : Local (0,1) (-2,2) (4,-1) 0 := by
  apply move (-2,2) (2,1) [(0,2),(0,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node579
  · exact node580
  · exact node581
private theorem node583 : Local (2,1) (-2,2) (4,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2823 (by decide +kernel)
private theorem node584 : Local (0,1) (-2,2) (4,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2822 (by decide +kernel)
private theorem node585 : Local (1,0) (-2,2) (4,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2326 (by decide +kernel)
private theorem node586 : Local (0,0) (-2,2) (4,2) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2801 (by decide +kernel)
private theorem node587 : Local (1,1) (-2,2) (4,-1) 0 := by
  apply move (-2,2) (4,2) [(2,1),(0,1),(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node583
  · exact node584
  · exact node585
  · exact node586
private theorem p25 : Post (-2,2) (4,-1) := by
  apply post [(1,0),(-1,0),(0,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node577
  · exact node578
  · exact node582
  · exact node587
private theorem node588 : Local (1,0) (-1,2) (4,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2271 (by decide +kernel)
private theorem node589 : Local (3,-1) (-1,2) (4,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2281 (by decide +kernel)
private theorem node590 : Local (1,-1) (-1,2) (4,1) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2270 (by decide +kernel)
private theorem node591 : Local (2,0) (-1,2) (4,-1) 1 := by
  apply move (-1,2) (4,1) [(1,0),(3,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node588
  · exact node589
  · exact node590
private theorem node592 : Local (0,0) (-1,2) (4,-1) 1 := by
  apply move (-1,2) (3,-1) [(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node294
  · exact node295
private theorem node593 : Local (2,1) (-1,2) (4,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2303 (by decide +kernel)
private theorem node594 : Local (1,0) (-1,2) (4,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 183 (by decide +kernel)
private theorem node595 : Local (0,0) (-1,2) (4,2) 2 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 182 (by decide +kernel)
private theorem node596 : Local (1,1) (-1,2) (4,-1) 1 := by
  apply move (-1,2) (4,2) [(2,1),(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node593
  · exact node594
  · exact node595
private theorem node597 : Local (1,0) (-2,3) (4,-1) 0 := by
  apply move (-1,2) (4,-1) [(2,0),(0,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node591
  · exact node592
  · exact node596
private theorem node598 : Local (-1,0) (-2,3) (4,-1) 0 := by
  apply move (-2,3) (1,-1) [(-2,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node220
  · exact node221
  · exact node222
private theorem node599 : Local (0,2) (-2,3) (1,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 995 (by decide +kernel)
private theorem node600 : Local (-1,0) (-2,3) (1,-1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2950 (by decide +kernel)
private theorem node601 : Local (0,1) (-2,3) (4,-1) 0 := by
  apply move (-2,3) (1,-1) [(0,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node599
  · exact node600
private theorem node602 : Local (1,1) (-2,3) (4,-1) 0 := by
  apply move (-2,3) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node62
  · exact node65
  · exact node66
private theorem node603 : Local (-1,1) (-2,3) (4,-1) 0 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node225
private theorem p26 : Post (-2,3) (4,-1) := by
  apply post [(1,0),(-1,0),(0,1),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node597
  · exact node598
  · exact node601
  · exact node602
  · exact node603
private theorem node604 : Local (2,0) (0,2) (4,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node605 : Local (0,0) (0,2) (4,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 33 (by decide +kernel)
private theorem node606 : Local (1,0) (-1,2) (4,-1) 2 := by
  apply move (0,2) (4,-1) [(2,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node604
  · exact node605
private theorem node607 : Local (3,0) (-1,2) (4,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1885 (by decide +kernel)
private theorem node608 : Local (2,2) (-1,2) (4,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node609 : Local (2,0) (-1,2) (4,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1880 (by decide +kernel)
private theorem node610 : Local (3,1) (-1,2) (4,-1) 2 := by
  apply move (-1,2) (4,3) [(3,0),(2,2),(2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node607
  · exact node608
  · exact node609
private theorem node611 : Local (2,1) (-1,2) (4,2) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2303 (by decide +kernel)
private theorem node612 : Local (1,0) (-1,2) (4,2) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 183 (by decide +kernel)
private theorem node613 : Local (0,0) (-1,2) (4,2) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 182 (by decide +kernel)
private theorem node614 : Local (1,1) (-1,2) (4,-1) 2 := by
  apply move (-1,2) (4,2) [(2,1),(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node611
  · exact node612
  · exact node613
private theorem node615 : Local (2,0) (-2,3) (4,-1) 1 := by
  apply move (-1,2) (4,-1) [(1,0),(3,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node606
  · exact node610
  · exact node614
private theorem node616 : Local (-1,0) (-2,3) (2,-1) 2 := by
  apply move (-2,2) (2,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node141
  · exact node142
private theorem node617 : Local (1,1) (-2,3) (2,-1) 2 := by
  apply move (-2,3) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node287
  · exact node288
  · exact node282
private theorem node618 : Local (-2,0) (-2,3) (0,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3131 (by decide +kernel)
private theorem node619 : Local (-1,1) (-2,3) (2,-1) 2 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node618
private theorem node620 : Local (0,0) (-2,3) (4,-1) 1 := by
  apply move (-2,3) (2,-1) [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node616
  · exact node617
  · exact node619
private theorem node621 : Local (1,2) (-1,2) (4,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node622 : Local (3,1) (-1,2) (4,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node623 : Local (1,1) (-1,2) (4,3) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node624 : Local (2,2) (-1,2) (4,-1) 2 := by
  apply move (-1,2) (4,3) [(1,2),(3,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node621
  · exact node622
  · exact node623
private theorem node625 : Local (1,0) (-1,2) (4,1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2271 (by decide +kernel)
private theorem node626 : Local (3,-1) (-1,2) (4,1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2281 (by decide +kernel)
private theorem node627 : Local (1,-1) (-1,2) (4,1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2270 (by decide +kernel)
private theorem node628 : Local (2,0) (-1,2) (4,-1) 2 := by
  apply move (-1,2) (4,1) [(1,0),(3,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node625
  · exact node626
  · exact node627
private theorem node629 : Local (1,0) (-1,2) (3,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node630 : Local (-1,0) (-1,2) (3,-1) 3 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 33 (by decide +kernel)
private theorem node631 : Local (0,0) (-1,2) (4,-1) 2 := by
  apply move (-1,2) (3,-1) [(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node629
  · exact node630
private theorem node632 : Local (1,1) (-2,3) (4,-1) 1 := by
  apply move (-1,2) (4,-1) [(1,0),(2,2),(2,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node606
  · exact node624
  · exact node628
  · exact node631
private theorem node633 : Local (1,1) (-2,3) (0,3) 2 := by
  apply move (-2,3) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node287
  · exact node288
  · exact node282
private theorem node634 : Local (-1,1) (-2,3) (0,3) 2 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node618
private theorem node635 : Local (1,0) (-2,3) (0,3) 2 := by
  apply move (-2,3) (2,3) [(0,0),(1,1),(1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node282
  · exact node283
  · exact node284
  · exact node285
private theorem node636 : Local (-1,0) (-2,3) (0,3) 2 := by
  exact landing NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 424 (by decide +kernel)
private theorem node637 : Local (0,1) (-2,3) (4,-1) 1 := by
  apply move (-2,3) (0,3) [(1,1),(-1,1),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node633
  · exact node634
  · exact node635
  · exact node636
private theorem node638 : Local (1,0) (-2,4) (4,-1) 0 := by
  apply move (-2,3) (4,-1) [(2,0),(0,0),(1,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node615
  · exact node620
  · exact node632
  · exact node637
private theorem node639 : Local (-1,0) (-2,4) (4,-1) 0 := by
  apply move (-2,4) (1,-1) [(-2,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node245
  · exact node246
  · exact node252
private theorem node640 : Local (0,2) (-2,4) (2,1) 1 := by
  apply move (-2,4) (2,3) [(-1,2),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node275
  · exact node276
  · exact node280
private theorem node641 : Local (0,0) (-2,4) (2,1) 1 := by
  exact landing AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2198 (by decide +kernel)
private theorem node642 : Local (-1,2) (-2,4) (2,1) 1 := by
  apply move (-2,4) (1,2) [(-1,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node270
  · exact node271
private theorem node643 : Local (-1,0) (-2,4) (2,1) 1 := by
  apply move (-1,3) (2,1) [(0,0),(-2,0),(-1,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node512
  · exact node513
  · exact node514
  · exact node515
private theorem node644 : Local (0,1) (-2,4) (4,-1) 0 := by
  apply move (-2,4) (2,1) [(0,2),(0,0),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node640
  · exact node641
  · exact node642
  · exact node643
private theorem node645 : Local (1,1) (-2,4) (4,-1) 0 := by
  apply move (-1,3) (4,-1) [(0,1),(1,0),(2,2),(2,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node494
  · exact node518
  · exact node522
  · exact node484
  · exact node488
private theorem node646 : Local (-1,1) (-2,4) (4,-1) 0 := by
  apply move (-2,4) (-2,-1) [(-1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node272
  · exact node281
  · exact node292
private theorem p27 : Post (-2,4) (4,-1) := by
  apply post [(1,0),(-1,0),(0,1),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node638
  · exact node639
  · exact node644
  · exact node645
  · exact node646
theorem allPosts {v h u : ℤ} (hv : 2≤v ∧ v≤4) (hh : 5≤h ∧ h≤6) (hu : 0≤u ∧ u≤4)
    (far : v-h ≤ -2 ∨ 2≤u) : Post (v-h,u) (v,-1) := by
  obtain ⟨v0,v1⟩ := hv;obtain ⟨h0,h1⟩ := hh;obtain ⟨u0,u1⟩ := hu
  interval_cases v <;> interval_cases h <;> interval_cases u <;> first | omega | assumption | exact p0 | exact p1 | exact p2 | exact p3 | exact p4 | exact p5 | exact p6 | exact p7 | exact p8 | exact p9 | exact p10 | exact p11 | exact p12 | exact p13 | exact p14 | exact p15 | exact p16 | exact p17 | exact p18 | exact p19 | exact p20 | exact p21 | exact p22 | exact p23 | exact p24 | exact p25 | exact p26 | exact p27
#print axioms allPosts
end OMA.S_oeis_a225551.SkewPursuit

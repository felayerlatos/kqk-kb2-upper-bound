import SeamBase
namespace OMA.S_oeis_a225551.Seam
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
private theorem node0 : Local ⟨10,5,10,7⟩ (0,0) (-3,0) (2,1) 0 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node1 : Local ⟨10,5,10,7⟩ (0,0) (-3,1) (2,1) 0 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2303 (by decide +kernel)
private theorem node2 : Local ⟨10,5,10,7⟩ (1,-1) (-2,1) (2,1) 1 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node3 : Local ⟨10,5,10,7⟩ (-1,-1) (-2,1) (2,1) 1 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1987 (by decide +kernel)
private theorem node4 : Local ⟨10,5,10,7⟩ (0,0) (-3,2) (2,1) 0 := by
  apply move (-2,1) (2,1) [(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node2
  · exact node3
private theorem node5 : Local ⟨10,4,11,7⟩ (0,0) (-2,0) (3,1) 0 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2321 (by decide +kernel)
private theorem node6 : Local ⟨10,4,11,7⟩ (1,-2) (-1,0) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1376 (by decide +kernel)
private theorem node7 : Local ⟨10,4,11,7⟩ (0,-2) (-1,0) (2,1) 2 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 250 (by decide +kernel)
private theorem node8 : Local ⟨10,4,11,7⟩ (1,-1) (-2,1) (2,1) 1 := by
  apply move (-1,0) (2,1) [(1,-2),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node6
  · exact node7
private theorem node9 : Local ⟨10,4,11,7⟩ (-2,-1) (-1,1) (2,1) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1650 (by decide +kernel)
private theorem node10 : Local ⟨10,4,11,7⟩ (0,-2) (-1,1) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1012 (by decide +kernel)
private theorem node11 : Local ⟨10,4,11,7⟩ (-2,-2) (-1,1) (2,1) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1649 (by decide +kernel)
private theorem node12 : Local ⟨10,4,11,7⟩ (-1,-1) (-2,1) (2,1) 1 := by
  apply move (-1,1) (2,1) [(-2,-1),(0,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node9
  · exact node10
  · exact node11
private theorem node13 : Local ⟨10,4,11,7⟩ (0,0) (-2,1) (3,1) 0 := by
  apply move (-2,1) (2,1) [(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node8
  · exact node12
private theorem node14 : Local ⟨10,4,11,7⟩ (2,-1) (-1,1) (3,1) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node15 : Local ⟨10,4,11,7⟩ (0,-1) (-1,1) (3,1) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1987 (by decide +kernel)
private theorem node16 : Local ⟨10,4,11,7⟩ (1,0) (-1,2) (3,1) 1 := by
  apply move (-1,1) (3,1) [(2,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node14
  · exact node15
private theorem node17 : Local ⟨10,4,11,7⟩ (-1,-1) (-1,2) (1,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1421 (by decide +kernel)
private theorem node18 : Local ⟨10,4,11,7⟩ (0,0) (-1,2) (-2,1) 2 := by
  apply move (-1,2) (1,-2) [(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node17
private theorem node19 : Local ⟨10,4,11,7⟩ (-1,-1) (-1,2) (-2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1676 (by decide +kernel)
private theorem node20 : Local ⟨10,4,11,7⟩ (-1,0) (-1,2) (3,1) 1 := by
  apply move (-1,2) (-2,1) [(0,0),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node18
  · exact node19
private theorem node21 : Local ⟨10,4,11,7⟩ (-1,-1) (0,1) (3,1) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1843 (by decide +kernel)
private theorem node22 : Local ⟨10,4,11,7⟩ (1,-2) (0,1) (3,1) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 526 (by decide +kernel)
private theorem node23 : Local ⟨10,4,11,7⟩ (-1,-2) (0,1) (3,1) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1842 (by decide +kernel)
private theorem node24 : Local ⟨10,4,11,7⟩ (0,-1) (-1,2) (3,1) 1 := by
  apply move (0,1) (3,1) [(-1,-1),(1,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node21
  · exact node22
  · exact node23
private theorem node25 : Local ⟨10,4,11,7⟩ (0,-2) (-1,2) (-4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 848 (by decide +kernel)
private theorem node26 : Local ⟨10,4,11,7⟩ (-2,-2) (-1,2) (-4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1043 (by decide +kernel)
private theorem node27 : Local ⟨10,4,11,7⟩ (-1,-1) (-1,2) (-4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 814 (by decide +kernel)
private theorem node28 : Local ⟨10,4,11,7⟩ (0,-1) (-1,2) (-4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 849 (by decide +kernel)
private theorem node29 : Local ⟨10,4,11,7⟩ (-1,-2) (-1,2) (0,1) 2 := by
  apply move (-1,2) (-4,-3) [(0,-2),(-2,-2),(-1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node25
  · exact node26
  · exact node27
  · exact node28
private theorem node30 : Local ⟨10,4,11,7⟩ (-1,-1) (-1,2) (-3,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 727 (by decide +kernel)
private theorem node31 : Local ⟨10,4,11,7⟩ (-2,0) (-1,2) (0,1) 2 := by
  apply move (-1,2) (-3,-2) [(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node30
private theorem node32 : Local ⟨10,4,11,7⟩ (-1,-2) (-1,2) (-4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 697 (by decide +kernel)
private theorem node33 : Local ⟨10,4,11,7⟩ (-3,-1) (-1,2) (-4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 783 (by decide +kernel)
private theorem node34 : Local ⟨10,4,11,7⟩ (-2,-2) (-1,2) (0,1) 2 := by
  apply move (-1,2) (-4,-3) [(-1,-2),(-1,-1),(-3,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node32
  · exact node27
  · exact node33
private theorem node35 : Local ⟨10,4,11,7⟩ (-1,-1) (-1,2) (3,1) 1 := by
  apply move (-1,2) (0,1) [(-1,-2),(-2,0),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node29
  · exact node31
  · exact node34
private theorem node36 : Local ⟨10,4,11,7⟩ (0,0) (-2,2) (3,1) 0 := by
  apply move (-1,2) (3,1) [(1,0),(-1,0),(0,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node16
  · exact node20
  · exact node24
  · exact node35
private theorem node37 : Local ⟨10,3,12,7⟩ (2,0) (0,2) (0,1) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 2798 (by decide +kernel)
private theorem node38 : Local ⟨10,3,12,7⟩ (1,-1) (0,2) (0,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3155 (by decide +kernel)
private theorem node39 : Local ⟨10,3,12,7⟩ (1,0) (0,2) (4,1) 1 := by
  apply move (0,2) (0,1) [(2,0),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node37
  · exact node38
private theorem node40 : Local ⟨10,3,12,7⟩ (0,-1) (0,2) (-2,0) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 527 (by decide +kernel)
private theorem node41 : Local ⟨10,3,12,7⟩ (1,-1) (0,2) (-2,0) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 540 (by decide +kernel)
private theorem node42 : Local ⟨10,3,12,7⟩ (0,0) (0,2) (-2,-5) 2 := by
  apply move (0,2) (-2,0) [(0,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node40
  · exact node41
private theorem node43 : Local ⟨10,3,12,7⟩ (-1,0) (0,2) (-2,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2404 (by decide +kernel)
private theorem node44 : Local ⟨10,3,12,7⟩ (0,0) (0,2) (-2,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2401 (by decide +kernel)
private theorem node45 : Local ⟨10,3,12,7⟩ (0,-2) (0,2) (-2,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2412 (by decide +kernel)
private theorem node46 : Local ⟨10,3,12,7⟩ (-1,-1) (0,2) (-2,-5) 2 := by
  apply move (0,2) (-2,-3) [(-1,0),(0,0),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node43
  · exact node44
  · exact node45
private theorem node47 : Local ⟨10,3,12,7⟩ (1,-1) (0,1) (-2,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 327 (by decide +kernel)
private theorem node48 : Local ⟨10,3,12,7⟩ (-1,-1) (0,1) (-2,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1763 (by decide +kernel)
private theorem node49 : Local ⟨10,3,12,7⟩ (0,-2) (0,1) (-2,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 273 (by decide +kernel)
private theorem node50 : Local ⟨10,3,12,7⟩ (-1,-2) (0,1) (-2,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 272 (by decide +kernel)
private theorem node51 : Local ⟨10,3,12,7⟩ (0,-1) (0,2) (-2,-5) 2 := by
  apply move (0,1) (-2,-5) [(1,-1),(-1,-1),(0,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node47
  · exact node48
  · exact node49
  · exact node50
private theorem node52 : Local ⟨10,3,12,7⟩ (-1,0) (0,2) (4,1) 1 := by
  apply move (0,2) (-2,-5) [(0,0),(-1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node42
  · exact node46
  · exact node51
private theorem node53 : Local ⟨10,3,12,7⟩ (1,-2) (0,2) (-3,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 848 (by decide +kernel)
private theorem node54 : Local ⟨10,3,12,7⟩ (-1,-2) (0,2) (-3,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1043 (by decide +kernel)
private theorem node55 : Local ⟨10,3,12,7⟩ (0,-1) (0,2) (-3,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 814 (by decide +kernel)
private theorem node56 : Local ⟨10,3,12,7⟩ (1,-1) (0,2) (-3,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 849 (by decide +kernel)
private theorem node57 : Local ⟨10,3,12,7⟩ (0,-2) (0,2) (1,1) 2 := by
  apply move (0,2) (-3,-3) [(1,-2),(-1,-2),(0,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node53
  · exact node54
  · exact node55
  · exact node56
private theorem node58 : Local ⟨10,3,12,7⟩ (0,-1) (0,2) (-2,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 727 (by decide +kernel)
private theorem node59 : Local ⟨10,3,12,7⟩ (-1,0) (0,2) (1,1) 2 := by
  apply move (0,2) (-2,-2) [(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node58
private theorem node60 : Local ⟨10,3,12,7⟩ (0,-2) (0,2) (-3,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 697 (by decide +kernel)
private theorem node61 : Local ⟨10,3,12,7⟩ (-2,-1) (0,2) (-3,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 783 (by decide +kernel)
private theorem node62 : Local ⟨10,3,12,7⟩ (-1,-2) (0,2) (1,1) 2 := by
  apply move (0,2) (-3,-3) [(0,-2),(0,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node60
  · exact node55
  · exact node61
private theorem node63 : Local ⟨10,3,12,7⟩ (0,-1) (0,2) (4,1) 1 := by
  apply move (0,2) (1,1) [(0,-2),(-1,0),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node57
  · exact node59
  · exact node62
private theorem node64 : Local ⟨10,3,12,7⟩ (0,-1) (1,1) (4,1) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1843 (by decide +kernel)
private theorem node65 : Local ⟨10,3,12,7⟩ (2,-2) (1,1) (4,1) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 526 (by decide +kernel)
private theorem node66 : Local ⟨10,3,12,7⟩ (0,-2) (1,1) (4,1) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1842 (by decide +kernel)
private theorem node67 : Local ⟨10,3,12,7⟩ (1,-1) (0,2) (4,1) 1 := by
  apply move (1,1) (4,1) [(0,-1),(2,-2),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node64
  · exact node65
  · exact node66
private theorem node68 : Local ⟨10,3,12,7⟩ (-1,-1) (0,2) (-2,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 749 (by decide +kernel)
private theorem node69 : Local ⟨10,3,12,7⟩ (0,-1) (0,2) (-2,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2408 (by decide +kernel)
private theorem node70 : Local ⟨10,3,12,7⟩ (0,-3) (0,2) (-2,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 755 (by decide +kernel)
private theorem node71 : Local ⟨10,3,12,7⟩ (-1,-2) (0,2) (-2,1) 2 := by
  apply move (0,2) (-2,-4) [(-1,-1),(0,-1),(0,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node68
  · exact node69
  · exact node70
private theorem node72 : Local ⟨10,3,12,7⟩ (0,0) (0,2) (-2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 633 (by decide +kernel)
private theorem node73 : Local ⟨10,3,12,7⟩ (0,-2) (0,2) (-2,1) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1110 (by decide +kernel)
private theorem node74 : Local ⟨10,3,12,7⟩ (-1,-1) (0,2) (4,1) 1 := by
  apply move (0,2) (-2,1) [(-1,-2),(0,0),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node71
  · exact node72
  · exact node73
private theorem node75 : Local ⟨10,3,12,7⟩ (0,0) (-1,2) (4,1) 0 := by
  apply move (0,2) (4,1) [(1,0),(-1,0),(0,-1),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node39
  · exact node52
  · exact node63
  · exact node67
  · exact node74
private theorem node76 : Local ⟨10,6,11,8⟩ (-1,0) (-3,0) (2,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node77 : Local ⟨10,6,11,8⟩ (1,-1) (-3,0) (2,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node78 : Local ⟨10,6,11,8⟩ (-1,-1) (-3,0) (2,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3069 (by decide +kernel)
private theorem node79 : Local ⟨10,6,11,8⟩ (0,0) (-4,0) (2,1) 0 := by
  apply move (-3,0) (2,1) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node76
  · exact node77
  · exact node78
private theorem node80 : Local ⟨10,6,11,8⟩ (0,0) (-4,1) (2,1) 0 := by
  apply move (-3,0) (2,1) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node76
  · exact node77
  · exact node78
private theorem node81 : Local ⟨10,6,11,8⟩ (0,0) (-3,0) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node82 : Local ⟨10,6,11,8⟩ (-1,-1) (-3,0) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3069 (by decide +kernel)
private theorem node83 : Local ⟨10,6,11,8⟩ (-1,0) (-3,1) (2,1) 1 := by
  apply move (-3,0) (2,1) [(0,0),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node81
  · exact node82
private theorem node84 : Local ⟨10,6,11,8⟩ (1,-1) (-3,1) (2,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1808 (by decide +kernel)
private theorem node85 : Local ⟨10,6,11,8⟩ (-1,-2) (-3,1) (0,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3405 (by decide +kernel)
private theorem node86 : Local ⟨10,6,11,8⟩ (-2,-2) (-3,1) (0,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1012 (by decide +kernel)
private theorem node87 : Local ⟨10,6,11,8⟩ (-1,-1) (-3,1) (2,1) 1 := by
  apply move (-3,1) (0,1) [(-1,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node85
  · exact node86
private theorem node88 : Local ⟨10,6,11,8⟩ (0,0) (-4,2) (2,1) 0 := by
  apply move (-3,1) (2,1) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node83
  · exact node84
  · exact node87
private theorem node89 : Local ⟨10,5,12,8⟩ (1,0) (-2,0) (3,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node90 : Local ⟨10,5,12,8⟩ (0,-1) (-2,0) (3,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3069 (by decide +kernel)
private theorem node91 : Local ⟨10,5,12,8⟩ (0,0) (-3,0) (3,1) 0 := by
  apply move (-2,0) (3,1) [(1,0),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node89
  · exact node90
private theorem node92 : Local ⟨10,5,12,8⟩ (0,0) (-3,1) (3,1) 0 := by
  apply move (-2,0) (3,1) [(1,0),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node89
  · exact node90
private theorem node93 : Local ⟨10,5,12,8⟩ (1,0) (-2,1) (3,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2303 (by decide +kernel)
private theorem node94 : Local ⟨10,5,12,8⟩ (0,-2) (-2,1) (1,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3405 (by decide +kernel)
private theorem node95 : Local ⟨10,5,12,8⟩ (-1,-2) (-2,1) (1,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1012 (by decide +kernel)
private theorem node96 : Local ⟨10,5,12,8⟩ (0,-1) (-2,1) (3,1) 1 := by
  apply move (-2,1) (1,1) [(0,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node94
  · exact node95
private theorem node97 : Local ⟨10,5,12,8⟩ (0,-1) (-1,1) (3,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2354 (by decide +kernel)
private theorem node98 : Local ⟨10,5,12,8⟩ (-2,-1) (-1,1) (3,1) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1625 (by decide +kernel)
private theorem node99 : Local ⟨10,5,12,8⟩ (-1,-2) (-1,1) (3,1) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1622 (by decide +kernel)
private theorem node100 : Local ⟨10,5,12,8⟩ (-2,-2) (-1,1) (3,1) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1624 (by decide +kernel)
private theorem node101 : Local ⟨10,5,12,8⟩ (-1,-1) (-2,1) (3,1) 1 := by
  apply move (-1,1) (3,1) [(0,-1),(-2,-1),(-1,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node97
  · exact node98
  · exact node99
  · exact node100
private theorem node102 : Local ⟨10,5,12,8⟩ (0,0) (-3,2) (3,1) 0 := by
  apply move (-2,1) (3,1) [(1,0),(0,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node93
  · exact node96
  · exact node101
private theorem node103 : Local ⟨10,4,13,8⟩ (1,-1) (-2,0) (2,1) 1 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node104 : Local ⟨10,4,13,8⟩ (0,0) (-2,0) (4,1) 0 := by
  apply move (-2,0) (2,1) [(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node103
private theorem node105 : Local ⟨10,4,13,8⟩ (1,-2) (-1,0) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1376 (by decide +kernel)
private theorem node106 : Local ⟨10,4,13,8⟩ (0,-2) (-1,0) (2,1) 2 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 250 (by decide +kernel)
private theorem node107 : Local ⟨10,4,13,8⟩ (1,-1) (-2,1) (2,1) 1 := by
  apply move (-1,0) (2,1) [(1,-2),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node105
  · exact node106
private theorem node108 : Local ⟨10,4,13,8⟩ (-2,-1) (-1,1) (2,1) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1650 (by decide +kernel)
private theorem node109 : Local ⟨10,4,13,8⟩ (0,-2) (-1,1) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1012 (by decide +kernel)
private theorem node110 : Local ⟨10,4,13,8⟩ (-2,-2) (-1,1) (2,1) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1649 (by decide +kernel)
private theorem node111 : Local ⟨10,4,13,8⟩ (-1,-1) (-2,1) (2,1) 1 := by
  apply move (-1,1) (2,1) [(-2,-1),(0,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node108
  · exact node109
  · exact node110
private theorem node112 : Local ⟨10,4,13,8⟩ (0,0) (-2,1) (4,1) 0 := by
  apply move (-2,1) (2,1) [(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node107
  · exact node111
private theorem node113 : Local ⟨10,4,13,8⟩ (1,0) (-1,2) (-1,1) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 2798 (by decide +kernel)
private theorem node114 : Local ⟨10,4,13,8⟩ (0,-1) (-1,2) (-1,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3155 (by decide +kernel)
private theorem node115 : Local ⟨10,4,13,8⟩ (0,0) (-1,2) (2,1) 2 := by
  apply move (-1,2) (-1,1) [(1,0),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node113
  · exact node114
private theorem node116 : Local ⟨10,4,13,8⟩ (-1,0) (-1,2) (-3,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2381 (by decide +kernel)
private theorem node117 : Local ⟨10,4,13,8⟩ (-2,-1) (-1,2) (-3,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 749 (by decide +kernel)
private theorem node118 : Local ⟨10,4,13,8⟩ (-1,-1) (-1,2) (-3,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2408 (by decide +kernel)
private theorem node119 : Local ⟨10,4,13,8⟩ (-2,0) (-1,2) (2,1) 2 := by
  apply move (-1,2) (-3,-4) [(-1,0),(-2,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node116
  · exact node117
  · exact node118
private theorem node120 : Local ⟨10,4,13,8⟩ (-2,-1) (-1,1) (2,1) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1650 (by decide +kernel)
private theorem node121 : Local ⟨10,4,13,8⟩ (0,-2) (-1,1) (2,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1012 (by decide +kernel)
private theorem node122 : Local ⟨10,4,13,8⟩ (-2,-2) (-1,1) (2,1) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1649 (by decide +kernel)
private theorem node123 : Local ⟨10,4,13,8⟩ (-1,-1) (-1,2) (2,1) 2 := by
  apply move (-1,1) (2,1) [(-2,-1),(0,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node120
  · exact node121
  · exact node122
private theorem node124 : Local ⟨10,4,13,8⟩ (-2,0) (-1,2) (-3,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1763 (by decide +kernel)
private theorem node125 : Local ⟨10,4,13,8⟩ (-2,-2) (-1,2) (-3,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2383 (by decide +kernel)
private theorem node126 : Local ⟨10,4,13,8⟩ (-2,-1) (-1,2) (2,1) 2 := by
  apply move (-1,2) (-3,-4) [(-1,-1),(-2,0),(-2,-2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node118
  · exact node124
  · exact node125
  · exact node116
private theorem node127 : Local ⟨10,4,13,8⟩ (-1,0) (-2,2) (2,1) 1 := by
  apply move (-1,2) (2,1) [(0,0),(-2,0),(-1,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node115
  · exact node119
  · exact node123
  · exact node126
private theorem node128 : Local ⟨10,4,13,8⟩ (1,-2) (-1,1) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3405 (by decide +kernel)
private theorem node129 : Local ⟨10,4,13,8⟩ (1,-1) (-2,2) (2,1) 1 := by
  apply move (-1,1) (2,1) [(1,-2),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node128
  · exact node109
private theorem node130 : Local ⟨10,4,13,8⟩ (-1,-1) (-2,2) (2,1) 1 := by
  apply move (-1,1) (2,1) [(-2,-1),(0,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node108
  · exact node109
  · exact node110
private theorem node131 : Local ⟨10,4,13,8⟩ (0,0) (-2,2) (4,1) 0 := by
  apply move (-2,2) (2,1) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node127
  · exact node129
  · exact node130
private theorem node132 : Local ⟨9,5,12,10⟩ (1,-1) (-2,0) (2,1) 1 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node133 : Local ⟨9,5,12,10⟩ (0,0) (-2,0) (3,2) 0 := by
  apply move (-2,0) (2,1) [(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node132
private theorem node134 : Local ⟨9,5,12,10⟩ (1,0) (-2,0) (2,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2318 (by decide +kernel)
private theorem node135 : Local ⟨9,5,12,10⟩ (0,1) (-2,0) (3,2) 1 := by
  apply move (-2,0) (2,2) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node134
private theorem node136 : Local ⟨9,5,12,10⟩ (2,0) (-1,0) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node137 : Local ⟨9,5,12,10⟩ (1,1) (-2,0) (3,2) 1 := by
  apply move (-1,0) (3,2) [(2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node136
private theorem node138 : Local ⟨9,5,12,10⟩ (0,-1) (-2,0) (2,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2773 (by decide +kernel)
private theorem node139 : Local ⟨9,5,12,10⟩ (1,-2) (-2,0) (2,2) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 490 (by decide +kernel)
private theorem node140 : Local ⟨9,5,12,10⟩ (0,-2) (-2,0) (2,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2314 (by decide +kernel)
private theorem node141 : Local ⟨9,5,12,10⟩ (1,-1) (-2,0) (3,2) 1 := by
  apply move (-2,0) (2,2) [(0,-1),(1,0),(1,-2),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node138
  · exact node134
  · exact node139
  · exact node140
private theorem node142 : Local ⟨9,5,12,10⟩ (0,0) (-2,1) (3,2) 0 := by
  apply move (-2,0) (3,2) [(0,1),(1,1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node135
  · exact node137
  · exact node141
private theorem node143 : Local ⟨9,5,12,10⟩ (0,0) (-1,2) (-2,-3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2586 (by decide +kernel)
private theorem node144 : Local ⟨9,5,12,10⟩ (-1,-1) (-1,2) (-2,-3) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1633 (by decide +kernel)
private theorem node145 : Local ⟨9,5,12,10⟩ (-1,0) (-1,2) (3,2) 1 := by
  apply move (-1,2) (-2,-3) [(0,0),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node143
  · exact node144
private theorem node146 : Local ⟨9,5,12,10⟩ (1,1) (-1,2) (3,2) 1 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1975 (by decide +kernel)
private theorem node147 : Local ⟨9,5,12,10⟩ (2,-1) (0,1) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 92 (by decide +kernel)
private theorem node148 : Local ⟨9,5,12,10⟩ (1,-2) (0,1) (3,2) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1372 (by decide +kernel)
private theorem node149 : Local ⟨9,5,12,10⟩ (2,0) (0,1) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2200 (by decide +kernel)
private theorem node150 : Local ⟨9,5,12,10⟩ (2,-2) (0,1) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1729 (by decide +kernel)
private theorem node151 : Local ⟨9,5,12,10⟩ (0,-2) (0,1) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1736 (by decide +kernel)
private theorem node152 : Local ⟨9,5,12,10⟩ (1,-1) (-1,2) (3,2) 1 := by
  apply move (0,1) (3,2) [(2,-1),(1,-2),(2,0),(2,-2),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node147
  · exact node148
  · exact node149
  · exact node150
  · exact node151
private theorem node153 : Local ⟨9,5,12,10⟩ (-1,0) (-1,2) (-2,-3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2580 (by decide +kernel)
private theorem node154 : Local ⟨9,5,12,10⟩ (0,-2) (-1,2) (-2,-3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2585 (by decide +kernel)
private theorem node155 : Local ⟨9,5,12,10⟩ (-1,-1) (-1,2) (3,2) 1 := by
  apply move (-1,2) (-2,-3) [(-1,0),(0,0),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node153
  · exact node143
  · exact node154
private theorem node156 : Local ⟨9,5,12,10⟩ (0,0) (-2,2) (3,2) 0 := by
  apply move (-1,2) (3,2) [(-1,0),(1,1),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node145
  · exact node146
  · exact node152
  · exact node155
private theorem node157 : Local ⟨9,5,12,10⟩ (0,0) (-2,3) (3,2) 0 := by
  apply move (-1,2) (3,2) [(-1,0),(1,1),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node145
  · exact node146
  · exact node152
  · exact node155
private theorem node158 : Local ⟨9,4,13,10⟩ (-1,-1) (0,1) (2,0) 2 := by
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 3105 (by decide +kernel)
private theorem node159 : Local ⟨9,4,13,10⟩ (0,-2) (0,1) (2,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 536 (by decide +kernel)
private theorem node160 : Local ⟨9,4,13,10⟩ (1,-1) (0,1) (2,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1525 (by decide +kernel)
private theorem node161 : Local ⟨9,4,13,10⟩ (1,-3) (0,1) (2,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1524 (by decide +kernel)
private theorem node162 : Local ⟨9,4,13,10⟩ (0,-1) (0,1) (2,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 537 (by decide +kernel)
private theorem node163 : Local ⟨9,4,13,10⟩ (1,-2) (0,1) (2,0) 2 := by
  apply move (0,1) (2,-5) [(0,-2),(1,-1),(1,-3),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node159
  · exact node160
  · exact node161
  · exact node162
private theorem node164 : Local ⟨9,4,13,10⟩ (-1,-2) (0,1) (2,0) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1179 (by decide +kernel)
private theorem node165 : Local ⟨9,4,13,10⟩ (0,-1) (-1,2) (2,0) 1 := by
  apply move (0,1) (2,0) [(-1,-1),(1,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node158
  · exact node163
  · exact node164
private theorem node166 : Local ⟨9,4,13,10⟩ (1,-2) (0,1) (-1,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1912 (by decide +kernel)
private theorem node167 : Local ⟨9,4,13,10⟩ (0,-1) (-1,2) (-1,-3) 2 := by
  apply move (0,1) (-1,-3) [(1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node166
private theorem node168 : Local ⟨9,4,13,10⟩ (-2,0) (-1,2) (-3,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2404 (by decide +kernel)
private theorem node169 : Local ⟨9,4,13,10⟩ (-1,0) (-1,2) (-3,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1148 (by decide +kernel)
private theorem node170 : Local ⟨9,4,13,10⟩ (-1,-2) (-1,2) (-3,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2412 (by decide +kernel)
private theorem node171 : Local ⟨9,4,13,10⟩ (-2,-1) (-1,2) (-1,-3) 2 := by
  apply move (-1,2) (-3,-3) [(-2,0),(-1,0),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node168
  · exact node169
  · exact node170
private theorem node172 : Local ⟨9,4,13,10⟩ (1,0) (0,2) (-1,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2586 (by decide +kernel)
private theorem node173 : Local ⟨9,4,13,10⟩ (0,-1) (0,2) (-1,-3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1633 (by decide +kernel)
private theorem node174 : Local ⟨9,4,13,10⟩ (0,0) (-1,2) (-1,-3) 2 := by
  apply move (0,2) (-1,-3) [(1,0),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node172
  · exact node173
private theorem node175 : Local ⟨9,4,13,10⟩ (-2,-1) (-1,2) (-3,-3) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 646 (by decide +kernel)
private theorem node176 : Local ⟨9,4,13,10⟩ (-2,0) (-1,2) (-1,-3) 2 := by
  apply move (-1,2) (-3,-3) [(-1,0),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node169
  · exact node175
private theorem node177 : Local ⟨9,4,13,10⟩ (-1,-1) (-1,2) (2,0) 1 := by
  apply move (-1,2) (-1,-3) [(0,-1),(-2,-1),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node167
  · exact node171
  · exact node174
  · exact node176
private theorem node178 : Local ⟨9,4,13,10⟩ (0,0) (-1,2) (4,2) 0 := by
  apply move (-1,2) (2,0) [(0,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node165
  · exact node177
private theorem node179 : Local ⟨9,4,13,10⟩ (1,0) (0,2) (4,2) 1 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1987 (by decide +kernel)
private theorem node180 : Local ⟨9,4,13,10⟩ (1,0) (0,2) (-2,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 726 (by decide +kernel)
private theorem node181 : Local ⟨9,4,13,10⟩ (0,0) (0,2) (-2,-4) 2 := by
  apply move (0,2) (-2,-1) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node180
private theorem node182 : Local ⟨9,4,13,10⟩ (-1,-1) (0,2) (-2,-4) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 272 (by decide +kernel)
private theorem node183 : Local ⟨9,4,13,10⟩ (0,-1) (0,2) (-2,-4) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 273 (by decide +kernel)
private theorem node184 : Local ⟨9,4,13,10⟩ (-1,0) (0,2) (4,2) 1 := by
  apply move (0,2) (-2,-4) [(0,0),(-1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node181
  · exact node182
  · exact node183
private theorem node185 : Local ⟨9,4,13,10⟩ (-1,-1) (0,1) (4,2) 2 := by
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 2524 (by decide +kernel)
private theorem node186 : Local ⟨9,4,13,10⟩ (2,-2) (1,0) (4,2) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 125 (by decide +kernel)
private theorem node187 : Local ⟨9,4,13,10⟩ (1,-3) (1,0) (4,2) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 541 (by decide +kernel)
private theorem node188 : Local ⟨9,4,13,10⟩ (2,-3) (1,0) (4,2) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 537 (by decide +kernel)
private theorem node189 : Local ⟨9,4,13,10⟩ (0,-3) (1,0) (4,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2293 (by decide +kernel)
private theorem node190 : Local ⟨9,4,13,10⟩ (1,-2) (0,1) (4,2) 2 := by
  apply move (1,0) (4,2) [(2,-2),(1,-3),(2,-3),(0,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node186
  · exact node187
  · exact node188
  · exact node189
private theorem node191 : Local ⟨9,4,13,10⟩ (-1,-2) (0,1) (4,2) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 696 (by decide +kernel)
private theorem node192 : Local ⟨9,4,13,10⟩ (0,-1) (0,2) (4,2) 1 := by
  apply move (0,1) (4,2) [(-1,-1),(1,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node185
  · exact node190
  · exact node191
private theorem node193 : Local ⟨9,4,13,10⟩ (-1,0) (0,2) (-2,-4) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1763 (by decide +kernel)
private theorem node194 : Local ⟨9,4,13,10⟩ (-1,-2) (0,2) (-2,-4) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 291 (by decide +kernel)
private theorem node195 : Local ⟨9,4,13,10⟩ (-1,-1) (0,2) (4,2) 1 := by
  apply move (0,2) (-2,-4) [(0,-1),(-1,0),(-1,-2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node183
  · exact node193
  · exact node194
  · exact node181
private theorem node196 : Local ⟨9,4,13,10⟩ (0,0) (-1,3) (4,2) 0 := by
  apply move (0,2) (4,2) [(1,0),(-1,0),(0,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node179
  · exact node184
  · exact node192
  · exact node195
private theorem node197 : Local ⟨9,6,13,11⟩ (1,0) (-2,0) (2,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node198 : Local ⟨9,6,13,11⟩ (0,1) (-2,0) (3,2) 1 := by
  apply move (-2,0) (2,2) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node197
private theorem node199 : Local ⟨9,6,13,11⟩ (2,0) (-1,0) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node200 : Local ⟨9,6,13,11⟩ (1,1) (-2,0) (3,2) 1 := by
  apply move (-1,0) (3,2) [(2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node199
private theorem node201 : Local ⟨9,6,13,11⟩ (1,-2) (-2,0) (2,1) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 494 (by decide +kernel)
private theorem node202 : Local ⟨9,6,13,11⟩ (0,0) (-2,0) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2208 (by decide +kernel)
private theorem node203 : Local ⟨9,6,13,11⟩ (0,-2) (-2,0) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1366 (by decide +kernel)
private theorem node204 : Local ⟨9,6,13,11⟩ (1,-1) (-2,0) (3,2) 1 := by
  apply move (-2,0) (2,1) [(1,-2),(0,0),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node201
  · exact node202
  · exact node203
private theorem node205 : Local ⟨9,6,13,11⟩ (0,0) (-3,0) (3,2) 0 := by
  apply move (-2,0) (3,2) [(0,1),(1,1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node198
  · exact node200
  · exact node204
private theorem node206 : Local ⟨9,6,13,11⟩ (0,0) (-3,1) (3,2) 0 := by
  apply move (-2,0) (3,2) [(0,1),(1,1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node198
  · exact node200
  · exact node204
private theorem node207 : Local ⟨9,6,13,11⟩ (0,0) (-1,2) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2354 (by decide +kernel)
private theorem node208 : Local ⟨9,6,13,11⟩ (-2,0) (-1,2) (3,2) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1625 (by decide +kernel)
private theorem node209 : Local ⟨9,6,13,11⟩ (-1,-1) (-1,2) (3,2) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1622 (by decide +kernel)
private theorem node210 : Local ⟨9,6,13,11⟩ (-2,-1) (-1,2) (3,2) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1624 (by decide +kernel)
private theorem node211 : Local ⟨9,6,13,11⟩ (-1,0) (-2,2) (3,2) 1 := by
  apply move (-1,2) (3,2) [(0,0),(-2,0),(-1,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node207
  · exact node208
  · exact node209
  · exact node210
private theorem node212 : Local ⟨9,6,13,11⟩ (1,1) (-2,1) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node213 : Local ⟨9,6,13,11⟩ (0,0) (-2,1) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3069 (by decide +kernel)
private theorem node214 : Local ⟨9,6,13,11⟩ (0,1) (-2,2) (3,2) 1 := by
  apply move (-2,1) (3,2) [(1,1),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node212
  · exact node213
private theorem node215 : Local ⟨9,6,13,11⟩ (1,1) (-2,2) (3,2) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2303 (by decide +kernel)
private theorem node216 : Local ⟨9,6,13,11⟩ (1,-2) (-2,2) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2356 (by decide +kernel)
private theorem node217 : Local ⟨9,6,13,11⟩ (0,0) (-2,2) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2355 (by decide +kernel)
private theorem node218 : Local ⟨9,6,13,11⟩ (0,-2) (-2,2) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2352 (by decide +kernel)
private theorem node219 : Local ⟨9,6,13,11⟩ (1,-1) (-2,2) (3,2) 1 := by
  apply move (-2,2) (2,1) [(1,-2),(0,0),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node216
  · exact node217
  · exact node218
private theorem node220 : Local ⟨9,6,13,11⟩ (-2,-1) (-1,1) (3,2) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 678 (by decide +kernel)
private theorem node221 : Local ⟨9,6,13,11⟩ (0,-2) (-1,1) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1250 (by decide +kernel)
private theorem node222 : Local ⟨9,6,13,11⟩ (-2,-2) (-1,1) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1244 (by decide +kernel)
private theorem node223 : Local ⟨9,6,13,11⟩ (-1,-1) (-2,2) (3,2) 1 := by
  apply move (-1,1) (3,2) [(-2,-1),(0,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node220
  · exact node221
  · exact node222
private theorem node224 : Local ⟨9,6,13,11⟩ (0,0) (-3,2) (3,2) 0 := by
  apply move (-2,2) (3,2) [(-1,0),(0,1),(1,1),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node211
  · exact node214
  · exact node215
  · exact node219
  · exact node223
private theorem node225 : Local ⟨9,6,13,11⟩ (0,0) (-3,3) (3,2) 0 := by
  apply move (-2,2) (3,2) [(-1,0),(0,1),(1,1),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node211
  · exact node214
  · exact node215
  · exact node219
  · exact node223
private theorem node226 : Local ⟨9,5,14,11⟩ (0,-1) (-2,0) (1,2) 1 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1917 (by decide +kernel)
private theorem node227 : Local ⟨9,5,14,11⟩ (0,0) (-2,0) (4,2) 0 := by
  apply move (-2,0) (1,2) [(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node226
private theorem node228 : Local ⟨9,5,14,11⟩ (1,0) (-2,1) (2,2) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node229 : Local ⟨9,5,14,11⟩ (0,1) (-2,1) (2,0) 1 := by
  apply move (-2,1) (2,2) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node228
private theorem node230 : Local ⟨9,5,14,11⟩ (1,-2) (-2,0) (2,0) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node231 : Local ⟨9,5,14,11⟩ (-1,-2) (-2,0) (2,0) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1539 (by decide +kernel)
private theorem node232 : Local ⟨9,5,14,11⟩ (0,-1) (-2,1) (2,0) 1 := by
  apply move (-2,0) (2,0) [(1,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node230
  · exact node231
private theorem node233 : Local ⟨9,5,14,11⟩ (0,-1) (-2,1) (-2,0) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 604 (by decide +kernel)
private theorem node234 : Local ⟨9,5,14,11⟩ (-1,-2) (-2,1) (-2,0) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 164 (by decide +kernel)
private theorem node235 : Local ⟨9,5,14,11⟩ (-1,-1) (-2,1) (2,0) 1 := by
  apply move (-2,1) (-2,0) [(0,-1),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node233
  · exact node234
private theorem node236 : Local ⟨9,5,14,11⟩ (0,0) (-2,1) (4,2) 0 := by
  apply move (-2,1) (2,0) [(0,1),(0,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node229
  · exact node232
  · exact node235
private theorem node237 : Local ⟨9,5,14,11⟩ (-1,-1) (-1,1) (1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 256 (by decide +kernel)
private theorem node238 : Local ⟨9,5,14,11⟩ (-1,-2) (-1,1) (1,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 536 (by decide +kernel)
private theorem node239 : Local ⟨9,5,14,11⟩ (0,-1) (-1,1) (1,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1525 (by decide +kernel)
private theorem node240 : Local ⟨9,5,14,11⟩ (0,-3) (-1,1) (1,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1524 (by decide +kernel)
private theorem node241 : Local ⟨9,5,14,11⟩ (-1,-1) (-1,1) (1,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 537 (by decide +kernel)
private theorem node242 : Local ⟨9,5,14,11⟩ (0,-2) (-1,1) (1,2) 2 := by
  apply move (-1,1) (1,-5) [(-1,-2),(0,-1),(0,-3),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node238
  · exact node239
  · exact node240
  · exact node241
private theorem node243 : Local ⟨9,5,14,11⟩ (0,-2) (-1,1) (-4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 611 (by decide +kernel)
private theorem node244 : Local ⟨9,5,14,11⟩ (-2,-2) (-1,1) (-4,-3) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 381 (by decide +kernel)
private theorem node245 : Local ⟨9,5,14,11⟩ (-1,-1) (-1,1) (-4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1913 (by decide +kernel)
private theorem node246 : Local ⟨9,5,14,11⟩ (0,-1) (-1,1) (-4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 612 (by decide +kernel)
private theorem node247 : Local ⟨9,5,14,11⟩ (-1,-2) (-1,1) (1,2) 2 := by
  apply move (-1,1) (-4,-3) [(0,-2),(-2,-2),(-1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node243
  · exact node244
  · exact node245
  · exact node246
private theorem node248 : Local ⟨9,5,14,11⟩ (0,-1) (-2,2) (1,2) 1 := by
  apply move (-1,1) (1,2) [(-1,-1),(0,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node237
  · exact node242
  · exact node247
private theorem node249 : Local ⟨9,5,14,11⟩ (0,-1) (-1,1) (1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2190 (by decide +kernel)
private theorem node250 : Local ⟨9,5,14,11⟩ (-1,-2) (-1,1) (-4,-3) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 379 (by decide +kernel)
private theorem node251 : Local ⟨9,5,14,11⟩ (-3,-1) (-1,1) (-4,-3) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 393 (by decide +kernel)
private theorem node252 : Local ⟨9,5,14,11⟩ (-2,-2) (-1,1) (1,2) 2 := by
  apply move (-1,1) (-4,-3) [(-1,-2),(-1,-1),(-3,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node250
  · exact node245
  · exact node251
private theorem node253 : Local ⟨9,5,14,11⟩ (-1,-1) (-2,2) (1,2) 1 := by
  apply move (-1,1) (1,2) [(0,-1),(-1,-2),(0,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node249
  · exact node247
  · exact node242
  · exact node252
private theorem node254 : Local ⟨9,5,14,11⟩ (0,0) (-2,2) (4,2) 0 := by
  apply move (-2,2) (1,2) [(0,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node248
  · exact node253
private theorem node255 : Local ⟨9,5,14,11⟩ (1,-1) (-1,2) (2,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3405 (by decide +kernel)
private theorem node256 : Local ⟨9,5,14,11⟩ (0,-1) (-1,2) (2,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1012 (by decide +kernel)
private theorem node257 : Local ⟨9,5,14,11⟩ (1,0) (-1,2) (4,2) 1 := by
  apply move (-1,2) (2,2) [(1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node255
  · exact node256
private theorem node258 : Local ⟨9,5,14,11⟩ (-2,0) (-1,2) (1,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1420 (by decide +kernel)
private theorem node259 : Local ⟨9,5,14,11⟩ (-1,0) (-1,2) (4,2) 1 := by
  apply move (-1,2) (1,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node258
private theorem node260 : Local ⟨9,5,14,11⟩ (-1,-1) (0,1) (4,2) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 678 (by decide +kernel)
private theorem node261 : Local ⟨9,5,14,11⟩ (1,-2) (0,1) (4,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1250 (by decide +kernel)
private theorem node262 : Local ⟨9,5,14,11⟩ (-1,-2) (0,1) (4,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1244 (by decide +kernel)
private theorem node263 : Local ⟨9,5,14,11⟩ (0,-1) (-1,2) (4,2) 1 := by
  apply move (0,1) (4,2) [(-1,-1),(1,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node260
  · exact node261
  · exact node262
private theorem node264 : Local ⟨9,5,14,11⟩ (2,1) (-1,1) (4,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node265 : Local ⟨9,5,14,11⟩ (1,0) (-1,1) (4,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3069 (by decide +kernel)
private theorem node266 : Local ⟨9,5,14,11⟩ (1,1) (-1,2) (4,2) 1 := by
  apply move (-1,1) (4,2) [(2,1),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node264
  · exact node265
private theorem node267 : Local ⟨9,5,14,11⟩ (0,0) (-1,2) (-3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 726 (by decide +kernel)
private theorem node268 : Local ⟨9,5,14,11⟩ (-1,0) (-1,2) (1,-1) 2 := by
  apply move (-1,2) (-3,-1) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node267
private theorem node269 : Local ⟨9,5,14,11⟩ (-1,-1) (-1,2) (-2,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 265 (by decide +kernel)
private theorem node270 : Local ⟨9,5,14,11⟩ (0,-1) (-1,2) (-2,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 270 (by decide +kernel)
private theorem node271 : Local ⟨9,5,14,11⟩ (0,-3) (-1,2) (-2,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 216 (by decide +kernel)
private theorem node272 : Local ⟨9,5,14,11⟩ (-1,-2) (-1,2) (1,-1) 2 := by
  apply move (-1,2) (-2,-4) [(-1,-1),(0,-1),(0,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node269
  · exact node270
  · exact node271
private theorem node273 : Local ⟨9,5,14,11⟩ (-1,-2) (-1,2) (-3,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 935 (by decide +kernel)
private theorem node274 : Local ⟨9,5,14,11⟩ (-2,-1) (-1,2) (-3,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 817 (by decide +kernel)
private theorem node275 : Local ⟨9,5,14,11⟩ (-2,-3) (-1,2) (-3,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 816 (by decide +kernel)
private theorem node276 : Local ⟨9,5,14,11⟩ (-1,-1) (-1,2) (-3,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 819 (by decide +kernel)
private theorem node277 : Local ⟨9,5,14,11⟩ (-2,-2) (-1,2) (1,-1) 2 := by
  apply move (-1,2) (-3,-5) [(-1,-2),(-2,-1),(-2,-3),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node273
  · exact node274
  · exact node275
  · exact node276
private theorem node278 : Local ⟨9,5,14,11⟩ (-1,-1) (-1,2) (4,2) 1 := by
  apply move (-1,2) (1,-1) [(-1,0),(-1,-2),(-2,0),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node268
  · exact node272
  · exact node258
  · exact node277
private theorem node279 : Local ⟨9,5,14,11⟩ (0,0) (-2,3) (4,2) 0 := by
  apply move (-1,2) (4,2) [(1,0),(-1,0),(0,-1),(1,1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node257
  · exact node259
  · exact node263
  · exact node266
  · exact node278
private theorem node280 : Local ⟨8,7,12,13⟩ (-1,0) (-3,0) (2,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node281 : Local ⟨8,7,12,13⟩ (1,-1) (-3,0) (2,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node282 : Local ⟨8,7,12,13⟩ (-1,-1) (-3,0) (2,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node283 : Local ⟨8,7,12,13⟩ (0,0) (-3,0) (2,3) 0 := by
  apply move (-3,0) (2,1) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node280
  · exact node281
  · exact node282
private theorem node284 : Local ⟨8,7,12,13⟩ (-1,0) (-3,1) (1,3) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2773 (by decide +kernel)
private theorem node285 : Local ⟨8,7,12,13⟩ (0,1) (-3,1) (1,3) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2318 (by decide +kernel)
private theorem node286 : Local ⟨8,7,12,13⟩ (0,-1) (-3,1) (1,3) 1 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 490 (by decide +kernel)
private theorem node287 : Local ⟨8,7,12,13⟩ (-1,-1) (-3,1) (1,3) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2314 (by decide +kernel)
private theorem node288 : Local ⟨8,7,12,13⟩ (0,0) (-3,1) (2,3) 0 := by
  apply move (-3,1) (1,3) [(-1,0),(0,1),(0,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node284
  · exact node285
  · exact node286
  · exact node287
private theorem node289 : Local ⟨8,7,12,13⟩ (1,0) (-2,1) (2,3) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2317 (by decide +kernel)
private theorem node290 : Local ⟨8,7,12,13⟩ (0,-1) (-2,1) (2,3) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1881 (by decide +kernel)
private theorem node291 : Local ⟨8,7,12,13⟩ (1,1) (-2,1) (2,3) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node292 : Local ⟨8,7,12,13⟩ (1,-1) (-2,1) (2,3) 1 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 490 (by decide +kernel)
private theorem node293 : Local ⟨8,7,12,13⟩ (0,-1) (-2,1) (2,-2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node294 : Local ⟨8,7,12,13⟩ (-2,-1) (-2,1) (2,-2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 352 (by decide +kernel)
private theorem node295 : Local ⟨8,7,12,13⟩ (-1,-1) (-2,1) (2,3) 1 := by
  apply move (-2,1) (2,-2) [(0,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node293
  · exact node294
private theorem node296 : Local ⟨8,7,12,13⟩ (0,0) (-3,2) (2,3) 0 := by
  apply move (-2,1) (2,3) [(1,0),(0,-1),(1,1),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node289
  · exact node290
  · exact node291
  · exact node292
  · exact node295
private theorem node297 : Local ⟨8,7,12,13⟩ (1,0) (-2,2) (2,3) 1 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 494 (by decide +kernel)
private theorem node298 : Local ⟨8,7,12,13⟩ (1,-1) (-1,2) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1729 (by decide +kernel)
private theorem node299 : Local ⟨8,7,12,13⟩ (-1,-1) (-1,2) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1736 (by decide +kernel)
private theorem node300 : Local ⟨8,7,12,13⟩ (0,0) (-1,2) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 91 (by decide +kernel)
private theorem node301 : Local ⟨8,7,12,13⟩ (0,-2) (-1,2) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1737 (by decide +kernel)
private theorem node302 : Local ⟨8,7,12,13⟩ (1,0) (-1,2) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 92 (by decide +kernel)
private theorem node303 : Local ⟨8,7,12,13⟩ (1,-2) (-1,2) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1234 (by decide +kernel)
private theorem node304 : Local ⟨8,7,12,13⟩ (-1,-2) (-1,2) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2203 (by decide +kernel)
private theorem node305 : Local ⟨8,7,12,13⟩ (0,-1) (-2,2) (2,3) 1 := by
  apply move (-1,2) (2,3) [(1,-1),(-1,-1),(0,0),(0,-2),(1,0),(1,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node298
  · exact node299
  · exact node300
  · exact node301
  · exact node302
  · exact node303
  · exact node304
private theorem node306 : Local ⟨8,7,12,13⟩ (1,1) (-2,2) (2,3) 1 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node307 : Local ⟨8,7,12,13⟩ (0,-1) (-1,1) (2,3) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 125 (by decide +kernel)
private theorem node308 : Local ⟨8,7,12,13⟩ (1,0) (-1,1) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 199 (by decide +kernel)
private theorem node309 : Local ⟨8,7,12,13⟩ (1,-2) (-1,1) (2,3) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1442 (by decide +kernel)
private theorem node310 : Local ⟨8,7,12,13⟩ (0,-2) (-1,1) (2,3) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 537 (by decide +kernel)
private theorem node311 : Local ⟨8,7,12,13⟩ (1,-1) (-2,2) (2,3) 1 := by
  apply move (-1,1) (2,3) [(0,-1),(1,0),(1,-2),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node307
  · exact node308
  · exact node309
  · exact node310
private theorem node312 : Local ⟨8,7,12,13⟩ (-1,-2) (-1,1) (2,3) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 541 (by decide +kernel)
private theorem node313 : Local ⟨8,7,12,13⟩ (-2,-2) (-1,1) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2293 (by decide +kernel)
private theorem node314 : Local ⟨8,7,12,13⟩ (-1,-1) (-2,2) (2,3) 1 := by
  apply move (-1,1) (2,3) [(0,-1),(-1,-2),(0,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node307
  · exact node312
  · exact node310
  · exact node313
private theorem node315 : Local ⟨8,7,12,13⟩ (0,0) (-3,3) (2,3) 0 := by
  apply move (-2,2) (2,3) [(1,0),(0,-1),(1,1),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node297
  · exact node305
  · exact node306
  · exact node311
  · exact node314
private theorem node316 : Local ⟨8,7,12,13⟩ (-1,0) (-1,2) (2,-1) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 60 (by decide +kernel)
private theorem node317 : Local ⟨8,7,12,13⟩ (1,1) (-1,2) (2,-1) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1944 (by decide +kernel)
private theorem node318 : Local ⟨8,7,12,13⟩ (0,0) (-2,3) (2,-1) 2 := by
  apply move (-1,2) (2,-1) [(-1,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node316
  · exact node317
private theorem node319 : Local ⟨8,7,12,13⟩ (-1,0) (-2,3) (-5,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 611 (by decide +kernel)
private theorem node320 : Local ⟨8,7,12,13⟩ (-3,0) (-2,3) (-5,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 813 (by decide +kernel)
private theorem node321 : Local ⟨8,7,12,13⟩ (-2,1) (-2,3) (-5,-1) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1671 (by decide +kernel)
private theorem node322 : Local ⟨8,7,12,13⟩ (-1,1) (-2,3) (-5,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 612 (by decide +kernel)
private theorem node323 : Local ⟨8,7,12,13⟩ (-2,0) (-2,3) (2,-1) 2 := by
  apply move (-2,3) (-5,-1) [(-1,0),(-3,0),(-2,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node319
  · exact node320
  · exact node321
  · exact node322
private theorem node324 : Local ⟨8,7,12,13⟩ (-2,0) (-2,3) (0,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 573 (by decide +kernel)
private theorem node325 : Local ⟨8,7,12,13⟩ (-1,1) (-2,3) (2,-1) 2 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node324
private theorem node326 : Local ⟨8,7,12,13⟩ (-1,0) (-2,3) (-3,-1) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1670 (by decide +kernel)
private theorem node327 : Local ⟨8,7,12,13⟩ (-2,1) (-2,3) (2,-1) 2 := by
  apply move (-2,3) (-3,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node326
private theorem node328 : Local ⟨8,7,12,13⟩ (-1,0) (-3,4) (2,-1) 1 := by
  apply move (-2,3) (2,-1) [(0,0),(-2,0),(-1,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node318
  · exact node323
  · exact node325
  · exact node327
private theorem node329 : Local ⟨8,7,12,13⟩ (1,1) (-2,3) (2,4) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 494 (by decide +kernel)
private theorem node330 : Local ⟨8,7,12,13⟩ (0,3) (-2,3) (2,4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2795 (by decide +kernel)
private theorem node331 : Local ⟨8,7,12,13⟩ (0,1) (-2,3) (2,4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2794 (by decide +kernel)
private theorem node332 : Local ⟨8,7,12,13⟩ (1,2) (-2,3) (2,-1) 2 := by
  apply move (-2,3) (2,4) [(1,1),(0,3),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node329
  · exact node330
  · exact node331
private theorem node333 : Local ⟨8,7,12,13⟩ (1,1) (-2,3) (2,3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node334 : Local ⟨8,7,12,13⟩ (-1,1) (-2,3) (2,3) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1987 (by decide +kernel)
private theorem node335 : Local ⟨8,7,12,13⟩ (0,2) (-2,3) (2,-1) 2 := by
  apply move (-2,3) (2,3) [(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node333
  · exact node334
private theorem node336 : Local ⟨8,7,12,13⟩ (1,1) (-3,4) (2,-1) 1 := by
  apply move (-2,3) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node332
  · exact node335
  · exact node318
private theorem node337 : Local ⟨8,7,12,13⟩ (0,0) (-2,2) (2,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 355 (by decide +kernel)
private theorem node338 : Local ⟨8,7,12,13⟩ (-2,0) (-2,2) (2,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 352 (by decide +kernel)
private theorem node339 : Local ⟨8,7,12,13⟩ (-1,0) (-2,3) (2,-1) 2 := by
  apply move (-2,2) (2,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node337
  · exact node338
private theorem node340 : Local ⟨8,7,12,13⟩ (-1,1) (-3,4) (2,-1) 1 := by
  apply move (-2,3) (2,-1) [(-2,1),(-1,0),(0,2),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node327
  · exact node339
  · exact node335
  · exact node318
  · exact node323
private theorem node341 : Local ⟨8,7,12,13⟩ (0,0) (-3,4) (2,3) 0 := by
  apply move (-3,4) (2,-1) [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node328
  · exact node336
  · exact node340
private theorem node342 : Local ⟨8,5,14,13⟩ (-1,0) (0,2) (4,3) 1 := by
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 2524 (by decide +kernel)
private theorem node343 : Local ⟨8,5,14,13⟩ (2,-1) (1,1) (4,3) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 125 (by decide +kernel)
private theorem node344 : Local ⟨8,5,14,13⟩ (1,-2) (1,1) (4,3) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 541 (by decide +kernel)
private theorem node345 : Local ⟨8,5,14,13⟩ (2,-2) (1,1) (4,3) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 537 (by decide +kernel)
private theorem node346 : Local ⟨8,5,14,13⟩ (0,-2) (1,1) (4,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2293 (by decide +kernel)
private theorem node347 : Local ⟨8,5,14,13⟩ (1,-1) (0,2) (4,3) 1 := by
  apply move (1,1) (4,3) [(2,-1),(1,-2),(2,-2),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node343
  · exact node344
  · exact node345
  · exact node346
private theorem node348 : Local ⟨8,5,14,13⟩ (-1,-1) (0,2) (4,3) 1 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 696 (by decide +kernel)
private theorem node349 : Local ⟨8,5,14,13⟩ (0,0) (-1,2) (4,3) 0 := by
  apply move (0,2) (4,3) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node342
  · exact node347
  · exact node348
private theorem node350 : Local ⟨8,5,14,13⟩ (0,0) (-1,3) (4,3) 0 := by
  apply move (0,2) (4,3) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node342
  · exact node347
  · exact node348
private theorem node351 : Local ⟨8,5,14,13⟩ (1,0) (1,2) (4,-1) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 60 (by decide +kernel)
private theorem node352 : Local ⟨8,5,14,13⟩ (3,1) (1,2) (4,-1) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1944 (by decide +kernel)
private theorem node353 : Local ⟨8,5,14,13⟩ (2,0) (0,3) (4,-1) 2 := by
  apply move (1,2) (4,-1) [(1,0),(3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node351
  · exact node352
private theorem node354 : Local ⟨8,5,14,13⟩ (1,0) (0,3) (-3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 611 (by decide +kernel)
private theorem node355 : Local ⟨8,5,14,13⟩ (-1,0) (0,3) (-3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 813 (by decide +kernel)
private theorem node356 : Local ⟨8,5,14,13⟩ (0,1) (0,3) (-3,-1) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1671 (by decide +kernel)
private theorem node357 : Local ⟨8,5,14,13⟩ (1,1) (0,3) (-3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 612 (by decide +kernel)
private theorem node358 : Local ⟨8,5,14,13⟩ (0,0) (0,3) (4,-1) 2 := by
  apply move (0,3) (-3,-1) [(1,0),(-1,0),(0,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node354
  · exact node355
  · exact node356
  · exact node357
private theorem node359 : Local ⟨8,5,14,13⟩ (0,0) (0,3) (2,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 573 (by decide +kernel)
private theorem node360 : Local ⟨8,5,14,13⟩ (1,1) (0,3) (4,-1) 2 := by
  apply move (0,3) (2,-1) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node359
private theorem node361 : Local ⟨8,5,14,13⟩ (1,0) (0,3) (-1,-1) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1670 (by decide +kernel)
private theorem node362 : Local ⟨8,5,14,13⟩ (0,1) (0,3) (4,-1) 2 := by
  apply move (0,3) (-1,-1) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node361
private theorem node363 : Local ⟨8,5,14,13⟩ (1,0) (-1,4) (4,-1) 1 := by
  apply move (0,3) (4,-1) [(2,0),(0,0),(1,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node353
  · exact node358
  · exact node360
  · exact node362
private theorem node364 : Local ⟨8,5,14,13⟩ (0,0) (-1,4) (-3,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3304 (by decide +kernel)
private theorem node365 : Local ⟨8,5,14,13⟩ (0,1) (-1,4) (-3,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3305 (by decide +kernel)
private theorem node366 : Local ⟨8,5,14,13⟩ (-2,1) (-1,4) (-3,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2937 (by decide +kernel)
private theorem node367 : Local ⟨8,5,14,13⟩ (-1,0) (-1,4) (4,-1) 1 := by
  apply move (-1,4) (-3,-1) [(0,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node364
  · exact node365
  · exact node366
private theorem node368 : Local ⟨8,5,14,13⟩ (0,0) (0,3) (-2,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3437 (by decide +kernel)
private theorem node369 : Local ⟨8,5,14,13⟩ (-1,1) (0,3) (4,-1) 2 := by
  apply move (0,3) (-2,-1) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node368
private theorem node370 : Local ⟨8,5,14,13⟩ (2,0) (0,2) (4,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 355 (by decide +kernel)
private theorem node371 : Local ⟨8,5,14,13⟩ (0,0) (0,2) (4,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 352 (by decide +kernel)
private theorem node372 : Local ⟨8,5,14,13⟩ (1,0) (0,3) (4,-1) 2 := by
  apply move (0,2) (4,-1) [(2,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node370
  · exact node371
private theorem node373 : Local ⟨8,5,14,13⟩ (0,0) (0,3) (-3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 616 (by decide +kernel)
private theorem node374 : Local ⟨8,5,14,13⟩ (-2,1) (0,3) (-3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1042 (by decide +kernel)
private theorem node375 : Local ⟨8,5,14,13⟩ (-1,0) (0,3) (4,-1) 2 := by
  apply move (0,3) (-3,-1) [(0,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node373
  · exact node356
  · exact node374
private theorem node376 : Local ⟨8,5,14,13⟩ (0,1) (-1,4) (4,-1) 1 := by
  apply move (0,3) (4,-1) [(1,1),(-1,1),(0,0),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node360
  · exact node369
  · exact node358
  · exact node372
  · exact node375
private theorem node377 : Local ⟨8,5,14,13⟩ (3,1) (0,3) (4,3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node378 : Local ⟨8,5,14,13⟩ (1,1) (0,3) (4,3) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1987 (by decide +kernel)
private theorem node379 : Local ⟨8,5,14,13⟩ (2,2) (0,3) (4,-1) 2 := by
  apply move (0,3) (4,3) [(3,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node377
  · exact node378
private theorem node380 : Local ⟨8,5,14,13⟩ (1,1) (-1,4) (4,-1) 1 := by
  apply move (0,3) (4,-1) [(0,1),(1,0),(2,2),(2,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node362
  · exact node372
  · exact node379
  · exact node353
  · exact node358
private theorem node381 : Local ⟨8,5,14,13⟩ (0,1) (-1,4) (-2,0) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1147 (by decide +kernel)
private theorem node382 : Local ⟨8,5,14,13⟩ (-1,2) (-1,4) (-2,-1) 2 := by
  apply move (-1,4) (-2,0) [(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node381
private theorem node383 : Local ⟨8,5,14,13⟩ (-1,2) (0,4) (-2,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2404 (by decide +kernel)
private theorem node384 : Local ⟨8,5,14,13⟩ (1,1) (0,4) (-2,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3305 (by decide +kernel)
private theorem node385 : Local ⟨8,5,14,13⟩ (-1,1) (0,4) (-2,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2937 (by decide +kernel)
private theorem node386 : Local ⟨8,5,14,13⟩ (0,2) (-1,4) (-2,-1) 2 := by
  apply move (0,4) (-2,-1) [(-1,2),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node383
  · exact node384
  · exact node385
private theorem node387 : Local ⟨8,5,14,13⟩ (1,0) (0,4) (-2,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3304 (by decide +kernel)
private theorem node388 : Local ⟨8,5,14,13⟩ (0,0) (-1,4) (-2,-1) 2 := by
  apply move (0,4) (-2,-1) [(1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node387
  · exact node384
  · exact node385
private theorem node389 : Local ⟨8,5,14,13⟩ (-1,1) (-1,4) (4,-1) 1 := by
  apply move (-1,4) (-2,-1) [(-1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node382
  · exact node386
  · exact node388
private theorem node390 : Local ⟨8,5,14,13⟩ (0,0) (-1,4) (4,3) 0 := by
  apply move (-1,4) (4,-1) [(1,0),(-1,0),(0,1),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node363
  · exact node367
  · exact node376
  · exact node380
  · exact node389
private theorem node391 : Local ⟨8,8,13,14⟩ (-1,-1) (-3,0) (1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1882 (by decide +kernel)
private theorem node392 : Local ⟨8,8,13,14⟩ (0,0) (-3,0) (1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node393 : Local ⟨8,8,13,14⟩ (0,-2) (-3,0) (1,2) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 490 (by decide +kernel)
private theorem node394 : Local ⟨8,8,13,14⟩ (-1,-2) (-3,0) (1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1881 (by decide +kernel)
private theorem node395 : Local ⟨8,8,13,14⟩ (0,-1) (-4,0) (1,2) 1 := by
  apply move (-3,0) (1,2) [(-1,-1),(0,0),(0,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node391
  · exact node392
  · exact node393
  · exact node394
private theorem node396 : Local ⟨8,8,13,14⟩ (-1,1) (-4,0) (1,2) 1 := by
  apply move (-3,0) (1,2) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node392
private theorem node397 : Local ⟨8,8,13,14⟩ (-1,-2) (-4,0) (0,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2210 (by decide +kernel)
private theorem node398 : Local ⟨8,8,13,14⟩ (-2,0) (-4,0) (0,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2208 (by decide +kernel)
private theorem node399 : Local ⟨8,8,13,14⟩ (-2,-2) (-4,0) (0,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1366 (by decide +kernel)
private theorem node400 : Local ⟨8,8,13,14⟩ (-1,-1) (-4,0) (1,2) 1 := by
  apply move (-4,0) (0,1) [(-1,-2),(-2,0),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node397
  · exact node398
  · exact node399
private theorem node401 : Local ⟨8,8,13,14⟩ (0,0) (-4,0) (2,3) 0 := by
  apply move (-4,0) (1,2) [(0,-1),(-1,1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node395
  · exact node396
  · exact node400
private theorem node402 : Local ⟨8,8,13,14⟩ (0,-1) (-4,1) (1,2) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2818 (by decide +kernel)
private theorem node403 : Local ⟨8,8,13,14⟩ (-1,1) (-4,1) (1,2) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node404 : Local ⟨8,8,13,14⟩ (0,-1) (-3,0) (1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2317 (by decide +kernel)
private theorem node405 : Local ⟨8,8,13,14⟩ (-2,-3) (-3,0) (-1,0) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 274 (by decide +kernel)
private theorem node406 : Local ⟨8,8,13,14⟩ (-3,-3) (-3,0) (-1,0) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 417 (by decide +kernel)
private theorem node407 : Local ⟨8,8,13,14⟩ (-2,-2) (-3,0) (1,2) 2 := by
  apply move (-3,0) (-1,0) [(-2,-3),(-3,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node405
  · exact node406
private theorem node408 : Local ⟨8,8,13,14⟩ (-1,-1) (-4,1) (1,2) 1 := by
  apply move (-3,0) (1,2) [(0,-1),(-1,-2),(0,0),(0,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node404
  · exact node394
  · exact node392
  · exact node393
  · exact node407
private theorem node409 : Local ⟨8,8,13,14⟩ (0,0) (-4,1) (2,3) 0 := by
  apply move (-4,1) (1,2) [(0,-1),(-1,1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node402
  · exact node403
  · exact node408
private theorem node410 : Local ⟨8,8,13,14⟩ (-1,-1) (-3,1) (1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1366 (by decide +kernel)
private theorem node411 : Local ⟨8,8,13,14⟩ (0,0) (-3,1) (1,2) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node412 : Local ⟨8,8,13,14⟩ (-1,-2) (-2,0) (1,2) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 125 (by decide +kernel)
private theorem node413 : Local ⟨8,8,13,14⟩ (0,-1) (-2,0) (1,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 199 (by decide +kernel)
private theorem node414 : Local ⟨8,8,13,14⟩ (0,-3) (-2,0) (1,2) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1442 (by decide +kernel)
private theorem node415 : Local ⟨8,8,13,14⟩ (-1,-3) (-2,0) (1,2) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 438 (by decide +kernel)
private theorem node416 : Local ⟨8,8,13,14⟩ (0,-2) (-3,1) (1,2) 2 := by
  apply move (-2,0) (1,2) [(-1,-2),(0,-1),(0,-3),(-1,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node412
  · exact node413
  · exact node414
  · exact node415
private theorem node417 : Local ⟨8,8,13,14⟩ (0,-2) (-2,0) (1,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 201 (by decide +kernel)
private theorem node418 : Local ⟨8,8,13,14⟩ (-2,-2) (-2,0) (1,2) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1445 (by decide +kernel)
private theorem node419 : Local ⟨8,8,13,14⟩ (-2,-3) (-2,0) (1,2) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 439 (by decide +kernel)
private theorem node420 : Local ⟨8,8,13,14⟩ (-1,-2) (-3,1) (1,2) 2 := by
  apply move (-2,0) (1,2) [(0,-2),(-2,-2),(-1,-3),(0,-1),(0,-3),(-2,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node417
  · exact node418
  · exact node415
  · exact node413
  · exact node414
  · exact node419
private theorem node421 : Local ⟨8,8,13,14⟩ (0,-1) (-4,2) (1,2) 1 := by
  apply move (-3,1) (1,2) [(-1,-1),(0,0),(0,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node410
  · exact node411
  · exact node416
  · exact node420
private theorem node422 : Local ⟨8,8,13,14⟩ (-1,1) (-4,2) (1,2) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2303 (by decide +kernel)
private theorem node423 : Local ⟨8,8,13,14⟩ (0,-1) (-3,1) (1,2) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 494 (by decide +kernel)
private theorem node424 : Local ⟨8,8,13,14⟩ (-2,-2) (-3,1) (1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1250 (by decide +kernel)
private theorem node425 : Local ⟨8,8,13,14⟩ (-1,-1) (-4,2) (1,2) 1 := by
  apply move (-3,1) (1,2) [(0,-1),(-1,-2),(0,0),(0,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node423
  · exact node420
  · exact node411
  · exact node416
  · exact node424
private theorem node426 : Local ⟨8,8,13,14⟩ (0,0) (-4,2) (2,3) 0 := by
  apply move (-4,2) (1,2) [(0,-1),(-1,1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node421
  · exact node422
  · exact node425
private theorem node427 : Local ⟨8,8,13,14⟩ (1,0) (-3,2) (2,3) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2818 (by decide +kernel)
private theorem node428 : Local ⟨8,8,13,14⟩ (0,-1) (-2,2) (1,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 12 (by decide +kernel)
private theorem node429 : Local ⟨8,8,13,14⟩ (-1,-2) (-2,2) (1,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2351 (by decide +kernel)
private theorem node430 : Local ⟨8,8,13,14⟩ (0,0) (-2,2) (1,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 93 (by decide +kernel)
private theorem node431 : Local ⟨8,8,13,14⟩ (0,-2) (-2,2) (1,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 154 (by decide +kernel)
private theorem node432 : Local ⟨8,8,13,14⟩ (-2,0) (-2,2) (1,2) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1729 (by decide +kernel)
private theorem node433 : Local ⟨8,8,13,14⟩ (-2,-2) (-2,2) (1,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 165 (by decide +kernel)
private theorem node434 : Local ⟨8,8,13,14⟩ (-1,-1) (-3,2) (1,2) 2 := by
  apply move (-2,2) (1,2) [(0,-1),(-1,-2),(0,0),(0,-2),(-2,0),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node428
  · exact node429
  · exact node430
  · exact node431
  · exact node432
  · exact node433
private theorem node435 : Local ⟨8,8,13,14⟩ (0,0) (-3,2) (1,2) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node436 : Local ⟨8,8,13,14⟩ (0,-1) (-3,2) (1,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1335 (by decide +kernel)
private theorem node437 : Local ⟨8,8,13,14⟩ (-1,-1) (-3,2) (1,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1334 (by decide +kernel)
private theorem node438 : Local ⟨8,8,13,14⟩ (-1,-3) (-3,2) (1,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 989 (by decide +kernel)
private theorem node439 : Local ⟨8,8,13,14⟩ (0,-2) (-3,2) (1,2) 2 := by
  apply move (-3,2) (1,-4) [(0,-1),(-1,-1),(-1,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node436
  · exact node437
  · exact node438
private theorem node440 : Local ⟨8,8,13,14⟩ (0,-2) (-3,2) (1,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 222 (by decide +kernel)
private theorem node441 : Local ⟨8,8,13,14⟩ (-2,-2) (-3,2) (1,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 941 (by decide +kernel)
private theorem node442 : Local ⟨8,8,13,14⟩ (-2,-3) (-3,2) (1,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 939 (by decide +kernel)
private theorem node443 : Local ⟨8,8,13,14⟩ (-1,-2) (-3,2) (1,2) 2 := by
  apply move (-3,2) (1,-4) [(0,-2),(-2,-2),(-1,-1),(-1,-3),(0,-1),(-2,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node440
  · exact node441
  · exact node437
  · exact node438
  · exact node436
  · exact node442
private theorem node444 : Local ⟨8,8,13,14⟩ (0,-1) (-3,2) (2,3) 1 := by
  apply move (-3,2) (1,2) [(-1,-1),(0,0),(0,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node434
  · exact node435
  · exact node439
  · exact node443
private theorem node445 : Local ⟨8,8,13,14⟩ (1,1) (-3,2) (2,3) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node446 : Local ⟨8,8,13,14⟩ (-1,-1) (-2,2) (1,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 11 (by decide +kernel)
private theorem node447 : Local ⟨8,8,13,14⟩ (0,-1) (-2,2) (2,3) 2 := by
  apply move (-2,2) (1,2) [(-1,-1),(0,0),(0,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node446
  · exact node430
  · exact node431
  · exact node429
private theorem node448 : Local ⟨8,8,13,14⟩ (1,0) (-2,2) (2,3) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 494 (by decide +kernel)
private theorem node449 : Local ⟨8,8,13,14⟩ (1,-1) (-2,2) (2,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1335 (by decide +kernel)
private theorem node450 : Local ⟨8,8,13,14⟩ (0,-1) (-2,2) (2,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1334 (by decide +kernel)
private theorem node451 : Local ⟨8,8,13,14⟩ (0,-3) (-2,2) (2,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 989 (by decide +kernel)
private theorem node452 : Local ⟨8,8,13,14⟩ (1,-2) (-2,2) (2,3) 2 := by
  apply move (-2,2) (2,-4) [(1,-1),(0,-1),(0,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node449
  · exact node450
  · exact node451
private theorem node453 : Local ⟨8,8,13,14⟩ (0,0) (-2,2) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1366 (by decide +kernel)
private theorem node454 : Local ⟨8,8,13,14⟩ (-1,-2) (-2,2) (2,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 511 (by decide +kernel)
private theorem node455 : Local ⟨8,8,13,14⟩ (1,-1) (-2,2) (2,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1326 (by decide +kernel)
private theorem node456 : Local ⟨8,8,13,14⟩ (-1,-1) (-2,2) (2,-3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 450 (by decide +kernel)
private theorem node457 : Local ⟨8,8,13,14⟩ (0,-2) (-2,2) (2,3) 2 := by
  apply move (-2,2) (2,-3) [(-1,-2),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node454
  · exact node455
  · exact node456
private theorem node458 : Local ⟨8,8,13,14⟩ (1,-1) (-3,2) (2,3) 1 := by
  apply move (-2,2) (2,3) [(0,-1),(1,0),(1,-2),(0,0),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node447
  · exact node448
  · exact node452
  · exact node453
  · exact node457
private theorem node459 : Local ⟨8,8,13,14⟩ (-1,1) (-3,2) (2,3) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3069 (by decide +kernel)
private theorem node460 : Local ⟨8,8,13,14⟩ (0,-1) (-2,1) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1881 (by decide +kernel)
private theorem node461 : Local ⟨8,8,13,14⟩ (0,-2) (-2,1) (2,-3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 374 (by decide +kernel)
private theorem node462 : Local ⟨8,8,13,14⟩ (-2,-2) (-2,1) (2,-3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 375 (by decide +kernel)
private theorem node463 : Local ⟨8,8,13,14⟩ (-1,-1) (-2,1) (2,-3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1947 (by decide +kernel)
private theorem node464 : Local ⟨8,8,13,14⟩ (-2,-1) (-2,1) (2,-3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 305 (by decide +kernel)
private theorem node465 : Local ⟨8,8,13,14⟩ (-1,-2) (-2,1) (2,3) 2 := by
  apply move (-2,1) (2,-3) [(0,-2),(-2,-2),(-1,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node461
  · exact node462
  · exact node463
  · exact node464
private theorem node466 : Local ⟨8,8,13,14⟩ (0,0) (-2,1) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1882 (by decide +kernel)
private theorem node467 : Local ⟨8,8,13,14⟩ (0,-1) (-2,1) (2,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node468 : Local ⟨8,8,13,14⟩ (0,-3) (-2,1) (2,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1726 (by decide +kernel)
private theorem node469 : Local ⟨8,8,13,14⟩ (-1,-1) (-2,1) (2,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1725 (by decide +kernel)
private theorem node470 : Local ⟨8,8,13,14⟩ (-1,-3) (-2,1) (2,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3090 (by decide +kernel)
private theorem node471 : Local ⟨8,8,13,14⟩ (0,-2) (-2,1) (2,3) 2 := by
  apply move (-2,1) (2,-2) [(0,-1),(0,-3),(-1,-1),(-1,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node467
  · exact node468
  · exact node469
  · exact node470
private theorem node472 : Local ⟨8,8,13,14⟩ (-2,-2) (-2,1) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2763 (by decide +kernel)
private theorem node473 : Local ⟨8,8,13,14⟩ (-1,-1) (-3,2) (2,3) 1 := by
  apply move (-2,1) (2,3) [(0,-1),(-1,-2),(0,0),(0,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node460
  · exact node465
  · exact node466
  · exact node471
  · exact node472
private theorem node474 : Local ⟨8,8,13,14⟩ (0,0) (-4,3) (2,3) 0 := by
  apply move (-3,2) (2,3) [(1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node427
  · exact node444
  · exact node445
  · exact node458
  · exact node459
  · exact node473
private theorem node475 : Local ⟨8,8,13,14⟩ (1,1) (-2,2) (2,3) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node476 : Local ⟨8,8,13,14⟩ (0,-1) (-1,1) (2,3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 125 (by decide +kernel)
private theorem node477 : Local ⟨8,8,13,14⟩ (1,0) (-1,1) (2,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 199 (by decide +kernel)
private theorem node478 : Local ⟨8,8,13,14⟩ (1,-2) (-1,1) (2,3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1442 (by decide +kernel)
private theorem node479 : Local ⟨8,8,13,14⟩ (0,-2) (-1,1) (2,3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 438 (by decide +kernel)
private theorem node480 : Local ⟨8,8,13,14⟩ (1,-1) (-2,2) (2,3) 2 := by
  apply move (-1,1) (2,3) [(0,-1),(1,0),(1,-2),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node476
  · exact node477
  · exact node478
  · exact node479
private theorem node481 : Local ⟨8,8,13,14⟩ (1,0) (-3,3) (2,3) 1 := by
  apply move (-2,2) (2,3) [(0,0),(1,1),(1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node453
  · exact node475
  · exact node480
  · exact node447
private theorem node482 : Local ⟨8,8,13,14⟩ (-1,-1) (-2,2) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1250 (by decide +kernel)
private theorem node483 : Local ⟨8,8,13,14⟩ (0,-2) (-2,2) (2,-3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 449 (by decide +kernel)
private theorem node484 : Local ⟨8,8,13,14⟩ (-2,-2) (-2,2) (2,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 732 (by decide +kernel)
private theorem node485 : Local ⟨8,8,13,14⟩ (-2,-1) (-2,2) (2,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1386 (by decide +kernel)
private theorem node486 : Local ⟨8,8,13,14⟩ (-1,-2) (-2,2) (2,3) 2 := by
  apply move (-2,2) (2,-3) [(0,-2),(-2,-2),(-1,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node483
  · exact node484
  · exact node456
  · exact node485
private theorem node487 : Local ⟨8,8,13,14⟩ (0,-1) (-3,3) (2,3) 1 := by
  apply move (-2,2) (2,3) [(1,-1),(-1,-1),(0,0),(0,-2),(1,0),(1,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node480
  · exact node482
  · exact node453
  · exact node457
  · exact node448
  · exact node452
  · exact node486
private theorem node488 : Local ⟨8,8,13,14⟩ (1,1) (-3,3) (2,3) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1808 (by decide +kernel)
private theorem node489 : Local ⟨8,8,13,14⟩ (1,-1) (-3,3) (2,3) 1 := by
  apply move (-2,2) (2,3) [(0,-1),(1,0),(1,-2),(0,0),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node447
  · exact node448
  · exact node452
  · exact node453
  · exact node457
private theorem node490 : Local ⟨8,8,13,14⟩ (-1,0) (-3,3) (0,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3405 (by decide +kernel)
private theorem node491 : Local ⟨8,8,13,14⟩ (-2,0) (-3,3) (0,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1012 (by decide +kernel)
private theorem node492 : Local ⟨8,8,13,14⟩ (-1,1) (-3,3) (2,3) 1 := by
  apply move (-3,3) (0,3) [(-1,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node490
  · exact node491
private theorem node493 : Local ⟨8,8,13,14⟩ (-1,-1) (-2,2) (-3,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1912 (by decide +kernel)
private theorem node494 : Local ⟨8,8,13,14⟩ (-2,0) (-2,2) (2,3) 2 := by
  apply move (-2,2) (-3,-2) [(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node493
private theorem node495 : Local ⟨8,8,13,14⟩ (-1,-2) (-2,2) (-4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 20 (by decide +kernel)
private theorem node496 : Local ⟨8,8,13,14⟩ (-1,-1) (-2,2) (-4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 6 (by decide +kernel)
private theorem node497 : Local ⟨8,8,13,14⟩ (-3,-1) (-2,2) (-4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3 (by decide +kernel)
private theorem node498 : Local ⟨8,8,13,14⟩ (-2,-2) (-2,2) (2,3) 2 := by
  apply move (-2,2) (-4,-3) [(-1,-2),(-1,-1),(-3,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node495
  · exact node496
  · exact node497
private theorem node499 : Local ⟨8,8,13,14⟩ (-1,-1) (-3,3) (2,3) 1 := by
  apply move (-2,2) (2,3) [(0,-1),(-1,-2),(0,0),(0,-2),(-2,0),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node447
  · exact node486
  · exact node453
  · exact node457
  · exact node494
  · exact node498
private theorem node500 : Local ⟨8,8,13,14⟩ (0,0) (-4,4) (2,3) 0 := by
  apply move (-3,3) (2,3) [(1,0),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node481
  · exact node487
  · exact node488
  · exact node489
  · exact node492
  · exact node499
private theorem node501 : Local ⟨8,6,15,14⟩ (1,-1) (-2,0) (2,1) 1 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node502 : Local ⟨8,6,15,14⟩ (0,0) (-2,0) (4,3) 0 := by
  apply move (-2,0) (2,1) [(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node501
private theorem node503 : Local ⟨8,6,15,14⟩ (1,-1) (-2,1) (2,1) 1 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node504 : Local ⟨8,6,15,14⟩ (-1,-1) (-2,1) (2,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1539 (by decide +kernel)
private theorem node505 : Local ⟨8,6,15,14⟩ (0,0) (-2,1) (4,3) 0 := by
  apply move (-2,1) (2,1) [(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node503
  · exact node504
private theorem node506 : Local ⟨8,6,15,14⟩ (0,0) (-2,2) (-2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 604 (by decide +kernel)
private theorem node507 : Local ⟨8,6,15,14⟩ (-1,-1) (-2,2) (-2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 164 (by decide +kernel)
private theorem node508 : Local ⟨8,6,15,14⟩ (-1,0) (-2,2) (2,1) 1 := by
  apply move (-2,2) (-2,1) [(0,0),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node506
  · exact node507
private theorem node509 : Local ⟨8,6,15,14⟩ (1,-1) (-2,2) (2,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 157 (by decide +kernel)
private theorem node510 : Local ⟨8,6,15,14⟩ (-1,-1) (-2,2) (2,1) 1 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 531 (by decide +kernel)
private theorem node511 : Local ⟨8,6,15,14⟩ (0,0) (-2,2) (4,3) 0 := by
  apply move (-2,2) (2,1) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node508
  · exact node509
  · exact node510
private theorem node512 : Local ⟨8,6,15,14⟩ (-1,-1) (-1,2) (1,0) 2 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1441 (by decide +kernel)
private theorem node513 : Local ⟨8,6,15,14⟩ (-2,-1) (-1,2) (1,0) 2 := by
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 2472 (by decide +kernel)
private theorem node514 : Local ⟨8,6,15,14⟩ (-1,0) (-1,2) (4,3) 1 := by
  apply move (-1,2) (1,0) [(-1,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node512
  · exact node513
private theorem node515 : Local ⟨8,6,15,14⟩ (1,1) (-1,2) (4,3) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3069 (by decide +kernel)
private theorem node516 : Local ⟨8,6,15,14⟩ (2,-1) (0,1) (4,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1881 (by decide +kernel)
private theorem node517 : Local ⟨8,6,15,14⟩ (2,-2) (0,1) (4,-3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 374 (by decide +kernel)
private theorem node518 : Local ⟨8,6,15,14⟩ (0,-2) (0,1) (4,-3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 375 (by decide +kernel)
private theorem node519 : Local ⟨8,6,15,14⟩ (1,-1) (0,1) (4,-3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1947 (by decide +kernel)
private theorem node520 : Local ⟨8,6,15,14⟩ (0,-1) (0,1) (4,-3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 305 (by decide +kernel)
private theorem node521 : Local ⟨8,6,15,14⟩ (1,-2) (0,1) (4,3) 2 := by
  apply move (0,1) (4,-3) [(2,-2),(0,-2),(1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node517
  · exact node518
  · exact node519
  · exact node520
private theorem node522 : Local ⟨8,6,15,14⟩ (2,0) (0,1) (4,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1882 (by decide +kernel)
private theorem node523 : Local ⟨8,6,15,14⟩ (2,-1) (0,1) (4,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node524 : Local ⟨8,6,15,14⟩ (2,-3) (0,1) (4,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1726 (by decide +kernel)
private theorem node525 : Local ⟨8,6,15,14⟩ (1,-1) (0,1) (4,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1725 (by decide +kernel)
private theorem node526 : Local ⟨8,6,15,14⟩ (1,-3) (0,1) (4,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3090 (by decide +kernel)
private theorem node527 : Local ⟨8,6,15,14⟩ (2,-2) (0,1) (4,3) 2 := by
  apply move (0,1) (4,-2) [(2,-1),(2,-3),(1,-1),(1,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node523
  · exact node524
  · exact node525
  · exact node526
private theorem node528 : Local ⟨8,6,15,14⟩ (0,-2) (0,1) (4,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2763 (by decide +kernel)
private theorem node529 : Local ⟨8,6,15,14⟩ (1,-1) (-1,2) (4,3) 1 := by
  apply move (0,1) (4,3) [(2,-1),(1,-2),(2,0),(2,-2),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node516
  · exact node521
  · exact node522
  · exact node527
  · exact node528
private theorem node530 : Local ⟨8,6,15,14⟩ (0,-1) (-1,2) (1,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 538 (by decide +kernel)
private theorem node531 : Local ⟨8,6,15,14⟩ (-1,-1) (-1,2) (1,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 536 (by decide +kernel)
private theorem node532 : Local ⟨8,6,15,14⟩ (-1,-3) (-1,2) (1,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 554 (by decide +kernel)
private theorem node533 : Local ⟨8,6,15,14⟩ (0,-2) (-1,2) (1,0) 2 := by
  apply move (-1,2) (1,-4) [(0,-1),(-1,-1),(-1,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node530
  · exact node531
  · exact node532
private theorem node534 : Local ⟨8,6,15,14⟩ (-2,-2) (-1,2) (1,0) 2 := by
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 2470 (by decide +kernel)
private theorem node535 : Local ⟨8,6,15,14⟩ (-1,-1) (-1,2) (4,3) 1 := by
  apply move (-1,2) (1,0) [(-2,-1),(0,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node513
  · exact node533
  · exact node534
private theorem node536 : Local ⟨8,6,15,14⟩ (0,0) (-2,3) (4,3) 0 := by
  apply move (-1,2) (4,3) [(-1,0),(1,1),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node514
  · exact node515
  · exact node529
  · exact node535
private theorem node537 : Local ⟨8,6,15,14⟩ (0,1) (-1,3) (-3,0) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 726 (by decide +kernel)
private theorem node538 : Local ⟨8,6,15,14⟩ (-1,1) (-1,3) (1,0) 2 := by
  apply move (-1,3) (-3,0) [(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node537
private theorem node539 : Local ⟨8,6,15,14⟩ (-1,0) (-1,3) (-2,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 265 (by decide +kernel)
private theorem node540 : Local ⟨8,6,15,14⟩ (0,0) (-1,3) (-2,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 270 (by decide +kernel)
private theorem node541 : Local ⟨8,6,15,14⟩ (0,-2) (-1,3) (-2,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 216 (by decide +kernel)
private theorem node542 : Local ⟨8,6,15,14⟩ (-1,-1) (-1,3) (1,0) 2 := by
  apply move (-1,3) (-2,-3) [(-1,0),(0,0),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node539
  · exact node540
  · exact node541
private theorem node543 : Local ⟨8,6,15,14⟩ (-2,1) (-1,3) (1,0) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1420 (by decide +kernel)
private theorem node544 : Local ⟨8,6,15,14⟩ (-1,-1) (-1,3) (-3,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 935 (by decide +kernel)
private theorem node545 : Local ⟨8,6,15,14⟩ (-2,0) (-1,3) (-3,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 817 (by decide +kernel)
private theorem node546 : Local ⟨8,6,15,14⟩ (-2,-2) (-1,3) (-3,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 816 (by decide +kernel)
private theorem node547 : Local ⟨8,6,15,14⟩ (-1,0) (-1,3) (-3,-4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 819 (by decide +kernel)
private theorem node548 : Local ⟨8,6,15,14⟩ (-2,-1) (-1,3) (1,0) 2 := by
  apply move (-1,3) (-3,-4) [(-1,-1),(-2,0),(-2,-2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node544
  · exact node545
  · exact node546
  · exact node547
private theorem node549 : Local ⟨8,6,15,14⟩ (-1,0) (-1,3) (4,3) 1 := by
  apply move (-1,3) (1,0) [(-1,1),(-1,-1),(-2,1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node538
  · exact node542
  · exact node543
  · exact node548
private theorem node550 : Local ⟨8,6,15,14⟩ (1,1) (0,3) (4,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2354 (by decide +kernel)
private theorem node551 : Local ⟨8,6,15,14⟩ (-1,1) (0,3) (4,3) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1625 (by decide +kernel)
private theorem node552 : Local ⟨8,6,15,14⟩ (0,0) (0,3) (4,3) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1622 (by decide +kernel)
private theorem node553 : Local ⟨8,6,15,14⟩ (-1,0) (0,3) (4,3) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1624 (by decide +kernel)
private theorem node554 : Local ⟨8,6,15,14⟩ (0,1) (-1,3) (4,3) 1 := by
  apply move (0,3) (4,3) [(1,1),(-1,1),(0,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node550
  · exact node551
  · exact node552
  · exact node553
private theorem node555 : Local ⟨8,6,15,14⟩ (1,0) (-1,3) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3405 (by decide +kernel)
private theorem node556 : Local ⟨8,6,15,14⟩ (0,0) (-1,3) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1012 (by decide +kernel)
private theorem node557 : Local ⟨8,6,15,14⟩ (1,1) (-1,3) (4,3) 1 := by
  apply move (-1,3) (2,3) [(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node555
  · exact node556
private theorem node558 : Local ⟨8,6,15,14⟩ (1,-1) (0,2) (3,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 11 (by decide +kernel)
private theorem node559 : Local ⟨8,6,15,14⟩ (2,0) (0,2) (3,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 93 (by decide +kernel)
private theorem node560 : Local ⟨8,6,15,14⟩ (2,-2) (0,2) (3,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 154 (by decide +kernel)
private theorem node561 : Local ⟨8,6,15,14⟩ (1,-2) (0,2) (3,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2351 (by decide +kernel)
private theorem node562 : Local ⟨8,6,15,14⟩ (2,-1) (0,2) (4,3) 2 := by
  apply move (0,2) (3,2) [(1,-1),(2,0),(2,-2),(1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node558
  · exact node559
  · exact node560
  · exact node561
private theorem node563 : Local ⟨8,6,15,14⟩ (2,-2) (0,2) (4,-3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 449 (by decide +kernel)
private theorem node564 : Local ⟨8,6,15,14⟩ (0,-2) (0,2) (4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 732 (by decide +kernel)
private theorem node565 : Local ⟨8,6,15,14⟩ (1,-1) (0,2) (4,-3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 450 (by decide +kernel)
private theorem node566 : Local ⟨8,6,15,14⟩ (0,-1) (0,2) (4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1386 (by decide +kernel)
private theorem node567 : Local ⟨8,6,15,14⟩ (1,-2) (0,2) (4,3) 2 := by
  apply move (0,2) (4,-3) [(2,-2),(0,-2),(1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node563
  · exact node564
  · exact node565
  · exact node566
private theorem node568 : Local ⟨8,6,15,14⟩ (2,0) (0,2) (4,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1366 (by decide +kernel)
private theorem node569 : Local ⟨8,6,15,14⟩ (1,-2) (0,2) (4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 511 (by decide +kernel)
private theorem node570 : Local ⟨8,6,15,14⟩ (3,-1) (0,2) (4,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1326 (by decide +kernel)
private theorem node571 : Local ⟨8,6,15,14⟩ (2,-2) (0,2) (4,3) 2 := by
  apply move (0,2) (4,-3) [(1,-2),(3,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node569
  · exact node570
  · exact node565
private theorem node572 : Local ⟨8,6,15,14⟩ (1,-1) (0,2) (-1,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1912 (by decide +kernel)
private theorem node573 : Local ⟨8,6,15,14⟩ (0,0) (0,2) (4,3) 2 := by
  apply move (0,2) (-1,-2) [(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node572
private theorem node574 : Local ⟨8,6,15,14⟩ (1,-2) (0,2) (-2,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 20 (by decide +kernel)
private theorem node575 : Local ⟨8,6,15,14⟩ (1,-1) (0,2) (-2,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 6 (by decide +kernel)
private theorem node576 : Local ⟨8,6,15,14⟩ (-1,-1) (0,2) (-2,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3 (by decide +kernel)
private theorem node577 : Local ⟨8,6,15,14⟩ (0,-2) (0,2) (4,3) 2 := by
  apply move (0,2) (-2,-3) [(1,-2),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node574
  · exact node575
  · exact node576
private theorem node578 : Local ⟨8,6,15,14⟩ (1,-1) (-1,3) (4,3) 1 := by
  apply move (0,2) (4,3) [(2,-1),(1,-2),(2,0),(2,-2),(0,0),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node562
  · exact node567
  · exact node568
  · exact node571
  · exact node573
  · exact node577
private theorem node579 : Local ⟨8,6,15,14⟩ (-1,1) (-1,3) (4,3) 1 := by
  apply move (-1,3) (1,0) [(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node543
private theorem node580 : Local ⟨8,6,15,14⟩ (-1,0) (-1,3) (-2,-3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 265 (by decide +kernel)
private theorem node581 : Local ⟨8,6,15,14⟩ (0,0) (-1,3) (-2,-3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 270 (by decide +kernel)
private theorem node582 : Local ⟨8,6,15,14⟩ (0,-2) (-1,3) (-2,-3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 216 (by decide +kernel)
private theorem node583 : Local ⟨8,6,15,14⟩ (-1,-1) (-1,3) (4,3) 1 := by
  apply move (-1,3) (-2,-3) [(-1,0),(0,0),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node580
  · exact node581
  · exact node582
private theorem node584 : Local ⟨8,6,15,14⟩ (0,0) (-2,4) (4,3) 0 := by
  apply move (-1,3) (4,3) [(-1,0),(0,1),(1,1),(1,-1),(-1,1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node549
  · exact node554
  · exact node557
  · exact node578
  · exact node579
  · exact node583
private theorem node585 : Local ⟨13,4,11,7⟩ (0,-1) (-2,2) (1,2) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2290 (by decide +kernel)
private theorem node586 : Local ⟨13,4,11,7⟩ (-1,-1) (-2,2) (1,2) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2288 (by decide +kernel)
private theorem node587 : Local ⟨13,4,11,7⟩ (0,0) (-2,2) (2,1) 0 := by
  apply move (-2,2) (1,2) [(0,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node585
  · exact node586
private theorem node588 : Local ⟨13,3,12,7⟩ (1,0) (-1,2) (-1,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2340 (by decide +kernel)
private theorem node589 : Local ⟨13,3,12,7⟩ (0,-1) (-1,2) (-1,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3155 (by decide +kernel)
private theorem node590 : Local ⟨13,3,12,7⟩ (0,0) (-1,2) (3,1) 0 := by
  apply move (-1,2) (-1,1) [(1,0),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node588
  · exact node589
private theorem node591 : Local ⟨13,2,13,7⟩ (-1,0) (0,2) (2,-1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1772 (by decide +kernel)
private theorem node592 : Local ⟨13,2,13,7⟩ (0,0) (0,2) (4,1) 0 := by
  apply move (0,2) (2,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node591
private theorem node593 : Local ⟨12,4,13,10⟩ (-1,0) (0,2) (3,2) 1 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 2074 (by decide +kernel)
private theorem node594 : Local ⟨12,4,13,10⟩ (1,-1) (0,2) (3,2) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2288 (by decide +kernel)
private theorem node595 : Local ⟨12,4,13,10⟩ (-1,-1) (0,2) (3,2) 1 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1649 (by decide +kernel)
private theorem node596 : Local ⟨12,4,13,10⟩ (0,0) (-1,3) (3,2) 0 := by
  apply move (0,2) (3,2) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node593
  · exact node594
  · exact node595
private theorem node597 : Local ⟨12,3,14,10⟩ (1,-1) (0,3) (-3,-2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2875 (by decide +kernel)
private theorem node598 : Local ⟨12,3,14,10⟩ (-1,-1) (0,3) (-3,-2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2867 (by decide +kernel)
private theorem node599 : Local ⟨12,3,14,10⟩ (0,0) (0,3) (-3,-2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3444 (by decide +kernel)
private theorem node600 : Local ⟨12,3,14,10⟩ (1,0) (0,3) (-3,-2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2877 (by decide +kernel)
private theorem node601 : Local ⟨12,3,14,10⟩ (0,-1) (0,3) (1,2) 1 := by
  apply move (0,3) (-3,-2) [(1,-1),(-1,-1),(0,0),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node597
  · exact node598
  · exact node599
  · exact node600
private theorem node602 : Local ⟨12,3,14,10⟩ (0,0) (0,3) (-2,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2625 (by decide +kernel)
private theorem node603 : Local ⟨12,3,14,10⟩ (-1,1) (0,3) (1,2) 1 := by
  apply move (0,3) (-2,-1) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node602
private theorem node604 : Local ⟨12,3,14,10⟩ (0,-1) (0,3) (-3,-2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2853 (by decide +kernel)
private theorem node605 : Local ⟨12,3,14,10⟩ (-2,0) (0,3) (-3,-2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3430 (by decide +kernel)
private theorem node606 : Local ⟨12,3,14,10⟩ (-1,-1) (0,3) (1,2) 1 := by
  apply move (0,3) (-3,-2) [(0,-1),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node604
  · exact node599
  · exact node605
private theorem node607 : Local ⟨12,3,14,10⟩ (0,0) (0,3) (4,2) 0 := by
  apply move (0,3) (1,2) [(0,-1),(-1,1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node601
  · exact node603
  · exact node606
private theorem node608 : Local ⟨8,6,12,12⟩ (0,-1) (-3,0) (1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2317 (by decide +kernel)
private theorem node609 : Local ⟨8,6,12,12⟩ (0,0) (-3,1) (1,2) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node610 : Local ⟨8,6,12,12⟩ (-1,1) (-3,0) (1,2) 2 := by
  apply move (-3,1) (1,2) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node609
private theorem node611 : Local ⟨8,6,12,12⟩ (-1,-1) (-3,0) (1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2773 (by decide +kernel)
private theorem node612 : Local ⟨8,6,12,12⟩ (0,0) (-3,0) (-2,-1) 1 := by
  apply move (-3,0) (1,2) [(0,-1),(-1,1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node608
  · exact node610
  · exact node611
private theorem node613 : Local ⟨8,6,12,12⟩ (0,0) (-3,0) (1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2318 (by decide +kernel)
private theorem node614 : Local ⟨8,6,12,12⟩ (-1,1) (-3,0) (-2,-1) 1 := by
  apply move (-3,0) (1,2) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node613
private theorem node615 : Local ⟨8,6,12,12⟩ (-1,0) (-3,0) (2,-1) 0 := by
  apply move (-3,0) (-2,-1) [(0,0),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node612
  · exact node614
private theorem node616 : Local ⟨8,6,12,12⟩ (0,-1) (-2,0) (2,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2335 (by decide +kernel)
private theorem node617 : Local ⟨8,6,12,12⟩ (1,0) (-2,0) (2,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node618 : Local ⟨8,6,12,12⟩ (1,-2) (-2,0) (2,2) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 490 (by decide +kernel)
private theorem node619 : Local ⟨8,6,12,12⟩ (0,-2) (-2,0) (2,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1881 (by decide +kernel)
private theorem node620 : Local ⟨8,6,12,12⟩ (1,-1) (-3,0) (2,2) 2 := by
  apply move (-2,0) (2,2) [(0,-1),(1,0),(1,-2),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node616
  · exact node617
  · exact node618
  · exact node619
private theorem node621 : Local ⟨8,6,12,12⟩ (0,1) (-3,0) (2,2) 2 := by
  apply move (-2,0) (2,2) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node617
private theorem node622 : Local ⟨8,6,12,12⟩ (-1,-1) (-3,0) (1,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2773 (by decide +kernel)
private theorem node623 : Local ⟨8,6,12,12⟩ (0,0) (-3,0) (1,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2318 (by decide +kernel)
private theorem node624 : Local ⟨8,6,12,12⟩ (0,-2) (-3,0) (1,2) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 490 (by decide +kernel)
private theorem node625 : Local ⟨8,6,12,12⟩ (-1,-2) (-3,0) (1,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2772 (by decide +kernel)
private theorem node626 : Local ⟨8,6,12,12⟩ (0,-1) (-3,0) (2,2) 2 := by
  apply move (-3,0) (1,2) [(-1,-1),(0,0),(0,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node622
  · exact node623
  · exact node624
  · exact node625
private theorem node627 : Local ⟨8,6,12,12⟩ (1,0) (-3,0) (2,3) 1 := by
  apply move (-3,0) (2,2) [(1,-1),(0,1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node620
  · exact node621
  · exact node626
private theorem node628 : Local ⟨8,6,12,12⟩ (1,1) (-2,1) (2,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2318 (by decide +kernel)
private theorem node629 : Local ⟨8,6,12,12⟩ (0,2) (-3,0) (2,3) 1 := by
  apply move (-2,1) (2,3) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node628
private theorem node630 : Local ⟨8,6,12,12⟩ (0,0) (-3,0) (2,3) 1 := by
  apply move (-3,0) (1,2) [(0,-1),(-1,1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node608
  · exact node610
  · exact node611
private theorem node631 : Local ⟨8,6,12,12⟩ (1,1) (-3,0) (2,-1) 0 := by
  apply move (-3,0) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node627
  · exact node629
  · exact node630
private theorem node632 : Local ⟨8,6,12,12⟩ (1,0) (-2,0) (2,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node633 : Local ⟨8,6,12,12⟩ (0,1) (-3,0) (2,2) 1 := by
  apply move (-2,0) (2,2) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node632
private theorem node634 : Local ⟨8,6,12,12⟩ (0,-1) (-3,0) (1,1) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node635 : Local ⟨8,6,12,12⟩ (-1,0) (-3,0) (2,2) 1 := by
  apply move (-3,0) (1,1) [(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node634
private theorem node636 : Local ⟨8,6,12,12⟩ (-1,1) (-3,0) (2,-1) 0 := by
  apply move (-3,0) (2,2) [(0,1),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node633
  · exact node635
private theorem post0 : Post ⟨8,6,12,12⟩ (-3,0) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node615
  · exact node631
  · exact node636
private theorem node637 : Local ⟨8,6,12,12⟩ (-1,0) (-3,0) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node638 : Local ⟨8,6,12,12⟩ (1,-1) (-3,0) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node639 : Local ⟨8,6,12,12⟩ (0,-2) (-3,0) (1,0) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node640 : Local ⟨8,6,12,12⟩ (-2,-2) (-3,0) (1,0) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1539 (by decide +kernel)
private theorem node641 : Local ⟨8,6,12,12⟩ (-1,-1) (-3,0) (2,1) 2 := by
  apply move (-3,0) (1,0) [(0,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node639
  · exact node640
private theorem node642 : Local ⟨8,6,12,12⟩ (0,0) (-3,0) (2,-1) 1 := by
  apply move (-3,0) (2,1) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node637
  · exact node638
  · exact node641
private theorem node643 : Local ⟨8,6,12,12⟩ (0,-1) (-3,0) (1,1) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node644 : Local ⟨8,6,12,12⟩ (-1,0) (-3,0) (2,2) 2 := by
  apply move (-3,0) (1,1) [(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node643
private theorem node645 : Local ⟨8,6,12,12⟩ (-1,1) (-3,0) (2,-1) 1 := by
  apply move (-3,0) (2,2) [(0,1),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node621
  · exact node644
private theorem node646 : Local ⟨8,6,12,12⟩ (-1,0) (-3,1) (2,-1) 0 := by
  apply move (-3,0) (2,-1) [(0,0),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node642
  · exact node645
private theorem node647 : Local ⟨8,6,12,12⟩ (0,-1) (-2,0) (1,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 199 (by decide +kernel)
private theorem node648 : Local ⟨8,6,12,12⟩ (0,0) (-2,0) (2,3) 2 := by
  apply move (-2,0) (1,2) [(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node647
private theorem node649 : Local ⟨8,6,12,12⟩ (1,0) (-1,1) (2,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 199 (by decide +kernel)
private theorem node650 : Local ⟨8,6,12,12⟩ (1,1) (-2,0) (2,3) 2 := by
  apply move (-1,1) (2,3) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node649
private theorem node651 : Local ⟨8,6,12,12⟩ (1,0) (-1,0) (2,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 200 (by decide +kernel)
private theorem node652 : Local ⟨8,6,12,12⟩ (1,-2) (-1,0) (2,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 198 (by decide +kernel)
private theorem node653 : Local ⟨8,6,12,12⟩ (0,-2) (-1,0) (2,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 197 (by decide +kernel)
private theorem node654 : Local ⟨8,6,12,12⟩ (1,-1) (-2,0) (2,3) 2 := by
  apply move (-1,0) (2,3) [(1,0),(1,-2),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node651
  · exact node652
  · exact node653
private theorem node655 : Local ⟨8,6,12,12⟩ (1,-2) (-2,0) (2,0) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node656 : Local ⟨8,6,12,12⟩ (-1,-2) (-2,0) (2,0) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 173 (by decide +kernel)
private theorem node657 : Local ⟨8,6,12,12⟩ (0,-1) (-2,0) (2,3) 2 := by
  apply move (-2,0) (2,0) [(1,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node655
  · exact node656
private theorem node658 : Local ⟨8,6,12,12⟩ (1,0) (-3,1) (2,3) 1 := by
  apply move (-2,0) (2,3) [(0,0),(1,1),(1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node648
  · exact node650
  · exact node654
  · exact node657
private theorem node659 : Local ⟨8,6,12,12⟩ (0,2) (-3,1) (2,3) 1 := by
  apply move (-2,1) (2,3) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node628
private theorem node660 : Local ⟨8,6,12,12⟩ (1,1) (-1,0) (2,3) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1916 (by decide +kernel)
private theorem node661 : Local ⟨8,6,12,12⟩ (1,-1) (-1,0) (2,3) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1914 (by decide +kernel)
private theorem node662 : Local ⟨8,6,12,12⟩ (1,0) (-2,0) (2,3) 2 := by
  apply move (-1,0) (2,3) [(1,1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node660
  · exact node661
private theorem node663 : Local ⟨8,6,12,12⟩ (0,0) (-3,1) (2,3) 1 := by
  apply move (-2,0) (2,3) [(1,0),(0,-1),(1,1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node662
  · exact node657
  · exact node650
  · exact node654
private theorem node664 : Local ⟨8,6,12,12⟩ (1,1) (-3,1) (2,-1) 0 := by
  apply move (-3,1) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node658
  · exact node659
  · exact node663
private theorem node665 : Local ⟨8,6,12,12⟩ (0,1) (-3,1) (2,2) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node666 : Local ⟨8,6,12,12⟩ (-1,1) (-3,0) (2,2) 2 := by
  apply move (-3,0) (1,2) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node623
private theorem node667 : Local ⟨8,6,12,12⟩ (-1,0) (-3,1) (2,2) 1 := by
  apply move (-3,0) (2,2) [(-1,1),(0,1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node666
  · exact node621
  · exact node626
private theorem node668 : Local ⟨8,6,12,12⟩ (-1,1) (-3,1) (2,-1) 0 := by
  apply move (-3,1) (2,2) [(0,1),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node665
  · exact node667
private theorem post1 : Post ⟨8,6,12,12⟩ (-3,1) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node646
  · exact node664
  · exact node668
private theorem node669 : Local ⟨8,6,12,12⟩ (1,1) (-1,0) (2,3) 4 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1916 (by decide +kernel)
private theorem node670 : Local ⟨8,6,12,12⟩ (1,-1) (-1,0) (2,3) 4 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1914 (by decide +kernel)
private theorem node671 : Local ⟨8,6,12,12⟩ (1,0) (-2,0) (2,3) 3 := by
  apply move (-1,0) (2,3) [(1,1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node669
  · exact node670
private theorem node672 : Local ⟨8,6,12,12⟩ (1,1) (-2,1) (2,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2318 (by decide +kernel)
private theorem node673 : Local ⟨8,6,12,12⟩ (0,2) (-2,0) (2,3) 3 := by
  apply move (-2,1) (2,3) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node672
private theorem node674 : Local ⟨8,6,12,12⟩ (0,-1) (-2,0) (1,2) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 199 (by decide +kernel)
private theorem node675 : Local ⟨8,6,12,12⟩ (0,0) (-2,0) (2,3) 3 := by
  apply move (-2,0) (1,2) [(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node674
private theorem node676 : Local ⟨8,6,12,12⟩ (1,1) (-2,0) (2,-1) 2 := by
  apply move (-2,0) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node671
  · exact node673
  · exact node675
private theorem node677 : Local ⟨8,6,12,12⟩ (0,0) (-3,1) (2,-1) 1 := by
  apply move (-2,0) (2,-1) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node676
private theorem node678 : Local ⟨8,6,12,12⟩ (0,1) (-3,1) (2,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node679 : Local ⟨8,6,12,12⟩ (0,0) (-3,0) (1,2) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2318 (by decide +kernel)
private theorem node680 : Local ⟨8,6,12,12⟩ (-1,1) (-3,0) (2,2) 3 := by
  apply move (-3,0) (1,2) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node679
private theorem node681 : Local ⟨8,6,12,12⟩ (1,0) (-2,0) (2,2) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node682 : Local ⟨8,6,12,12⟩ (0,1) (-3,0) (2,2) 3 := by
  apply move (-2,0) (2,2) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node681
private theorem node683 : Local ⟨8,6,12,12⟩ (-1,-1) (-3,0) (1,2) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2773 (by decide +kernel)
private theorem node684 : Local ⟨8,6,12,12⟩ (0,-2) (-3,0) (1,2) 4 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 490 (by decide +kernel)
private theorem node685 : Local ⟨8,6,12,12⟩ (-1,-2) (-3,0) (1,2) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2772 (by decide +kernel)
private theorem node686 : Local ⟨8,6,12,12⟩ (0,-1) (-3,0) (2,2) 3 := by
  apply move (-3,0) (1,2) [(-1,-1),(0,0),(0,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node683
  · exact node679
  · exact node684
  · exact node685
private theorem node687 : Local ⟨8,6,12,12⟩ (-1,0) (-3,1) (2,2) 2 := by
  apply move (-3,0) (2,2) [(-1,1),(0,1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node680
  · exact node682
  · exact node686
private theorem node688 : Local ⟨8,6,12,12⟩ (-1,1) (-3,1) (2,-1) 1 := by
  apply move (-3,1) (2,2) [(0,1),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node678
  · exact node687
private theorem node689 : Local ⟨8,6,12,12⟩ (-1,0) (-3,2) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(0,0),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node677
  · exact node688
private theorem node690 : Local ⟨8,6,12,12⟩ (0,0) (-2,1) (1,3) 4 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1917 (by decide +kernel)
private theorem node691 : Local ⟨8,6,12,12⟩ (0,1) (-2,1) (2,4) 3 := by
  apply move (-2,1) (1,3) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node690
private theorem node692 : Local ⟨8,6,12,12⟩ (1,1) (-1,2) (2,4) 4 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1917 (by decide +kernel)
private theorem node693 : Local ⟨8,6,12,12⟩ (1,2) (-2,1) (2,4) 3 := by
  apply move (-1,2) (2,4) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node692
private theorem node694 : Local ⟨8,6,12,12⟩ (1,1) (-1,1) (2,4) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 200 (by decide +kernel)
private theorem node695 : Local ⟨8,6,12,12⟩ (1,-1) (-1,1) (2,4) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 198 (by decide +kernel)
private theorem node696 : Local ⟨8,6,12,12⟩ (0,-1) (-1,1) (2,4) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 197 (by decide +kernel)
private theorem node697 : Local ⟨8,6,12,12⟩ (1,0) (-2,1) (2,4) 3 := by
  apply move (-1,1) (2,4) [(1,1),(1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node694
  · exact node695
  · exact node696
private theorem node698 : Local ⟨8,6,12,12⟩ (1,-1) (-2,1) (2,1) 4 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node699 : Local ⟨8,6,12,12⟩ (-1,-1) (-2,1) (2,1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1539 (by decide +kernel)
private theorem node700 : Local ⟨8,6,12,12⟩ (0,0) (-2,1) (2,4) 3 := by
  apply move (-2,1) (2,1) [(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node698
  · exact node699
private theorem node701 : Local ⟨8,6,12,12⟩ (1,1) (-3,1) (2,4) 2 := by
  apply move (-2,1) (2,4) [(0,1),(1,2),(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node691
  · exact node693
  · exact node697
  · exact node700
private theorem node702 : Local ⟨8,6,12,12⟩ (1,2) (-2,2) (2,4) 3 := by
  apply move (-1,2) (2,4) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node692
private theorem node703 : Local ⟨8,6,12,12⟩ (0,3) (-3,1) (2,4) 2 := by
  apply move (-2,2) (2,4) [(1,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node702
private theorem node704 : Local ⟨8,6,12,12⟩ (1,2) (-1,1) (2,4) 4 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1916 (by decide +kernel)
private theorem node705 : Local ⟨8,6,12,12⟩ (1,0) (-1,1) (2,4) 4 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1914 (by decide +kernel)
private theorem node706 : Local ⟨8,6,12,12⟩ (1,1) (-2,1) (2,4) 3 := by
  apply move (-1,1) (2,4) [(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node704
  · exact node705
private theorem node707 : Local ⟨8,6,12,12⟩ (0,1) (-3,1) (2,4) 2 := by
  apply move (-2,1) (2,4) [(1,1),(0,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node706
  · exact node700
  · exact node693
  · exact node697
private theorem node708 : Local ⟨8,6,12,12⟩ (1,2) (-3,1) (2,-1) 1 := by
  apply move (-3,1) (2,4) [(1,1),(0,3),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node701
  · exact node703
  · exact node707
private theorem node709 : Local ⟨8,6,12,12⟩ (0,1) (-3,1) (1,3) 3 := by
  apply move (-2,1) (1,3) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node690
private theorem node710 : Local ⟨8,6,12,12⟩ (-1,2) (-3,1) (2,3) 2 := by
  apply move (-3,1) (1,3) [(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node709
private theorem node711 : Local ⟨8,6,12,12⟩ (1,1) (-3,1) (2,3) 2 := by
  apply move (-2,0) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node671
  · exact node673
  · exact node675
private theorem node712 : Local ⟨8,6,12,12⟩ (-1,1) (-3,1) (2,3) 2 := by
  apply move (-3,1) (1,2) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node609
private theorem node713 : Local ⟨8,6,12,12⟩ (0,2) (-3,1) (2,-1) 1 := by
  apply move (-3,1) (2,3) [(-1,2),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node710
  · exact node711
  · exact node712
private theorem node714 : Local ⟨8,6,12,12⟩ (1,1) (-3,2) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node708
  · exact node713
  · exact node677
private theorem node715 : Local ⟨8,6,12,12⟩ (-1,0) (-3,0) (2,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node716 : Local ⟨8,6,12,12⟩ (1,-1) (-3,0) (2,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node717 : Local ⟨8,6,12,12⟩ (0,-2) (-3,0) (1,0) 4 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node718 : Local ⟨8,6,12,12⟩ (-2,-2) (-3,0) (1,0) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1539 (by decide +kernel)
private theorem node719 : Local ⟨8,6,12,12⟩ (-1,-1) (-3,0) (2,1) 3 := by
  apply move (-3,0) (1,0) [(0,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node717
  · exact node718
private theorem node720 : Local ⟨8,6,12,12⟩ (0,0) (-3,0) (2,-1) 2 := by
  apply move (-3,0) (2,1) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node715
  · exact node716
  · exact node719
private theorem node721 : Local ⟨8,6,12,12⟩ (0,-1) (-3,0) (1,1) 4 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node722 : Local ⟨8,6,12,12⟩ (-1,0) (-3,0) (2,2) 3 := by
  apply move (-3,0) (1,1) [(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node721
private theorem node723 : Local ⟨8,6,12,12⟩ (-1,1) (-3,0) (2,-1) 2 := by
  apply move (-3,0) (2,2) [(0,1),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node682
  · exact node722
private theorem node724 : Local ⟨8,6,12,12⟩ (-1,0) (-3,1) (2,-1) 1 := by
  apply move (-3,0) (2,-1) [(0,0),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node720
  · exact node723
private theorem node725 : Local ⟨8,6,12,12⟩ (-1,1) (-3,2) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(-1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node724
  · exact node713
  · exact node677
private theorem post2 : Post ⟨8,6,12,12⟩ (-3,2) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node689
  · exact node714
  · exact node725
private theorem node726 : Local ⟨8,6,12,12⟩ (1,2) (-1,2) (2,-1) 3 := by
  apply move (-1,2) (2,4) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node692
private theorem node727 : Local ⟨8,6,12,12⟩ (-1,0) (0,2) (2,-1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 255 (by decide +kernel)
private theorem node728 : Local ⟨8,6,12,12⟩ (0,0) (-1,2) (2,-1) 3 := by
  apply move (0,2) (2,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node727
private theorem node729 : Local ⟨8,6,12,12⟩ (1,1) (-2,1) (2,-1) 2 := by
  apply move (-1,2) (2,-1) [(1,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node726
  · exact node728
private theorem node730 : Local ⟨8,6,12,12⟩ (0,0) (-2,2) (2,-1) 1 := by
  apply move (-2,1) (2,-1) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node729
private theorem node731 : Local ⟨8,6,12,12⟩ (-3,0) (-2,2) (0,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1420 (by decide +kernel)
private theorem node732 : Local ⟨8,6,12,12⟩ (-2,0) (-2,2) (2,-1) 1 := by
  apply move (-2,2) (0,-1) [(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node731
private theorem node733 : Local ⟨8,6,12,12⟩ (-1,0) (-3,3) (2,-1) 0 := by
  apply move (-2,2) (2,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node730
  · exact node732
private theorem node734 : Local ⟨8,6,12,12⟩ (2,2) (-1,3) (0,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2216 (by decide +kernel)
private theorem node735 : Local ⟨8,6,12,12⟩ (1,1) (-1,3) (0,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1750 (by decide +kernel)
private theorem node736 : Local ⟨8,6,12,12⟩ (1,2) (-1,3) (2,5) 3 := by
  apply move (-1,3) (0,3) [(2,2),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node734
  · exact node735
private theorem node737 : Local ⟨8,6,12,12⟩ (1,3) (-1,3) (2,-1) 2 := by
  apply move (-1,3) (2,5) [(1,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node736
private theorem node738 : Local ⟨8,6,12,12⟩ (1,1) (-1,3) (2,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2564 (by decide +kernel)
private theorem node739 : Local ⟨8,6,12,12⟩ (1,2) (-2,2) (2,-1) 1 := by
  apply move (-1,3) (2,-1) [(1,3),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node737
  · exact node738
private theorem node740 : Local ⟨8,6,12,12⟩ (1,1) (-2,2) (2,3) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node741 : Local ⟨8,6,12,12⟩ (0,2) (-2,2) (2,-1) 1 := by
  apply move (-2,2) (2,3) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node740
private theorem node742 : Local ⟨8,6,12,12⟩ (1,1) (-3,3) (2,-1) 0 := by
  apply move (-2,2) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node739
  · exact node741
  · exact node730
private theorem node743 : Local ⟨8,6,12,12⟩ (-2,2) (-1,4) (-3,-1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2404 (by decide +kernel)
private theorem node744 : Local ⟨8,6,12,12⟩ (0,1) (-1,4) (-3,-1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3305 (by decide +kernel)
private theorem node745 : Local ⟨8,6,12,12⟩ (-2,1) (-1,4) (-3,-1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2937 (by decide +kernel)
private theorem node746 : Local ⟨8,6,12,12⟩ (-1,2) (-2,4) (-3,-1) 3 := by
  apply move (-1,4) (-3,-1) [(-2,2),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node743
  · exact node744
  · exact node745
private theorem node747 : Local ⟨8,6,12,12⟩ (-1,0) (-2,3) (-3,-1) 4 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1670 (by decide +kernel)
private theorem node748 : Local ⟨8,6,12,12⟩ (-2,1) (-2,4) (-3,-1) 3 := by
  apply move (-2,3) (-3,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node747
private theorem node749 : Local ⟨8,6,12,12⟩ (-2,2) (-2,4) (0,-1) 2 := by
  apply move (-2,4) (-3,-1) [(-1,2),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node746
  · exact node748
private theorem node750 : Local ⟨8,6,12,12⟩ (-2,0) (-2,3) (0,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1421 (by decide +kernel)
private theorem node751 : Local ⟨8,6,12,12⟩ (-1,1) (-2,4) (0,-1) 2 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node750
private theorem node752 : Local ⟨8,6,12,12⟩ (-1,2) (-3,3) (0,-1) 1 := by
  apply move (-2,4) (0,-1) [(-2,2),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node749
  · exact node751
private theorem node753 : Local ⟨8,6,12,12⟩ (-2,0) (-3,3) (0,-1) 1 := by
  apply move (-2,2) (0,-1) [(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node731
private theorem node754 : Local ⟨8,6,12,12⟩ (-1,1) (-3,3) (2,-1) 0 := by
  apply move (-3,3) (0,-1) [(-1,2),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node752
  · exact node753
private theorem post3 : Post ⟨8,6,12,12⟩ (-3,3) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node733
  · exact node742
  · exact node754
private theorem node755 : Local ⟨8,6,12,12⟩ (-3,0) (-2,2) (0,-1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1420 (by decide +kernel)
private theorem node756 : Local ⟨8,6,12,12⟩ (-2,0) (-2,2) (1,-1) 3 := by
  apply move (-2,2) (0,-1) [(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node755
private theorem node757 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (1,-1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 573 (by decide +kernel)
private theorem node758 : Local ⟨8,6,12,12⟩ (0,1) (-2,2) (1,-1) 3 := by
  apply move (-1,3) (1,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node757
private theorem node759 : Local ⟨8,6,12,12⟩ (-1,0) (-2,2) (2,-1) 2 := by
  apply move (-2,2) (1,-1) [(-2,0),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node756
  · exact node758
private theorem node760 : Local ⟨8,6,12,12⟩ (1,1) (-2,2) (2,-1) 2 := by
  apply move (-1,2) (2,-1) [(1,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node726
  · exact node728
private theorem node761 : Local ⟨8,6,12,12⟩ (0,0) (-2,3) (2,-1) 1 := by
  apply move (-2,2) (2,-1) [(-1,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node759
  · exact node760
private theorem node762 : Local ⟨8,6,12,12⟩ (-1,0) (-2,3) (-4,-1) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 2952 (by decide +kernel)
private theorem node763 : Local ⟨8,6,12,12⟩ (-1,1) (-2,3) (-4,-1) 2 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node750
private theorem node764 : Local ⟨8,6,12,12⟩ (-2,0) (-3,3) (-4,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1147 (by decide +kernel)
private theorem node765 : Local ⟨8,6,12,12⟩ (-3,1) (-2,3) (-4,-1) 2 := by
  apply move (-3,3) (-4,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node764
private theorem node766 : Local ⟨8,6,12,12⟩ (-2,0) (-2,3) (2,-1) 1 := by
  apply move (-2,3) (-4,-1) [(-1,0),(-1,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node762
  · exact node763
  · exact node765
private theorem node767 : Local ⟨8,6,12,12⟩ (-2,0) (-2,3) (0,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1421 (by decide +kernel)
private theorem node768 : Local ⟨8,6,12,12⟩ (-1,1) (-2,3) (2,-1) 1 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node767
private theorem node769 : Local ⟨8,6,12,12⟩ (-1,0) (-2,3) (-3,-1) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1670 (by decide +kernel)
private theorem node770 : Local ⟨8,6,12,12⟩ (-2,1) (-2,3) (2,-1) 1 := by
  apply move (-2,3) (-3,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node769
private theorem node771 : Local ⟨8,6,12,12⟩ (-1,0) (-3,4) (2,-1) 0 := by
  apply move (-2,3) (2,-1) [(0,0),(-2,0),(-1,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node761
  · exact node766
  · exact node768
  · exact node770
private theorem node772 : Local ⟨8,6,12,12⟩ (1,2) (-2,3) (2,-1) 1 := by
  apply move (-1,3) (2,-1) [(1,3),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node737
  · exact node738
private theorem node773 : Local ⟨8,6,12,12⟩ (1,0) (-1,2) (2,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1376 (by decide +kernel)
private theorem node774 : Local ⟨8,6,12,12⟩ (0,0) (-1,2) (2,3) 3 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 250 (by decide +kernel)
private theorem node775 : Local ⟨8,6,12,12⟩ (1,1) (-2,3) (2,3) 2 := by
  apply move (-1,2) (2,3) [(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node773
  · exact node774
private theorem node776 : Local ⟨8,6,12,12⟩ (-2,1) (-1,3) (2,3) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1650 (by decide +kernel)
private theorem node777 : Local ⟨8,6,12,12⟩ (0,0) (-1,3) (2,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1012 (by decide +kernel)
private theorem node778 : Local ⟨8,6,12,12⟩ (-2,0) (-1,3) (2,3) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1649 (by decide +kernel)
private theorem node779 : Local ⟨8,6,12,12⟩ (-1,1) (-2,3) (2,3) 2 := by
  apply move (-1,3) (2,3) [(-2,1),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node776
  · exact node777
  · exact node778
private theorem node780 : Local ⟨8,6,12,12⟩ (0,2) (-2,3) (2,-1) 1 := by
  apply move (-2,3) (2,3) [(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node775
  · exact node779
private theorem node781 : Local ⟨8,6,12,12⟩ (1,1) (-3,4) (2,-1) 0 := by
  apply move (-2,3) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node772
  · exact node780
  · exact node761
private theorem node782 : Local ⟨8,6,12,12⟩ (-2,0) (-1,2) (1,-1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 255 (by decide +kernel)
private theorem node783 : Local ⟨8,6,12,12⟩ (-1,0) (-1,2) (2,-1) 3 := by
  apply move (-1,2) (1,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node782
private theorem node784 : Local ⟨8,6,12,12⟩ (0,0) (0,3) (2,-1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 573 (by decide +kernel)
private theorem node785 : Local ⟨8,6,12,12⟩ (1,1) (-1,2) (2,-1) 3 := by
  apply move (0,3) (2,-1) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node784
private theorem node786 : Local ⟨8,6,12,12⟩ (0,0) (-2,2) (2,-1) 2 := by
  apply move (-1,2) (2,-1) [(-1,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node783
  · exact node785
private theorem node787 : Local ⟨8,6,12,12⟩ (-3,0) (-2,2) (0,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1420 (by decide +kernel)
private theorem node788 : Local ⟨8,6,12,12⟩ (-2,0) (-2,2) (2,-1) 2 := by
  apply move (-2,2) (0,-1) [(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node787
private theorem node789 : Local ⟨8,6,12,12⟩ (-1,0) (-2,3) (2,-1) 1 := by
  apply move (-2,2) (2,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node786
  · exact node788
private theorem node790 : Local ⟨8,6,12,12⟩ (-1,1) (-3,4) (2,-1) 0 := by
  apply move (-2,3) (2,-1) [(-2,1),(-1,0),(0,2),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node770
  · exact node789
  · exact node780
  · exact node761
  · exact node766
private theorem post4 : Post ⟨8,6,12,12⟩ (-3,4) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node771
  · exact node781
  · exact node790
private theorem node791 : Local ⟨8,6,12,12⟩ (-1,0) (-4,0) (2,-1) 0 := by
  apply move (-3,0) (2,-1) [(0,0),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node642
  · exact node645
private theorem node792 : Local ⟨8,6,12,12⟩ (1,1) (-4,0) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node708
  · exact node713
  · exact node677
private theorem node793 : Local ⟨8,6,12,12⟩ (-1,1) (-4,0) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(-1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node724
  · exact node713
  · exact node677
private theorem post5 : Post ⟨8,6,12,12⟩ (-4,0) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node791
  · exact node792
  · exact node793
private theorem node794 : Local ⟨8,6,12,12⟩ (-1,0) (-4,1) (2,-1) 0 := by
  apply move (-3,0) (2,-1) [(0,0),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node642
  · exact node645
private theorem node795 : Local ⟨8,6,12,12⟩ (1,1) (-4,1) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node708
  · exact node713
  · exact node677
private theorem node796 : Local ⟨8,6,12,12⟩ (-1,1) (-4,1) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(-1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node724
  · exact node713
  · exact node677
private theorem post6 : Post ⟨8,6,12,12⟩ (-4,1) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node794
  · exact node795
  · exact node796
private theorem node797 : Local ⟨8,6,12,12⟩ (-1,0) (-4,2) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(0,0),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node677
  · exact node688
private theorem node798 : Local ⟨8,6,12,12⟩ (1,1) (-4,2) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node708
  · exact node713
  · exact node677
private theorem node799 : Local ⟨8,6,12,12⟩ (-1,1) (-4,2) (2,-1) 0 := by
  apply move (-3,1) (2,-1) [(-1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node724
  · exact node713
  · exact node677
private theorem post7 : Post ⟨8,6,12,12⟩ (-4,2) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node797
  · exact node798
  · exact node799
private theorem node800 : Local ⟨8,6,12,12⟩ (0,0) (-3,2) (2,-1) 1 := by
  apply move (-2,1) (2,-1) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node729
private theorem node801 : Local ⟨8,6,12,12⟩ (-2,0) (-2,2) (-6,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 984 (by decide +kernel)
private theorem node802 : Local ⟨8,6,12,12⟩ (-3,1) (-3,3) (-5,-2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1148 (by decide +kernel)
private theorem node803 : Local ⟨8,6,12,12⟩ (-4,0) (-3,3) (-5,-2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3469 (by decide +kernel)
private theorem node804 : Local ⟨8,6,12,12⟩ (-4,1) (-2,2) (-5,-2) 4 := by
  apply move (-3,3) (-5,-2) [(-3,1),(-4,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node802
  · exact node803
private theorem node805 : Local ⟨8,6,12,12⟩ (-3,-1) (-2,2) (-5,-2) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2974 (by decide +kernel)
private theorem node806 : Local ⟨8,6,12,12⟩ (-4,0) (-2,2) (-6,-1) 3 := by
  apply move (-2,2) (-5,-2) [(-4,1),(-3,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node804
  · exact node805
private theorem node807 : Local ⟨8,6,12,12⟩ (-3,0) (-2,2) (2,-1) 2 := by
  apply move (-2,2) (-6,-1) [(-2,0),(-4,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node801
  · exact node806
private theorem node808 : Local ⟨8,6,12,12⟩ (-2,0) (-3,2) (2,-1) 1 := by
  apply move (-2,2) (2,-1) [(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node759
  · exact node807
private theorem node809 : Local ⟨8,6,12,12⟩ (-1,0) (-3,0) (2,1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node810 : Local ⟨8,6,12,12⟩ (1,-1) (-3,0) (2,1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node811 : Local ⟨8,6,12,12⟩ (0,-2) (-3,0) (1,0) 5 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node812 : Local ⟨8,6,12,12⟩ (-2,-2) (-3,0) (1,0) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1539 (by decide +kernel)
private theorem node813 : Local ⟨8,6,12,12⟩ (-1,-1) (-3,0) (2,1) 4 := by
  apply move (-3,0) (1,0) [(0,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node811
  · exact node812
private theorem node814 : Local ⟨8,6,12,12⟩ (0,0) (-3,0) (2,-1) 3 := by
  apply move (-3,0) (2,1) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node809
  · exact node810
  · exact node813
private theorem node815 : Local ⟨8,6,12,12⟩ (1,0) (-2,0) (2,2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node816 : Local ⟨8,6,12,12⟩ (0,1) (-3,0) (2,2) 4 := by
  apply move (-2,0) (2,2) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node815
private theorem node817 : Local ⟨8,6,12,12⟩ (0,-1) (-3,0) (1,1) 5 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node818 : Local ⟨8,6,12,12⟩ (-1,0) (-3,0) (2,2) 4 := by
  apply move (-3,0) (1,1) [(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node817
private theorem node819 : Local ⟨8,6,12,12⟩ (-1,1) (-3,0) (2,-1) 3 := by
  apply move (-3,0) (2,2) [(0,1),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node816
  · exact node818
private theorem node820 : Local ⟨8,6,12,12⟩ (-1,0) (-3,1) (2,-1) 2 := by
  apply move (-3,0) (2,-1) [(0,0),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node814
  · exact node819
private theorem node821 : Local ⟨8,6,12,12⟩ (0,0) (-2,1) (1,3) 5 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1917 (by decide +kernel)
private theorem node822 : Local ⟨8,6,12,12⟩ (0,1) (-3,1) (1,3) 4 := by
  apply move (-2,1) (1,3) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node821
private theorem node823 : Local ⟨8,6,12,12⟩ (-1,2) (-3,1) (2,3) 3 := by
  apply move (-3,1) (1,3) [(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node822
private theorem node824 : Local ⟨8,6,12,12⟩ (1,1) (-1,0) (2,3) 5 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1916 (by decide +kernel)
private theorem node825 : Local ⟨8,6,12,12⟩ (1,-1) (-1,0) (2,3) 5 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1914 (by decide +kernel)
private theorem node826 : Local ⟨8,6,12,12⟩ (1,0) (-2,0) (2,3) 4 := by
  apply move (-1,0) (2,3) [(1,1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node824
  · exact node825
private theorem node827 : Local ⟨8,6,12,12⟩ (1,1) (-2,1) (2,3) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2318 (by decide +kernel)
private theorem node828 : Local ⟨8,6,12,12⟩ (0,2) (-2,0) (2,3) 4 := by
  apply move (-2,1) (2,3) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node827
private theorem node829 : Local ⟨8,6,12,12⟩ (0,-1) (-2,0) (1,2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 199 (by decide +kernel)
private theorem node830 : Local ⟨8,6,12,12⟩ (0,0) (-2,0) (2,3) 4 := by
  apply move (-2,0) (1,2) [(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node829
private theorem node831 : Local ⟨8,6,12,12⟩ (1,1) (-3,1) (2,3) 3 := by
  apply move (-2,0) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node826
  · exact node828
  · exact node830
private theorem node832 : Local ⟨8,6,12,12⟩ (0,0) (-3,1) (1,2) 4 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node833 : Local ⟨8,6,12,12⟩ (-1,1) (-3,1) (2,3) 3 := by
  apply move (-3,1) (1,2) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node832
private theorem node834 : Local ⟨8,6,12,12⟩ (0,2) (-3,1) (2,-1) 2 := by
  apply move (-3,1) (2,3) [(-1,2),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node823
  · exact node831
  · exact node833
private theorem node835 : Local ⟨8,6,12,12⟩ (1,1) (-2,0) (2,-1) 3 := by
  apply move (-2,0) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node826
  · exact node828
  · exact node830
private theorem node836 : Local ⟨8,6,12,12⟩ (0,0) (-3,1) (2,-1) 2 := by
  apply move (-2,0) (2,-1) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node835
private theorem node837 : Local ⟨8,6,12,12⟩ (-1,1) (-3,2) (2,-1) 1 := by
  apply move (-3,1) (2,-1) [(-1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node820
  · exact node834
  · exact node836
private theorem node838 : Local ⟨8,6,12,12⟩ (-1,0) (-4,3) (2,-1) 0 := by
  apply move (-3,2) (2,-1) [(0,0),(-2,0),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node800
  · exact node808
  · exact node837
private theorem node839 : Local ⟨8,6,12,12⟩ (1,1) (-3,2) (2,4) 2 := by
  apply move (-2,1) (2,4) [(0,1),(1,2),(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node691
  · exact node693
  · exact node697
  · exact node700
private theorem node840 : Local ⟨8,6,12,12⟩ (0,3) (-3,2) (2,4) 2 := by
  apply move (-2,2) (2,4) [(1,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node702
private theorem node841 : Local ⟨8,6,12,12⟩ (0,1) (-3,2) (2,4) 2 := by
  apply move (-2,1) (2,4) [(1,1),(0,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node706
  · exact node700
  · exact node693
  · exact node697
private theorem node842 : Local ⟨8,6,12,12⟩ (1,2) (-3,2) (2,-1) 1 := by
  apply move (-3,2) (2,4) [(1,1),(0,3),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node839
  · exact node840
  · exact node841
private theorem node843 : Local ⟨8,6,12,12⟩ (-1,2) (-3,2) (2,3) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1919 (by decide +kernel)
private theorem node844 : Local ⟨8,6,12,12⟩ (1,0) (-1,1) (2,3) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 199 (by decide +kernel)
private theorem node845 : Local ⟨8,6,12,12⟩ (1,1) (-2,0) (2,3) 4 := by
  apply move (-1,1) (2,3) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node844
private theorem node846 : Local ⟨8,6,12,12⟩ (1,0) (-1,0) (2,3) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 200 (by decide +kernel)
private theorem node847 : Local ⟨8,6,12,12⟩ (1,-2) (-1,0) (2,3) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 198 (by decide +kernel)
private theorem node848 : Local ⟨8,6,12,12⟩ (0,-2) (-1,0) (2,3) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 197 (by decide +kernel)
private theorem node849 : Local ⟨8,6,12,12⟩ (1,-1) (-2,0) (2,3) 4 := by
  apply move (-1,0) (2,3) [(1,0),(1,-2),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node846
  · exact node847
  · exact node848
private theorem node850 : Local ⟨8,6,12,12⟩ (1,-2) (-2,0) (2,0) 5 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node851 : Local ⟨8,6,12,12⟩ (-1,-2) (-2,0) (2,0) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 173 (by decide +kernel)
private theorem node852 : Local ⟨8,6,12,12⟩ (0,-1) (-2,0) (2,3) 4 := by
  apply move (-2,0) (2,0) [(1,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node850
  · exact node851
private theorem node853 : Local ⟨8,6,12,12⟩ (1,0) (-3,1) (2,3) 3 := by
  apply move (-2,0) (2,3) [(0,0),(1,1),(1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node830
  · exact node845
  · exact node849
  · exact node852
private theorem node854 : Local ⟨8,6,12,12⟩ (0,2) (-3,1) (2,3) 3 := by
  apply move (-2,1) (2,3) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node672
private theorem node855 : Local ⟨8,6,12,12⟩ (0,0) (-3,1) (2,3) 3 := by
  apply move (-2,0) (2,3) [(1,0),(0,-1),(1,1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node826
  · exact node852
  · exact node845
  · exact node849
private theorem node856 : Local ⟨8,6,12,12⟩ (1,1) (-3,2) (2,3) 2 := by
  apply move (-3,1) (2,3) [(1,0),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node853
  · exact node854
  · exact node855
private theorem node857 : Local ⟨8,6,12,12⟩ (-1,1) (-3,2) (2,3) 2 := by
  apply move (-3,1) (2,3) [(-1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node823
  · exact node854
  · exact node855
private theorem node858 : Local ⟨8,6,12,12⟩ (0,2) (-3,2) (2,-1) 1 := by
  apply move (-3,2) (2,3) [(-1,2),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node843
  · exact node856
  · exact node857
private theorem node859 : Local ⟨8,6,12,12⟩ (1,1) (-4,3) (2,-1) 0 := by
  apply move (-3,2) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node842
  · exact node858
  · exact node800
private theorem node860 : Local ⟨8,6,12,12⟩ (0,1) (-3,1) (2,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node861 : Local ⟨8,6,12,12⟩ (0,0) (-3,0) (1,2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2318 (by decide +kernel)
private theorem node862 : Local ⟨8,6,12,12⟩ (-1,1) (-3,0) (2,2) 4 := by
  apply move (-3,0) (1,2) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node861
private theorem node863 : Local ⟨8,6,12,12⟩ (-1,-1) (-3,0) (1,2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2773 (by decide +kernel)
private theorem node864 : Local ⟨8,6,12,12⟩ (0,-2) (-3,0) (1,2) 5 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 490 (by decide +kernel)
private theorem node865 : Local ⟨8,6,12,12⟩ (-1,-2) (-3,0) (1,2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2772 (by decide +kernel)
private theorem node866 : Local ⟨8,6,12,12⟩ (0,-1) (-3,0) (2,2) 4 := by
  apply move (-3,0) (1,2) [(-1,-1),(0,0),(0,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node863
  · exact node861
  · exact node864
  · exact node865
private theorem node867 : Local ⟨8,6,12,12⟩ (-1,0) (-3,1) (2,2) 3 := by
  apply move (-3,0) (2,2) [(-1,1),(0,1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node862
  · exact node816
  · exact node866
private theorem node868 : Local ⟨8,6,12,12⟩ (-1,1) (-3,1) (2,-1) 2 := by
  apply move (-3,1) (2,2) [(0,1),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node860
  · exact node867
private theorem node869 : Local ⟨8,6,12,12⟩ (-1,0) (-3,2) (2,-1) 1 := by
  apply move (-3,1) (2,-1) [(0,0),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node836
  · exact node868
private theorem node870 : Local ⟨8,6,12,12⟩ (-1,1) (-4,3) (2,-1) 0 := by
  apply move (-3,2) (2,-1) [(-1,0),(0,2),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node869
  · exact node858
  · exact node800
  · exact node808
private theorem post8 : Post ⟨8,6,12,12⟩ (-4,3) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node838
  · exact node859
  · exact node870
private theorem node871 : Local ⟨8,6,12,12⟩ (0,0) (-3,3) (2,-1) 1 := by
  apply move (-2,2) (2,-1) [(-1,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node759
  · exact node760
private theorem node872 : Local ⟨8,6,12,12⟩ (-2,0) (-3,3) (2,-1) 1 := by
  apply move (-2,2) (2,-1) [(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node759
  · exact node807
private theorem node873 : Local ⟨8,6,12,12⟩ (-1,0) (-2,3) (-3,-1) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1670 (by decide +kernel)
private theorem node874 : Local ⟨8,6,12,12⟩ (-2,1) (-2,3) (2,-1) 2 := by
  apply move (-2,3) (-3,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node873
private theorem node875 : Local ⟨8,6,12,12⟩ (-2,0) (-1,2) (1,-1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 255 (by decide +kernel)
private theorem node876 : Local ⟨8,6,12,12⟩ (-1,0) (-1,2) (2,-1) 4 := by
  apply move (-1,2) (1,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node875
private theorem node877 : Local ⟨8,6,12,12⟩ (0,0) (0,3) (2,-1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 573 (by decide +kernel)
private theorem node878 : Local ⟨8,6,12,12⟩ (1,1) (-1,2) (2,-1) 4 := by
  apply move (0,3) (2,-1) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node877
private theorem node879 : Local ⟨8,6,12,12⟩ (0,0) (-2,2) (2,-1) 3 := by
  apply move (-1,2) (2,-1) [(-1,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node876
  · exact node878
private theorem node880 : Local ⟨8,6,12,12⟩ (-2,0) (-2,2) (2,-1) 3 := by
  apply move (-2,2) (0,-1) [(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node755
private theorem node881 : Local ⟨8,6,12,12⟩ (-1,0) (-2,3) (2,-1) 2 := by
  apply move (-2,2) (2,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node879
  · exact node880
private theorem node882 : Local ⟨8,6,12,12⟩ (1,0) (-1,2) (2,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1376 (by decide +kernel)
private theorem node883 : Local ⟨8,6,12,12⟩ (0,0) (-1,2) (2,3) 4 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 250 (by decide +kernel)
private theorem node884 : Local ⟨8,6,12,12⟩ (1,1) (-2,3) (2,3) 3 := by
  apply move (-1,2) (2,3) [(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node882
  · exact node883
private theorem node885 : Local ⟨8,6,12,12⟩ (-2,1) (-1,3) (2,3) 4 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1650 (by decide +kernel)
private theorem node886 : Local ⟨8,6,12,12⟩ (0,0) (-1,3) (2,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1012 (by decide +kernel)
private theorem node887 : Local ⟨8,6,12,12⟩ (-2,0) (-1,3) (2,3) 4 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1649 (by decide +kernel)
private theorem node888 : Local ⟨8,6,12,12⟩ (-1,1) (-2,3) (2,3) 3 := by
  apply move (-1,3) (2,3) [(-2,1),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node885
  · exact node886
  · exact node887
private theorem node889 : Local ⟨8,6,12,12⟩ (0,2) (-2,3) (2,-1) 2 := by
  apply move (-2,3) (2,3) [(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node884
  · exact node888
private theorem node890 : Local ⟨8,6,12,12⟩ (-3,0) (-2,2) (0,-1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1420 (by decide +kernel)
private theorem node891 : Local ⟨8,6,12,12⟩ (-2,0) (-2,2) (1,-1) 4 := by
  apply move (-2,2) (0,-1) [(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node890
private theorem node892 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (1,-1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 573 (by decide +kernel)
private theorem node893 : Local ⟨8,6,12,12⟩ (0,1) (-2,2) (1,-1) 4 := by
  apply move (-1,3) (1,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node892
private theorem node894 : Local ⟨8,6,12,12⟩ (-1,0) (-2,2) (2,-1) 3 := by
  apply move (-2,2) (1,-1) [(-2,0),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node891
  · exact node893
private theorem node895 : Local ⟨8,6,12,12⟩ (1,1) (-1,2) (2,4) 5 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1917 (by decide +kernel)
private theorem node896 : Local ⟨8,6,12,12⟩ (1,2) (-1,2) (2,-1) 4 := by
  apply move (-1,2) (2,4) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node895
private theorem node897 : Local ⟨8,6,12,12⟩ (-1,0) (0,2) (2,-1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 255 (by decide +kernel)
private theorem node898 : Local ⟨8,6,12,12⟩ (0,0) (-1,2) (2,-1) 4 := by
  apply move (0,2) (2,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node897
private theorem node899 : Local ⟨8,6,12,12⟩ (1,1) (-2,2) (2,-1) 3 := by
  apply move (-1,2) (2,-1) [(1,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node896
  · exact node898
private theorem node900 : Local ⟨8,6,12,12⟩ (0,0) (-2,3) (2,-1) 2 := by
  apply move (-2,2) (2,-1) [(-1,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node894
  · exact node899
private theorem node901 : Local ⟨8,6,12,12⟩ (-1,0) (-2,3) (-4,-1) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 2952 (by decide +kernel)
private theorem node902 : Local ⟨8,6,12,12⟩ (-2,0) (-2,3) (0,-1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1421 (by decide +kernel)
private theorem node903 : Local ⟨8,6,12,12⟩ (-1,1) (-2,3) (-4,-1) 3 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node902
private theorem node904 : Local ⟨8,6,12,12⟩ (-2,0) (-3,3) (-4,-1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1147 (by decide +kernel)
private theorem node905 : Local ⟨8,6,12,12⟩ (-3,1) (-2,3) (-4,-1) 3 := by
  apply move (-3,3) (-4,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node904
private theorem node906 : Local ⟨8,6,12,12⟩ (-2,0) (-2,3) (2,-1) 2 := by
  apply move (-2,3) (-4,-1) [(-1,0),(-1,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node901
  · exact node903
  · exact node905
private theorem node907 : Local ⟨8,6,12,12⟩ (-1,1) (-3,3) (2,-1) 1 := by
  apply move (-2,3) (2,-1) [(-2,1),(-1,0),(0,2),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node874
  · exact node881
  · exact node889
  · exact node900
  · exact node906
private theorem node908 : Local ⟨8,6,12,12⟩ (0,0) (-1,2) (-5,-1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 356 (by decide +kernel)
private theorem node909 : Local ⟨8,6,12,12⟩ (-2,0) (-1,2) (-5,-1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 29 (by decide +kernel)
private theorem node910 : Local ⟨8,6,12,12⟩ (-1,0) (-2,2) (-5,-1) 4 := by
  apply move (-1,2) (-5,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node908
  · exact node909
private theorem node911 : Local ⟨8,6,12,12⟩ (-3,0) (-2,2) (-5,-1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 18 (by decide +kernel)
private theorem node912 : Local ⟨8,6,12,12⟩ (-2,0) (-3,3) (-5,-1) 3 := by
  apply move (-2,2) (-5,-1) [(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node910
  · exact node911
private theorem node913 : Local ⟨8,6,12,12⟩ (-2,0) (-2,3) (0,-1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1421 (by decide +kernel)
private theorem node914 : Local ⟨8,6,12,12⟩ (-1,1) (-2,3) (-5,-1) 4 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node913
private theorem node915 : Local ⟨8,6,12,12⟩ (-1,0) (-2,3) (-4,-2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 766 (by decide +kernel)
private theorem node916 : Local ⟨8,6,12,12⟩ (-3,0) (-2,3) (-4,-2) 5 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 646 (by decide +kernel)
private theorem node917 : Local ⟨8,6,12,12⟩ (-2,1) (-2,3) (-4,-2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1148 (by decide +kernel)
private theorem node918 : Local ⟨8,6,12,12⟩ (-2,-1) (-2,3) (-4,-2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2412 (by decide +kernel)
private theorem node919 : Local ⟨8,6,12,12⟩ (-1,-1) (-2,3) (-4,-2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 765 (by decide +kernel)
private theorem node920 : Local ⟨8,6,12,12⟩ (-3,1) (-2,3) (-4,-2) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2404 (by decide +kernel)
private theorem node921 : Local ⟨8,6,12,12⟩ (-2,0) (-2,3) (-5,-1) 4 := by
  apply move (-2,3) (-4,-2) [(-1,0),(-3,0),(-2,1),(-2,-1),(-1,-1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node915
  · exact node916
  · exact node917
  · exact node918
  · exact node919
  · exact node920
private theorem node922 : Local ⟨8,6,12,12⟩ (-1,0) (-2,3) (-5,-1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 357 (by decide +kernel)
private theorem node923 : Local ⟨8,6,12,12⟩ (-3,0) (-2,3) (-5,-1) 4 := by
  apply move (-2,3) (-4,-2) [(-3,1),(-2,1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node920
  · exact node917
  · exact node918
private theorem node924 : Local ⟨8,6,12,12⟩ (-2,1) (-3,3) (-5,-1) 3 := by
  apply move (-2,3) (-5,-1) [(-1,1),(-2,0),(-1,0),(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node914
  · exact node921
  · exact node922
  · exact node923
private theorem node925 : Local ⟨8,6,12,12⟩ (-3,1) (-3,3) (-5,-2) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1148 (by decide +kernel)
private theorem node926 : Local ⟨8,6,12,12⟩ (-4,0) (-3,3) (-5,-2) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3469 (by decide +kernel)
private theorem node927 : Local ⟨8,6,12,12⟩ (-4,1) (-3,3) (-5,-1) 3 := by
  apply move (-3,3) (-5,-2) [(-3,1),(-4,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node925
  · exact node926
private theorem node928 : Local ⟨8,6,12,12⟩ (-3,0) (-3,3) (-1,-1) 2 := by
  apply move (-3,3) (-5,-1) [(-2,0),(-2,1),(-4,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node912
  · exact node924
  · exact node927
private theorem node929 : Local ⟨8,6,12,12⟩ (-2,1) (-3,3) (2,-1) 1 := by
  apply move (-3,3) (-1,-1) [(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node928
private theorem node930 : Local ⟨8,6,12,12⟩ (-1,0) (-4,4) (2,-1) 0 := by
  apply move (-3,3) (2,-1) [(0,0),(-2,0),(-1,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node871
  · exact node872
  · exact node907
  · exact node929
private theorem node931 : Local ⟨8,6,12,12⟩ (1,1) (-2,2) (2,3) 5 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node932 : Local ⟨8,6,12,12⟩ (0,2) (-2,2) (2,1) 4 := by
  apply move (-2,2) (2,3) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node931
private theorem node933 : Local ⟨8,6,12,12⟩ (1,-1) (-2,1) (2,1) 5 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node934 : Local ⟨8,6,12,12⟩ (-1,-1) (-2,1) (2,1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1539 (by decide +kernel)
private theorem node935 : Local ⟨8,6,12,12⟩ (0,0) (-2,2) (2,1) 4 := by
  apply move (-2,1) (2,1) [(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node933
  · exact node934
private theorem node936 : Local ⟨8,6,12,12⟩ (0,0) (-2,2) (-2,1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 604 (by decide +kernel)
private theorem node937 : Local ⟨8,6,12,12⟩ (-1,-1) (-2,2) (-2,1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 164 (by decide +kernel)
private theorem node938 : Local ⟨8,6,12,12⟩ (-1,0) (-2,2) (2,1) 4 := by
  apply move (-2,2) (-2,1) [(0,0),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node936
  · exact node937
private theorem node939 : Local ⟨8,6,12,12⟩ (0,1) (-2,2) (2,4) 3 := by
  apply move (-2,2) (2,1) [(0,2),(0,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node932
  · exact node935
  · exact node938
private theorem node940 : Local ⟨8,6,12,12⟩ (1,0) (-2,2) (2,4) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 490 (by decide +kernel)
private theorem node941 : Local ⟨8,6,12,12⟩ (1,-1) (-2,2) (2,1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 157 (by decide +kernel)
private theorem node942 : Local ⟨8,6,12,12⟩ (-1,-1) (-2,2) (2,1) 4 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 531 (by decide +kernel)
private theorem node943 : Local ⟨8,6,12,12⟩ (0,0) (-2,2) (2,4) 3 := by
  apply move (-2,2) (2,1) [(-1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node938
  · exact node941
  · exact node942
private theorem node944 : Local ⟨8,6,12,12⟩ (1,1) (-3,3) (2,4) 2 := by
  apply move (-2,2) (2,4) [(0,1),(1,2),(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node939
  · exact node702
  · exact node940
  · exact node943
private theorem node945 : Local ⟨8,6,12,12⟩ (0,3) (-3,3) (2,4) 2 := by
  apply move (-2,2) (2,4) [(1,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node702
private theorem node946 : Local ⟨8,6,12,12⟩ (1,1) (-2,2) (2,4) 3 := by
  apply move (-1,1) (2,4) [(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node704
  · exact node705
private theorem node947 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (2,-1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3325 (by decide +kernel)
private theorem node948 : Local ⟨8,6,12,12⟩ (1,1) (-1,3) (2,-1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2564 (by decide +kernel)
private theorem node949 : Local ⟨8,6,12,12⟩ (-1,1) (-1,3) (2,-1) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1290 (by decide +kernel)
private theorem node950 : Local ⟨8,6,12,12⟩ (0,0) (-2,2) (2,-1) 4 := by
  apply move (-1,3) (2,-1) [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node947
  · exact node948
  · exact node949
private theorem node951 : Local ⟨8,6,12,12⟩ (-2,0) (-2,2) (2,-1) 4 := by
  apply move (-2,2) (0,-1) [(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node890
private theorem node952 : Local ⟨8,6,12,12⟩ (-1,0) (-2,2) (2,4) 3 := by
  apply move (-2,2) (2,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node950
  · exact node951
private theorem node953 : Local ⟨8,6,12,12⟩ (0,1) (-3,3) (2,4) 2 := by
  apply move (-2,2) (2,4) [(1,1),(0,0),(1,2),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node946
  · exact node943
  · exact node702
  · exact node940
  · exact node952
private theorem node954 : Local ⟨8,6,12,12⟩ (1,2) (-3,3) (2,-1) 1 := by
  apply move (-3,3) (2,4) [(1,1),(0,3),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node944
  · exact node945
  · exact node953
private theorem node955 : Local ⟨8,6,12,12⟩ (2,2) (-1,3) (0,3) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2216 (by decide +kernel)
private theorem node956 : Local ⟨8,6,12,12⟩ (1,1) (-1,3) (0,3) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1750 (by decide +kernel)
private theorem node957 : Local ⟨8,6,12,12⟩ (1,2) (-1,3) (2,5) 4 := by
  apply move (-1,3) (0,3) [(2,2),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node955
  · exact node956
private theorem node958 : Local ⟨8,6,12,12⟩ (1,3) (-1,3) (2,-1) 3 := by
  apply move (-1,3) (2,5) [(1,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node957
private theorem node959 : Local ⟨8,6,12,12⟩ (1,1) (-1,3) (2,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2564 (by decide +kernel)
private theorem node960 : Local ⟨8,6,12,12⟩ (1,2) (-2,3) (2,-1) 2 := by
  apply move (-1,3) (2,-1) [(1,3),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node958
  · exact node959
private theorem node961 : Local ⟨8,6,12,12⟩ (1,2) (-2,3) (2,4) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1918 (by decide +kernel)
private theorem node962 : Local ⟨8,6,12,12⟩ (0,3) (-2,3) (2,-1) 2 := by
  apply move (-2,3) (2,4) [(1,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node961
private theorem node963 : Local ⟨8,6,12,12⟩ (1,3) (-1,2) (2,5) 4 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1916 (by decide +kernel)
private theorem node964 : Local ⟨8,6,12,12⟩ (1,0) (-1,2) (2,3) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1376 (by decide +kernel)
private theorem node965 : Local ⟨8,6,12,12⟩ (0,0) (-1,2) (2,3) 5 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 250 (by decide +kernel)
private theorem node966 : Local ⟨8,6,12,12⟩ (1,1) (-1,2) (2,5) 4 := by
  apply move (-1,2) (2,3) [(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node964
  · exact node965
private theorem node967 : Local ⟨8,6,12,12⟩ (1,2) (-2,3) (2,5) 3 := by
  apply move (-1,2) (2,5) [(1,3),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node963
  · exact node966
private theorem node968 : Local ⟨8,6,12,12⟩ (2,3) (-1,3) (3,5) 5 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 530 (by decide +kernel)
private theorem node969 : Local ⟨8,6,12,12⟩ (1,4) (-2,3) (3,5) 4 := by
  apply move (-1,3) (3,5) [(2,3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node968
private theorem node970 : Local ⟨8,6,12,12⟩ (1,2) (-2,3) (2,4) 5 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1918 (by decide +kernel)
private theorem node971 : Local ⟨8,6,12,12⟩ (0,3) (-2,3) (3,5) 4 := by
  apply move (-2,3) (2,4) [(1,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node970
private theorem node972 : Local ⟨8,6,12,12⟩ (0,4) (-2,3) (2,5) 3 := by
  apply move (-2,3) (3,5) [(1,4),(0,3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node969
  · exact node971
private theorem node973 : Local ⟨8,6,12,12⟩ (1,1) (-2,3) (2,3) 4 := by
  apply move (-1,2) (2,3) [(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node964
  · exact node965
private theorem node974 : Local ⟨8,6,12,12⟩ (-2,1) (-1,3) (2,3) 5 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1650 (by decide +kernel)
private theorem node975 : Local ⟨8,6,12,12⟩ (0,0) (-1,3) (2,3) 5 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1012 (by decide +kernel)
private theorem node976 : Local ⟨8,6,12,12⟩ (-2,0) (-1,3) (2,3) 5 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1649 (by decide +kernel)
private theorem node977 : Local ⟨8,6,12,12⟩ (-1,1) (-2,3) (2,3) 4 := by
  apply move (-1,3) (2,3) [(-2,1),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node974
  · exact node975
  · exact node976
private theorem node978 : Local ⟨8,6,12,12⟩ (0,2) (-2,3) (2,5) 3 := by
  apply move (-2,3) (2,3) [(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node973
  · exact node977
private theorem node979 : Local ⟨8,6,12,12⟩ (1,3) (-2,3) (2,-1) 2 := by
  apply move (-2,3) (2,5) [(1,2),(0,4),(0,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node967
  · exact node972
  · exact node978
private theorem node980 : Local ⟨8,6,12,12⟩ (1,1) (-2,3) (2,-1) 2 := by
  apply move (-1,2) (2,-1) [(1,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node726
  · exact node728
private theorem node981 : Local ⟨8,6,12,12⟩ (-1,1) (-2,3) (2,-1) 2 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node750
private theorem node982 : Local ⟨8,6,12,12⟩ (0,2) (-3,3) (2,-1) 1 := by
  apply move (-2,3) (2,-1) [(1,2),(0,3),(1,3),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node960
  · exact node962
  · exact node979
  · exact node980
  · exact node981
private theorem node983 : Local ⟨8,6,12,12⟩ (1,1) (-4,4) (2,-1) 0 := by
  apply move (-3,3) (2,-1) [(1,2),(0,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node954
  · exact node982
  · exact node871
private theorem node984 : Local ⟨8,6,12,12⟩ (-1,0) (-3,3) (2,-1) 1 := by
  apply move (-2,2) (2,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node786
  · exact node788
private theorem node985 : Local ⟨8,6,12,12⟩ (-1,1) (-4,4) (2,-1) 0 := by
  apply move (-3,3) (2,-1) [(-2,1),(-1,0),(0,2),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node929
  · exact node984
  · exact node982
  · exact node871
  · exact node872
private theorem post9 : Post ⟨8,6,12,12⟩ (-4,4) (2,-1) := by
  apply post [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node930
  · exact node983
  · exact node985
private theorem node986 : Local ⟨8,6,12,12⟩ (0,0) (-2,0) (3,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node987 : Local ⟨8,6,12,12⟩ (2,-1) (-2,0) (3,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node988 : Local ⟨8,6,12,12⟩ (0,-1) (-2,0) (3,1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node989 : Local ⟨8,6,12,12⟩ (1,0) (-2,0) (3,-1) 0 := by
  apply move (-2,0) (3,1) [(0,0),(2,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node986
  · exact node987
  · exact node988
private theorem node990 : Local ⟨8,6,12,12⟩ (2,0) (-1,0) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node991 : Local ⟨8,6,12,12⟩ (1,1) (-2,0) (3,2) 1 := by
  apply move (-1,0) (3,2) [(2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node990
private theorem node992 : Local ⟨8,6,12,12⟩ (1,-1) (-2,0) (2,1) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node993 : Local ⟨8,6,12,12⟩ (0,0) (-2,0) (3,2) 1 := by
  apply move (-2,0) (2,1) [(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node992
private theorem node994 : Local ⟨8,6,12,12⟩ (0,1) (-2,0) (3,-1) 0 := by
  apply move (-2,0) (3,2) [(1,1),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node991
  · exact node993
private theorem post10 : Post ⟨8,6,12,12⟩ (-2,0) (3,-1) := by
  apply post [(1,0),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node989
  · exact node994
private theorem node995 : Local ⟨8,6,12,12⟩ (-1,0) (-1,2) (1,-3) 2 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 598 (by decide +kernel)
private theorem node996 : Local ⟨8,6,12,12⟩ (0,-1) (-1,2) (1,-3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 662 (by decide +kernel)
private theorem node997 : Local ⟨8,6,12,12⟩ (0,0) (-1,2) (3,-1) 1 := by
  apply move (-1,2) (1,-3) [(-1,0),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node995
  · exact node996
private theorem node998 : Local ⟨8,6,12,12⟩ (2,0) (-1,2) (3,3) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 494 (by decide +kernel)
private theorem node999 : Local ⟨8,6,12,12⟩ (1,2) (-1,2) (3,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2208 (by decide +kernel)
private theorem node1000 : Local ⟨8,6,12,12⟩ (1,0) (-1,2) (3,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2606 (by decide +kernel)
private theorem node1001 : Local ⟨8,6,12,12⟩ (2,1) (-1,2) (3,-1) 1 := by
  apply move (-1,2) (3,3) [(2,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node998
  · exact node999
  · exact node1000
private theorem node1002 : Local ⟨8,6,12,12⟩ (1,0) (-2,1) (3,-1) 0 := by
  apply move (-1,2) (3,-1) [(0,0),(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node997
  · exact node1001
private theorem node1003 : Local ⟨8,6,12,12⟩ (1,1) (-2,1) (3,2) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node1004 : Local ⟨8,6,12,12⟩ (1,-1) (-2,1) (2,1) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node1005 : Local ⟨8,6,12,12⟩ (-1,-1) (-2,1) (2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1539 (by decide +kernel)
private theorem node1006 : Local ⟨8,6,12,12⟩ (0,0) (-2,1) (3,2) 1 := by
  apply move (-2,1) (2,1) [(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1004
  · exact node1005
private theorem node1007 : Local ⟨8,6,12,12⟩ (0,1) (-2,1) (3,-1) 0 := by
  apply move (-2,1) (3,2) [(1,1),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1003
  · exact node1006
private theorem post11 : Post ⟨8,6,12,12⟩ (-2,1) (3,-1) := by
  apply post [(1,0),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1002
  · exact node1007
private theorem node1008 : Local ⟨8,6,12,12⟩ (1,0) (-2,2) (3,-1) 0 := by
  apply move (-1,2) (3,-1) [(0,0),(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node997
  · exact node1001
private theorem node1009 : Local ⟨8,6,12,12⟩ (-1,0) (-2,2) (3,-1) 0 := by
  apply move (-2,2) (2,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node730
  · exact node732
private theorem node1010 : Local ⟨8,6,12,12⟩ (0,0) (-1,3) (-2,-1) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1670 (by decide +kernel)
private theorem node1011 : Local ⟨8,6,12,12⟩ (-1,1) (-1,3) (3,-1) 1 := by
  apply move (-1,3) (-2,-1) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1010
private theorem node1012 : Local ⟨8,6,12,12⟩ (1,0) (-1,2) (3,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 355 (by decide +kernel)
private theorem node1013 : Local ⟨8,6,12,12⟩ (-1,0) (-1,2) (3,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 352 (by decide +kernel)
private theorem node1014 : Local ⟨8,6,12,12⟩ (0,0) (-1,3) (3,-1) 1 := by
  apply move (-1,2) (3,-1) [(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1012
  · exact node1013
private theorem node1015 : Local ⟨8,6,12,12⟩ (2,1) (-1,3) (3,3) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node1016 : Local ⟨8,6,12,12⟩ (0,1) (-1,3) (3,3) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1987 (by decide +kernel)
private theorem node1017 : Local ⟨8,6,12,12⟩ (1,2) (-1,3) (3,-1) 1 := by
  apply move (-1,3) (3,3) [(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1015
  · exact node1016
private theorem node1018 : Local ⟨8,6,12,12⟩ (0,0) (0,2) (3,-1) 2 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 60 (by decide +kernel)
private theorem node1019 : Local ⟨8,6,12,12⟩ (2,1) (0,2) (3,-1) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1944 (by decide +kernel)
private theorem node1020 : Local ⟨8,6,12,12⟩ (1,0) (-1,3) (3,-1) 1 := by
  apply move (0,2) (3,-1) [(0,0),(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1018
  · exact node1019
private theorem node1021 : Local ⟨8,6,12,12⟩ (0,0) (-1,3) (-4,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 611 (by decide +kernel)
private theorem node1022 : Local ⟨8,6,12,12⟩ (-2,0) (-1,3) (-4,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 813 (by decide +kernel)
private theorem node1023 : Local ⟨8,6,12,12⟩ (-1,1) (-1,3) (-4,-1) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1671 (by decide +kernel)
private theorem node1024 : Local ⟨8,6,12,12⟩ (0,1) (-1,3) (-4,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 612 (by decide +kernel)
private theorem node1025 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (3,-1) 1 := by
  apply move (-1,3) (-4,-1) [(0,0),(-2,0),(-1,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1021
  · exact node1022
  · exact node1023
  · exact node1024
private theorem node1026 : Local ⟨8,6,12,12⟩ (0,1) (-2,2) (3,-1) 0 := by
  apply move (-1,3) (3,-1) [(-1,1),(0,0),(1,2),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1011
  · exact node1014
  · exact node1017
  · exact node1020
  · exact node1025
private theorem post12 : Post ⟨8,6,12,12⟩ (-2,2) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1008
  · exact node1009
  · exact node1026
private theorem node1027 : Local ⟨8,6,12,12⟩ (1,0) (-2,3) (3,-1) 0 := by
  apply move (-1,2) (3,-1) [(0,0),(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node997
  · exact node1001
private theorem node1028 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (-4,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 616 (by decide +kernel)
private theorem node1029 : Local ⟨8,6,12,12⟩ (-3,1) (-1,3) (-4,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1042 (by decide +kernel)
private theorem node1030 : Local ⟨8,6,12,12⟩ (-2,0) (-1,3) (3,-1) 1 := by
  apply move (-1,3) (-4,-1) [(-1,0),(-1,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1028
  · exact node1023
  · exact node1029
private theorem node1031 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (1,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 573 (by decide +kernel)
private theorem node1032 : Local ⟨8,6,12,12⟩ (0,1) (-1,3) (3,-1) 1 := by
  apply move (-1,3) (1,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1031
private theorem node1033 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (-3,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3437 (by decide +kernel)
private theorem node1034 : Local ⟨8,6,12,12⟩ (-2,1) (-1,3) (3,-1) 1 := by
  apply move (-1,3) (-3,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1033
private theorem node1035 : Local ⟨8,6,12,12⟩ (-1,0) (-2,3) (3,-1) 0 := by
  apply move (-1,3) (3,-1) [(0,0),(-2,0),(-1,1),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1014
  · exact node1030
  · exact node1011
  · exact node1032
  · exact node1034
private theorem node1036 : Local ⟨8,6,12,12⟩ (0,1) (-2,3) (3,-1) 0 := by
  apply move (-1,3) (3,-1) [(-1,1),(0,0),(1,2),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1011
  · exact node1014
  · exact node1017
  · exact node1020
  · exact node1025
private theorem node1037 : Local ⟨8,6,12,12⟩ (-2,0) (-2,3) (0,-1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1421 (by decide +kernel)
private theorem node1038 : Local ⟨8,6,12,12⟩ (-1,1) (-2,3) (3,-1) 0 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1037
private theorem post13 : Post ⟨8,6,12,12⟩ (-2,3) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1027
  · exact node1035
  · exact node1036
  · exact node1038
private theorem node1039 : Local ⟨8,6,12,12⟩ (0,0) (-2,3) (3,-1) 1 := by
  apply move (-1,2) (3,-1) [(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1012
  · exact node1013
private theorem node1040 : Local ⟨8,6,12,12⟩ (2,1) (-1,3) (3,4) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 494 (by decide +kernel)
private theorem node1041 : Local ⟨8,6,12,12⟩ (1,3) (-1,3) (3,4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2795 (by decide +kernel)
private theorem node1042 : Local ⟨8,6,12,12⟩ (1,1) (-1,3) (3,4) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2794 (by decide +kernel)
private theorem node1043 : Local ⟨8,6,12,12⟩ (2,2) (-1,3) (3,-1) 2 := by
  apply move (-1,3) (3,4) [(2,1),(1,3),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1040
  · exact node1041
  · exact node1042
private theorem node1044 : Local ⟨8,6,12,12⟩ (2,1) (-1,3) (3,3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node1045 : Local ⟨8,6,12,12⟩ (0,1) (-1,3) (3,3) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1987 (by decide +kernel)
private theorem node1046 : Local ⟨8,6,12,12⟩ (1,2) (-1,3) (3,-1) 2 := by
  apply move (-1,3) (3,3) [(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1044
  · exact node1045
private theorem node1047 : Local ⟨8,6,12,12⟩ (0,0) (0,2) (3,-1) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 60 (by decide +kernel)
private theorem node1048 : Local ⟨8,6,12,12⟩ (2,1) (0,2) (3,-1) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1944 (by decide +kernel)
private theorem node1049 : Local ⟨8,6,12,12⟩ (1,0) (-1,3) (3,-1) 2 := by
  apply move (0,2) (3,-1) [(0,0),(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1047
  · exact node1048
private theorem node1050 : Local ⟨8,6,12,12⟩ (2,1) (-2,3) (3,-1) 1 := by
  apply move (-1,3) (3,-1) [(2,2),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1043
  · exact node1046
  · exact node1049
private theorem node1051 : Local ⟨8,6,12,12⟩ (0,0) (-1,3) (-2,-1) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1670 (by decide +kernel)
private theorem node1052 : Local ⟨8,6,12,12⟩ (-1,1) (-1,3) (3,-1) 2 := by
  apply move (-1,3) (-2,-1) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1051
private theorem node1053 : Local ⟨8,6,12,12⟩ (1,0) (-1,2) (3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 355 (by decide +kernel)
private theorem node1054 : Local ⟨8,6,12,12⟩ (-1,0) (-1,2) (3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 352 (by decide +kernel)
private theorem node1055 : Local ⟨8,6,12,12⟩ (0,0) (-1,3) (3,-1) 2 := by
  apply move (-1,2) (3,-1) [(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1053
  · exact node1054
private theorem node1056 : Local ⟨8,6,12,12⟩ (0,0) (-1,3) (-4,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 611 (by decide +kernel)
private theorem node1057 : Local ⟨8,6,12,12⟩ (-2,0) (-1,3) (-4,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 813 (by decide +kernel)
private theorem node1058 : Local ⟨8,6,12,12⟩ (-1,1) (-1,3) (-4,-1) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1671 (by decide +kernel)
private theorem node1059 : Local ⟨8,6,12,12⟩ (0,1) (-1,3) (-4,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 612 (by decide +kernel)
private theorem node1060 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (3,-1) 2 := by
  apply move (-1,3) (-4,-1) [(0,0),(-2,0),(-1,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1056
  · exact node1057
  · exact node1058
  · exact node1059
private theorem node1061 : Local ⟨8,6,12,12⟩ (0,1) (-2,3) (3,-1) 1 := by
  apply move (-1,3) (3,-1) [(-1,1),(0,0),(1,2),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1052
  · exact node1055
  · exact node1046
  · exact node1049
  · exact node1060
private theorem node1062 : Local ⟨8,6,12,12⟩ (1,0) (-2,4) (3,-1) 0 := by
  apply move (-2,3) (3,-1) [(0,0),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1039
  · exact node1050
  · exact node1061
private theorem node1063 : Local ⟨8,6,12,12⟩ (-2,0) (-2,4) (1,-1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3306 (by decide +kernel)
private theorem node1064 : Local ⟨8,6,12,12⟩ (0,1) (-2,4) (1,-1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2952 (by decide +kernel)
private theorem node1065 : Local ⟨8,6,12,12⟩ (-1,1) (-2,4) (-3,0) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1147 (by decide +kernel)
private theorem node1066 : Local ⟨8,6,12,12⟩ (-2,2) (-2,4) (-3,-1) 2 := by
  apply move (-2,4) (-3,0) [(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1065
private theorem node1067 : Local ⟨8,6,12,12⟩ (-2,2) (-1,4) (-3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2404 (by decide +kernel)
private theorem node1068 : Local ⟨8,6,12,12⟩ (0,1) (-1,4) (-3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3305 (by decide +kernel)
private theorem node1069 : Local ⟨8,6,12,12⟩ (-2,1) (-1,4) (-3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2937 (by decide +kernel)
private theorem node1070 : Local ⟨8,6,12,12⟩ (-1,2) (-2,4) (-3,-1) 2 := by
  apply move (-1,4) (-3,-1) [(-2,2),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1067
  · exact node1068
  · exact node1069
private theorem node1071 : Local ⟨8,6,12,12⟩ (0,0) (-1,4) (-3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3304 (by decide +kernel)
private theorem node1072 : Local ⟨8,6,12,12⟩ (-1,0) (-2,4) (-3,-1) 2 := by
  apply move (-1,4) (-3,-1) [(0,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1071
  · exact node1068
  · exact node1069
private theorem node1073 : Local ⟨8,6,12,12⟩ (-2,1) (-2,4) (1,-1) 1 := by
  apply move (-2,4) (-3,-1) [(-2,2),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1066
  · exact node1070
  · exact node1072
private theorem node1074 : Local ⟨8,6,12,12⟩ (-1,0) (-2,4) (3,-1) 0 := by
  apply move (-2,4) (1,-1) [(-2,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1063
  · exact node1064
  · exact node1073
private theorem node1075 : Local ⟨8,6,12,12⟩ (-1,2) (-1,4) (1,-1) 2 := by
  apply move (-1,4) (-3,-1) [(-2,2),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1067
  · exact node1068
  · exact node1069
private theorem node1076 : Local ⟨8,6,12,12⟩ (0,1) (-1,4) (1,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1631 (by decide +kernel)
private theorem node1077 : Local ⟨8,6,12,12⟩ (0,2) (-2,4) (1,-1) 1 := by
  apply move (-1,4) (1,-1) [(-1,2),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1075
  · exact node1076
private theorem node1078 : Local ⟨8,6,12,12⟩ (0,2) (-1,4) (1,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1634 (by decide +kernel)
private theorem node1079 : Local ⟨8,6,12,12⟩ (-1,2) (-1,4) (-3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2401 (by decide +kernel)
private theorem node1080 : Local ⟨8,6,12,12⟩ (-1,0) (-1,4) (-3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2412 (by decide +kernel)
private theorem node1081 : Local ⟨8,6,12,12⟩ (-2,1) (-1,4) (1,-1) 2 := by
  apply move (-1,4) (-3,-1) [(-2,2),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1067
  · exact node1079
  · exact node1080
private theorem node1082 : Local ⟨8,6,12,12⟩ (-1,2) (-2,4) (1,-1) 1 := by
  apply move (-1,4) (1,-1) [(0,2),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1078
  · exact node1076
  · exact node1081
private theorem node1083 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (-4,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 616 (by decide +kernel)
private theorem node1084 : Local ⟨8,6,12,12⟩ (-3,1) (-1,3) (-4,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1042 (by decide +kernel)
private theorem node1085 : Local ⟨8,6,12,12⟩ (-2,0) (-1,3) (1,-1) 2 := by
  apply move (-1,3) (-4,-1) [(-1,0),(-1,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1083
  · exact node1058
  · exact node1084
private theorem node1086 : Local ⟨8,6,12,12⟩ (-1,0) (0,3) (1,-1) 3 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 358 (by decide +kernel)
private theorem node1087 : Local ⟨8,6,12,12⟩ (0,1) (-1,3) (1,-1) 2 := by
  apply move (0,3) (1,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1086
private theorem node1088 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (-3,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3437 (by decide +kernel)
private theorem node1089 : Local ⟨8,6,12,12⟩ (-2,1) (-1,3) (1,-1) 2 := by
  apply move (-1,3) (-3,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1088
private theorem node1090 : Local ⟨8,6,12,12⟩ (-1,0) (-2,4) (1,-1) 1 := by
  apply move (-1,3) (1,-1) [(-2,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1085
  · exact node1087
  · exact node1089
private theorem node1091 : Local ⟨8,6,12,12⟩ (0,1) (-2,4) (3,-1) 0 := by
  apply move (-2,4) (1,-1) [(0,2),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1077
  · exact node1082
  · exact node1090
private theorem node1092 : Local ⟨8,6,12,12⟩ (-2,2) (-1,4) (0,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3246 (by decide +kernel)
private theorem node1093 : Local ⟨8,6,12,12⟩ (-1,1) (-1,4) (0,-1) 2 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node750
private theorem node1094 : Local ⟨8,6,12,12⟩ (-1,2) (-2,4) (0,-1) 1 := by
  apply move (-1,4) (0,-1) [(-2,2),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1092
  · exact node1093
private theorem node1095 : Local ⟨8,6,12,12⟩ (-2,1) (-2,4) (-3,-1) 2 := by
  apply move (-2,3) (-3,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node873
private theorem node1096 : Local ⟨8,6,12,12⟩ (-2,2) (-2,4) (0,-1) 1 := by
  apply move (-2,4) (-3,-1) [(-1,2),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1070
  · exact node1095
private theorem node1097 : Local ⟨8,6,12,12⟩ (-1,0) (-2,4) (-4,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3304 (by decide +kernel)
private theorem node1098 : Local ⟨8,6,12,12⟩ (-1,1) (-2,4) (-4,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3305 (by decide +kernel)
private theorem node1099 : Local ⟨8,6,12,12⟩ (-3,1) (-2,4) (-4,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2937 (by decide +kernel)
private theorem node1100 : Local ⟨8,6,12,12⟩ (-2,0) (-2,4) (0,-1) 1 := by
  apply move (-2,4) (-4,-1) [(-1,0),(-1,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1097
  · exact node1098
  · exact node1099
private theorem node1101 : Local ⟨8,6,12,12⟩ (-1,1) (-2,4) (3,-1) 0 := by
  apply move (-2,4) (0,-1) [(-1,2),(-2,2),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1094
  · exact node1096
  · exact node1100
private theorem post14 : Post ⟨8,6,12,12⟩ (-2,4) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1062
  · exact node1074
  · exact node1091
  · exact node1101
private theorem node1102 : Local ⟨8,6,12,12⟩ (0,1) (-2,0) (2,0) 2 := by
  apply move (-2,0) (2,2) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node617
private theorem node1103 : Local ⟨8,6,12,12⟩ (0,-1) (-2,0) (2,0) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1877 (by decide +kernel)
private theorem node1104 : Local ⟨8,6,12,12⟩ (0,0) (-2,0) (3,-1) 1 := by
  apply move (-2,0) (2,0) [(0,1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1102
  · exact node1103
private theorem node1105 : Local ⟨8,6,12,12⟩ (1,0) (-1,1) (3,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2335 (by decide +kernel)
private theorem node1106 : Local ⟨8,6,12,12⟩ (2,1) (-1,1) (3,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node1107 : Local ⟨8,6,12,12⟩ (2,-1) (-1,1) (3,3) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 490 (by decide +kernel)
private theorem node1108 : Local ⟨8,6,12,12⟩ (1,-1) (-1,1) (3,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1881 (by decide +kernel)
private theorem node1109 : Local ⟨8,6,12,12⟩ (2,0) (-2,0) (3,3) 2 := by
  apply move (-1,1) (3,3) [(1,0),(2,1),(2,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1105
  · exact node1106
  · exact node1107
  · exact node1108
private theorem node1110 : Local ⟨8,6,12,12⟩ (1,2) (-2,0) (3,3) 2 := by
  apply move (-1,1) (3,3) [(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1106
private theorem node1111 : Local ⟨8,6,12,12⟩ (0,0) (-2,0) (3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node1112 : Local ⟨8,6,12,12⟩ (2,-1) (-2,0) (3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node1113 : Local ⟨8,6,12,12⟩ (0,-1) (-2,0) (3,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node1114 : Local ⟨8,6,12,12⟩ (1,0) (-2,0) (3,3) 2 := by
  apply move (-2,0) (3,1) [(0,0),(2,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1111
  · exact node1112
  · exact node1113
private theorem node1115 : Local ⟨8,6,12,12⟩ (2,1) (-2,0) (3,-1) 1 := by
  apply move (-2,0) (3,3) [(2,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1109
  · exact node1110
  · exact node1114
private theorem node1116 : Local ⟨8,6,12,12⟩ (2,0) (-1,0) (3,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node1117 : Local ⟨8,6,12,12⟩ (1,1) (-2,0) (3,2) 2 := by
  apply move (-1,0) (3,2) [(2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1116
private theorem node1118 : Local ⟨8,6,12,12⟩ (1,-1) (-2,0) (2,1) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node1119 : Local ⟨8,6,12,12⟩ (0,0) (-2,0) (3,2) 2 := by
  apply move (-2,0) (2,1) [(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1118
private theorem node1120 : Local ⟨8,6,12,12⟩ (0,1) (-2,0) (3,-1) 1 := by
  apply move (-2,0) (3,2) [(1,1),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1117
  · exact node1119
private theorem node1121 : Local ⟨8,6,12,12⟩ (1,0) (-3,0) (3,-1) 0 := by
  apply move (-2,0) (3,-1) [(0,0),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1104
  · exact node1115
  · exact node1120
private theorem node1122 : Local ⟨8,6,12,12⟩ (0,-1) (-3,0) (1,1) 1 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node1123 : Local ⟨8,6,12,12⟩ (-1,0) (-3,0) (3,-1) 0 := by
  apply move (-3,0) (1,1) [(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1122
private theorem node1124 : Local ⟨8,6,12,12⟩ (0,0) (-2,1) (3,-1) 1 := by
  apply move (-1,2) (3,-1) [(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1012
  · exact node1013
private theorem node1125 : Local ⟨8,6,12,12⟩ (1,1) (-2,1) (2,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2318 (by decide +kernel)
private theorem node1126 : Local ⟨8,6,12,12⟩ (0,2) (-2,1) (3,3) 2 := by
  apply move (-2,1) (2,3) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1125
private theorem node1127 : Local ⟨8,6,12,12⟩ (2,0) (-1,2) (3,3) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 494 (by decide +kernel)
private theorem node1128 : Local ⟨8,6,12,12⟩ (1,2) (-1,2) (3,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2208 (by decide +kernel)
private theorem node1129 : Local ⟨8,6,12,12⟩ (1,0) (-1,2) (3,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2606 (by decide +kernel)
private theorem node1130 : Local ⟨8,6,12,12⟩ (2,1) (-2,1) (3,3) 2 := by
  apply move (-1,2) (3,3) [(2,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1127
  · exact node1128
  · exact node1129
private theorem node1131 : Local ⟨8,6,12,12⟩ (1,0) (-2,1) (2,2) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node1132 : Local ⟨8,6,12,12⟩ (0,1) (-2,1) (3,3) 2 := by
  apply move (-2,1) (2,2) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1131
private theorem node1133 : Local ⟨8,6,12,12⟩ (1,2) (-2,1) (3,-1) 1 := by
  apply move (-2,1) (3,3) [(0,2),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1126
  · exact node1130
  · exact node1132
private theorem node1134 : Local ⟨8,6,12,12⟩ (-1,0) (-1,2) (1,-3) 3 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 598 (by decide +kernel)
private theorem node1135 : Local ⟨8,6,12,12⟩ (0,-1) (-1,2) (1,-3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 662 (by decide +kernel)
private theorem node1136 : Local ⟨8,6,12,12⟩ (0,0) (-1,2) (3,-1) 2 := by
  apply move (-1,2) (1,-3) [(-1,0),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1134
  · exact node1135
private theorem node1137 : Local ⟨8,6,12,12⟩ (2,1) (-1,2) (3,-1) 2 := by
  apply move (-1,2) (3,3) [(2,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1127
  · exact node1128
  · exact node1129
private theorem node1138 : Local ⟨8,6,12,12⟩ (1,0) (-2,1) (3,-1) 1 := by
  apply move (-1,2) (3,-1) [(0,0),(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1136
  · exact node1137
private theorem node1139 : Local ⟨8,6,12,12⟩ (0,1) (-3,0) (3,-1) 0 := by
  apply move (-2,1) (3,-1) [(0,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1124
  · exact node1133
  · exact node1138
private theorem node1140 : Local ⟨8,6,12,12⟩ (0,1) (-3,0) (3,2) 1 := by
  apply move (-2,0) (3,2) [(1,1),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1117
  · exact node1119
private theorem node1141 : Local ⟨8,6,12,12⟩ (-1,-1) (-3,0) (0,2) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1917 (by decide +kernel)
private theorem node1142 : Local ⟨8,6,12,12⟩ (-1,0) (-3,0) (3,2) 1 := by
  apply move (-3,0) (0,2) [(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1141
private theorem node1143 : Local ⟨8,6,12,12⟩ (0,1) (-2,0) (3,2) 2 := by
  apply move (-2,0) (2,2) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node617
private theorem node1144 : Local ⟨8,6,12,12⟩ (1,-2) (-2,0) (2,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2210 (by decide +kernel)
private theorem node1145 : Local ⟨8,6,12,12⟩ (0,0) (-2,0) (2,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2208 (by decide +kernel)
private theorem node1146 : Local ⟨8,6,12,12⟩ (0,-2) (-2,0) (2,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1366 (by decide +kernel)
private theorem node1147 : Local ⟨8,6,12,12⟩ (1,-1) (-2,0) (3,2) 2 := by
  apply move (-2,0) (2,1) [(1,-2),(0,0),(0,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1144
  · exact node1145
  · exact node1146
private theorem node1148 : Local ⟨8,6,12,12⟩ (0,0) (-3,0) (3,2) 1 := by
  apply move (-2,0) (3,2) [(0,1),(1,1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1143
  · exact node1117
  · exact node1147
private theorem node1149 : Local ⟨8,6,12,12⟩ (-1,1) (-3,0) (3,-1) 0 := by
  apply move (-3,0) (3,2) [(0,1),(-1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1140
  · exact node1142
  · exact node1148
private theorem post15 : Post ⟨8,6,12,12⟩ (-3,0) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1121
  · exact node1123
  · exact node1139
  · exact node1149
private theorem node1150 : Local ⟨8,6,12,12⟩ (1,0) (-3,1) (3,-1) 0 := by
  apply move (-2,0) (3,-1) [(0,0),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1104
  · exact node1115
  · exact node1120
private theorem node1151 : Local ⟨8,6,12,12⟩ (-1,-1) (-2,1) (0,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 722 (by decide +kernel)
private theorem node1152 : Local ⟨8,6,12,12⟩ (-3,-1) (-2,1) (0,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 718 (by decide +kernel)
private theorem node1153 : Local ⟨8,6,12,12⟩ (-2,-2) (-2,1) (0,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 536 (by decide +kernel)
private theorem node1154 : Local ⟨8,6,12,12⟩ (-1,-2) (-2,1) (0,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 538 (by decide +kernel)
private theorem node1155 : Local ⟨8,6,12,12⟩ (-2,-1) (-3,1) (0,-5) 2 := by
  apply move (-2,1) (0,-5) [(-1,-1),(-3,-1),(-2,-2),(-1,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1151
  · exact node1152
  · exact node1153
  · exact node1154
private theorem node1156 : Local ⟨8,6,12,12⟩ (-2,0) (-2,2) (0,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 724 (by decide +kernel)
private theorem node1157 : Local ⟨8,6,12,12⟩ (-1,-1) (-2,2) (0,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 725 (by decide +kernel)
private theorem node1158 : Local ⟨8,6,12,12⟩ (-2,-1) (-2,2) (0,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 723 (by decide +kernel)
private theorem node1159 : Local ⟨8,6,12,12⟩ (-1,0) (-3,1) (0,-5) 2 := by
  apply move (-2,2) (0,-5) [(-2,0),(-1,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1156
  · exact node1157
  · exact node1158
private theorem node1160 : Local ⟨8,6,12,12⟩ (-2,-2) (-2,0) (0,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 681 (by decide +kernel)
private theorem node1161 : Local ⟨8,6,12,12⟩ (-1,-3) (-2,0) (0,-5) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3 (by decide +kernel)
private theorem node1162 : Local ⟨8,6,12,12⟩ (-1,-2) (-3,1) (0,-5) 2 := by
  apply move (-2,0) (0,-5) [(-2,-2),(-1,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1160
  · exact node1161
private theorem node1163 : Local ⟨8,6,12,12⟩ (-1,-2) (-2,0) (0,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2010 (by decide +kernel)
private theorem node1164 : Local ⟨8,6,12,12⟩ (-3,-3) (-2,0) (0,-5) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 533 (by decide +kernel)
private theorem node1165 : Local ⟨8,6,12,12⟩ (-2,-2) (-3,1) (0,-5) 2 := by
  apply move (-2,0) (0,-5) [(-1,-2),(-1,-3),(-3,-3)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1163
  · exact node1161
  · exact node1164
private theorem node1166 : Local ⟨8,6,12,12⟩ (-1,-1) (-3,1) (0,2) 1 := by
  apply move (-3,1) (0,-5) [(-2,-1),(-1,0),(-1,-2),(-2,-2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1155
  · exact node1159
  · exact node1162
  · exact node1165
private theorem node1167 : Local ⟨8,6,12,12⟩ (-2,-1) (-3,1) (-5,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2466 (by decide +kernel)
private theorem node1168 : Local ⟨8,6,12,12⟩ (-3,-1) (-3,1) (0,-2) 2 := by
  apply move (-3,1) (-5,-2) [(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1167
private theorem node1169 : Local ⟨8,6,12,12⟩ (-2,-1) (-2,2) (0,-2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 573 (by decide +kernel)
private theorem node1170 : Local ⟨8,6,12,12⟩ (-1,0) (-3,1) (0,-2) 2 := by
  apply move (-2,2) (0,-2) [(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1169
private theorem node1171 : Local ⟨8,6,12,12⟩ (-2,-1) (-3,1) (0,2) 1 := by
  apply move (-3,1) (0,-2) [(-3,-1),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1168
  · exact node1170
private theorem node1172 : Local ⟨8,6,12,12⟩ (-1,0) (-3,1) (3,-1) 0 := by
  apply move (-3,1) (0,2) [(-1,-1),(-2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1166
  · exact node1171
private theorem node1173 : Local ⟨8,6,12,12⟩ (0,1) (-3,1) (3,-1) 0 := by
  apply move (-2,1) (3,-1) [(0,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1124
  · exact node1133
  · exact node1138
private theorem node1174 : Local ⟨8,6,12,12⟩ (0,0) (-2,1) (1,3) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1917 (by decide +kernel)
private theorem node1175 : Local ⟨8,6,12,12⟩ (0,1) (-3,1) (1,3) 2 := by
  apply move (-2,1) (1,3) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1174
private theorem node1176 : Local ⟨8,6,12,12⟩ (-1,2) (-3,1) (1,1) 1 := by
  apply move (-3,1) (1,3) [(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1175
private theorem node1177 : Local ⟨8,6,12,12⟩ (-1,0) (-3,1) (1,1) 1 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1975 (by decide +kernel)
private theorem node1178 : Local ⟨8,6,12,12⟩ (-1,1) (-3,1) (3,-1) 0 := by
  apply move (-3,1) (1,1) [(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1176
  · exact node1177
private theorem post16 : Post ⟨8,6,12,12⟩ (-3,1) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1150
  · exact node1172
  · exact node1173
  · exact node1178
private theorem node1179 : Local ⟨8,6,12,12⟩ (2,0) (-2,1) (3,3) 2 := by
  apply move (-1,1) (3,3) [(1,0),(2,1),(2,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1105
  · exact node1106
  · exact node1107
  · exact node1108
private theorem node1180 : Local ⟨8,6,12,12⟩ (1,2) (-2,1) (3,3) 2 := by
  apply move (-1,1) (3,3) [(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1106
private theorem node1181 : Local ⟨8,6,12,12⟩ (0,0) (-2,1) (2,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2773 (by decide +kernel)
private theorem node1182 : Local ⟨8,6,12,12⟩ (1,-1) (-2,1) (2,3) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 490 (by decide +kernel)
private theorem node1183 : Local ⟨8,6,12,12⟩ (0,-1) (-2,1) (2,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2314 (by decide +kernel)
private theorem node1184 : Local ⟨8,6,12,12⟩ (1,0) (-2,1) (3,3) 2 := by
  apply move (-2,1) (2,3) [(0,0),(1,1),(1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1181
  · exact node1125
  · exact node1182
  · exact node1183
private theorem node1185 : Local ⟨8,6,12,12⟩ (2,1) (-2,1) (3,-1) 1 := by
  apply move (-2,1) (3,3) [(2,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1179
  · exact node1180
  · exact node1184
private theorem node1186 : Local ⟨8,6,12,12⟩ (1,1) (-2,1) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node1187 : Local ⟨8,6,12,12⟩ (1,-1) (-2,1) (2,1) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 790 (by decide +kernel)
private theorem node1188 : Local ⟨8,6,12,12⟩ (-1,-1) (-2,1) (2,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1539 (by decide +kernel)
private theorem node1189 : Local ⟨8,6,12,12⟩ (0,0) (-2,1) (3,2) 2 := by
  apply move (-2,1) (2,1) [(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1187
  · exact node1188
private theorem node1190 : Local ⟨8,6,12,12⟩ (0,1) (-2,1) (3,-1) 1 := by
  apply move (-2,1) (3,2) [(1,1),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1186
  · exact node1189
private theorem node1191 : Local ⟨8,6,12,12⟩ (1,0) (-3,2) (3,-1) 0 := by
  apply move (-2,1) (3,-1) [(0,0),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1124
  · exact node1185
  · exact node1190
private theorem node1192 : Local ⟨8,6,12,12⟩ (0,0) (-2,2) (3,-1) 1 := by
  apply move (-1,2) (3,-1) [(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1012
  · exact node1013
private theorem node1193 : Local ⟨8,6,12,12⟩ (-2,0) (-2,2) (3,-1) 1 := by
  apply move (-2,2) (0,-1) [(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node731
private theorem node1194 : Local ⟨8,6,12,12⟩ (0,1) (-2,2) (3,-1) 1 := by
  apply move (-1,3) (3,-1) [(-1,1),(0,0),(1,2),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1052
  · exact node1055
  · exact node1046
  · exact node1049
  · exact node1060
private theorem node1195 : Local ⟨8,6,12,12⟩ (-1,0) (-3,2) (3,-1) 0 := by
  apply move (-2,2) (3,-1) [(0,0),(-2,0),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1192
  · exact node1193
  · exact node1194
private theorem node1196 : Local ⟨8,6,12,12⟩ (0,1) (-3,2) (3,-1) 0 := by
  apply move (-2,1) (3,-1) [(0,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1124
  · exact node1133
  · exact node1138
private theorem node1197 : Local ⟨8,6,12,12⟩ (-2,1) (-2,3) (3,-1) 1 := by
  apply move (-2,3) (-3,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node769
private theorem node1198 : Local ⟨8,6,12,12⟩ (-2,0) (-1,3) (3,-1) 2 := by
  apply move (-1,3) (-4,-1) [(-1,0),(-1,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1083
  · exact node1058
  · exact node1084
private theorem node1199 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (1,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 573 (by decide +kernel)
private theorem node1200 : Local ⟨8,6,12,12⟩ (0,1) (-1,3) (3,-1) 2 := by
  apply move (-1,3) (1,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1199
private theorem node1201 : Local ⟨8,6,12,12⟩ (-2,1) (-1,3) (3,-1) 2 := by
  apply move (-1,3) (-3,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1088
private theorem node1202 : Local ⟨8,6,12,12⟩ (-1,0) (-2,3) (3,-1) 1 := by
  apply move (-1,3) (3,-1) [(0,0),(-2,0),(-1,1),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1055
  · exact node1198
  · exact node1052
  · exact node1200
  · exact node1201
private theorem node1203 : Local ⟨8,6,12,12⟩ (-2,0) (-2,3) (3,-1) 1 := by
  apply move (-2,3) (-4,-1) [(-1,0),(-1,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node762
  · exact node763
  · exact node765
private theorem node1204 : Local ⟨8,6,12,12⟩ (-1,1) (-3,2) (3,-1) 0 := by
  apply move (-2,3) (3,-1) [(0,1),(-2,1),(-1,0),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1061
  · exact node1197
  · exact node1202
  · exact node1039
  · exact node1203
private theorem post17 : Post ⟨8,6,12,12⟩ (-3,2) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1191
  · exact node1195
  · exact node1196
  · exact node1204
private theorem node1205 : Local ⟨8,6,12,12⟩ (2,2) (0,1) (3,4) 4 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1916 (by decide +kernel)
private theorem node1206 : Local ⟨8,6,12,12⟩ (2,0) (0,1) (3,4) 4 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1914 (by decide +kernel)
private theorem node1207 : Local ⟨8,6,12,12⟩ (2,1) (-1,1) (3,4) 3 := by
  apply move (0,1) (3,4) [(2,2),(2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1205
  · exact node1206
private theorem node1208 : Local ⟨8,6,12,12⟩ (2,2) (-1,2) (3,4) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2318 (by decide +kernel)
private theorem node1209 : Local ⟨8,6,12,12⟩ (1,3) (-1,1) (3,4) 3 := by
  apply move (-1,2) (3,4) [(2,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1208
private theorem node1210 : Local ⟨8,6,12,12⟩ (1,0) (-1,1) (2,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 199 (by decide +kernel)
private theorem node1211 : Local ⟨8,6,12,12⟩ (1,1) (-1,1) (3,4) 3 := by
  apply move (-1,1) (2,3) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1210
private theorem node1212 : Local ⟨8,6,12,12⟩ (2,2) (-1,1) (3,-1) 2 := by
  apply move (-1,1) (3,4) [(2,1),(1,3),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1207
  · exact node1209
  · exact node1211
private theorem node1213 : Local ⟨8,6,12,12⟩ (1,2) (-1,1) (3,-1) 2 := by
  apply move (-1,1) (3,3) [(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1106
private theorem node1214 : Local ⟨8,6,12,12⟩ (-1,0) (-1,2) (1,-3) 4 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 598 (by decide +kernel)
private theorem node1215 : Local ⟨8,6,12,12⟩ (0,-1) (-1,2) (1,-3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 662 (by decide +kernel)
private theorem node1216 : Local ⟨8,6,12,12⟩ (0,0) (-1,2) (3,-1) 3 := by
  apply move (-1,2) (1,-3) [(-1,0),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1214
  · exact node1215
private theorem node1217 : Local ⟨8,6,12,12⟩ (2,0) (-1,2) (3,3) 4 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 494 (by decide +kernel)
private theorem node1218 : Local ⟨8,6,12,12⟩ (1,2) (-1,2) (3,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2208 (by decide +kernel)
private theorem node1219 : Local ⟨8,6,12,12⟩ (1,0) (-1,2) (3,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2606 (by decide +kernel)
private theorem node1220 : Local ⟨8,6,12,12⟩ (2,1) (-1,2) (3,-1) 3 := by
  apply move (-1,2) (3,3) [(2,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1217
  · exact node1218
  · exact node1219
private theorem node1221 : Local ⟨8,6,12,12⟩ (1,0) (-1,1) (3,-1) 2 := by
  apply move (-1,2) (3,-1) [(0,0),(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1216
  · exact node1220
private theorem node1222 : Local ⟨8,6,12,12⟩ (2,1) (-2,2) (3,-1) 1 := by
  apply move (-1,1) (3,-1) [(2,2),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1212
  · exact node1213
  · exact node1221
private theorem node1223 : Local ⟨8,6,12,12⟩ (1,0) (-3,3) (3,-1) 0 := by
  apply move (-2,2) (3,-1) [(0,0),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1192
  · exact node1222
  · exact node1194
private theorem node1224 : Local ⟨8,6,12,12⟩ (-1,0) (-3,3) (3,-1) 0 := by
  apply move (-2,2) (3,-1) [(0,0),(-2,0),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1192
  · exact node1193
  · exact node1194
private theorem node1225 : Local ⟨8,6,12,12⟩ (0,2) (-2,2) (3,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2321 (by decide +kernel)
private theorem node1226 : Local ⟨8,6,12,12⟩ (1,0) (-1,1) (3,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2335 (by decide +kernel)
private theorem node1227 : Local ⟨8,6,12,12⟩ (2,1) (-1,1) (3,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node1228 : Local ⟨8,6,12,12⟩ (2,-1) (-1,1) (3,3) 4 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 490 (by decide +kernel)
private theorem node1229 : Local ⟨8,6,12,12⟩ (1,-1) (-1,1) (3,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1881 (by decide +kernel)
private theorem node1230 : Local ⟨8,6,12,12⟩ (2,0) (-2,1) (3,3) 3 := by
  apply move (-1,1) (3,3) [(1,0),(2,1),(2,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1226
  · exact node1227
  · exact node1228
  · exact node1229
private theorem node1231 : Local ⟨8,6,12,12⟩ (1,2) (-2,1) (3,3) 3 := by
  apply move (-1,1) (3,3) [(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1227
private theorem node1232 : Local ⟨8,6,12,12⟩ (0,0) (-2,1) (2,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2773 (by decide +kernel)
private theorem node1233 : Local ⟨8,6,12,12⟩ (1,-1) (-2,1) (2,3) 4 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 490 (by decide +kernel)
private theorem node1234 : Local ⟨8,6,12,12⟩ (0,-1) (-2,1) (2,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2314 (by decide +kernel)
private theorem node1235 : Local ⟨8,6,12,12⟩ (1,0) (-2,1) (3,3) 3 := by
  apply move (-2,1) (2,3) [(0,0),(1,1),(1,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1232
  · exact node672
  · exact node1233
  · exact node1234
private theorem node1236 : Local ⟨8,6,12,12⟩ (2,1) (-2,2) (3,3) 2 := by
  apply move (-2,1) (3,3) [(2,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1230
  · exact node1231
  · exact node1235
private theorem node1237 : Local ⟨8,6,12,12⟩ (0,2) (-2,1) (3,3) 3 := by
  apply move (-2,1) (2,3) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node672
private theorem node1238 : Local ⟨8,6,12,12⟩ (0,1) (-2,2) (3,3) 2 := by
  apply move (-2,1) (3,3) [(0,2),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1237
  · exact node1231
  · exact node1235
private theorem node1239 : Local ⟨8,6,12,12⟩ (1,2) (-2,2) (3,-1) 1 := by
  apply move (-2,2) (3,3) [(0,2),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1225
  · exact node1236
  · exact node1238
private theorem node1240 : Local ⟨8,6,12,12⟩ (2,1) (0,2) (3,4) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 199 (by decide +kernel)
private theorem node1241 : Local ⟨8,6,12,12⟩ (2,2) (0,2) (3,-1) 3 := by
  apply move (0,2) (3,4) [(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1240
private theorem node1242 : Local ⟨8,6,12,12⟩ (1,0) (0,2) (3,-1) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2 (by decide +kernel)
private theorem node1243 : Local ⟨8,6,12,12⟩ (2,1) (-1,1) (3,-1) 2 := by
  apply move (0,2) (3,-1) [(2,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1241
  · exact node1242
private theorem node1244 : Local ⟨8,6,12,12⟩ (1,0) (-2,2) (3,-1) 1 := by
  apply move (-1,1) (3,-1) [(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1243
private theorem node1245 : Local ⟨8,6,12,12⟩ (-1,0) (-1,2) (-4,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1945 (by decide +kernel)
private theorem node1246 : Local ⟨8,6,12,12⟩ (-2,0) (-2,3) (-4,-1) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 727 (by decide +kernel)
private theorem node1247 : Local ⟨8,6,12,12⟩ (-3,1) (-1,2) (-4,-1) 3 := by
  apply move (-2,3) (-4,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1246
private theorem node1248 : Local ⟨8,6,12,12⟩ (-2,0) (-1,2) (3,-1) 2 := by
  apply move (-1,2) (-4,-1) [(-1,0),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1245
  · exact node1247
private theorem node1249 : Local ⟨8,6,12,12⟩ (-1,0) (-2,2) (3,-1) 1 := by
  apply move (-1,2) (3,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1136
  · exact node1248
private theorem node1250 : Local ⟨8,6,12,12⟩ (0,1) (-3,3) (3,-1) 0 := by
  apply move (-2,2) (3,-1) [(0,0),(1,2),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1192
  · exact node1239
  · exact node1244
  · exact node1249
private theorem node1251 : Local ⟨8,6,12,12⟩ (-1,1) (-3,3) (3,-1) 0 := by
  apply move (-3,3) (0,-1) [(-1,2),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node752
  · exact node753
private theorem post18 : Post ⟨8,6,12,12⟩ (-3,3) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1223
  · exact node1224
  · exact node1250
  · exact node1251
private theorem node1252 : Local ⟨8,6,12,12⟩ (1,0) (-3,4) (3,-1) 0 := by
  apply move (-2,3) (3,-1) [(0,0),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1039
  · exact node1050
  · exact node1061
private theorem node1253 : Local ⟨8,6,12,12⟩ (-1,1) (-2,3) (3,-1) 1 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node767
private theorem node1254 : Local ⟨8,6,12,12⟩ (-1,0) (-3,4) (3,-1) 0 := by
  apply move (-2,3) (3,-1) [(0,0),(-2,0),(-1,1),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1039
  · exact node1203
  · exact node1253
  · exact node1061
  · exact node1197
private theorem node1255 : Local ⟨8,6,12,12⟩ (0,2) (-2,3) (3,3) 2 := by
  apply move (-2,3) (2,3) [(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node884
  · exact node888
private theorem node1256 : Local ⟨8,6,12,12⟩ (2,1) (-2,3) (3,3) 2 := by
  apply move (-1,2) (3,3) [(2,0),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1127
  · exact node1128
  · exact node1129
private theorem node1257 : Local ⟨8,6,12,12⟩ (0,1) (-1,3) (-2,-2) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2586 (by decide +kernel)
private theorem node1258 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (-2,-2) 4 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1633 (by decide +kernel)
private theorem node1259 : Local ⟨8,6,12,12⟩ (-1,1) (-1,3) (3,3) 3 := by
  apply move (-1,3) (-2,-2) [(0,1),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1257
  · exact node1258
private theorem node1260 : Local ⟨8,6,12,12⟩ (1,2) (-1,3) (3,3) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1975 (by decide +kernel)
private theorem node1261 : Local ⟨8,6,12,12⟩ (2,0) (0,2) (3,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 92 (by decide +kernel)
private theorem node1262 : Local ⟨8,6,12,12⟩ (1,-1) (0,2) (3,3) 4 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1372 (by decide +kernel)
private theorem node1263 : Local ⟨8,6,12,12⟩ (2,1) (0,2) (3,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2200 (by decide +kernel)
private theorem node1264 : Local ⟨8,6,12,12⟩ (2,-1) (0,2) (3,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1729 (by decide +kernel)
private theorem node1265 : Local ⟨8,6,12,12⟩ (0,-1) (0,2) (3,3) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1736 (by decide +kernel)
private theorem node1266 : Local ⟨8,6,12,12⟩ (1,0) (-1,3) (3,3) 3 := by
  apply move (0,2) (3,3) [(2,0),(1,-1),(2,1),(2,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1261
  · exact node1262
  · exact node1263
  · exact node1264
  · exact node1265
private theorem node1267 : Local ⟨8,6,12,12⟩ (-1,1) (-1,3) (-2,-2) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2580 (by decide +kernel)
private theorem node1268 : Local ⟨8,6,12,12⟩ (0,-1) (-1,3) (-2,-2) 4 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2585 (by decide +kernel)
private theorem node1269 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (3,3) 3 := by
  apply move (-1,3) (-2,-2) [(-1,1),(0,1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1267
  · exact node1257
  · exact node1268
private theorem node1270 : Local ⟨8,6,12,12⟩ (0,1) (-2,3) (3,3) 2 := by
  apply move (-1,3) (3,3) [(-1,1),(1,2),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1259
  · exact node1260
  · exact node1266
  · exact node1269
private theorem node1271 : Local ⟨8,6,12,12⟩ (1,2) (-2,3) (3,-1) 1 := by
  apply move (-2,3) (3,3) [(0,2),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1255
  · exact node1256
  · exact node1270
private theorem node1272 : Local ⟨8,6,12,12⟩ (1,0) (-2,3) (3,-1) 1 := by
  apply move (-1,2) (3,-1) [(0,0),(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1136
  · exact node1137
private theorem node1273 : Local ⟨8,6,12,12⟩ (0,1) (-3,4) (3,-1) 0 := by
  apply move (-2,3) (3,-1) [(-1,1),(0,0),(1,2),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1253
  · exact node1039
  · exact node1271
  · exact node1272
  · exact node1202
private theorem node1274 : Local ⟨8,6,12,12⟩ (-1,1) (-3,4) (3,-1) 0 := by
  apply move (-2,3) (3,-1) [(0,1),(-2,1),(-1,0),(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1061
  · exact node1197
  · exact node1202
  · exact node1039
  · exact node1203
private theorem post19 : Post ⟨8,6,12,12⟩ (-3,4) (3,-1) := by
  apply post [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1252
  · exact node1254
  · exact node1273
  · exact node1274
private theorem node1275 : Local ⟨8,6,12,12⟩ (1,0) (-1,1) (4,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1807 (by decide +kernel)
private theorem node1276 : Local ⟨8,6,12,12⟩ (3,-1) (-1,1) (4,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1808 (by decide +kernel)
private theorem node1277 : Local ⟨8,6,12,12⟩ (1,-1) (-1,1) (4,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 183 (by decide +kernel)
private theorem node1278 : Local ⟨8,6,12,12⟩ (2,0) (-1,1) (4,-1) 1 := by
  apply move (-1,1) (4,1) [(1,0),(3,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1275
  · exact node1276
  · exact node1277
private theorem node1279 : Local ⟨8,6,12,12⟩ (2,1) (-1,1) (4,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node1280 : Local ⟨8,6,12,12⟩ (1,0) (-1,1) (4,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node1281 : Local ⟨8,6,12,12⟩ (1,1) (-1,1) (4,-1) 1 := by
  apply move (-1,1) (4,2) [(2,1),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1279
  · exact node1280
private theorem node1282 : Local ⟨8,6,12,12⟩ (1,0) (-1,2) (4,-1) 0 := by
  apply move (-1,1) (4,-1) [(2,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1278
  · exact node1281
private theorem node1283 : Local ⟨8,6,12,12⟩ (-2,0) (-1,2) (1,-1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 255 (by decide +kernel)
private theorem node1284 : Local ⟨8,6,12,12⟩ (-1,0) (-1,2) (4,-1) 0 := by
  apply move (-1,2) (1,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1283
private theorem node1285 : Local ⟨8,6,12,12⟩ (1,1) (-1,2) (2,4) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1917 (by decide +kernel)
private theorem node1286 : Local ⟨8,6,12,12⟩ (1,2) (-1,2) (2,-1) 1 := by
  apply move (-1,2) (2,4) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1285
private theorem node1287 : Local ⟨8,6,12,12⟩ (-1,0) (0,2) (2,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 255 (by decide +kernel)
private theorem node1288 : Local ⟨8,6,12,12⟩ (0,0) (-1,2) (2,-1) 1 := by
  apply move (0,2) (2,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1287
private theorem node1289 : Local ⟨8,6,12,12⟩ (1,1) (-1,2) (4,-1) 0 := by
  apply move (-1,2) (2,-1) [(1,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1286
  · exact node1288
private theorem post20 : Post ⟨8,6,12,12⟩ (-1,2) (4,-1) := by
  apply post [(1,0),(-1,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1282
  · exact node1284
  · exact node1289
private theorem node1290 : Local ⟨8,6,12,12⟩ (2,0) (0,2) (4,-1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node1291 : Local ⟨8,6,12,12⟩ (0,0) (0,2) (4,-1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 352 (by decide +kernel)
private theorem node1292 : Local ⟨8,6,12,12⟩ (1,0) (-1,3) (4,-1) 0 := by
  apply move (0,2) (4,-1) [(2,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1290
  · exact node1291
private theorem node1293 : Local ⟨8,6,12,12⟩ (-2,0) (-1,3) (1,-1) 1 := by
  apply move (-1,3) (-4,-1) [(-1,0),(-1,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1028
  · exact node1023
  · exact node1029
private theorem node1294 : Local ⟨8,6,12,12⟩ (-1,0) (0,3) (1,-1) 2 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 358 (by decide +kernel)
private theorem node1295 : Local ⟨8,6,12,12⟩ (0,1) (-1,3) (1,-1) 1 := by
  apply move (0,3) (1,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1294
private theorem node1296 : Local ⟨8,6,12,12⟩ (-2,1) (-1,3) (1,-1) 1 := by
  apply move (-1,3) (-3,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1033
private theorem node1297 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (4,-1) 0 := by
  apply move (-1,3) (1,-1) [(-2,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1293
  · exact node1295
  · exact node1296
private theorem node1298 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (1,-1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 573 (by decide +kernel)
private theorem node1299 : Local ⟨8,6,12,12⟩ (0,1) (-1,3) (4,-1) 0 := by
  apply move (-1,3) (1,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1298
private theorem node1300 : Local ⟨8,6,12,12⟩ (-1,1) (-1,3) (1,-4) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 724 (by decide +kernel)
private theorem node1301 : Local ⟨8,6,12,12⟩ (0,0) (-1,3) (1,-4) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 725 (by decide +kernel)
private theorem node1302 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (1,-4) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 723 (by decide +kernel)
private theorem node1303 : Local ⟨8,6,12,12⟩ (0,1) (-1,3) (2,-3) 1 := by
  apply move (-1,3) (1,-4) [(-1,1),(0,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1300
  · exact node1301
  · exact node1302
private theorem node1304 : Local ⟨8,6,12,12⟩ (0,2) (0,4) (2,-3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 724 (by decide +kernel)
private theorem node1305 : Local ⟨8,6,12,12⟩ (1,1) (0,4) (2,-3) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 981 (by decide +kernel)
private theorem node1306 : Local ⟨8,6,12,12⟩ (0,1) (0,4) (2,-3) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 991 (by decide +kernel)
private theorem node1307 : Local ⟨8,6,12,12⟩ (1,2) (-1,3) (2,-3) 1 := by
  apply move (0,4) (2,-3) [(0,2),(1,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1304
  · exact node1305
  · exact node1306
private theorem node1308 : Local ⟨8,6,12,12⟩ (0,0) (0,2) (2,-3) 2 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 598 (by decide +kernel)
private theorem node1309 : Local ⟨8,6,12,12⟩ (1,-1) (0,2) (2,-3) 2 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3 (by decide +kernel)
private theorem node1310 : Local ⟨8,6,12,12⟩ (1,0) (-1,3) (2,-3) 1 := by
  apply move (0,2) (2,-3) [(0,0),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1308
  · exact node1309
private theorem node1311 : Local ⟨8,6,12,12⟩ (1,0) (0,2) (2,-3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 574 (by decide +kernel)
private theorem node1312 : Local ⟨8,6,12,12⟩ (-1,-1) (0,2) (2,-3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2009 (by decide +kernel)
private theorem node1313 : Local ⟨8,6,12,12⟩ (0,0) (-1,3) (2,-3) 1 := by
  apply move (0,2) (2,-3) [(1,0),(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1311
  · exact node1309
  · exact node1312
private theorem node1314 : Local ⟨8,6,12,12⟩ (1,1) (-1,3) (4,-1) 0 := by
  apply move (-1,3) (2,-3) [(0,1),(1,2),(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1303
  · exact node1307
  · exact node1310
  · exact node1313
private theorem node1315 : Local ⟨8,6,12,12⟩ (-2,0) (-1,3) (0,-1) 1 := by
  apply move (-2,2) (0,-1) [(-3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node731
private theorem node1316 : Local ⟨8,6,12,12⟩ (-1,1) (-1,3) (4,-1) 0 := by
  apply move (-1,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1315
private theorem post21 : Post ⟨8,6,12,12⟩ (-1,3) (4,-1) := by
  apply post [(1,0),(-1,0),(0,1),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1292
  · exact node1297
  · exact node1299
  · exact node1314
  · exact node1316
private theorem node1317 : Local ⟨8,6,12,12⟩ (2,0) (0,3) (4,-1) 1 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2223 (by decide +kernel)
private theorem node1318 : Local ⟨8,6,12,12⟩ (1,0) (0,3) (-2,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1200 (by decide +kernel)
private theorem node1319 : Local ⟨8,6,12,12⟩ (1,1) (0,3) (-2,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1954 (by decide +kernel)
private theorem node1320 : Local ⟨8,6,12,12⟩ (-1,1) (0,3) (-2,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2761 (by decide +kernel)
private theorem node1321 : Local ⟨8,6,12,12⟩ (0,0) (0,3) (4,-1) 1 := by
  apply move (0,3) (-2,-1) [(1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1318
  · exact node1319
  · exact node1320
private theorem node1322 : Local ⟨8,6,12,12⟩ (0,0) (0,3) (2,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 573 (by decide +kernel)
private theorem node1323 : Local ⟨8,6,12,12⟩ (1,1) (0,3) (4,-1) 1 := by
  apply move (0,3) (2,-1) [(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1322
private theorem node1324 : Local ⟨8,6,12,12⟩ (0,1) (0,3) (4,-1) 1 := by
  apply move (0,3) (1,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1294
private theorem node1325 : Local ⟨8,6,12,12⟩ (1,0) (-1,4) (4,-1) 0 := by
  apply move (0,3) (4,-1) [(2,0),(0,0),(1,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1317
  · exact node1321
  · exact node1323
  · exact node1324
private theorem node1326 : Local ⟨8,6,12,12⟩ (-1,0) (-1,4) (-4,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 697 (by decide +kernel)
private theorem node1327 : Local ⟨8,6,12,12⟩ (-1,1) (-1,4) (-4,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 814 (by decide +kernel)
private theorem node1328 : Local ⟨8,6,12,12⟩ (-3,1) (-1,4) (-4,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 783 (by decide +kernel)
private theorem node1329 : Local ⟨8,6,12,12⟩ (-2,0) (-1,4) (1,-1) 1 := by
  apply move (-1,4) (-4,-1) [(-1,0),(-1,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1326
  · exact node1327
  · exact node1328
private theorem node1330 : Local ⟨8,6,12,12⟩ (0,1) (-1,4) (1,-1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1631 (by decide +kernel)
private theorem node1331 : Local ⟨8,6,12,12⟩ (-2,2) (-1,4) (-3,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2404 (by decide +kernel)
private theorem node1332 : Local ⟨8,6,12,12⟩ (-1,2) (-1,4) (-3,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2401 (by decide +kernel)
private theorem node1333 : Local ⟨8,6,12,12⟩ (-1,0) (-1,4) (-3,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2412 (by decide +kernel)
private theorem node1334 : Local ⟨8,6,12,12⟩ (-2,1) (-1,4) (1,-1) 1 := by
  apply move (-1,4) (-3,-1) [(-2,2),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1331
  · exact node1332
  · exact node1333
private theorem node1335 : Local ⟨8,6,12,12⟩ (-1,0) (-1,4) (4,-1) 0 := by
  apply move (-1,4) (1,-1) [(-2,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1329
  · exact node1330
  · exact node1334
private theorem node1336 : Local ⟨8,6,12,12⟩ (0,2) (-1,4) (1,-1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1634 (by decide +kernel)
private theorem node1337 : Local ⟨8,6,12,12⟩ (0,1) (-1,4) (-3,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3305 (by decide +kernel)
private theorem node1338 : Local ⟨8,6,12,12⟩ (-2,1) (-1,4) (-3,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2937 (by decide +kernel)
private theorem node1339 : Local ⟨8,6,12,12⟩ (-1,2) (-1,4) (1,-1) 1 := by
  apply move (-1,4) (-3,-1) [(-2,2),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1331
  · exact node1337
  · exact node1338
private theorem node1340 : Local ⟨8,6,12,12⟩ (0,0) (-1,4) (-3,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3304 (by decide +kernel)
private theorem node1341 : Local ⟨8,6,12,12⟩ (-1,0) (-1,4) (1,-1) 1 := by
  apply move (-1,4) (-3,-1) [(0,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1340
  · exact node1337
  · exact node1338
private theorem node1342 : Local ⟨8,6,12,12⟩ (0,1) (-1,4) (4,-1) 0 := by
  apply move (-1,4) (1,-1) [(0,2),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1336
  · exact node1339
  · exact node1341
private theorem node1343 : Local ⟨8,6,12,12⟩ (1,1) (0,3) (4,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1543 (by decide +kernel)
private theorem node1344 : Local ⟨8,6,12,12⟩ (3,0) (0,3) (4,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 157 (by decide +kernel)
private theorem node1345 : Local ⟨8,6,12,12⟩ (1,0) (0,3) (4,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 149 (by decide +kernel)
private theorem node1346 : Local ⟨8,6,12,12⟩ (2,1) (-1,4) (4,2) 1 := by
  apply move (0,3) (4,2) [(1,1),(3,0),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1343
  · exact node1344
  · exact node1345
private theorem node1347 : Local ⟨8,6,12,12⟩ (-1,1) (0,3) (4,2) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1610 (by decide +kernel)
private theorem node1348 : Local ⟨8,6,12,12⟩ (0,0) (0,3) (4,2) 2 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1608 (by decide +kernel)
private theorem node1349 : Local ⟨8,6,12,12⟩ (-1,0) (0,3) (4,2) 2 := by
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1189 (by decide +kernel)
private theorem node1350 : Local ⟨8,6,12,12⟩ (0,1) (-1,4) (4,2) 1 := by
  apply move (0,3) (4,2) [(1,1),(-1,1),(0,0),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1343
  · exact node1347
  · exact node1348
  · exact node1345
  · exact node1349
private theorem node1351 : Local ⟨8,6,12,12⟩ (2,1) (0,3) (4,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 175 (by decide +kernel)
private theorem node1352 : Local ⟨8,6,12,12⟩ (2,-1) (0,3) (4,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2352 (by decide +kernel)
private theorem node1353 : Local ⟨8,6,12,12⟩ (0,1) (0,3) (4,2) 2 := by
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 359 (by decide +kernel)
private theorem node1354 : Local ⟨8,6,12,12⟩ (0,-1) (0,3) (4,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 281 (by decide +kernel)
private theorem node1355 : Local ⟨8,6,12,12⟩ (1,0) (-1,4) (4,2) 1 := by
  apply move (0,3) (4,2) [(0,0),(1,1),(2,1),(2,-1),(0,1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node1348
  · exact node1343
  · exact node1351
  · exact node1352
  · exact node1353
  · exact node1354
private theorem node1356 : Local ⟨8,6,12,12⟩ (0,-1) (-1,4) (-1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1414 (by decide +kernel)
private theorem node1357 : Local ⟨8,6,12,12⟩ (1,1) (-1,4) (-1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1417 (by decide +kernel)
private theorem node1358 : Local ⟨8,6,12,12⟩ (1,-1) (-1,4) (-1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1416 (by decide +kernel)
private theorem node1359 : Local ⟨8,6,12,12⟩ (0,0) (-1,4) (4,2) 1 := by
  apply move (-1,4) (-1,2) [(0,-1),(1,1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1356
  · exact node1357
  · exact node1358
private theorem node1360 : Local ⟨8,6,12,12⟩ (1,1) (-1,4) (4,-1) 0 := by
  apply move (-1,4) (4,2) [(2,1),(0,1),(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1346
  · exact node1350
  · exact node1355
  · exact node1359
private theorem node1361 : Local ⟨8,6,12,12⟩ (-1,1) (-1,4) (-3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 527 (by decide +kernel)
private theorem node1362 : Local ⟨8,6,12,12⟩ (0,1) (-1,4) (-3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 540 (by decide +kernel)
private theorem node1363 : Local ⟨8,6,12,12⟩ (-1,2) (-1,4) (0,-1) 1 := by
  apply move (-1,4) (-3,2) [(-1,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1361
  · exact node1362
private theorem node1364 : Local ⟨8,6,12,12⟩ (-2,2) (-1,4) (0,-1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3246 (by decide +kernel)
private theorem node1365 : Local ⟨8,6,12,12⟩ (-2,0) (-1,4) (0,-1) 1 := by
  apply move (-1,4) (-4,-1) [(-1,0),(-1,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1326
  · exact node1327
  · exact node1328
private theorem node1366 : Local ⟨8,6,12,12⟩ (-1,1) (-1,4) (4,-1) 0 := by
  apply move (-1,4) (0,-1) [(-1,2),(-2,2),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1363
  · exact node1364
  · exact node1365
private theorem post22 : Post ⟨8,6,12,12⟩ (-1,4) (4,-1) := by
  apply post [(1,0),(-1,0),(0,1),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1325
  · exact node1335
  · exact node1342
  · exact node1360
  · exact node1366
private theorem node1367 : Local ⟨8,6,12,12⟩ (1,0) (-2,0) (4,-1) 0 := by
  apply move (-1,1) (4,-1) [(2,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1278
  · exact node1281
private theorem node1368 : Local ⟨8,6,12,12⟩ (1,1) (-2,0) (4,2) 1 := by
  apply move (-1,1) (4,2) [(2,1),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1279
  · exact node1280
private theorem node1369 : Local ⟨8,6,12,12⟩ (0,-1) (-2,0) (1,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 199 (by decide +kernel)
private theorem node1370 : Local ⟨8,6,12,12⟩ (0,0) (-2,0) (4,2) 1 := by
  apply move (-2,0) (1,2) [(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1369
private theorem node1371 : Local ⟨8,6,12,12⟩ (0,0) (-2,0) (3,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node1372 : Local ⟨8,6,12,12⟩ (2,-1) (-2,0) (3,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node1373 : Local ⟨8,6,12,12⟩ (0,-1) (-2,0) (3,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node1374 : Local ⟨8,6,12,12⟩ (1,0) (-2,0) (4,2) 1 := by
  apply move (-2,0) (3,1) [(0,0),(2,-1),(0,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1371
  · exact node1372
  · exact node1373
private theorem node1375 : Local ⟨8,6,12,12⟩ (0,1) (-2,0) (4,-1) 0 := by
  apply move (-2,0) (4,2) [(1,1),(0,0),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1368
  · exact node1370
  · exact node1374
private theorem node1376 : Local ⟨8,6,12,12⟩ (1,1) (-1,1) (4,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node1377 : Local ⟨8,6,12,12⟩ (3,0) (-1,1) (4,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node1378 : Local ⟨8,6,12,12⟩ (2,1) (-2,0) (4,2) 1 := by
  apply move (-1,1) (4,2) [(1,1),(3,0),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1376
  · exact node1377
  · exact node1280
private theorem node1379 : Local ⟨8,6,12,12⟩ (0,1) (-2,0) (4,2) 1 := by
  apply move (-2,0) (2,2) [(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node632
private theorem node1380 : Local ⟨8,6,12,12⟩ (1,1) (-2,0) (4,-1) 0 := by
  apply move (-2,0) (4,2) [(2,1),(0,1),(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1378
  · exact node1379
  · exact node1374
  · exact node1370
private theorem post23 : Post ⟨8,6,12,12⟩ (-2,0) (4,-1) := by
  apply post [(1,0),(0,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1367
  · exact node1375
  · exact node1380
private theorem node1381 : Local ⟨8,6,12,12⟩ (1,0) (-1,0) (4,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node1382 : Local ⟨8,6,12,12⟩ (3,-1) (-1,0) (4,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node1383 : Local ⟨8,6,12,12⟩ (1,-1) (-1,0) (4,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node1384 : Local ⟨8,6,12,12⟩ (2,0) (-1,0) (4,-1) 1 := by
  apply move (-1,0) (4,1) [(1,0),(3,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1381
  · exact node1382
  · exact node1383
private theorem node1385 : Local ⟨8,6,12,12⟩ (3,0) (0,0) (4,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1874 (by decide +kernel)
private theorem node1386 : Local ⟨8,6,12,12⟩ (2,1) (-1,0) (4,2) 2 := by
  apply move (0,0) (4,2) [(3,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1385
private theorem node1387 : Local ⟨8,6,12,12⟩ (2,-1) (-1,0) (3,1) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node1388 : Local ⟨8,6,12,12⟩ (1,0) (-1,0) (4,2) 2 := by
  apply move (-1,0) (3,1) [(2,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1387
private theorem node1389 : Local ⟨8,6,12,12⟩ (1,1) (-1,0) (4,-1) 1 := by
  apply move (-1,0) (4,2) [(2,1),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1386
  · exact node1388
private theorem node1390 : Local ⟨8,6,12,12⟩ (1,0) (-2,1) (4,-1) 0 := by
  apply move (-1,0) (4,-1) [(2,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1384
  · exact node1389
private theorem node1391 : Local ⟨8,6,12,12⟩ (0,1) (-2,1) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node1392 : Local ⟨8,6,12,12⟩ (2,0) (-2,1) (3,2) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node1393 : Local ⟨8,6,12,12⟩ (1,1) (-2,1) (3,0) 1 := by
  apply move (-2,1) (3,2) [(0,1),(2,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1391
  · exact node1392
  · exact node1189
private theorem node1394 : Local ⟨8,6,12,12⟩ (0,2) (-2,1) (3,0) 1 := by
  apply move (-2,1) (3,3) [(1,2),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1180
  · exact node1132
private theorem node1395 : Local ⟨8,6,12,12⟩ (0,1) (-2,1) (4,-1) 0 := by
  apply move (-2,1) (3,0) [(1,1),(0,2)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1393
  · exact node1394
private theorem node1396 : Local ⟨8,6,12,12⟩ (2,0) (0,2) (4,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 34 (by decide +kernel)
private theorem node1397 : Local ⟨8,6,12,12⟩ (0,0) (0,2) (4,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 352 (by decide +kernel)
private theorem node1398 : Local ⟨8,6,12,12⟩ (1,0) (-1,1) (4,-1) 1 := by
  apply move (0,2) (4,-1) [(2,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1396
  · exact node1397
private theorem node1399 : Local ⟨8,6,12,12⟩ (1,2) (-1,1) (4,3) 2 := by
  apply move (-1,1) (3,3) [(2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1106
private theorem node1400 : Local ⟨8,6,12,12⟩ (3,0) (0,2) (4,3) 3 := by
  apply reflect
  exact land NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 494 (by decide +kernel)
private theorem node1401 : Local ⟨8,6,12,12⟩ (2,2) (0,2) (4,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2208 (by decide +kernel)
private theorem node1402 : Local ⟨8,6,12,12⟩ (2,0) (0,2) (4,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1366 (by decide +kernel)
private theorem node1403 : Local ⟨8,6,12,12⟩ (3,1) (-1,1) (4,3) 2 := by
  apply move (0,2) (4,3) [(3,0),(2,2),(2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1400
  · exact node1401
  · exact node1402
private theorem node1404 : Local ⟨8,6,12,12⟩ (2,0) (-1,1) (3,2) 3 := by
  apply reflect
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1974 (by decide +kernel)
private theorem node1405 : Local ⟨8,6,12,12⟩ (1,1) (-1,1) (4,3) 2 := by
  apply move (-1,1) (3,2) [(2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1404
private theorem node1406 : Local ⟨8,6,12,12⟩ (2,2) (-1,1) (4,-1) 1 := by
  apply move (-1,1) (4,3) [(1,2),(3,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1399
  · exact node1403
  · exact node1405
private theorem node1407 : Local ⟨8,6,12,12⟩ (1,1) (-2,1) (4,-1) 0 := by
  apply move (-1,1) (4,-1) [(1,0),(2,2),(2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1398
  · exact node1406
  · exact node1278
private theorem post24 : Post ⟨8,6,12,12⟩ (-2,1) (4,-1) := by
  apply post [(1,0),(0,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1390
  · exact node1395
  · exact node1407
private theorem node1408 : Local ⟨8,6,12,12⟩ (1,0) (-2,2) (4,-1) 0 := by
  apply move (-1,1) (4,-1) [(2,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1278
  · exact node1281
private theorem node1409 : Local ⟨8,6,12,12⟩ (-1,0) (-2,2) (4,-1) 0 := by
  apply move (-2,2) (2,-1) [(0,0),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node730
  · exact node732
private theorem node1410 : Local ⟨8,6,12,12⟩ (0,2) (-2,2) (2,1) 1 := by
  apply move (-2,2) (2,3) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node740
private theorem node1411 : Local ⟨8,6,12,12⟩ (0,0) (-2,2) (2,1) 1 := by
  apply move (-2,1) (2,1) [(1,-1),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1004
  · exact node1005
private theorem node1412 : Local ⟨8,6,12,12⟩ (0,0) (-2,2) (-2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 604 (by decide +kernel)
private theorem node1413 : Local ⟨8,6,12,12⟩ (-1,-1) (-2,2) (-2,1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 164 (by decide +kernel)
private theorem node1414 : Local ⟨8,6,12,12⟩ (-1,0) (-2,2) (2,1) 1 := by
  apply move (-2,2) (-2,1) [(0,0),(-1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1412
  · exact node1413
private theorem node1415 : Local ⟨8,6,12,12⟩ (0,1) (-2,2) (4,-1) 0 := by
  apply move (-2,2) (2,1) [(0,2),(0,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1410
  · exact node1411
  · exact node1414
private theorem node1416 : Local ⟨8,6,12,12⟩ (1,1) (-2,2) (4,-1) 0 := by
  apply move (-1,1) (4,-1) [(1,0),(2,2),(2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1398
  · exact node1406
  · exact node1278
private theorem post25 : Post ⟨8,6,12,12⟩ (-2,2) (4,-1) := by
  apply post [(1,0),(-1,0),(0,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1408
  · exact node1409
  · exact node1415
  · exact node1416
private theorem node1417 : Local ⟨8,6,12,12⟩ (1,0) (0,2) (4,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1725 (by decide +kernel)
private theorem node1418 : Local ⟨8,6,12,12⟩ (3,2) (1,3) (4,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 995 (by decide +kernel)
private theorem node1419 : Local ⟨8,6,12,12⟩ (2,0) (1,3) (4,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2950 (by decide +kernel)
private theorem node1420 : Local ⟨8,6,12,12⟩ (3,1) (0,2) (4,-1) 2 := by
  apply move (1,3) (4,-1) [(3,2),(2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1418
  · exact node1419
private theorem node1421 : Local ⟨8,6,12,12⟩ (2,0) (-1,2) (4,-1) 1 := by
  apply move (0,2) (4,-1) [(1,0),(3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1417
  · exact node1420
private theorem node1422 : Local ⟨8,6,12,12⟩ (0,0) (-1,2) (4,-1) 1 := by
  apply move (-1,2) (3,-1) [(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1012
  · exact node1013
private theorem node1423 : Local ⟨8,6,12,12⟩ (1,1) (-1,2) (2,4) 3 := by
  apply reflect
  exact land NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1917 (by decide +kernel)
private theorem node1424 : Local ⟨8,6,12,12⟩ (1,2) (-1,2) (2,-1) 2 := by
  apply move (-1,2) (2,4) [(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1423
private theorem node1425 : Local ⟨8,6,12,12⟩ (-1,0) (0,2) (2,-1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 255 (by decide +kernel)
private theorem node1426 : Local ⟨8,6,12,12⟩ (0,0) (-1,2) (2,-1) 2 := by
  apply move (0,2) (2,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1425
private theorem node1427 : Local ⟨8,6,12,12⟩ (1,1) (-1,2) (4,-1) 1 := by
  apply move (-1,2) (2,-1) [(1,2),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1424
  · exact node1426
private theorem node1428 : Local ⟨8,6,12,12⟩ (1,0) (-2,3) (4,-1) 0 := by
  apply move (-1,2) (4,-1) [(2,0),(0,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1421
  · exact node1422
  · exact node1427
private theorem node1429 : Local ⟨8,6,12,12⟩ (-2,0) (-2,3) (1,-1) 1 := by
  apply move (-2,3) (-4,-1) [(-1,0),(-1,1),(-3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node762
  · exact node763
  · exact node765
private theorem node1430 : Local ⟨8,6,12,12⟩ (0,1) (-2,3) (1,-1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2564 (by decide +kernel)
private theorem node1431 : Local ⟨8,6,12,12⟩ (-2,1) (-2,3) (1,-1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1290 (by decide +kernel)
private theorem node1432 : Local ⟨8,6,12,12⟩ (-1,0) (-2,3) (4,-1) 0 := by
  apply move (-2,3) (1,-1) [(-2,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1429
  · exact node1430
  · exact node1431
private theorem node1433 : Local ⟨8,6,12,12⟩ (0,2) (-2,3) (1,-1) 1 := by
  apply move (-1,4) (1,-1) [(-1,2),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1075
  · exact node1076
private theorem node1434 : Local ⟨8,6,12,12⟩ (-1,0) (-2,3) (1,-1) 1 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2950 (by decide +kernel)
private theorem node1435 : Local ⟨8,6,12,12⟩ (0,1) (-2,3) (4,-1) 0 := by
  apply move (-2,3) (1,-1) [(0,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1433
  · exact node1434
private theorem node1436 : Local ⟨8,6,12,12⟩ (1,0) (-1,1) (4,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1807 (by decide +kernel)
private theorem node1437 : Local ⟨8,6,12,12⟩ (3,-1) (-1,1) (4,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1808 (by decide +kernel)
private theorem node1438 : Local ⟨8,6,12,12⟩ (1,-1) (-1,1) (4,1) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 183 (by decide +kernel)
private theorem node1439 : Local ⟨8,6,12,12⟩ (2,0) (-1,1) (4,-1) 2 := by
  apply move (-1,1) (4,1) [(1,0),(3,-1),(1,-1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1436
  · exact node1437
  · exact node1438
private theorem node1440 : Local ⟨8,6,12,12⟩ (2,1) (-1,1) (4,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node1441 : Local ⟨8,6,12,12⟩ (1,0) (-1,1) (4,2) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1363 (by decide +kernel)
private theorem node1442 : Local ⟨8,6,12,12⟩ (1,1) (-1,1) (4,-1) 2 := by
  apply move (-1,1) (4,2) [(2,1),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1440
  · exact node1441
private theorem node1443 : Local ⟨8,6,12,12⟩ (1,0) (-1,2) (4,-1) 1 := by
  apply move (-1,1) (4,-1) [(2,0),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1439
  · exact node1442
private theorem node1444 : Local ⟨8,6,12,12⟩ (1,2) (-1,2) (4,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2213 (by decide +kernel)
private theorem node1445 : Local ⟨8,6,12,12⟩ (3,1) (-1,2) (4,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2214 (by decide +kernel)
private theorem node1446 : Local ⟨8,6,12,12⟩ (1,1) (-1,2) (4,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3069 (by decide +kernel)
private theorem node1447 : Local ⟨8,6,12,12⟩ (2,2) (-1,2) (4,-1) 1 := by
  apply move (-1,2) (4,3) [(1,2),(3,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1444
  · exact node1445
  · exact node1446
private theorem node1448 : Local ⟨8,6,12,12⟩ (1,1) (-2,3) (4,-1) 0 := by
  apply move (-1,2) (4,-1) [(1,0),(2,2),(2,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1443
  · exact node1447
  · exact node1421
  · exact node1422
private theorem node1449 : Local ⟨8,6,12,12⟩ (-1,1) (-2,3) (4,-1) 0 := by
  apply move (-2,3) (0,-1) [(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1037
private theorem post26 : Post ⟨8,6,12,12⟩ (-2,3) (4,-1) := by
  apply post [(1,0),(-1,0),(0,1),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1428
  · exact node1432
  · exact node1435
  · exact node1448
  · exact node1449
private theorem node1450 : Local ⟨8,6,12,12⟩ (0,0) (-2,4) (3,-1) 1 := by
  apply move (-1,3) (3,-1) [(1,0),(-1,0),(0,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact node1049
  · exact node1060
  · exact node1200
  · exact node1052
private theorem node1451 : Local ⟨8,6,12,12⟩ (2,1) (-2,4) (3,-1) 1 := by
  apply move (-1,3) (3,-1) [(2,2),(1,2),(1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1043
  · exact node1046
  · exact node1049
private theorem node1452 : Local ⟨8,6,12,12⟩ (0,1) (-2,4) (3,-1) 1 := by
  apply move (-1,3) (3,-1) [(-1,1),(0,0),(1,2),(1,0),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1052
  · exact node1055
  · exact node1046
  · exact node1049
  · exact node1060
private theorem node1453 : Local ⟨8,6,12,12⟩ (1,0) (-2,4) (4,-1) 0 := by
  apply move (-2,4) (3,-1) [(0,0),(2,1),(0,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1450
  · exact node1451
  · exact node1452
private theorem node1454 : Local ⟨8,6,12,12⟩ (-1,0) (-2,4) (4,-1) 0 := by
  apply move (-2,4) (1,-1) [(-2,0),(0,1),(-2,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1063
  · exact node1064
  · exact node1073
private theorem node1455 : Local ⟨8,6,12,12⟩ (0,1) (-2,4) (4,-1) 0 := by
  apply move (-2,4) (1,-1) [(0,2),(-1,2),(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1077
  · exact node1082
  · exact node1090
private theorem node1456 : Local ⟨8,6,12,12⟩ (0,1) (-1,3) (4,-1) 1 := by
  apply move (-1,3) (1,-1) [(-1,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact node1031
private theorem node1457 : Local ⟨8,6,12,12⟩ (1,0) (-1,3) (4,-1) 1 := by
  apply move (0,2) (4,-1) [(2,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1396
  · exact node1397
private theorem node1458 : Local ⟨8,6,12,12⟩ (2,2) (-1,2) (4,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1875 (by decide +kernel)
private theorem node1459 : Local ⟨8,6,12,12⟩ (1,1) (-1,2) (4,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3069 (by decide +kernel)
private theorem node1460 : Local ⟨8,6,12,12⟩ (1,2) (-1,3) (4,3) 2 := by
  apply move (-1,2) (4,3) [(2,2),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1458
  · exact node1459
private theorem node1461 : Local ⟨8,6,12,12⟩ (3,1) (-1,3) (4,3) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1808 (by decide +kernel)
private theorem node1462 : Local ⟨8,6,12,12⟩ (1,0) (-1,3) (2,3) 3 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3405 (by decide +kernel)
private theorem node1463 : Local ⟨8,6,12,12⟩ (1,1) (-1,3) (4,3) 2 := by
  apply move (-1,3) (2,3) [(1,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1462
  · exact node777
private theorem node1464 : Local ⟨8,6,12,12⟩ (2,2) (-1,3) (4,-1) 1 := by
  apply move (-1,3) (4,3) [(1,2),(3,1),(1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1460
  · exact node1461
  · exact node1463
private theorem node1465 : Local ⟨8,6,12,12⟩ (2,0) (-1,3) (4,-1) 1 := by
  apply move (0,2) (4,-1) [(1,0),(3,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact node1417
  · exact node1420
private theorem node1466 : Local ⟨8,6,12,12⟩ (-1,0) (-1,3) (2,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3325 (by decide +kernel)
private theorem node1467 : Local ⟨8,6,12,12⟩ (-1,1) (-1,3) (2,-1) 2 := by
  exact land AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1290 (by decide +kernel)
private theorem node1468 : Local ⟨8,6,12,12⟩ (0,0) (-1,3) (4,-1) 1 := by
  apply move (-1,3) (2,-1) [(-1,0),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1466
  · exact node738
  · exact node1467
private theorem node1469 : Local ⟨8,6,12,12⟩ (1,1) (-2,4) (4,-1) 0 := by
  apply move (-1,3) (4,-1) [(0,1),(1,0),(2,2),(2,0),(0,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1456
  · exact node1457
  · exact node1464
  · exact node1465
  · exact node1468
private theorem node1470 : Local ⟨8,6,12,12⟩ (-1,1) (-2,4) (4,-1) 0 := by
  apply move (-2,4) (0,-1) [(-1,2),(-2,2),(-2,0)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact node1094
  · exact node1096
  · exact node1100
private theorem post27 : Post ⟨8,6,12,12⟩ (-2,4) (4,-1) := by
  apply post [(1,0),(-1,0),(0,1),(1,1),(-1,1)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact node1453
  · exact node1454
  · exact node1455
  · exact node1469
  · exact node1470
theorem contact {u h v l : ℤ} (hu : 1≤u ∧ u≤3) (hh : 2≤h ∧ h≤3) (hv : 2≤v ∧ v≤4)
    (hl : 0≤l ∧ l≤4) (lag : l≤u+1) (off : u≠v) (far : v-h-3 ≤ -2 ∨ 2≤l) :
    Local ⟨max 8 (11-u),u+h+4-v,u+h+v+5,3*u+h+2⟩ (0,0) (v-h-3,l) (v,u) 0 := by
  obtain ⟨hul,hur⟩ := hu;obtain ⟨hhl,hhr⟩ := hh;obtain ⟨hvl,hvr⟩ := hv;obtain ⟨hll,hlr⟩ := hl
  interval_cases u <;> interval_cases h <;> interval_cases v <;> interval_cases l <;> first | omega | exact node0 | exact node1 | exact node4 | exact node5 | exact node13 | exact node36 | exact node75 | exact node79 | exact node80 | exact node88 | exact node91 | exact node92 | exact node102 | exact node104 | exact node112 | exact node131 | exact node133 | exact node142 | exact node156 | exact node157 | exact node178 | exact node196 | exact node205 | exact node206 | exact node224 | exact node225 | exact node227 | exact node236 | exact node254 | exact node279 | exact node283 | exact node288 | exact node296 | exact node315 | exact node341 | exact node349 | exact node350 | exact node390 | exact node401 | exact node409 | exact node426 | exact node474 | exact node500 | exact node502 | exact node505 | exact node511 | exact node536 | exact node584
theorem shallow {u v : ℤ} (hu : 1≤u ∧ u≤2) (hv : 2≤v ∧ v≤4) (off : u≠v) :
    Local ⟨14-u,u+5-v,u+8+v,3*u+4⟩ (0,0) (v-4,u+1) (v,u) 0 := by
  obtain ⟨hul,hur⟩ := hu;obtain ⟨hvl,hvr⟩ := hv
  interval_cases u <;> interval_cases v <;> first | omega | exact node587 | exact node590 | exact node592 | exact node596 | exact node607
theorem farther {v h l : ℤ} (hv : 2≤v ∧ v≤4) (hh : 2≤h ∧ h≤3) (hl : 0≤l ∧ l≤4)
    (far : v-h-3 ≤ -2 ∨ 2≤l) : Post ⟨8,6,12,12⟩ (v-h-3,l) (v,-1) := by
  obtain ⟨hvl,hvr⟩ := hv;obtain ⟨hhl,hhr⟩ := hh;obtain ⟨hll,hlr⟩ := hl
  interval_cases v <;> interval_cases h <;> interval_cases l <;> first | omega | exact post0 | exact post1 | exact post2 | exact post3 | exact post4 | exact post5 | exact post6 | exact post7 | exact post8 | exact post9 | exact post10 | exact post11 | exact post12 | exact post13 | exact post14 | exact post15 | exact post16 | exact post17 | exact post18 | exact post19 | exact post20 | exact post21 | exact post22 | exact post23 | exact post24 | exact post25 | exact post26 | exact post27
#print axioms contact
#print axioms shallow
#print axioms farther
end OMA.S_oeis_a225551.Seam

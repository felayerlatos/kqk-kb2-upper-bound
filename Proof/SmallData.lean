import SmallBridge
namespace OMA.S_oeis_a225551.SquareCrossing
open Upstream
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000
private theorem small0 : Small 29 31 (9,13) (11,11) (8,10) := by
  apply smallSwap
  exact fromCorner 25234 (by decide +kernel)
private theorem small1 : Small 29 31 (10,13) (11,11) (8,10) := by
  apply smallSwap
  exact fromCorner 25235 (by decide +kernel)
private theorem small2 : Small 29 32 (9,12) (11,11) (8,8) := by
  apply smallPlay (11,11) (8,10) [(9,13),(10,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small0
  · exact small1
private theorem small3 : Small 29 32 (9,10) (11,11) (8,8) := by
  exact fromCorner 17367 (by decide +kernel)
private theorem small4 : Small 29 33 (9,11) (12,12) (8,8) := by
  apply smallPlay (11,11) (8,8) [(9,12),(9,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small2
  · exact small3
private theorem small5 : Small 29 32 (9,12) (12,12) (8,10) := by
  apply smallSwap
  exact fromCorner 25236 (by decide +kernel)
private theorem small6 : Small 29 33 (10,11) (12,12) (8,8) := by
  apply smallPlay (12,12) (8,10) [(9,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small5
private theorem small7 : Small 29 32 (11,9) (11,11) (8,8) := by
  exact fromCorner 17370 (by decide +kernel)
private theorem small8 : Small 29 33 (10,9) (12,12) (8,8) := by
  apply smallPlay (11,11) (8,8) [(11,9),(9,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small7
  · exact small3
private theorem small9 : Small 29 34 (9,10) (12,12) (11,11) := by
  apply smallPlay (12,12) (8,8) [(9,11),(10,11),(10,9)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small4
  · exact small6
  · exact small8
private theorem small10 : Small 29 32 (9,12) (11,12) (8,15) := by
  apply smallSwap
  exact fromCorner 25275 (by decide +kernel)
private theorem small11 : Small 29 32 (10,14) (11,12) (8,15) := by
  apply smallSwap
  exact fromCorner 25281 (by decide +kernel)
private theorem small12 : Small 29 33 (9,13) (11,12) (8,9) := by
  apply smallPlay (11,12) (8,15) [(9,12),(10,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small10
  · exact small11
private theorem small13 : Small 29 32 (8,12) (11,12) (7,10) := by
  apply smallSwap
  exact fromCorner 22374 (by decide +kernel)
private theorem small14 : Small 29 33 (9,11) (11,12) (8,9) := by
  apply smallPlay (11,12) (7,10) [(8,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small13
private theorem small15 : Small 29 34 (9,12) (12,12) (8,9) := by
  apply smallPlay (11,12) (8,9) [(9,13),(9,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small12
  · exact small14
private theorem small16 : Small 29 33 (9,13) (12,12) (8,11) := by
  apply smallSwap
  exact fromCorner 20405 (by decide +kernel)
private theorem small17 : Small 29 34 (10,12) (12,12) (8,9) := by
  apply smallPlay (12,12) (8,11) [(9,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small16
private theorem small18 : Small 29 32 (12,10) (11,12) (10,11) := by
  exact fromCorner 22434 (by decide +kernel)
private theorem small19 : Small 29 32 (11,9) (11,12) (10,11) := by
  exact fromCorner 22432 (by decide +kernel)
private theorem small20 : Small 29 33 (11,10) (11,12) (8,9) := by
  apply smallPlay (11,12) (10,11) [(12,10),(11,9)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small18
  · exact small19
private theorem small21 : Small 29 34 (10,10) (12,12) (8,9) := by
  apply smallPlay (11,12) (8,9) [(11,10),(9,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small20
  · exact small14
private theorem small22 : Small 29 35 (9,11) (12,12) (11,12) := by
  apply smallPlay (12,12) (8,9) [(9,12),(10,12),(10,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small15
  · exact small17
  · exact small21
private theorem small23 : Small 31 35 (8,12) (11,12) (11,13) := by
  apply smallSwap
  exact fromCorner 23200 (by decide +kernel)
private theorem small24 : Small 31 35 (8,11) (11,12) (11,13) := by
  apply smallSwap
  exact fromCorner 23127 (by decide +kernel)
private theorem small25 : Small 31 36 (9,12) (12,12) (11,13) := by
  apply smallPlay (11,12) (11,13) [(8,12),(8,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small23
  · exact small24
private theorem small26 : Small 33 36 (8,13) (11,11) (11,14) := by
  apply smallSwap
  exact fromCorner 15206 (by decide +kernel)
private theorem small27 : Small 33 36 (8,12) (11,11) (11,14) := by
  apply smallSwap
  exact fromCorner 15204 (by decide +kernel)
private theorem small28 : Small 33 37 (9,13) (12,12) (11,14) := by
  apply smallPlay (11,11) (11,14) [(8,13),(8,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small26
  · exact small27
private theorem small29 : Small 35 37 (8,14) (11,12) (11,15) := by
  apply smallSwap
  exact fromCorner 22470 (by decide +kernel)
private theorem small30 : Small 35 37 (8,13) (11,12) (11,15) := by
  apply smallSwap
  exact fromCorner 22466 (by decide +kernel)
private theorem small31 : Small 35 38 (9,14) (12,12) (11,15) := by
  apply smallPlay (11,12) (11,15) [(8,14),(8,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small29
  · exact small30
private theorem small32 : Small 37 39 (9,15) (12,12) (11,16) := by
  apply smallSwap
  exact fromCorner 20681 (by decide +kernel)
private theorem small33 : Small 39 39 (8,16) (11,13) (11,17) := by
  apply smallSwap
  exact fromCorner 31910 (by decide +kernel)
private theorem small34 : Small 39 39 (10,15) (11,13) (11,17) := by
  apply smallSwap
  exact fromCorner 31909 (by decide +kernel)
private theorem small35 : Small 39 39 (8,15) (11,13) (11,17) := by
  apply smallSwap
  exact fromCorner 31908 (by decide +kernel)
private theorem small36 : Small 39 40 (9,16) (12,12) (11,17) := by
  apply smallPlay (11,13) (11,17) [(8,16),(10,15),(8,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small33
  · exact small34
  · exact small35
private theorem small37 : Small 29 33 (9,11) (12,12) (7,10) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2937 (by decide +kernel)
private theorem small38 : Small 29 32 (9,13) (12,12) (8,11) := by
  apply smallSwap
  exact fromCorner 20405 (by decide +kernel)
private theorem small39 : Small 29 33 (10,12) (12,12) (7,10) := by
  apply smallPlay (12,12) (8,11) [(9,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small38
private theorem small40 : Small 29 34 (10,11) (12,12) (9,8) := by
  apply smallPlay (12,12) (7,10) [(9,11),(10,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small37
  · exact small39
private theorem small41 : Small 29 32 (13,9) (11,11) (10,8) := by
  exact fromCorner 25234 (by decide +kernel)
private theorem small42 : Small 29 32 (13,10) (11,11) (10,8) := by
  exact fromCorner 25235 (by decide +kernel)
private theorem small43 : Small 29 33 (12,9) (11,11) (9,8) := by
  apply smallPlay (11,11) (10,8) [(13,9),(13,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small41
  · exact small42
private theorem small44 : Small 29 34 (11,9) (12,12) (9,8) := by
  apply smallPlay (11,11) (9,8) [(12,9)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small43
private theorem small45 : Small 29 35 (10,10) (12,12) (12,11) := by
  apply smallPlay (12,12) (9,8) [(10,11),(11,9)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small40
  · exact small44
private theorem small46 : Small 31 33 (10,15) (12,13) (9,17) := by
  apply smallSwap
  exact fromCorner 22733 (by decide +kernel)
private theorem small47 : Small 31 33 (10,13) (12,13) (9,17) := by
  apply smallSwap
  exact fromCorner 22671 (by decide +kernel)
private theorem small48 : Small 31 34 (10,14) (12,13) (9,9) := by
  apply smallPlay (12,13) (9,17) [(10,15),(10,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small46
  · exact small47
private theorem small49 : Small 31 33 (9,12) (12,13) (7,11) := by
  apply smallSwap
  exact fromCorner 22737 (by decide +kernel)
private theorem small50 : Small 31 33 (10,13) (12,13) (7,11) := by
  apply smallSwap
  exact fromCorner 22529 (by decide +kernel)
private theorem small51 : Small 31 34 (10,12) (12,13) (9,9) := by
  apply smallPlay (12,13) (7,11) [(9,12),(10,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small49
  · exact small50
private theorem small52 : Small 31 35 (10,13) (12,12) (9,9) := by
  apply smallPlay (12,13) (9,9) [(10,14),(10,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small48
  · exact small51
private theorem small53 : Small 31 34 (9,12) (12,12) (8,10) := by
  apply smallSwap
  exact fromCorner 25236 (by decide +kernel)
private theorem small54 : Small 31 35 (10,11) (12,12) (9,9) := by
  apply smallPlay (12,12) (8,10) [(9,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small53
private theorem small55 : Small 31 36 (10,12) (13,13) (9,9) := by
  apply smallPlay (12,12) (9,9) [(10,13),(10,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small52
  · exact small54
private theorem small56 : Small 31 35 (10,13) (13,13) (9,11) := by
  apply smallSwap
  exact fromCorner 30014 (by decide +kernel)
private theorem small57 : Small 31 36 (11,12) (13,13) (9,9) := by
  apply smallPlay (13,13) (9,11) [(10,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small56
private theorem small58 : Small 31 33 (12,10) (13,12) (11,7) := by
  exact fromCorner 22484 (by decide +kernel)
private theorem small59 : Small 31 33 (14,9) (13,12) (11,7) := by
  exact fromCorner 22743 (by decide +kernel)
private theorem small60 : Small 31 33 (12,9) (13,12) (11,7) := by
  exact fromCorner 22737 (by decide +kernel)
private theorem small61 : Small 31 34 (13,10) (12,12) (11,7) := by
  apply smallPlay (13,12) (11,7) [(12,10),(14,9),(12,9)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small58
  · exact small59
  · exact small60
private theorem small62 : Small 31 33 (13,8) (12,11) (11,7) := by
  exact fromCorner 20718 (by decide +kernel)
private theorem small63 : Small 31 34 (12,9) (12,12) (11,7) := by
  apply smallPlay (12,11) (11,7) [(13,8)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small62
private theorem small64 : Small 31 35 (12,10) (12,12) (9,9) := by
  apply smallPlay (12,12) (11,7) [(13,10),(12,9)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small61
  · exact small63
private theorem small65 : Small 31 36 (11,10) (13,13) (9,9) := by
  apply smallPlay (12,12) (9,9) [(12,10),(10,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small64
  · exact small54
private theorem small66 : Small 31 37 (10,11) (13,13) (12,12) := by
  apply smallPlay (13,13) (9,9) [(10,12),(11,12),(11,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small55
  · exact small57
  · exact small65
private theorem small67 : Small 31 35 (9,12) (11,12) (6,13) := by
  apply smallSwap
  exact fromCorner 23199 (by decide +kernel)
private theorem small68 : Small 31 35 (9,11) (11,12) (6,13) := by
  apply smallSwap
  exact fromCorner 23198 (by decide +kernel)
private theorem small69 : Small 31 35 (7,11) (11,12) (6,13) := by
  apply smallSwap
  exact fromCorner 23185 (by decide +kernel)
private theorem small70 : Small 31 36 (8,12) (11,12) (12,13) := by
  apply smallPlay (11,12) (6,13) [(9,12),(9,11),(7,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small67
  · exact small68
  · exact small69
private theorem small71 : Small 31 34 (9,11) (11,12) (6,10) := by
  apply smallSwap
  exact fromCorner 22375 (by decide +kernel)
private theorem small72 : Small 31 34 (9,12) (11,12) (6,10) := by
  apply smallSwap
  exact fromCorner 22382 (by decide +kernel)
private theorem small73 : Small 31 34 (7,12) (11,12) (6,10) := by
  apply smallSwap
  exact fromCorner 22381 (by decide +kernel)
private theorem small74 : Small 31 35 (8,11) (11,12) (12,10) := by
  apply smallPlay (11,12) (6,10) [(9,11),(9,12),(7,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small71
  · exact small72
  · exact small73
private theorem small75 : Small 31 34 (8,13) (11,12) (10,12) := by
  apply smallSwap
  exact fromCorner 20628 (by decide +kernel)
private theorem small76 : Small 31 34 (8,11) (11,12) (10,12) := by
  apply smallSwap
  exact fromCorner 20577 (by decide +kernel)
private theorem small77 : Small 31 35 (9,12) (11,12) (12,10) := by
  apply smallPlay (11,12) (10,12) [(8,13),(8,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small75
  · exact small76
private theorem small78 : Small 31 34 (9,12) (11,12) (7,15) := by
  apply smallSwap
  exact fromCorner 25247 (by decide +kernel)
private theorem small79 : Small 31 34 (8,13) (11,12) (7,15) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2950 (by decide +kernel)
private theorem small80 : Small 31 34 (8,11) (11,12) (7,15) := by
  apply smallSwap
  exact fromCorner 25245 (by decide +kernel)
private theorem small81 : Small 31 34 (9,11) (11,12) (7,15) := by
  apply smallSwap
  exact fromCorner 25246 (by decide +kernel)
private theorem small82 : Small 31 35 (8,12) (11,12) (12,10) := by
  apply smallPlay (11,12) (7,15) [(9,12),(8,13),(8,11),(9,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small78
  · exact small79
  · exact small80
  · exact small81
private theorem small83 : Small 31 36 (9,11) (11,12) (12,13) := by
  apply smallPlay (11,12) (12,10) [(8,11),(9,12),(8,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small74
  · exact small77
  · exact small82
private theorem small84 : Small 31 35 (9,11) (11,12) (12,10) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 728 (by decide +kernel)
private theorem small85 : Small 31 34 (8,11) (11,12) (5,10) := by
  apply smallSwap
  exact fromCorner 25268 (by decide +kernel)
private theorem small86 : Small 31 34 (8,12) (11,12) (5,10) := by
  apply smallSwap
  exact fromCorner 25265 (by decide +kernel)
private theorem small87 : Small 31 34 (6,12) (11,12) (5,10) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 755 (by decide +kernel)
private theorem small88 : Small 31 35 (7,11) (11,12) (12,10) := by
  apply smallPlay (11,12) (5,10) [(8,11),(8,12),(6,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small85
  · exact small86
  · exact small87
private theorem small89 : Small 31 35 (7,12) (11,12) (12,10) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2880 (by decide +kernel)
private theorem small90 : Small 31 36 (8,11) (11,12) (12,13) := by
  apply smallPlay (11,12) (12,10) [(9,11),(7,11),(8,12),(9,12),(7,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact small84
  · exact small88
  · exact small82
  · exact small77
  · exact small89
private theorem small91 : Small 31 37 (9,12) (12,12) (12,13) := by
  apply smallPlay (11,12) (12,13) [(8,12),(9,11),(8,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small70
  · exact small83
  · exact small90
private theorem small92 : Small 31 34 (9,12) (11,12) (8,15) := by
  apply smallSwap
  exact fromCorner 25275 (by decide +kernel)
private theorem small93 : Small 31 34 (10,14) (11,12) (8,15) := by
  apply smallSwap
  exact fromCorner 25281 (by decide +kernel)
private theorem small94 : Small 31 35 (9,13) (11,12) (8,9) := by
  apply smallPlay (11,12) (8,15) [(9,12),(10,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small92
  · exact small93
private theorem small95 : Small 31 35 (9,11) (11,12) (8,9) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2391 (by decide +kernel)
private theorem small96 : Small 31 36 (9,12) (12,12) (8,9) := by
  apply smallPlay (11,12) (8,9) [(9,13),(9,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small94
  · exact small95
private theorem small97 : Small 31 35 (9,13) (12,12) (8,11) := by
  apply smallSwap
  exact fromCorner 20405 (by decide +kernel)
private theorem small98 : Small 31 36 (10,12) (12,12) (8,9) := by
  apply smallPlay (12,12) (8,11) [(9,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small97
private theorem small99 : Small 31 34 (12,10) (11,12) (10,11) := by
  exact fromCorner 22434 (by decide +kernel)
private theorem small100 : Small 31 34 (11,9) (11,12) (10,11) := by
  exact fromCorner 22432 (by decide +kernel)
private theorem small101 : Small 31 35 (11,10) (11,12) (8,9) := by
  apply smallPlay (11,12) (10,11) [(12,10),(11,9)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small99
  · exact small100
private theorem small102 : Small 31 36 (10,10) (12,12) (8,9) := by
  apply smallPlay (11,12) (8,9) [(11,10),(9,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small101
  · exact small95
private theorem small103 : Small 31 37 (9,11) (12,12) (12,13) := by
  apply smallPlay (12,12) (8,9) [(9,12),(10,12),(10,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small96
  · exact small98
  · exact small102
private theorem small104 : Small 31 38 (10,12) (13,13) (12,13) := by
  apply smallPlay (12,12) (12,13) [(9,12),(9,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small91
  · exact small103
private theorem small105 : Small 33 39 (10,13) (13,13) (12,14) := by
  apply smallSwap
  exact fromCorner 30016 (by decide +kernel)
private theorem small106 : Small 35 39 (9,14) (12,13) (12,15) := by
  apply smallSwap
  exact fromCorner 30034 (by decide +kernel)
private theorem small107 : Small 35 39 (9,13) (12,13) (12,15) := by
  apply smallSwap
  exact fromCorner 30032 (by decide +kernel)
private theorem small108 : Small 35 40 (10,14) (13,13) (12,15) := by
  apply smallPlay (12,13) (12,15) [(9,14),(9,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small106
  · exact small107
private theorem small109 : Small 37 40 (9,15) (12,13) (12,16) := by
  apply smallSwap
  exact fromCorner 21100 (by decide +kernel)
private theorem small110 : Small 37 40 (9,14) (12,13) (12,16) := by
  apply smallSwap
  exact fromCorner 21098 (by decide +kernel)
private theorem small111 : Small 37 41 (10,15) (13,13) (12,16) := by
  apply smallPlay (12,13) (12,16) [(9,15),(9,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small109
  · exact small110
private theorem small112 : Small 39 41 (9,16) (12,14) (12,17) := by
  apply smallSwap
  exact fromCorner 32324 (by decide +kernel)
private theorem small113 : Small 39 41 (9,15) (12,14) (12,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3403 (by decide +kernel)
private theorem small114 : Small 39 42 (10,16) (13,13) (12,17) := by
  apply smallPlay (12,14) (12,17) [(9,16),(9,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small112
  · exact small113
private theorem small115 : Small 31 35 (12,9) (12,12) (10,8) := by
  exact fromCorner 25236 (by decide +kernel)
private theorem small116 : Small 31 36 (11,10) (12,12) (13,11) := by
  apply smallPlay (12,12) (10,8) [(12,9)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small115
private theorem small117 : Small 31 36 (10,12) (13,13) (8,11) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2937 (by decide +kernel)
private theorem small118 : Small 31 35 (10,14) (13,13) (9,12) := by
  apply smallSwap
  exact fromCorner 30007 (by decide +kernel)
private theorem small119 : Small 31 36 (11,13) (13,13) (8,11) := by
  apply smallPlay (13,13) (9,12) [(10,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small118
private theorem small120 : Small 31 37 (11,12) (13,13) (10,9) := by
  apply smallPlay (13,13) (8,11) [(10,12),(11,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small117
  · exact small119
private theorem small121 : Small 31 35 (13,10) (13,13) (11,9) := by
  exact fromCorner 30014 (by decide +kernel)
private theorem small122 : Small 31 36 (12,11) (13,13) (11,8) := by
  apply smallPlay (13,13) (11,9) [(13,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small121
private theorem small123 : Small 31 35 (14,10) (13,13) (12,9) := by
  exact fromCorner 30007 (by decide +kernel)
private theorem small124 : Small 31 36 (13,11) (13,13) (11,8) := by
  apply smallPlay (13,13) (12,9) [(14,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small123
private theorem small125 : Small 31 35 (14,9) (13,12) (11,8) := by
  exact fromCorner 32986 (by decide +kernel)
private theorem small126 : Small 31 35 (14,10) (13,12) (11,8) := by
  exact fromCorner 32987 (by decide +kernel)
private theorem small127 : Small 31 35 (12,10) (13,12) (11,8) := by
  exact fromCorner 32984 (by decide +kernel)
private theorem small128 : Small 31 36 (13,9) (13,13) (11,8) := by
  apply smallPlay (13,12) (11,8) [(14,9),(14,10),(12,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small125
  · exact small126
  · exact small127
private theorem small129 : Small 31 37 (12,10) (13,13) (10,9) := by
  apply smallPlay (13,13) (11,8) [(12,11),(13,11),(13,9)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small122
  · exact small124
  · exact small128
private theorem small130 : Small 31 38 (11,11) (13,13) (13,12) := by
  apply smallPlay (13,13) (10,9) [(11,12),(12,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small120
  · exact small129
private theorem small131 : Small 33 36 (10,13) (13,13) (12,14) := by
  apply smallSwap
  exact fromCorner 30016 (by decide +kernel)
private theorem small132 : Small 33 36 (11,12) (13,13) (12,14) := by
  apply smallSwap
  exact fromCorner 30015 (by decide +kernel)
private theorem small133 : Small 33 37 (11,13) (13,13) (10,16) := by
  apply smallPlay (13,13) (12,14) [(10,13),(11,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small131
  · exact small132
private theorem small134 : Small 33 36 (11,15) (13,13) (14,16) := by
  apply smallSwap
  exact fromCorner 21104 (by decide +kernel)
private theorem small135 : Small 33 36 (11,14) (13,13) (14,16) := by
  apply smallSwap
  exact fromCorner 20683 (by decide +kernel)
private theorem small136 : Small 33 37 (12,15) (13,13) (10,16) := by
  apply smallPlay (13,13) (14,16) [(11,15),(11,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small134
  · exact small135
private theorem small137 : Small 33 38 (11,14) (13,13) (10,10) := by
  apply smallPlay (13,13) (10,16) [(11,13),(12,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small133
  · exact small136
private theorem small138 : Small 33 37 (10,13) (13,13) (9,11) := by
  apply smallSwap
  exact fromCorner 30014 (by decide +kernel)
private theorem small139 : Small 33 38 (11,12) (13,13) (10,10) := by
  apply smallPlay (13,13) (9,11) [(10,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small138
private theorem small140 : Small 33 39 (11,13) (14,14) (10,10) := by
  apply smallPlay (13,13) (10,10) [(11,14),(11,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small137
  · exact small139
private theorem small141 : Small 33 36 (11,16) (13,15) (10,12) := by
  apply smallSwap
  exact fromCorner 33135 (by decide +kernel)
private theorem small142 : Small 33 36 (11,14) (13,15) (10,12) := by
  apply smallSwap
  exact fromCorner 33132 (by decide +kernel)
private theorem small143 : Small 33 37 (11,15) (13,14) (10,12) := by
  apply smallPlay (13,15) (10,12) [(11,16),(11,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small141
  · exact small142
private theorem small144 : Small 33 38 (11,14) (14,14) (10,12) := by
  apply smallPlay (13,14) (10,12) [(11,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small143
private theorem small145 : Small 33 39 (12,13) (14,14) (10,10) := by
  apply smallPlay (14,14) (10,12) [(11,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small144
private theorem small146 : Small 33 36 (13,11) (14,13) (12,8) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2404 (by decide +kernel)
private theorem small147 : Small 33 36 (15,10) (14,13) (12,8) := by
  exact fromCorner 33197 (by decide +kernel)
private theorem small148 : Small 33 36 (13,10) (14,13) (12,8) := by
  exact fromCorner 33192 (by decide +kernel)
private theorem small149 : Small 33 37 (14,11) (13,13) (12,8) := by
  apply smallPlay (14,13) (12,8) [(13,11),(15,10),(13,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small146
  · exact small147
  · exact small148
private theorem small150 : Small 33 36 (14,9) (13,12) (12,8) := by
  exact fromCorner 22528 (by decide +kernel)
private theorem small151 : Small 33 37 (13,10) (13,13) (12,8) := by
  apply smallPlay (13,12) (12,8) [(14,9)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small150
private theorem small152 : Small 33 38 (13,11) (13,13) (10,10) := by
  apply smallPlay (13,13) (12,8) [(14,11),(13,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small149
  · exact small151
private theorem small153 : Small 33 39 (12,11) (14,14) (10,10) := by
  apply smallPlay (13,13) (10,10) [(13,11),(11,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small152
  · exact small139
private theorem small154 : Small 33 40 (11,12) (14,14) (13,13) := by
  apply smallPlay (14,14) (10,10) [(11,13),(12,13),(12,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small140
  · exact small145
  · exact small153
private theorem small155 : Small 33 38 (10,13) (13,14) (8,12) := by
  apply smallSwap
  exact fromCorner 33192 (by decide +kernel)
private theorem small156 : Small 33 38 (11,14) (13,14) (8,12) := by
  apply smallSwap
  exact fromCorner 33190 (by decide +kernel)
private theorem small157 : Small 33 39 (11,13) (14,14) (8,12) := by
  apply smallPlay (13,14) (8,12) [(10,13),(11,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small155
  · exact small156
private theorem small158 : Small 33 38 (11,13) (13,14) (8,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2404 (by decide +kernel)
private theorem small159 : Small 33 38 (10,15) (13,14) (8,12) := by
  apply smallSwap
  exact fromCorner 33197 (by decide +kernel)
private theorem small160 : Small 33 39 (11,14) (14,14) (8,12) := by
  apply smallPlay (13,14) (8,12) [(11,13),(10,15),(10,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small158
  · exact small159
  · exact small155
private theorem small161 : Small 33 38 (9,15) (13,14) (8,12) := by
  apply smallSwap
  exact fromCorner 33196 (by decide +kernel)
private theorem small162 : Small 33 39 (9,14) (14,14) (8,12) := by
  apply smallPlay (13,14) (8,12) [(9,15),(10,15),(10,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small161
  · exact small159
  · exact small155
private theorem small163 : Small 33 40 (10,13) (14,14) (13,12) := by
  apply smallPlay (14,14) (8,12) [(11,13),(11,14),(9,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small157
  · exact small160
  · exact small162
private theorem small164 : Small 33 38 (10,14) (13,15) (14,13) := by
  apply smallSwap
  exact fromLibrary NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1661 (by decide +kernel)
private theorem small165 : Small 33 38 (11,15) (13,15) (14,13) := by
  apply smallSwap
  exact fromCorner 33285 (by decide +kernel)
private theorem small166 : Small 33 38 (10,15) (13,15) (14,13) := by
  apply smallSwap
  exact fromLibrary NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1665 (by decide +kernel)
private theorem small167 : Small 33 39 (11,14) (14,14) (14,13) := by
  apply smallPlay (13,15) (14,13) [(10,14),(11,15),(10,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small164
  · exact small165
  · exact small166
private theorem small168 : Small 33 38 (11,14) (13,15) (14,13) := by
  apply smallSwap
  exact fromCorner 33287 (by decide +kernel)
private theorem small169 : Small 33 38 (10,16) (13,15) (14,13) := by
  apply smallSwap
  exact fromCorner 33288 (by decide +kernel)
private theorem small170 : Small 33 39 (11,15) (14,14) (14,13) := by
  apply smallPlay (13,15) (14,13) [(10,15),(11,14),(10,16),(10,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small166
  · exact small168
  · exact small169
  · exact small164
private theorem small171 : Small 33 40 (12,14) (14,14) (13,12) := by
  apply smallPlay (14,14) (14,13) [(11,14),(11,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small167
  · exact small170
private theorem small172 : Small 33 38 (10,14) (12,14) (13,12) := by
  apply smallSwap
  exact fromCorner 32424 (by decide +kernel)
private theorem small173 : Small 33 38 (8,14) (12,14) (13,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 930 (by decide +kernel)
private theorem small174 : Small 33 38 (9,15) (12,14) (13,12) := by
  apply smallSwap
  exact fromCorner 32444 (by decide +kernel)
private theorem small175 : Small 33 38 (9,13) (12,14) (13,12) := by
  apply smallSwap
  exact fromLibrary NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1661 (by decide +kernel)
private theorem small176 : Small 33 38 (10,13) (12,14) (13,12) := by
  apply smallSwap
  exact fromCorner 32443 (by decide +kernel)
private theorem small177 : Small 33 38 (8,15) (12,14) (13,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 945 (by decide +kernel)
private theorem small178 : Small 33 38 (8,13) (12,14) (13,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 929 (by decide +kernel)
private theorem small179 : Small 33 39 (9,14) (13,15) (13,12) := by
  apply smallPlay (12,14) (13,12) [(10,14),(8,14),(9,15),(9,13),(10,13),(8,15),(8,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact small172
  · exact small173
  · exact small174
  · exact small175
  · exact small176
  · exact small177
  · exact small178
private theorem small180 : Small 33 39 (10,13) (13,15) (13,12) := by
  apply smallSwap
  exact fromCorner 32425 (by decide +kernel)
private theorem small181 : Small 33 38 (10,14) (13,15) (9,16) := by
  apply smallSwap
  exact fromLibrary NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 776 (by decide +kernel)
private theorem small182 : Small 33 39 (11,15) (13,15) (13,12) := by
  apply smallPlay (13,15) (9,16) [(10,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small181
private theorem small183 : Small 33 38 (10,13) (12,15) (13,12) := by
  apply smallSwap
  exact fromCorner 32635 (by decide +kernel)
private theorem small184 : Small 33 38 (10,14) (12,15) (13,12) := by
  apply smallSwap
  exact fromCorner 32636 (by decide +kernel)
private theorem small185 : Small 33 39 (11,13) (13,15) (13,12) := by
  apply smallPlay (12,15) (13,12) [(10,13),(10,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small183
  · exact small184
private theorem small186 : Small 33 38 (9,14) (13,15) (8,17) := by
  apply smallSwap
  exact fromCorner 32281 (by decide +kernel)
private theorem small187 : Small 33 38 (10,16) (13,15) (8,17) := by
  apply smallSwap
  exact fromCorner 32319 (by decide +kernel)
private theorem small188 : Small 33 38 (10,14) (13,15) (8,17) := by
  apply smallSwap
  exact fromCorner 32285 (by decide +kernel)
private theorem small189 : Small 33 39 (9,15) (13,15) (13,12) := by
  apply smallPlay (13,15) (8,17) [(9,14),(10,16),(10,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small186
  · exact small187
  · exact small188
private theorem small190 : Small 33 38 (10,13) (13,15) (7,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1930 (by decide +kernel)
private theorem small191 : Small 33 38 (10,14) (13,15) (7,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1764 (by decide +kernel)
private theorem small192 : Small 33 38 (8,14) (13,15) (7,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1931 (by decide +kernel)
private theorem small193 : Small 33 39 (9,13) (13,15) (13,12) := by
  apply smallPlay (13,15) (7,12) [(10,13),(10,14),(8,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small190
  · exact small191
  · exact small192
private theorem small194 : Small 33 40 (10,14) (14,14) (13,12) := by
  apply smallPlay (13,15) (13,12) [(9,14),(10,13),(11,15),(11,13),(9,15),(9,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact small179
  · exact small180
  · exact small182
  · exact small185
  · exact small189
  · exact small193
private theorem small195 : Small 33 41 (11,13) (14,14) (13,14) := by
  apply smallPlay (14,14) (13,12) [(10,13),(12,14),(10,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small163
  · exact small171
  · exact small194
private theorem small196 : Small 35 42 (11,14) (14,14) (13,15) := by
  apply smallSwap
  exact fromCorner 33634 (by decide +kernel)
private theorem small197 : Small 37 42 (10,15) (13,13) (13,16) := by
  apply smallSwap
  exact fromCorner 23269 (by decide +kernel)
private theorem small198 : Small 37 42 (10,14) (13,13) (13,16) := by
  apply smallSwap
  exact fromCorner 23126 (by decide +kernel)
private theorem small199 : Small 37 43 (11,15) (14,14) (13,16) := by
  apply smallPlay (13,13) (13,16) [(10,15),(10,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small197
  · exact small198
private theorem small200 : Small 39 43 (10,16) (13,14) (13,17) := by
  apply smallSwap
  exact fromCorner 33215 (by decide +kernel)
private theorem small201 : Small 39 43 (10,15) (13,14) (13,17) := by
  apply smallSwap
  exact fromCorner 33214 (by decide +kernel)
private theorem small202 : Small 39 44 (11,16) (14,14) (13,17) := by
  apply smallPlay (13,14) (13,17) [(10,16),(10,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small200
  · exact small201
private theorem small203 : Small 33 36 (13,9) (12,12) (11,8) := by
  exact fromCorner 20405 (by decide +kernel)
private theorem small204 : Small 33 37 (12,10) (12,12) (14,11) := by
  apply smallPlay (12,12) (11,8) [(13,9)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small203
private theorem small205 : Small 33 39 (12,11) (13,13) (14,12) := by
  exact fromCorner 30015 (by decide +kernel)
private theorem small206 : Small 33 39 (11,13) (14,14) (9,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2937 (by decide +kernel)
private theorem small207 : Small 33 38 (11,15) (14,14) (10,13) := by
  apply smallSwap
  exact fromCorner 33628 (by decide +kernel)
private theorem small208 : Small 33 39 (12,14) (14,14) (9,12) := by
  apply smallPlay (14,14) (10,13) [(11,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small207
private theorem small209 : Small 33 40 (12,13) (14,14) (11,10) := by
  apply smallPlay (14,14) (9,12) [(11,13),(12,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small206
  · exact small208
private theorem small210 : Small 33 37 (14,11) (14,13) (17,10) := by
  exact fromCorner 33212 (by decide +kernel)
private theorem small211 : Small 33 37 (16,12) (14,13) (17,10) := by
  exact fromCorner 33217 (by decide +kernel)
private theorem small212 : Small 33 38 (15,11) (14,13) (11,10) := by
  apply smallPlay (14,13) (17,10) [(14,11),(16,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small210
  · exact small211
private theorem small213 : Small 33 37 (14,10) (14,13) (12,9) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 727 (by decide +kernel)
private theorem small214 : Small 33 38 (13,11) (14,13) (11,10) := by
  apply smallPlay (14,13) (12,9) [(14,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small213
private theorem small215 : Small 33 39 (14,11) (13,13) (11,10) := by
  apply smallPlay (14,13) (11,10) [(15,11),(13,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small212
  · exact small214
private theorem small216 : Small 33 40 (13,11) (14,14) (11,10) := by
  apply smallPlay (13,13) (11,10) [(14,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small215
private theorem small217 : Small 33 41 (12,12) (14,14) (14,13) := by
  apply smallPlay (14,14) (11,10) [(12,13),(13,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small209
  · exact small216
private theorem small218 : Small 35 40 (11,14) (14,14) (10,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3429 (by decide +kernel)
private theorem small219 : Small 35 41 (12,13) (14,14) (14,12) := by
  apply smallPlay (14,14) (10,12) [(11,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small218
private theorem small220 : Small 35 40 (11,13) (14,14) (8,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2864 (by decide +kernel)
private theorem small221 : Small 35 40 (11,14) (14,14) (8,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2408 (by decide +kernel)
private theorem small222 : Small 35 40 (9,14) (14,14) (8,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2865 (by decide +kernel)
private theorem small223 : Small 35 41 (10,13) (14,14) (14,12) := by
  apply smallPlay (14,14) (8,12) [(11,13),(11,14),(9,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small220
  · exact small221
  · exact small222
private theorem small224 : Small 35 40 (10,14) (13,14) (14,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 715 (by decide +kernel)
private theorem small225 : Small 35 40 (11,13) (13,14) (14,12) := by
  apply smallSwap
  exact fromCorner 33204 (by decide +kernel)
private theorem small226 : Small 35 40 (10,15) (13,14) (14,12) := by
  apply smallSwap
  exact fromCorner 33207 (by decide +kernel)
private theorem small227 : Small 35 40 (10,13) (13,14) (14,12) := by
  apply smallSwap
  exact fromCorner 33191 (by decide +kernel)
private theorem small228 : Small 35 41 (11,14) (14,14) (14,12) := by
  apply smallPlay (13,14) (14,12) [(10,14),(11,13),(10,15),(10,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small224
  · exact small225
  · exact small226
  · exact small227
private theorem small229 : Small 35 41 (10,14) (14,14) (14,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1116 (by decide +kernel)
private theorem small230 : Small 35 42 (11,13) (15,15) (14,12) := by
  apply smallPlay (14,14) (14,12) [(12,13),(10,13),(11,14),(10,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small219
  · exact small223
  · exact small228
  · exact small229
private theorem small231 : Small 35 40 (11,15) (14,16) (14,14) := by
  apply smallSwap
  exact fromCorner 33332 (by decide +kernel)
private theorem small232 : Small 35 40 (11,16) (14,16) (14,14) := by
  apply smallSwap
  exact fromCorner 33333 (by decide +kernel)
private theorem small233 : Small 35 41 (12,15) (14,16) (14,12) := by
  apply smallPlay (14,16) (14,14) [(11,15),(11,16)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small231
  · exact small232
private theorem small234 : Small 35 40 (11,13) (14,15) (14,12) := by
  apply smallSwap
  exact fromCorner 33200 (by decide +kernel)
private theorem small235 : Small 35 40 (11,14) (14,15) (14,12) := by
  apply smallSwap
  exact fromCorner 33208 (by decide +kernel)
private theorem small236 : Small 35 41 (12,13) (14,16) (14,12) := by
  apply smallPlay (14,15) (14,12) [(11,13),(11,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small234
  · exact small235
private theorem small237 : Small 35 42 (13,14) (15,15) (14,12) := by
  apply smallPlay (14,16) (14,12) [(12,15),(12,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small233
  · exact small236
private theorem small238 : Small 35 40 (11,14) (13,14) (14,12) := by
  apply smallSwap
  exact fromCorner 33199 (by decide +kernel)
private theorem small239 : Small 35 41 (11,13) (14,14) (14,12) := by
  apply smallPlay (13,14) (14,12) [(10,13),(11,14),(10,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small227
  · exact small238
  · exact small224
private theorem small240 : Small 35 40 (12,16) (14,15) (14,12) := by
  apply smallSwap
  exact fromCorner 33222 (by decide +kernel)
private theorem small241 : Small 35 40 (11,16) (14,15) (14,12) := by
  apply smallSwap
  exact fromCorner 33220 (by decide +kernel)
private theorem small242 : Small 35 41 (12,15) (14,14) (14,12) := by
  apply smallPlay (14,15) (14,12) [(12,16),(11,16),(11,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small240
  · exact small241
  · exact small235
private theorem small243 : Small 35 40 (10,14) (14,14) (9,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2941 (by decide +kernel)
private theorem small244 : Small 35 40 (11,16) (14,14) (9,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2952 (by decide +kernel)
private theorem small245 : Small 35 40 (11,14) (14,14) (9,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3308 (by decide +kernel)
private theorem small246 : Small 35 41 (10,15) (14,14) (14,12) := by
  apply smallPlay (14,14) (9,17) [(10,14),(11,16),(11,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small243
  · exact small244
  · exact small245
private theorem small247 : Small 35 42 (11,14) (15,15) (14,12) := by
  apply smallPlay (14,14) (14,12) [(10,14),(11,13),(12,15),(12,13),(10,15),(10,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact small229
  · exact small239
  · exact small242
  · exact small219
  · exact small246
  · exact small223
private theorem small248 : Small 35 43 (12,13) (15,15) (14,14) := by
  apply smallPlay (15,15) (14,12) [(11,13),(13,14),(11,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small230
  · exact small237
  · exact small247
private theorem small249 : Small 35 40 (10,14) (12,13) (7,15) := by
  apply smallSwap
  exact fromCorner 25283 (by decide +kernel)
private theorem small250 : Small 35 40 (10,13) (12,13) (7,15) := by
  apply smallSwap
  exact fromCorner 25273 (by decide +kernel)
private theorem small251 : Small 35 40 (8,13) (12,13) (7,15) := by
  apply smallSwap
  exact fromCorner 25262 (by decide +kernel)
private theorem small252 : Small 35 41 (9,14) (12,13) (14,15) := by
  apply smallPlay (12,13) (7,15) [(10,14),(10,13),(8,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small249
  · exact small250
  · exact small251
private theorem small253 : Small 35 40 (9,13) (12,13) (10,15) := by
  apply smallSwap
  exact fromCorner 25272 (by decide +kernel)
private theorem small254 : Small 35 40 (9,12) (12,13) (10,15) := by
  apply smallSwap
  exact fromCorner 25271 (by decide +kernel)
private theorem small255 : Small 35 41 (10,13) (12,13) (14,15) := by
  apply smallPlay (12,13) (10,15) [(9,13),(9,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small253
  · exact small254
private theorem small256 : Small 35 40 (9,14) (12,13) (7,15) := by
  apply smallSwap
  exact fromCorner 25274 (by decide +kernel)
private theorem small257 : Small 35 40 (9,12) (12,13) (7,15) := by
  apply smallSwap
  exact fromCorner 25261 (by decide +kernel)
private theorem small258 : Small 35 40 (8,12) (12,13) (7,15) := by
  apply smallSwap
  exact fromCorner 25257 (by decide +kernel)
private theorem small259 : Small 35 41 (9,13) (12,13) (14,15) := by
  apply smallPlay (12,13) (7,15) [(10,13),(8,13),(9,14),(9,12),(10,14),(8,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact small250
  · exact small251
  · exact small256
  · exact small257
  · exact small249
  · exact small258
private theorem small260 : Small 35 42 (10,14) (13,14) (14,15) := by
  apply smallPlay (12,13) (14,15) [(9,14),(10,13),(9,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small252
  · exact small255
  · exact small259
private theorem small261 : Small 35 41 (10,13) (13,14) (14,12) := by
  apply smallSwap
  exact fromCorner 33191 (by decide +kernel)
private theorem small262 : Small 35 41 (11,14) (13,14) (14,12) := by
  apply smallSwap
  exact fromCorner 33199 (by decide +kernel)
private theorem small263 : Small 35 41 (10,14) (13,14) (14,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 715 (by decide +kernel)
private theorem small264 : Small 35 42 (11,13) (13,14) (14,15) := by
  apply smallPlay (13,14) (14,12) [(10,13),(11,14),(10,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small261
  · exact small262
  · exact small263
private theorem small265 : Small 35 42 (10,13) (13,14) (14,15) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3491 (by decide +kernel)
private theorem small266 : Small 35 43 (11,14) (14,14) (14,15) := by
  apply smallPlay (13,14) (14,15) [(10,14),(11,13),(10,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small260
  · exact small264
  · exact small265
private theorem small267 : Small 35 40 (10,14) (13,14) (9,11) := by
  apply smallSwap
  exact fromCorner 33160 (by decide +kernel)
private theorem small268 : Small 35 40 (11,14) (13,14) (9,11) := by
  apply smallSwap
  exact fromCorner 33161 (by decide +kernel)
private theorem small269 : Small 35 40 (11,12) (13,14) (9,11) := by
  apply smallSwap
  exact fromCorner 33157 (by decide +kernel)
private theorem small270 : Small 35 41 (10,13) (13,14) (9,15) := by
  apply smallPlay (13,14) (9,11) [(10,14),(11,14),(11,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small267
  · exact small268
  · exact small269
private theorem small271 : Small 35 42 (11,14) (13,14) (14,15) := by
  apply smallPlay (13,14) (9,15) [(10,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small270
private theorem small272 : Small 35 40 (11,12) (12,14) (14,11) := by
  apply smallSwap
  exact fromCorner 32689 (by decide +kernel)
private theorem small273 : Small 35 41 (12,12) (13,14) (14,11) := by
  apply smallPlay (12,14) (14,11) [(11,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small272
private theorem small274 : Small 35 40 (11,12) (13,14) (8,11) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1149 (by decide +kernel)
private theorem small275 : Small 35 40 (11,13) (13,14) (8,11) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1150 (by decide +kernel)
private theorem small276 : Small 35 40 (9,13) (13,14) (8,11) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 844 (by decide +kernel)
private theorem small277 : Small 35 41 (10,12) (13,14) (14,11) := by
  apply smallPlay (13,14) (8,11) [(11,12),(11,13),(9,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small274
  · exact small275
  · exact small276
private theorem small278 : Small 35 40 (11,14) (13,14) (12,11) := by
  apply smallSwap
  exact fromCorner 31843 (by decide +kernel)
private theorem small279 : Small 35 40 (10,14) (13,14) (12,11) := by
  apply smallSwap
  exact fromCorner 31842 (by decide +kernel)
private theorem small280 : Small 35 40 (10,12) (13,14) (12,11) := by
  apply smallSwap
  exact fromCorner 31838 (by decide +kernel)
private theorem small281 : Small 35 41 (11,13) (13,14) (14,11) := by
  apply smallPlay (13,14) (12,11) [(11,14),(10,14),(10,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small278
  · exact small279
  · exact small280
private theorem small282 : Small 35 41 (10,13) (13,14) (14,11) := by
  apply smallPlay (13,14) (9,11) [(10,14),(11,14),(11,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small267
  · exact small268
  · exact small269
private theorem small283 : Small 35 42 (11,12) (13,14) (14,15) := by
  apply smallPlay (13,14) (14,11) [(12,12),(10,12),(11,13),(10,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small273
  · exact small277
  · exact small281
  · exact small282
private theorem small284 : Small 35 40 (10,12) (13,14) (13,11) := by
  apply smallSwap
  exact fromCorner 32990 (by decide +kernel)
private theorem small285 : Small 35 40 (10,13) (13,14) (13,11) := by
  apply smallSwap
  exact fromCorner 32998 (by decide +kernel)
private theorem small286 : Small 35 41 (11,12) (13,14) (14,11) := by
  apply smallPlay (13,14) (13,11) [(10,12),(10,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small284
  · exact small285
private theorem small287 : Small 35 42 (12,12) (13,14) (14,15) := by
  apply smallPlay (13,14) (14,11) [(11,12),(11,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small286
  · exact small281
private theorem small288 : Small 35 41 (9,12) (13,14) (14,11) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3338 (by decide +kernel)
private theorem small289 : Small 35 41 (9,13) (13,14) (14,11) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3339 (by decide +kernel)
private theorem small290 : Small 35 42 (10,12) (13,14) (14,15) := by
  apply smallPlay (13,14) (14,11) [(11,12),(9,12),(10,13),(11,13),(9,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact small286
  · exact small288
  · exact small282
  · exact small281
  · exact small289
private theorem small291 : Small 35 43 (11,13) (14,14) (14,15) := by
  apply smallPlay (13,14) (14,15) [(10,13),(11,14),(11,12),(12,12),(10,14),(10,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact small265
  · exact small271
  · exact small283
  · exact small287
  · exact small260
  · exact small290
private theorem small292 : Small 35 44 (12,14) (15,15) (14,15) := by
  apply smallPlay (14,14) (14,15) [(11,14),(11,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small266
  · exact small291
private theorem small293 : Small 37 44 (11,15) (14,15) (14,16) := by
  apply smallSwap
  exact fromCorner 33165 (by decide +kernel)
private theorem small294 : Small 37 44 (11,14) (14,15) (14,16) := by
  apply smallSwap
  exact fromCorner 33164 (by decide +kernel)
private theorem small295 : Small 37 45 (12,15) (15,15) (14,16) := by
  apply smallPlay (14,15) (14,16) [(11,15),(11,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small293
  · exact small294
private theorem small296 : Small 39 45 (11,16) (14,14) (14,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2290 (by decide +kernel)
private theorem small297 : Small 39 45 (11,15) (14,14) (14,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2288 (by decide +kernel)
private theorem small298 : Small 39 46 (12,16) (15,15) (14,17) := by
  apply smallPlay (14,14) (14,17) [(11,16),(11,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small296
  · exact small297
private theorem small299 : Small 35 37 (14,9) (11,11) (15,11) := by
  exact fromCorner 22185 (by decide +kernel)
private theorem small300 : Small 35 37 (12,9) (11,11) (15,11) := by
  exact fromCorner 22184 (by decide +kernel)
private theorem small301 : Small 35 38 (13,10) (12,12) (15,11) := by
  apply smallPlay (11,11) (15,11) [(14,9),(12,9)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small299
  · exact small300
private theorem small302 : Small 35 39 (14,10) (13,13) (12,9) := by
  exact fromCorner 30007 (by decide +kernel)
private theorem small303 : Small 35 40 (13,11) (13,13) (15,12) := by
  apply smallPlay (13,13) (12,9) [(14,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small302
private theorem small304 : Small 35 42 (13,12) (14,14) (15,13) := by
  exact fromCorner 33633 (by decide +kernel)
private theorem small305 : Small 35 40 (13,11) (14,13) (12,14) := by
  exact fromCorner 33204 (by decide +kernel)
private theorem small306 : Small 35 40 (14,10) (14,13) (12,14) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 715 (by decide +kernel)
private theorem small307 : Small 35 40 (15,10) (14,13) (12,14) := by
  exact fromCorner 33207 (by decide +kernel)
private theorem small308 : Small 35 40 (13,10) (14,13) (12,14) := by
  exact fromCorner 33191 (by decide +kernel)
private theorem small309 : Small 35 41 (14,11) (14,14) (12,14) := by
  apply smallPlay (14,13) (12,14) [(13,11),(14,10),(15,10),(13,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small305
  · exact small306
  · exact small307
  · exact small308
private theorem small310 : Small 35 40 (14,11) (14,14) (12,10) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3429 (by decide +kernel)
private theorem small311 : Small 35 41 (13,12) (14,14) (12,14) := by
  apply smallPlay (14,14) (12,10) [(14,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small310
private theorem small312 : Small 35 40 (13,11) (14,14) (12,8) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2864 (by decide +kernel)
private theorem small313 : Small 35 40 (14,11) (14,14) (12,8) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2408 (by decide +kernel)
private theorem small314 : Small 35 40 (14,9) (14,14) (12,8) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2865 (by decide +kernel)
private theorem small315 : Small 35 41 (13,10) (14,14) (12,14) := by
  apply smallPlay (14,14) (12,8) [(13,11),(14,11),(14,9)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small312
  · exact small313
  · exact small314
private theorem small316 : Small 35 41 (14,10) (14,14) (12,14) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1116 (by decide +kernel)
private theorem small317 : Small 35 42 (13,11) (15,15) (12,14) := by
  apply smallPlay (14,14) (12,14) [(14,11),(13,12),(13,10),(14,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small309
  · exact small311
  · exact small315
  · exact small316
private theorem small318 : Small 35 40 (15,11) (16,14) (14,14) := by
  exact fromCorner 33332 (by decide +kernel)
private theorem small319 : Small 35 40 (16,11) (16,14) (14,14) := by
  exact fromCorner 33333 (by decide +kernel)
private theorem small320 : Small 35 41 (15,12) (16,14) (12,14) := by
  apply smallPlay (16,14) (14,14) [(15,11),(16,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small318
  · exact small319
private theorem small321 : Small 35 40 (13,11) (15,14) (12,14) := by
  exact fromCorner 33200 (by decide +kernel)
private theorem small322 : Small 35 40 (14,11) (15,14) (12,14) := by
  exact fromCorner 33208 (by decide +kernel)
private theorem small323 : Small 35 41 (13,12) (16,14) (12,14) := by
  apply smallPlay (15,14) (12,14) [(13,11),(14,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small321
  · exact small322
private theorem small324 : Small 35 42 (14,13) (15,15) (12,14) := by
  apply smallPlay (16,14) (12,14) [(15,12),(13,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small320
  · exact small323
private theorem small325 : Small 35 40 (14,11) (14,13) (12,14) := by
  exact fromCorner 33199 (by decide +kernel)
private theorem small326 : Small 35 41 (13,11) (14,14) (12,14) := by
  apply smallPlay (14,13) (12,14) [(14,11),(13,10),(14,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small325
  · exact small308
  · exact small306
private theorem small327 : Small 35 40 (16,12) (15,14) (12,14) := by
  exact fromCorner 33222 (by decide +kernel)
private theorem small328 : Small 35 40 (16,11) (15,14) (12,14) := by
  exact fromCorner 33220 (by decide +kernel)
private theorem small329 : Small 35 41 (15,12) (14,14) (12,14) := by
  apply smallPlay (15,14) (12,14) [(16,12),(16,11),(14,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small327
  · exact small328
  · exact small322
private theorem small330 : Small 35 40 (14,10) (14,14) (17,9) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2941 (by decide +kernel)
private theorem small331 : Small 35 40 (16,11) (14,14) (17,9) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2952 (by decide +kernel)
private theorem small332 : Small 35 40 (14,11) (14,14) (17,9) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3308 (by decide +kernel)
private theorem small333 : Small 35 41 (15,10) (14,14) (12,14) := by
  apply smallPlay (14,14) (17,9) [(14,10),(16,11),(14,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small330
  · exact small331
  · exact small332
private theorem small334 : Small 35 42 (14,11) (15,15) (12,14) := by
  apply smallPlay (14,14) (12,14) [(13,11),(14,10),(15,12),(15,10),(13,12),(13,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact small326
  · exact small316
  · exact small329
  · exact small333
  · exact small311
  · exact small315
private theorem small335 : Small 35 43 (13,12) (15,15) (14,14) := by
  apply smallPlay (15,15) (12,14) [(13,11),(14,13),(14,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small317
  · exact small324
  · exact small334
private theorem small336 : Small 35 44 (13,13) (15,15) (15,14) := by
  apply smallPlay (15,15) (14,14) [(12,13),(13,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small248
  · exact small335
private theorem small337 : Small 37 44 (13,14) (15,15) (15,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1929 (by decide +kernel)
private theorem small338 : Small 37 44 (11,14) (15,15) (15,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1923 (by decide +kernel)
private theorem small339 : Small 37 44 (12,15) (15,15) (15,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2666 (by decide +kernel)
private theorem small340 : Small 37 44 (11,15) (15,15) (15,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1116 (by decide +kernel)
private theorem small341 : Small 37 45 (12,14) (16,16) (15,13) := by
  apply smallPlay (15,15) (15,13) [(13,14),(11,14),(12,15),(11,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small337
  · exact small338
  · exact small339
  · exact small340
private theorem small342 : Small 37 43 (12,16) (15,17) (15,15) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 491 (by decide +kernel)
private theorem small343 : Small 37 43 (12,17) (15,17) (15,15) := by
  apply smallSwap
  exact fromLibrary NarrowHandoff.West.turn NarrowHandoff.West.nTurn NarrowHandoff.West.turns_checked 1670 (by decide +kernel)
private theorem small344 : Small 37 44 (13,16) (15,17) (15,13) := by
  apply smallPlay (15,17) (15,15) [(12,16),(12,17)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small342
  · exact small343
private theorem small345 : Small 37 44 (13,14) (15,17) (15,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2928 (by decide +kernel)
private theorem small346 : Small 37 45 (14,15) (16,16) (15,13) := by
  apply smallPlay (15,17) (15,13) [(13,16),(13,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small344
  · exact small345
private theorem small347 : Small 37 44 (12,14) (15,15) (15,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2077 (by decide +kernel)
private theorem small348 : Small 37 43 (12,15) (15,15) (11,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1773 (by decide +kernel)
private theorem small349 : Small 37 44 (13,16) (15,15) (15,13) := by
  apply smallPlay (15,15) (11,17) [(12,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small348
private theorem small350 : Small 37 43 (11,15) (15,15) (10,18) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2941 (by decide +kernel)
private theorem small351 : Small 37 43 (12,17) (15,15) (10,18) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2952 (by decide +kernel)
private theorem small352 : Small 37 43 (12,15) (15,15) (10,18) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2951 (by decide +kernel)
private theorem small353 : Small 37 44 (11,16) (15,15) (15,13) := by
  apply smallPlay (15,15) (10,18) [(11,15),(12,17),(12,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small350
  · exact small351
  · exact small352
private theorem small354 : Small 37 45 (12,15) (16,16) (15,13) := by
  apply smallPlay (15,15) (15,13) [(11,15),(12,14),(13,16),(13,14),(11,16),(11,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact small340
  · exact small347
  · exact small349
  · exact small337
  · exact small353
  · exact small338
private theorem small355 : Small 37 46 (13,14) (16,16) (15,15) := by
  apply smallPlay (16,16) (15,13) [(12,14),(14,15),(12,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small341
  · exact small346
  · exact small354
private theorem small356 : Small 37 45 (11,15) (14,14) (15,16) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3488 (by decide +kernel)
private theorem small357 : Small 37 44 (12,15) (14,14) (11,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2372 (by decide +kernel)
private theorem small358 : Small 37 45 (12,14) (14,14) (15,16) := by
  apply smallPlay (14,14) (11,12) [(12,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small357
private theorem small359 : Small 37 43 (11,15) (14,14) (10,13) := by
  apply smallSwap
  exact fromCorner 33628 (by decide +kernel)
private theorem small360 : Small 37 44 (12,14) (14,14) (11,12) := by
  apply smallPlay (14,14) (10,13) [(11,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small359
private theorem small361 : Small 37 43 (10,15) (14,14) (9,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2939 (by decide +kernel)
private theorem small362 : Small 37 43 (11,15) (14,14) (9,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2940 (by decide +kernel)
private theorem small363 : Small 37 43 (11,13) (14,14) (9,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2937 (by decide +kernel)
private theorem small364 : Small 37 44 (10,14) (14,14) (11,12) := by
  apply smallPlay (14,14) (9,12) [(10,15),(11,15),(11,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small361
  · exact small362
  · exact small363
private theorem small365 : Small 37 43 (9,15) (14,14) (8,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1320 (by decide +kernel)
private theorem small366 : Small 37 43 (10,16) (14,14) (8,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1374 (by decide +kernel)
private theorem small367 : Small 37 43 (11,16) (14,14) (8,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1378 (by decide +kernel)
private theorem small368 : Small 37 43 (11,14) (14,14) (8,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2408 (by decide +kernel)
private theorem small369 : Small 37 43 (9,16) (14,14) (8,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1342 (by decide +kernel)
private theorem small370 : Small 37 43 (9,14) (14,14) (8,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2865 (by decide +kernel)
private theorem small371 : Small 37 44 (10,15) (14,14) (11,12) := by
  apply smallPlay (14,14) (8,12) [(9,15),(10,16),(11,16),(11,14),(9,16),(9,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact small365
  · exact small366
  · exact small367
  · exact small368
  · exact small369
  · exact small370
private theorem small372 : Small 37 45 (11,14) (14,14) (15,16) := by
  apply smallPlay (14,14) (11,12) [(12,14),(10,14),(12,15),(10,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small360
  · exact small364
  · exact small357
  · exact small371
private theorem small373 : Small 37 46 (12,15) (15,15) (15,16) := by
  apply smallPlay (14,14) (15,16) [(11,15),(12,14),(11,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small356
  · exact small358
  · exact small372
private theorem small374 : Small 37 43 (12,15) (14,15) (11,18) := by
  apply smallSwap
  exact fromCorner 31848 (by decide +kernel)
private theorem small375 : Small 37 43 (13,17) (14,15) (11,18) := by
  apply smallSwap
  exact fromCorner 31959 (by decide +kernel)
private theorem small376 : Small 37 44 (12,16) (14,15) (11,12) := by
  apply smallPlay (14,15) (11,18) [(12,15),(13,17)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small374
  · exact small375
private theorem small377 : Small 37 44 (12,14) (14,15) (11,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2391 (by decide +kernel)
private theorem small378 : Small 37 45 (12,15) (15,15) (11,12) := by
  apply smallPlay (14,15) (11,12) [(12,16),(12,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small376
  · exact small377
private theorem small379 : Small 37 44 (12,16) (15,15) (11,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3415 (by decide +kernel)
private theorem small380 : Small 37 45 (13,15) (15,15) (11,12) := by
  apply smallPlay (15,15) (11,14) [(12,16)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small379
private theorem small381 : Small 37 44 (12,14) (15,14) (11,12) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2989 (by decide +kernel)
private theorem small382 : Small 37 45 (13,13) (15,15) (11,12) := by
  apply smallPlay (15,14) (11,12) [(12,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small381
private theorem small383 : Small 37 46 (12,14) (15,15) (15,16) := by
  apply smallPlay (15,15) (11,12) [(12,15),(13,15),(13,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small378
  · exact small380
  · exact small382
private theorem small384 : Small 37 47 (13,15) (16,16) (15,16) := by
  apply smallPlay (15,15) (15,16) [(12,15),(12,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small373
  · exact small383
private theorem small385 : Small 39 46 (11,16) (14,16) (15,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3493 (by decide +kernel)
private theorem small386 : Small 39 46 (12,15) (14,16) (15,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3492 (by decide +kernel)
private theorem small387 : Small 39 46 (11,15) (14,16) (15,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3491 (by decide +kernel)
private theorem small388 : Small 39 47 (12,16) (15,16) (15,17) := by
  apply smallPlay (14,16) (15,17) [(11,16),(12,15),(11,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small385
  · exact small386
  · exact small387
private theorem small389 : Small 39 46 (12,16) (15,16) (11,13) := by
  apply smallSwap
  exact fromLibrary NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 1363 (by decide +kernel)
private theorem small390 : Small 39 46 (13,16) (15,16) (11,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2622 (by decide +kernel)
private theorem small391 : Small 39 46 (13,14) (15,16) (11,13) := by
  apply smallSwap
  exact fromCorner 32976 (by decide +kernel)
private theorem small392 : Small 39 47 (12,15) (15,16) (15,17) := by
  apply smallPlay (15,16) (11,13) [(12,16),(13,16),(13,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small389
  · exact small390
  · exact small391
private theorem small393 : Small 39 48 (13,16) (16,16) (15,17) := by
  apply smallPlay (15,16) (15,17) [(12,16),(12,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small388
  · exact small392
private theorem small394 : Small 37 39 (14,10) (12,12) (16,11) := by
  exact fromCorner 17231 (by decide +kernel)
private theorem small395 : Small 37 40 (15,10) (12,12) (16,12) := by
  exact fromCorner 22949 (by decide +kernel)
private theorem small396 : Small 37 40 (13,10) (12,12) (16,12) := by
  exact fromCorner 22948 (by decide +kernel)
private theorem small397 : Small 37 41 (14,11) (13,13) (16,12) := by
  apply smallPlay (12,12) (16,12) [(15,10),(13,10)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small395
  · exact small396
private theorem small398 : Small 37 42 (15,11) (14,14) (13,10) := by
  exact fromCorner 33628 (by decide +kernel)
private theorem small399 : Small 37 43 (14,12) (14,14) (16,13) := by
  apply smallPlay (14,14) (13,10) [(15,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small398
private theorem small400 : Small 37 44 (15,12) (15,15) (13,11) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2625 (by decide +kernel)
private theorem small401 : Small 37 45 (14,13) (15,15) (16,14) := by
  apply smallPlay (15,15) (13,11) [(15,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small400
private theorem small402 : Small 37 45 (12,14) (15,15) (16,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2105 (by decide +kernel)
private theorem small403 : Small 37 45 (13,15) (15,15) (16,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1818 (by decide +kernel)
private theorem small404 : Small 37 44 (13,15) (15,15) (15,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1901 (by decide +kernel)
private theorem small405 : Small 37 44 (11,15) (15,15) (15,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2081 (by decide +kernel)
private theorem small406 : Small 37 44 (12,16) (15,15) (15,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1817 (by decide +kernel)
private theorem small407 : Small 37 44 (11,16) (15,15) (15,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2100 (by decide +kernel)
private theorem small408 : Small 37 45 (12,15) (15,15) (16,13) := by
  apply smallPlay (15,15) (15,14) [(13,15),(11,15),(12,16),(11,16)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small404
  · exact small405
  · exact small406
  · exact small407
private theorem small409 : Small 37 46 (13,14) (16,16) (16,13) := by
  apply smallPlay (15,15) (16,13) [(12,14),(13,15),(12,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small402
  · exact small403
  · exact small408
private theorem small410 : Small 37 45 (13,14) (15,15) (16,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2990 (by decide +kernel)
private theorem small411 : Small 37 44 (11,16) (14,16) (16,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2244 (by decide +kernel)
private theorem small412 : Small 37 44 (12,15) (14,16) (16,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2136 (by decide +kernel)
private theorem small413 : Small 37 44 (11,17) (14,16) (16,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2565 (by decide +kernel)
private theorem small414 : Small 37 44 (11,15) (14,16) (16,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2119 (by decide +kernel)
private theorem small415 : Small 37 45 (12,16) (15,15) (16,13) := by
  apply smallPlay (14,16) (16,13) [(11,16),(12,15),(11,17),(11,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small411
  · exact small412
  · exact small413
  · exact small414
private theorem small416 : Small 37 46 (13,15) (16,16) (16,13) := by
  apply smallPlay (15,15) (16,13) [(12,15),(13,14),(12,16),(12,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small408
  · exact small410
  · exact small415
  · exact small402
private theorem small417 : Small 37 47 (14,14) (16,16) (16,15) := by
  apply smallPlay (16,16) (16,13) [(13,14),(13,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small409
  · exact small416
private theorem small418 : Small 39 47 (14,15) (17,17) (11,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2839 (by decide +kernel)
private theorem small419 : Small 39 46 (14,15) (16,16) (11,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 590 (by decide +kernel)
private theorem small420 : Small 39 46 (13,17) (16,16) (11,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2940 (by decide +kernel)
private theorem small421 : Small 39 46 (13,15) (16,16) (11,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2937 (by decide +kernel)
private theorem small422 : Small 39 47 (14,16) (17,17) (11,14) := by
  apply smallPlay (16,16) (11,14) [(14,15),(13,17),(13,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small419
  · exact small420
  · exact small421
private theorem small423 : Small 39 46 (12,17) (16,16) (11,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2939 (by decide +kernel)
private theorem small424 : Small 39 47 (12,16) (17,17) (11,14) := by
  apply smallPlay (16,16) (11,14) [(12,17),(13,17),(13,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small423
  · exact small420
  · exact small421
private theorem small425 : Small 39 48 (13,15) (17,17) (16,14) := by
  apply smallPlay (17,17) (11,14) [(14,15),(14,16),(12,16)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small418
  · exact small422
  · exact small424
private theorem small426 : Small 39 46 (13,17) (16,18) (16,16) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 491 (by decide +kernel)
private theorem small427 : Small 39 46 (13,18) (16,18) (16,16) := by
  apply smallSwap
  exact fromLibrary NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 567 (by decide +kernel)
private theorem small428 : Small 39 47 (14,17) (16,18) (16,14) := by
  apply smallPlay (16,18) (16,16) [(13,17),(13,18)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small426
  · exact small427
private theorem small429 : Small 39 47 (14,15) (16,18) (16,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2928 (by decide +kernel)
private theorem small430 : Small 39 48 (15,16) (17,17) (16,14) := by
  apply smallPlay (16,18) (16,14) [(14,17),(14,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small428
  · exact small429
private theorem small431 : Small 39 47 (12,16) (16,16) (16,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1966 (by decide +kernel)
private theorem small432 : Small 39 47 (13,15) (16,16) (16,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2077 (by decide +kernel)
private theorem small433 : Small 39 46 (13,16) (16,16) (12,18) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1773 (by decide +kernel)
private theorem small434 : Small 39 47 (14,17) (16,16) (16,14) := by
  apply smallPlay (16,16) (12,18) [(13,16)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small433
private theorem small435 : Small 39 47 (14,15) (16,16) (16,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1929 (by decide +kernel)
private theorem small436 : Small 39 46 (12,16) (16,16) (11,19) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2941 (by decide +kernel)
private theorem small437 : Small 39 46 (13,18) (16,16) (11,19) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2952 (by decide +kernel)
private theorem small438 : Small 39 46 (13,16) (16,16) (11,19) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2951 (by decide +kernel)
private theorem small439 : Small 39 47 (12,17) (16,16) (16,14) := by
  apply smallPlay (16,16) (11,19) [(12,16),(13,18),(13,16)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small436
  · exact small437
  · exact small438
private theorem small440 : Small 39 47 (12,15) (16,16) (16,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1923 (by decide +kernel)
private theorem small441 : Small 39 48 (13,16) (17,17) (16,14) := by
  apply smallPlay (16,16) (16,14) [(12,16),(13,15),(14,17),(14,15),(12,17),(12,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact small431
  · exact small432
  · exact small434
  · exact small435
  · exact small439
  · exact small440
private theorem small442 : Small 39 49 (14,15) (17,17) (16,16) := by
  apply smallPlay (17,17) (16,14) [(13,15),(15,16),(13,16)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small425
  · exact small430
  · exact small441
private theorem small443 : Small 39 48 (12,16) (15,16) (16,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3493 (by decide +kernel)
private theorem small444 : Small 39 48 (13,15) (15,16) (16,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3492 (by decide +kernel)
private theorem small445 : Small 39 48 (12,15) (15,16) (16,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3491 (by decide +kernel)
private theorem small446 : Small 39 49 (13,16) (16,16) (16,17) := by
  apply smallPlay (15,16) (16,17) [(12,16),(13,15),(12,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small443
  · exact small444
  · exact small445
private theorem small447 : Small 39 48 (12,15) (15,15) (16,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3484 (by decide +kernel)
private theorem small448 : Small 39 48 (13,16) (15,15) (16,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3489 (by decide +kernel)
private theorem small449 : Small 39 48 (12,16) (15,15) (16,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3488 (by decide +kernel)
private theorem small450 : Small 39 48 (12,14) (15,15) (16,17) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3473 (by decide +kernel)
private theorem small451 : Small 39 49 (13,15) (16,16) (16,17) := by
  apply smallPlay (15,15) (16,17) [(12,15),(13,16),(12,16),(12,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small447
  · exact small448
  · exact small449
  · exact small450
private theorem small452 : Small 39 50 (14,16) (17,17) (16,17) := by
  apply smallPlay (16,16) (16,17) [(13,16),(13,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small446
  · exact small451
private theorem small453 : Small 39 39 (16,9) (13,11) (17,11) := by
  exact fromCorner 31887 (by decide +kernel)
private theorem small454 : Small 39 39 (14,9) (13,11) (17,11) := by
  exact fromCorner 31881 (by decide +kernel)
private theorem small455 : Small 39 40 (15,10) (12,12) (17,11) := by
  apply smallPlay (13,11) (17,11) [(16,9),(14,9)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small453
  · exact small454
private theorem small456 : Small 39 42 (15,11) (13,13) (17,12) := by
  exact fromCorner 30037 (by decide +kernel)
private theorem small457 : Small 39 43 (16,11) (13,13) (17,13) := by
  exact fromCorner 25353 (by decide +kernel)
private theorem small458 : Small 39 43 (14,11) (13,13) (17,13) := by
  exact fromCorner 25313 (by decide +kernel)
private theorem small459 : Small 39 44 (15,12) (14,14) (17,13) := by
  apply smallPlay (13,13) (17,13) [(16,11),(14,11)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small457
  · exact small458
private theorem small460 : Small 39 45 (16,12) (15,15) (14,11) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 3415 (by decide +kernel)
private theorem small461 : Small 39 46 (15,13) (15,15) (17,14) := by
  apply smallPlay (15,15) (14,11) [(16,12)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small460
private theorem small462 : Small 39 47 (16,13) (16,16) (14,12) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2625 (by decide +kernel)
private theorem small463 : Small 39 48 (15,14) (16,16) (17,15) := by
  apply smallPlay (16,16) (14,12) [(16,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  subst z
  exact small462
private theorem small464 : Small 39 48 (13,15) (16,16) (17,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2105 (by decide +kernel)
private theorem small465 : Small 39 48 (14,16) (16,16) (17,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2133 (by decide +kernel)
private theorem small466 : Small 39 48 (13,16) (16,16) (17,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2130 (by decide +kernel)
private theorem small467 : Small 39 49 (14,15) (17,17) (17,14) := by
  apply smallPlay (16,16) (17,14) [(13,15),(14,16),(13,16)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small464
  · exact small465
  · exact small466
private theorem small468 : Small 39 48 (14,15) (16,16) (17,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2135 (by decide +kernel)
private theorem small469 : Small 39 48 (13,17) (16,16) (17,14) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2991 (by decide +kernel)
private theorem small470 : Small 39 49 (14,16) (17,17) (17,14) := by
  apply smallPlay (16,16) (17,14) [(13,16),(14,15),(13,17),(13,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small466
  · exact small468
  · exact small469
  · exact small464
private theorem small471 : Small 39 50 (15,15) (17,17) (17,16) := by
  apply smallPlay (17,17) (17,14) [(14,15),(14,16)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small467
  · exact small470
private theorem small472 : Small 41 50 (15,16) (17,18) (17,15) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2935 (by decide +kernel)
private theorem small473 : Small 41 50 (13,16) (17,18) (17,15) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2881 (by decide +kernel)
private theorem small474 : Small 41 50 (14,17) (17,18) (17,15) := by
  apply smallSwap
  exact fromLibrary NarrowHandoff.Cap.turn NarrowHandoff.Cap.nTurn NarrowHandoff.Cap.turns_checked 590 (by decide +kernel)
private theorem small475 : Small 41 50 (13,17) (17,18) (17,15) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2896 (by decide +kernel)
private theorem small476 : Small 41 51 (14,16) (17,18) (17,17) := by
  apply smallPlay (17,18) (17,15) [(15,16),(13,16),(14,17),(13,17)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small472
  · exact small473
  · exact small474
  · exact small475
private theorem small477 : Small 41 49 (17,14) (16,17) (13,13) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2459 (by decide +kernel)
private theorem small478 : Small 41 49 (15,14) (16,17) (13,13) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2445 (by decide +kernel)
private theorem small479 : Small 41 49 (16,15) (16,17) (13,13) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2622 (by decide +kernel)
private theorem small480 : Small 41 49 (17,15) (16,17) (13,13) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2460 (by decide +kernel)
private theorem small481 : Small 41 50 (16,14) (16,17) (17,17) := by
  apply smallPlay (16,17) (13,13) [(17,14),(15,14),(16,15),(17,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small477
  · exact small478
  · exact small479
  · exact small480
private theorem small482 : Small 41 49 (16,14) (16,17) (13,13) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2448 (by decide +kernel)
private theorem small483 : Small 41 49 (14,15) (16,17) (13,13) := by
  apply smallSwap
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2446 (by decide +kernel)
private theorem small484 : Small 41 50 (15,14) (16,17) (17,17) := by
  apply smallPlay (16,17) (13,13) [(16,14),(16,15),(14,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small482
  · exact small479
  · exact small483
private theorem small485 : Small 41 51 (16,15) (17,18) (17,17) := by
  apply smallPlay (16,17) (17,17) [(16,14),(15,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small481
  · exact small484
private theorem small486 : Small 41 49 (15,14) (16,17) (13,17) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 923 (by decide +kernel)
private theorem small487 : Small 41 49 (14,15) (16,17) (13,17) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2935 (by decide +kernel)
private theorem small488 : Small 41 49 (14,13) (16,17) (13,17) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2933 (by decide +kernel)
private theorem small489 : Small 41 49 (15,13) (16,17) (13,17) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2936 (by decide +kernel)
private theorem small490 : Small 41 50 (14,14) (17,18) (13,17) := by
  apply smallPlay (16,17) (13,17) [(15,14),(14,15),(14,13),(15,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact small486
  · exact small487
  · exact small488
  · exact small489
private theorem small491 : Small 41 49 (16,15) (17,17) (13,17) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2958 (by decide +kernel)
private theorem small492 : Small 41 49 (14,15) (17,17) (13,17) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2863 (by decide +kernel)
private theorem small493 : Small 41 50 (15,16) (17,18) (13,17) := by
  apply smallPlay (17,17) (13,17) [(16,15),(14,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact small491
  · exact small492
private theorem small494 : Small 41 49 (14,14) (16,17) (13,17) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2934 (by decide +kernel)
private theorem small495 : Small 41 49 (16,15) (16,17) (13,17) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 1838 (by decide +kernel)
private theorem small496 : Small 41 49 (16,13) (16,17) (13,17) := by
  exact fromLibrary AlignedHandoff.turn AlignedHandoff.nTurn AlignedHandoff.turns_checked 2955 (by decide +kernel)
private theorem small497 : Small 41 50 (15,14) (17,18) (13,17) := by
  apply smallPlay (16,17) (13,17) [(14,14),(15,13),(16,15),(16,13),(14,15),(14,13)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact small494
  · exact small489
  · exact small495
  · exact small496
  · exact small487
  · exact small488
private theorem small498 : Small 41 51 (14,15) (17,18) (17,17) := by
  apply smallPlay (17,18) (13,17) [(14,14),(15,16),(15,14)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small490
  · exact small493
  · exact small497
private theorem small499 : Small 41 52 (15,16) (18,18) (17,17) := by
  apply smallPlay (17,18) (17,17) [(14,16),(16,15),(14,15)] (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact small476
  · exact small485
  · exact small498
def minimumBoard (c r : ℕ) := 2*max (min c r-1) (max c r-2)+9
theorem smallBand {c r : ℕ} (hc : 11 ≤ c ∧ c ≤ 17) (hr : 11 ≤ r ∧ r ≤ 17) :
    let a:=min c r+1
    Small (minimumBoard c r) (a+c+r) (turnB c r) (pair a a) (pair c r) := by
  obtain ⟨_,_⟩ := hc;obtain ⟨_,_⟩ := hr
  interval_cases c <;> interval_cases r
  · exact small9
  · exact small22
  · exact small25
  · exact small28
  · exact small31
  · exact small32
  · exact small36
  · exact small45
  · exact small66
  · exact small104
  · exact small105
  · exact small108
  · exact small111
  · exact small114
  · exact small116
  · exact small130
  · exact small154
  · exact small195
  · exact small196
  · exact small199
  · exact small202
  · exact small204
  · exact small205
  · exact small217
  · exact small248
  · exact small292
  · exact small295
  · exact small298
  · exact small301
  · exact small303
  · exact small304
  · exact small336
  · exact small355
  · exact small384
  · exact small393
  · exact small394
  · exact small397
  · exact small399
  · exact small401
  · exact small417
  · exact small442
  · exact small452
  · exact small455
  · exact small456
  · exact small459
  · exact small461
  · exact small463
  · exact small471
  · exact small499
#print axioms smallBand
end OMA.S_oeis_a225551.SquareCrossing

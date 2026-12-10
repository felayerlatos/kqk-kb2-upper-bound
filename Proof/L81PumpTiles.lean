import L81PumpCore

namespace OMA.S_oeis_a225551.SolLower81
open SolLower45 SolLower57 SolLower69
set_option linter.unnecessarySeqFocus false

private theorem rightCert81_0 : Push81 (1) 1 (1,1) (1,-2) := by
  apply Push81.step (U:=(2,0)) (R:=[(1,-3),(2,-3),(2,-2)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl|rfl|rfl
  · omega
  · omega
  · exact Push81.done _

private theorem rightCert81_1 : Push81 (1) 1 (3,-1) (1,-2) := by
  apply Push81.step (U:=(2,0)) (R:=[(1,-3),(2,-3),(2,-2)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl|rfl|rfl
  · omega
  · omega
  · exact Push81.done _

private theorem rightCert81_2 : Push81 (1) 2 (3,0) (1,-1) := by
  apply Push81.step (U:=(3,-1)) (R:=[(1,-2)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl
  · exact weakenPush81 (by decide) rightCert81_1

private theorem rightCert81_3 : Push81 (1) 2 (3,-2) (1,-1) := by
  apply Push81.step (U:=(3,-1)) (R:=[(1,-2)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl
  · exact weakenPush81 (by decide) rightCert81_1

private theorem rightCert81_4 : Push81 (1) 3 (4,-1) (1,-2) := by
  apply Push81.step (U:=(3,-2)) (R:=[(1,-3),(1,-1)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl|rfl
  · omega
  · exact weakenPush81 (by decide) rightCert81_3

private theorem rightCert81_5 : Push81 (1) 2 (4,-1) (1,-1) := by
  apply Push81.step (U:=(3,-1)) (R:=[(1,-2)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl
  · exact weakenPush81 (by decide) rightCert81_1

private theorem rightCert81_6 : Push81 (1) 4 (3,0) (2,-2) := by
  apply Push81.step (U:=(4,-1)) (R:=[(1,-3),(1,-2),(1,-1),(2,-3),(3,-3)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · omega
  · exact weakenPush81 (by decide) rightCert81_4
  · exact weakenPush81 (by decide) rightCert81_5
  · omega
  · omega

private theorem rightCert81_7 : Push81 (1) 5 (2,0) (1,-2) := by
  apply Push81.step (U:=(3,0)) (R:=[(1,-3),(1,-1),(2,-3),(2,-2)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl|rfl|rfl|rfl
  · omega
  · exact weakenPush81 (by decide) rightCert81_2
  · omega
  · exact weakenPush81 (by decide) rightCert81_6

private theorem rightCert81_8 : Push81 (1) 6 (1,1) (2,-2) := by
  apply Push81.step (U:=(2,0)) (R:=[(1,-3),(1,-2),(2,-3),(3,-3)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl|rfl|rfl|rfl
  · omega
  · exact weakenPush81 (by decide) rightCert81_7
  · omega
  · omega

private theorem rightCert81_9 : Push81 (1) 7 (0,2) (1,-1) := by
  apply Push81.step (U:=(1,1)) (R:=[(1,-2),(2,-2)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl|rfl
  · exact weakenPush81 (by decide) rightCert81_0
  · exact weakenPush81 (by decide) rightCert81_8

theorem rightPump81 : Push81 (1) 7 (0,2) (1,-1) := rightCert81_9

private theorem leftCert81_0 : Push81 (-1) 1 (-1,1) (-1,-2) := by
  apply Push81.step (U:=(-2,0)) (R:=[(-1,-3),(-2,-3),(-2,-2)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl|rfl|rfl
  · omega
  · omega
  · exact Push81.done _

private theorem leftCert81_1 : Push81 (-1) 1 (-3,-1) (-1,-2) := by
  apply Push81.step (U:=(-2,0)) (R:=[(-1,-3),(-2,-3),(-2,-2)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl|rfl|rfl
  · omega
  · omega
  · exact Push81.done _

private theorem leftCert81_2 : Push81 (-1) 2 (-3,0) (-1,-1) := by
  apply Push81.step (U:=(-3,-1)) (R:=[(-1,-2)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl
  · exact weakenPush81 (by decide) leftCert81_1

private theorem leftCert81_3 : Push81 (-1) 2 (-3,-2) (-1,-1) := by
  apply Push81.step (U:=(-3,-1)) (R:=[(-1,-2)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl
  · exact weakenPush81 (by decide) leftCert81_1

private theorem leftCert81_4 : Push81 (-1) 3 (-4,-1) (-1,-2) := by
  apply Push81.step (U:=(-3,-2)) (R:=[(-1,-3),(-1,-1)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl|rfl
  · omega
  · exact weakenPush81 (by decide) leftCert81_3

private theorem leftCert81_5 : Push81 (-1) 2 (-4,-1) (-1,-1) := by
  apply Push81.step (U:=(-3,-1)) (R:=[(-1,-2)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl
  · exact weakenPush81 (by decide) leftCert81_1

private theorem leftCert81_6 : Push81 (-1) 4 (-3,0) (-2,-2) := by
  apply Push81.step (U:=(-4,-1)) (R:=[(-1,-3),(-1,-2),(-1,-1),(-2,-3),(-3,-3)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · omega
  · exact weakenPush81 (by decide) leftCert81_4
  · exact weakenPush81 (by decide) leftCert81_5
  · omega
  · omega

private theorem leftCert81_7 : Push81 (-1) 5 (-2,0) (-1,-2) := by
  apply Push81.step (U:=(-3,0)) (R:=[(-1,-3),(-1,-1),(-2,-3),(-2,-2)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl|rfl|rfl|rfl
  · omega
  · exact weakenPush81 (by decide) leftCert81_2
  · omega
  · exact weakenPush81 (by decide) leftCert81_6

private theorem leftCert81_8 : Push81 (-1) 6 (-1,1) (-2,-2) := by
  apply Push81.step (U:=(-2,0)) (R:=[(-1,-3),(-1,-2),(-2,-3),(-3,-3)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl|rfl|rfl|rfl
  · omega
  · exact weakenPush81 (by decide) leftCert81_7
  · omega
  · omega

private theorem leftCert81_9 : Push81 (-1) 7 (0,2) (-1,-1) := by
  apply Push81.step (U:=(-1,1)) (R:=[(-1,-2),(-2,-2)]) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro v h b
  simp at h
  rcases h with rfl|rfl
  · exact weakenPush81 (by decide) leftCert81_0
  · exact weakenPush81 (by decide) leftCert81_8

theorem leftPump81 : Push81 (-1) 7 (0,2) (-1,-1) := leftCert81_9

#print axioms rightPump81
#print axioms leftPump81
end OMA.S_oeis_a225551.SolLower81

import U94BeforeCore

namespace OMA.S_oeis_a225551.SolUpper94
open KnightRun SolLower45 SolLower38 SolLower90 SolUpper91 SolUpper92
open EdgeBridge (After)
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def longPrep94_0 : Guide94 := ⟨(-1,2),(2,3),0,(-1,2),(1,2)⟩

theorem play_longPrep94_0 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_0.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_0.w) (add45 z longPrep94_0.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_39,row94_41]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_39∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_41∈book94) (by omega) inside clock

def longPrep94_1 : Guide94 := ⟨(-2,2),(1,3),0,(-2,2),(1,2)⟩

theorem play_longPrep94_1 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_1.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_1.w) (add45 z longPrep94_1.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_1,row94_29]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_1∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_29∈book94) (by omega) inside clock

def longPrep94_2 : Guide94 := ⟨(-2,1),(1,3),0,(-2,1),(1,2)⟩

theorem play_longPrep94_2 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_2.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_2.w) (add45 z longPrep94_2.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_0,longPrep94_1]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact play_longPrep94_0 (by omega) inside clock
  · exact play_longPrep94_1 (by omega) inside clock

def longPrep94_3 : Guide94 := ⟨(-3,0),(1,2),0,(-2,0),(1,2)⟩

theorem play_longPrep94_3 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_3.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_3.w) (add45 z longPrep94_3.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_2]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact play_longPrep94_2 (by omega) inside clock

def longPrep94_4 : Guide94 := ⟨(-3,0),(2,1),0,(-2,-1),(2,1)⟩

theorem play_longPrep94_4 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_4.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_4.w) (add45 z longPrep94_4.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_3]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact play_longPrep94_3 (by omega) inside clock

def longPrep94_5 : Guide94 := ⟨(-2,2),(3,1),1,(-2,2),(2,1)⟩

theorem play_longPrep94_5 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_5.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_5.w) (add45 z longPrep94_5.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_26,row94_20,row94_28]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_26∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_20∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_28∈book94) (by omega) inside clock

def longPrep94_6 : Guide94 := ⟨(-2,1),(2,1),0,(-2,1),(1,2)⟩

theorem play_longPrep94_6 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_6.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_6.w) (add45 z longPrep94_6.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_0,longPrep94_1]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact play_longPrep94_0 (by omega) inside clock
  · exact play_longPrep94_1 (by omega) inside clock

def longPrep94_7 : Guide94 := ⟨(0,2),(4,2),0,(0,2),(2,0)⟩

theorem play_longPrep94_7 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_7.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_7.w) (add45 z longPrep94_7.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_23m,row94_31]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_23m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_31∈book94) (by omega) inside clock

def longPrep94_8 : Guide94 := ⟨(0,2),(-1,-3),0,(0,2),(-1,2)⟩

theorem play_longPrep94_8 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_8.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_8.w) (add45 z longPrep94_8.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_9m,row94_5]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_9m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_5∈book94) (by omega) inside clock

def longPrep94_9 : Guide94 := ⟨(-1,2),(-2,-3),1,(0,2),(-2,-3)⟩

theorem play_longPrep94_9 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_9.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_9.w) (add45 z longPrep94_9.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_38m,row94_34m,row94_16]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_38m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_34m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_16∈book94) (by omega) inside clock

def longPrep94_10 : Guide94 := ⟨(-1,4),(-2,-1),4,(0,3),(-2,-1)⟩

theorem play_longPrep94_10 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_10.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_10.w) (add45 z longPrep94_10.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_50m,row94_49,row94_11]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_50m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_49∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_11∈book94) (by omega) inside clock

def longPrep94_11 : Guide94 := ⟨(0,3),(4,3),5,(0,3),(-1,-2)⟩

theorem play_longPrep94_11 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_11.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_11.w) (add45 z longPrep94_11.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_8,longPrep94_9,longPrep94_10]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_8 (by omega) inside clock
  · exact play_longPrep94_9 (by omega) inside clock
  · exact play_longPrep94_10 (by omega) inside clock

def longPrep94_12 : Guide94 := ⟨(-2,1),(1,2),0,(-2,2),(1,2)⟩

theorem play_longPrep94_12 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_12.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_12.w) (add45 z longPrep94_12.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_1,row94_29]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_1∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_29∈book94) (by omega) inside clock

def longPrep94_13 : Guide94 := ⟨(0,3),(3,4),4,(0,3),(-2,-1)⟩

theorem play_longPrep94_13 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_13.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_13.w) (add45 z longPrep94_13.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_50m,row94_49,row94_11]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_50m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_49∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_11∈book94) (by omega) inside clock

def longPrep94_14 : Guide94 := ⟨(-1,3),(2,4),4,(-1,3),(2,-1)⟩

theorem play_longPrep94_14 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_14.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_14.w) (add45 z longPrep94_14.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_8,row94_43,row94_3]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3∈book94) (by omega) inside clock

def longPrep94_15 : Guide94 := ⟨(-2,3),(1,4),4,(-2,3),(1,-3)⟩

theorem play_longPrep94_15 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_15.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_15.w) (add45 z longPrep94_15.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_45,row94_47,row94_15,row94_46]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_45∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_47∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_15∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_46∈book94) (by omega) inside clock

def longPrep94_16 : Guide94 := ⟨(-2,3),(2,3),4,(-1,2),(2,3)⟩

theorem play_longPrep94_16 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_16.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_16.w) (add45 z longPrep94_16.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_12,longPrep94_1,longPrep94_13,longPrep94_14,longPrep94_15]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_12 (by omega) inside clock
  · exact play_longPrep94_1 (by omega) inside clock
  · exact play_longPrep94_13 (by omega) inside clock
  · exact play_longPrep94_14 (by omega) inside clock
  · exact play_longPrep94_15 (by omega) inside clock

def longPrep94_17 : Guide94 := ⟨(-2,3),(3,2),4,(-1,2),(3,2)⟩

theorem play_longPrep94_17 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_17.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_17.w) (add45 z longPrep94_17.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_6,longPrep94_7,longPrep94_11,longPrep94_16]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_6 (by omega) inside clock
  · exact play_longPrep94_7 (by omega) inside clock
  · exact play_longPrep94_11 (by omega) inside clock
  · exact play_longPrep94_16 (by omega) inside clock

def longPrep94_18 : Guide94 := ⟨(-3,3),(1,3),4,(-2,2),(1,3)⟩

theorem play_longPrep94_18 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_18.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_18.w) (add45 z longPrep94_18.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_12,longPrep94_0,longPrep94_14,longPrep94_15]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_12 (by omega) inside clock
  · exact play_longPrep94_0 (by omega) inside clock
  · exact play_longPrep94_14 (by omega) inside clock
  · exact play_longPrep94_15 (by omega) inside clock

def longPrep94_19 : Guide94 := ⟨(-4,3),(1,2),4,(-3,2),(1,2)⟩

theorem play_longPrep94_19 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_19.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_19.w) (add45 z longPrep94_19.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_6,longPrep94_16,longPrep94_18]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_6 (by omega) inside clock
  · exact play_longPrep94_16 (by omega) inside clock
  · exact play_longPrep94_18 (by omega) inside clock

def longPrep94_20 : Guide94 := ⟨(-3,2),(2,3),2,(-3,2),(2,1)⟩

theorem play_longPrep94_20 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_20.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_20.w) (add45 z longPrep94_20.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_5,longPrep94_17,longPrep94_19]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_5 (by omega) inside clock
  · exact play_longPrep94_17 (by omega) inside clock
  · exact play_longPrep94_19 (by omega) inside clock

def longPrep94_21 : Guide94 := ⟨(-2,1),(1,3),2,(-1,2),(1,3)⟩

theorem play_longPrep94_21 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_21.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_21.w) (add45 z longPrep94_21.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_30,row94_10,row94_6]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_30∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_10∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_6∈book94) (by omega) inside clock

def longPrep94_22 : Guide94 := ⟨(-3,1),(1,2),0,(-2,0),(1,2)⟩

theorem play_longPrep94_22 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_22.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_22.w) (add45 z longPrep94_22.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_21]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact play_longPrep94_21 (by omega) inside clock

def longPrep94_23 : Guide94 := ⟨(-3,1),(2,1),0,(-2,0),(2,1)⟩

theorem play_longPrep94_23 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_23.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_23.w) (add45 z longPrep94_23.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_22]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact play_longPrep94_22 (by omega) inside clock

def longPrep94_24 : Guide94 := ⟨(-3,2),(1,3),4,(-2,2),(1,3)⟩

theorem play_longPrep94_24 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_24.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_24.w) (add45 z longPrep94_24.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_12,longPrep94_0,longPrep94_14,longPrep94_15]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_12 (by omega) inside clock
  · exact play_longPrep94_0 (by omega) inside clock
  · exact play_longPrep94_14 (by omega) inside clock
  · exact play_longPrep94_15 (by omega) inside clock

def longPrep94_25 : Guide94 := ⟨(-1,2),(2,4),0,(-1,2),(2,0)⟩

theorem play_longPrep94_25 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_25.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_25.w) (add45 z longPrep94_25.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_13,row94_27]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_13∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_27∈book94) (by omega) inside clock

def longPrep94_26 : Guide94 := ⟨(1,3),(4,5),4,(1,3),(-2,-1)⟩

theorem play_longPrep94_26 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_26.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_26.w) (add45 z longPrep94_26.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_43m,row94_8m,row94_3m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3m∈book94) (by omega) inside clock

def longPrep94_27 : Guide94 := ⟨(0,3),(3,5),5,(0,3),(-3,-1)⟩

theorem play_longPrep94_27 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_27.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_27.w) (add45 z longPrep94_27.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_8m,row94_44,row94_17m,row94_42]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_44∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_17m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_42∈book94) (by omega) inside clock

def longPrep94_28 : Guide94 := ⟨(-1,3),(2,5),4,(-1,3),(2,-1)⟩

theorem play_longPrep94_28 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_28.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_28.w) (add45 z longPrep94_28.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_8,row94_43,row94_3]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3∈book94) (by omega) inside clock

def longPrep94_29 : Guide94 := ⟨(-1,3),(3,4),3,(0,2),(3,4)⟩

theorem play_longPrep94_29 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_29.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_29.w) (add45 z longPrep94_29.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_25,longPrep94_26,longPrep94_27,longPrep94_28]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_25 (by omega) inside clock
  · exact play_longPrep94_26 (by omega) inside clock
  · exact play_longPrep94_27 (by omega) inside clock
  · exact play_longPrep94_28 (by omega) inside clock

def longPrep94_30 : Guide94 := ⟨(0,2),(3,4),0,(0,2),(1,2)⟩

theorem play_longPrep94_30 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_30.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_30.w) (add45 z longPrep94_30.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_5m,row94_9]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_5m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_9∈book94) (by omega) inside clock

def longPrep94_31 : Guide94 := ⟨(-2,2),(1,4),0,(-2,2),(1,2)⟩

theorem play_longPrep94_31 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_31.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_31.w) (add45 z longPrep94_31.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_1,row94_29]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_1∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_29∈book94) (by omega) inside clock

def longPrep94_32 : Guide94 := ⟨(-2,3),(1,5),4,(-2,3),(1,-3)⟩

theorem play_longPrep94_32 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_32.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_32.w) (add45 z longPrep94_32.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_45,row94_47,row94_15,row94_46]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_45∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_47∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_15∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_46∈book94) (by omega) inside clock

def longPrep94_33 : Guide94 := ⟨(-2,3),(2,4),6,(-1,2),(2,4)⟩

theorem play_longPrep94_33 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_33.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_33.w) (add45 z longPrep94_33.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_21,longPrep94_30,longPrep94_31,longPrep94_27,longPrep94_28,longPrep94_32]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_21 (by omega) inside clock
  · exact play_longPrep94_30 (by omega) inside clock
  · exact play_longPrep94_31 (by omega) inside clock
  · exact play_longPrep94_27 (by omega) inside clock
  · exact play_longPrep94_28 (by omega) inside clock
  · exact play_longPrep94_32 (by omega) inside clock

def longPrep94_34 : Guide94 := ⟨(-3,3),(1,4),6,(-2,2),(1,4)⟩

theorem play_longPrep94_34 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_34.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_34.w) (add45 z longPrep94_34.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_21,longPrep94_25,longPrep94_28,longPrep94_32]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_21 (by omega) inside clock
  · exact play_longPrep94_25 (by omega) inside clock
  · exact play_longPrep94_28 (by omega) inside clock
  · exact play_longPrep94_32 (by omega) inside clock

def longPrep94_35 : Guide94 := ⟨(-3,3),(2,3),5,(-2,2),(2,3)⟩

theorem play_longPrep94_35 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_35.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_35.w) (add45 z longPrep94_35.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_22,longPrep94_24,longPrep94_29,longPrep94_33,longPrep94_34]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_22 (by omega) inside clock
  · exact play_longPrep94_24 (by omega) inside clock
  · exact play_longPrep94_29 (by omega) inside clock
  · exact play_longPrep94_33 (by omega) inside clock
  · exact play_longPrep94_34 (by omega) inside clock

def longPrep94_36 : Guide94 := ⟨(-2,2),(2,3),0,(-2,2),(1,2)⟩

theorem play_longPrep94_36 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_36.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_36.w) (add45 z longPrep94_36.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_1,row94_29]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_1∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_29∈book94) (by omega) inside clock

def longPrep94_37 : Guide94 := ⟨(-4,3),(1,3),4,(-3,2),(1,3)⟩

theorem play_longPrep94_37 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_37.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_37.w) (add45 z longPrep94_37.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_22,longPrep94_36,longPrep94_33,longPrep94_34]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_22 (by omega) inside clock
  · exact play_longPrep94_36 (by omega) inside clock
  · exact play_longPrep94_33 (by omega) inside clock
  · exact play_longPrep94_34 (by omega) inside clock

def longPrep94_38 : Guide94 := ⟨(-4,2),(1,3),4,(-4,2),(1,2)⟩

theorem play_longPrep94_38 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_38.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_38.w) (add45 z longPrep94_38.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_23,longPrep94_35,longPrep94_37]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_23 (by omega) inside clock
  · exact play_longPrep94_35 (by omega) inside clock
  · exact play_longPrep94_37 (by omega) inside clock

def longPrep94_39 : Guide94 := ⟨(-5,2),(1,2),4,(-4,1),(1,2)⟩

theorem play_longPrep94_39 {n k : ℕ} {z : P45} (high : 9≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_39.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_39.w) (add45 z longPrep94_39.q) z := by
  apply checkedLong94 (H:=8) (kids:=[longPrep94_4,longPrep94_20,longPrep94_38]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_4 (by omega) inside clock
  · exact play_longPrep94_20 (by omega) inside clock
  · exact play_longPrep94_38 (by omega) inside clock

def longPrep94_40 : Guide94 := ⟨(-1,2),(3,2),0,(-1,2),(1,2)⟩

theorem play_longPrep94_40 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_40.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_40.w) (add45 z longPrep94_40.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_39,row94_41]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_39∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_41∈book94) (by omega) inside clock

def longPrep94_41 : Guide94 := ⟨(-3,2),(1,2),0,(-2,1),(1,2)⟩

theorem play_longPrep94_41 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_41.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_41.w) (add45 z longPrep94_41.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_0,longPrep94_1]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact play_longPrep94_0 (by omega) inside clock
  · exact play_longPrep94_1 (by omega) inside clock

def longPrep94_42 : Guide94 := ⟨(-3,2),(2,1),0,(-2,1),(2,1)⟩

theorem play_longPrep94_42 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_42.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_42.w) (add45 z longPrep94_42.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_40,longPrep94_41]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact play_longPrep94_40 (by omega) inside clock
  · exact play_longPrep94_41 (by omega) inside clock

def longPrep94_43 : Guide94 := ⟨(-3,3),(1,3),4,(-3,2),(1,3)⟩

theorem play_longPrep94_43 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_43.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_43.w) (add45 z longPrep94_43.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_22,longPrep94_36,longPrep94_33,longPrep94_34]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_22 (by omega) inside clock
  · exact play_longPrep94_36 (by omega) inside clock
  · exact play_longPrep94_33 (by omega) inside clock
  · exact play_longPrep94_34 (by omega) inside clock

def longPrep94_44 : Guide94 := ⟨(1,2),(5,-2),1,(1,2),(-1,-2)⟩

theorem play_longPrep94_44 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_44.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_44.w) (add45 z longPrep94_44.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_35m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_35m∈book94) (by omega) inside clock

def longPrep94_45 : Guide94 := ⟨(-1,2),(3,-2),1,(-1,2),(1,-2)⟩

theorem play_longPrep94_45 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_45.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_45.w) (add45 z longPrep94_45.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_35]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_35∈book94) (by omega) inside clock

def longPrep94_46 : Guide94 := ⟨(1,3),(5,-1),4,(1,3),(-2,-1)⟩

theorem play_longPrep94_46 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_46.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_46.w) (add45 z longPrep94_46.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_43m,row94_8m,row94_3m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3m∈book94) (by omega) inside clock

def longPrep94_47 : Guide94 := ⟨(0,3),(4,-1),4,(0,3),(2,-1)⟩

theorem play_longPrep94_47 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_47.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_47.w) (add45 z longPrep94_47.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_49m,row94_50,row94_11m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_49m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_50∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_11m∈book94) (by omega) inside clock

def longPrep94_48 : Guide94 := ⟨(-1,3),(3,-1),2,(-1,2),(3,-1)⟩

theorem play_longPrep94_48 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_48.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_48.w) (add45 z longPrep94_48.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_4,row94_19]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_4∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_19∈book94) (by omega) inside clock

def longPrep94_49 : Guide94 := ⟨(0,3),(4,-2),2,(0,2),(4,-2)⟩

theorem play_longPrep94_49 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_49.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_49.w) (add45 z longPrep94_49.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_44,longPrep94_45,longPrep94_46,longPrep94_47,longPrep94_48]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_44 (by omega) inside clock
  · exact play_longPrep94_45 (by omega) inside clock
  · exact play_longPrep94_46 (by omega) inside clock
  · exact play_longPrep94_47 (by omega) inside clock
  · exact play_longPrep94_48 (by omega) inside clock

def longPrep94_50 : Guide94 := ⟨(-1,3),(3,-2),2,(0,2),(3,-2)⟩

theorem play_longPrep94_50 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_50.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_50.w) (add45 z longPrep94_50.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_44m,row94_42m,row94_3,row94_17]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_44m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_42m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_17∈book94) (by omega) inside clock

def longPrep94_51 : Guide94 := ⟨(0,2),(4,-2),0,(0,2),(2,0)⟩

theorem play_longPrep94_51 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_51.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_51.w) (add45 z longPrep94_51.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_23m,row94_31]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_23m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_31∈book94) (by omega) inside clock

def longPrep94_52 : Guide94 := ⟨(0,4),(4,-1),5,(0,3),(4,-1)⟩

theorem play_longPrep94_52 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_52.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_52.w) (add45 z longPrep94_52.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_44,longPrep94_51,longPrep94_45,longPrep94_46,longPrep94_48]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_44 (by omega) inside clock
  · exact play_longPrep94_51 (by omega) inside clock
  · exact play_longPrep94_45 (by omega) inside clock
  · exact play_longPrep94_46 (by omega) inside clock
  · exact play_longPrep94_48 (by omega) inside clock

def longPrep94_53 : Guide94 := ⟨(-2,4),(2,-1),4,(-1,3),(2,-1)⟩

theorem play_longPrep94_53 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_53.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_53.w) (add45 z longPrep94_53.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_8,row94_43,row94_3]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3∈book94) (by omega) inside clock

def longPrep94_54 : Guide94 := ⟨(-1,4),(3,4),6,(-1,4),(3,-1)⟩

theorem play_longPrep94_54 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_54.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_54.w) (add45 z longPrep94_54.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_49,longPrep94_50,longPrep94_52,longPrep94_53]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_49 (by omega) inside clock
  · exact play_longPrep94_50 (by omega) inside clock
  · exact play_longPrep94_52 (by omega) inside clock
  · exact play_longPrep94_53 (by omega) inside clock

def longPrep94_55 : Guide94 := ⟨(-1,2),(2,-3),0,(-1,2),(2,0)⟩

theorem play_longPrep94_55 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_55.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_55.w) (add45 z longPrep94_55.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_13,row94_27]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_13∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_27∈book94) (by omega) inside clock

def longPrep94_56 : Guide94 := ⟨(-2,2),(1,-3),0,(-2,2),(1,2)⟩

theorem play_longPrep94_56 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_56.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_56.w) (add45 z longPrep94_56.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_1,row94_29]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_1∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_29∈book94) (by omega) inside clock

def longPrep94_57 : Guide94 := ⟨(-1,4),(2,-1),4,(-1,3),(2,-1)⟩

theorem play_longPrep94_57 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_57.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_57.w) (add45 z longPrep94_57.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_8,row94_43,row94_3]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3∈book94) (by omega) inside clock

def longPrep94_58 : Guide94 := ⟨(-3,3),(1,-2),4,(-2,3),(1,-2)⟩

theorem play_longPrep94_58 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_58.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_58.w) (add45 z longPrep94_58.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_55,longPrep94_56,longPrep94_57]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_55 (by omega) inside clock
  · exact play_longPrep94_56 (by omega) inside clock
  · exact play_longPrep94_57 (by omega) inside clock

def longPrep94_59 : Guide94 := ⟨(-2,3),(2,-1),4,(-1,3),(2,-1)⟩

theorem play_longPrep94_59 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_59.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_59.w) (add45 z longPrep94_59.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_8,row94_43,row94_3]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3∈book94) (by omega) inside clock

def longPrep94_60 : Guide94 := ⟨(-1,4),(3,-1),5,(-1,3),(3,-1)⟩

theorem play_longPrep94_60 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_60.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_60.w) (add45 z longPrep94_60.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_51,longPrep94_45,longPrep94_47,longPrep94_59]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_51 (by omega) inside clock
  · exact play_longPrep94_45 (by omega) inside clock
  · exact play_longPrep94_47 (by omega) inside clock
  · exact play_longPrep94_59 (by omega) inside clock

def longPrep94_61 : Guide94 := ⟨(-2,4),(2,4),8,(-2,4),(2,-1)⟩

theorem play_longPrep94_61 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_61.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_61.w) (add45 z longPrep94_61.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_50,longPrep94_58,longPrep94_60]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_50 (by omega) inside clock
  · exact play_longPrep94_58 (by omega) inside clock
  · exact play_longPrep94_60 (by omega) inside clock

def longPrep94_62 : Guide94 := ⟨(-2,3),(2,-3),4,(-2,3),(1,-3)⟩

theorem play_longPrep94_62 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_62.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_62.w) (add45 z longPrep94_62.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_45,row94_47,row94_15,row94_46]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_45∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_47∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_15∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_46∈book94) (by omega) inside clock

def longPrep94_63 : Guide94 := ⟨(-3,3),(1,-3),4,(-2,3),(1,-3)⟩

theorem play_longPrep94_63 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_63.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_63.w) (add45 z longPrep94_63.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_45,row94_47,row94_15,row94_46]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_45∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_47∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_15∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_46∈book94) (by omega) inside clock

def longPrep94_64 : Guide94 := ⟨(0,3),(3,-2),2,(0,2),(3,-2)⟩

theorem play_longPrep94_64 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_64.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_64.w) (add45 z longPrep94_64.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_44m,row94_42m,row94_3,row94_17]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_44m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_42m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_17∈book94) (by omega) inside clock

def longPrep94_65 : Guide94 := ⟨(-2,3),(1,-2),1,(-1,2),(1,-2)⟩

theorem play_longPrep94_65 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_65.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_65.w) (add45 z longPrep94_65.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_35]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_35∈book94) (by omega) inside clock

def longPrep94_66 : Guide94 := ⟨(0,4),(3,-1),5,(0,3),(3,-1)⟩

theorem play_longPrep94_66 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_66.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_66.w) (add45 z longPrep94_66.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_44m,row94_8,row94_42m,row94_17]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_44m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_42m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_17∈book94) (by omega) inside clock

def longPrep94_67 : Guide94 := ⟨(-2,5),(2,-1),6,(-1,4),(2,-1)⟩

theorem play_longPrep94_67 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_67.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_67.w) (add45 z longPrep94_67.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_64,longPrep94_65,longPrep94_66]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_64 (by omega) inside clock
  · exact play_longPrep94_65 (by omega) inside clock
  · exact play_longPrep94_66 (by omega) inside clock

def longPrep94_68 : Guide94 := ⟨(-3,4),(1,4),8,(-3,4),(1,-2)⟩

theorem play_longPrep94_68 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_68.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_68.w) (add45 z longPrep94_68.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_62,longPrep94_63,longPrep94_67]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_62 (by omega) inside clock
  · exact play_longPrep94_63 (by omega) inside clock
  · exact play_longPrep94_67 (by omega) inside clock

def longPrep94_69 : Guide94 := ⟨(-3,4),(2,3),6,(-2,3),(2,3)⟩

theorem play_longPrep94_69 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_69.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_69.w) (add45 z longPrep94_69.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_40,longPrep94_41,longPrep94_43,longPrep94_54,longPrep94_61,longPrep94_68]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_40 (by omega) inside clock
  · exact play_longPrep94_41 (by omega) inside clock
  · exact play_longPrep94_43 (by omega) inside clock
  · exact play_longPrep94_54 (by omega) inside clock
  · exact play_longPrep94_61 (by omega) inside clock
  · exact play_longPrep94_68 (by omega) inside clock

def longPrep94_70 : Guide94 := ⟨(-2,1),(1,2),0,(-2,0),(1,2)⟩

theorem play_longPrep94_70 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_70.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_70.w) (add45 z longPrep94_70.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_21]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact play_longPrep94_21 (by omega) inside clock

def longPrep94_71 : Guide94 := ⟨(0,3),(3,4),3,(0,2),(3,4)⟩

theorem play_longPrep94_71 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_71.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_71.w) (add45 z longPrep94_71.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_25,longPrep94_26,longPrep94_27,longPrep94_28]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_25 (by omega) inside clock
  · exact play_longPrep94_26 (by omega) inside clock
  · exact play_longPrep94_27 (by omega) inside clock
  · exact play_longPrep94_28 (by omega) inside clock

def longPrep94_72 : Guide94 := ⟨(0,2),(2,4),0,(0,2),(2,0)⟩

theorem play_longPrep94_72 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_72.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_72.w) (add45 z longPrep94_72.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_23m,row94_31]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_23m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_31∈book94) (by omega) inside clock

def longPrep94_73 : Guide94 := ⟨(0,3),(2,5),4,(0,3),(2,-1)⟩

theorem play_longPrep94_73 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_73.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_73.w) (add45 z longPrep94_73.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_49m,row94_50,row94_11m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_49m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_50∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_11m∈book94) (by omega) inside clock

def longPrep94_74 : Guide94 := ⟨(-1,3),(1,5),4,(-1,3),(1,-2)⟩

theorem play_longPrep94_74 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_74.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_74.w) (add45 z longPrep94_74.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_22,row94_38,row94_7]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_22∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_38∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_7∈book94) (by omega) inside clock

def longPrep94_75 : Guide94 := ⟨(-2,3),(1,4),2,(-1,2),(1,4)⟩

theorem play_longPrep94_75 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_75.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_75.w) (add45 z longPrep94_75.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_72,longPrep94_73,longPrep94_74]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_72 (by omega) inside clock
  · exact play_longPrep94_73 (by omega) inside clock
  · exact play_longPrep94_74 (by omega) inside clock

def longPrep94_76 : Guide94 := ⟨(-2,3),(2,3),4,(-1,2),(2,3)⟩

theorem play_longPrep94_76 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_76.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_76.w) (add45 z longPrep94_76.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_70,longPrep94_1,longPrep94_71,longPrep94_14,longPrep94_75]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_70 (by omega) inside clock
  · exact play_longPrep94_1 (by omega) inside clock
  · exact play_longPrep94_71 (by omega) inside clock
  · exact play_longPrep94_14 (by omega) inside clock
  · exact play_longPrep94_75 (by omega) inside clock

def longPrep94_77 : Guide94 := ⟨(-4,4),(1,3),6,(-3,3),(1,3)⟩

theorem play_longPrep94_77 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_77.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_77.w) (add45 z longPrep94_77.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_41,longPrep94_76,longPrep94_61,longPrep94_68]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_41 (by omega) inside clock
  · exact play_longPrep94_76 (by omega) inside clock
  · exact play_longPrep94_61 (by omega) inside clock
  · exact play_longPrep94_68 (by omega) inside clock

def longPrep94_78 : Guide94 := ⟨(-4,3),(2,3),4,(-4,3),(1,2)⟩

theorem play_longPrep94_78 {n k : ℕ} {z : P45} (high : 9≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_78.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_78.w) (add45 z longPrep94_78.q) z := by
  apply checkedLong94 (H:=8) (kids:=[longPrep94_42,longPrep94_69,longPrep94_77]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_42 (by omega) inside clock
  · exact play_longPrep94_69 (by omega) inside clock
  · exact play_longPrep94_77 (by omega) inside clock

def longPrep94_79 : Guide94 := ⟨(-1,2),(2,1),0,(-2,1),(2,1)⟩

theorem play_longPrep94_79 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_79.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_79.w) (add45 z longPrep94_79.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_40,longPrep94_41]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact play_longPrep94_40 (by omega) inside clock
  · exact play_longPrep94_41 (by omega) inside clock

def longPrep94_80 : Guide94 := ⟨(0,4),(3,-1),5,(-1,3),(3,-1)⟩

theorem play_longPrep94_80 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_80.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_80.w) (add45 z longPrep94_80.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_51,longPrep94_45,longPrep94_47,longPrep94_59]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_51 (by omega) inside clock
  · exact play_longPrep94_45 (by omega) inside clock
  · exact play_longPrep94_47 (by omega) inside clock
  · exact play_longPrep94_59 (by omega) inside clock

def longPrep94_81 : Guide94 := ⟨(-1,4),(2,3),6,(-1,4),(2,-1)⟩

theorem play_longPrep94_81 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_81.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_81.w) (add45 z longPrep94_81.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_64,longPrep94_65,longPrep94_80]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_64 (by omega) inside clock
  · exact play_longPrep94_65 (by omega) inside clock
  · exact play_longPrep94_80 (by omega) inside clock

def longPrep94_82 : Guide94 := ⟨(-2,3),(1,-3),1,(-1,2),(1,-3)⟩

theorem play_longPrep94_82 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_82.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_82.w) (add45 z longPrep94_82.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_22,row94_34]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_22∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_34∈book94) (by omega) inside clock

def longPrep94_83 : Guide94 := ⟨(-1,5),(2,-1),6,(-1,4),(2,-1)⟩

theorem play_longPrep94_83 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_83.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_83.w) (add45 z longPrep94_83.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_64,longPrep94_65,longPrep94_66]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_64 (by omega) inside clock
  · exact play_longPrep94_65 (by omega) inside clock
  · exact play_longPrep94_66 (by omega) inside clock

def longPrep94_84 : Guide94 := ⟨(-2,4),(1,3),5,(-2,4),(1,-2)⟩

theorem play_longPrep94_84 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_84.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_84.w) (add45 z longPrep94_84.q) z := by
  apply checkedLong94 (H:=6) (kids:=[row94_15,longPrep94_82,longPrep94_83]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_15∈book94) (by omega) inside clock
  · exact play_longPrep94_82 (by omega) inside clock
  · exact play_longPrep94_83 (by omega) inside clock

def longPrep94_85 : Guide94 := ⟨(-2,3),(3,4),4,(-2,3),(1,2)⟩

theorem play_longPrep94_85 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_85.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_85.w) (add45 z longPrep94_85.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_79,longPrep94_81,longPrep94_84]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_79 (by omega) inside clock
  · exact play_longPrep94_81 (by omega) inside clock
  · exact play_longPrep94_84 (by omega) inside clock

def longPrep94_86 : Guide94 := ⟨(-2,1),(2,3),0,(-2,1),(1,2)⟩

theorem play_longPrep94_86 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_86.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_86.w) (add45 z longPrep94_86.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_0,longPrep94_1]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact play_longPrep94_0 (by omega) inside clock
  · exact play_longPrep94_1 (by omega) inside clock

def longPrep94_87 : Guide94 := ⟨(-3,-1),(1,2),0,(-2,0),(1,2)⟩

theorem play_longPrep94_87 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_87.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_87.w) (add45 z longPrep94_87.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_21]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact play_longPrep94_21 (by omega) inside clock

def longPrep94_88 : Guide94 := ⟨(-2,0),(2,3),0,(-2,0),(1,2)⟩

theorem play_longPrep94_88 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_88.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_88.w) (add45 z longPrep94_88.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_21]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact play_longPrep94_21 (by omega) inside clock

def longPrep94_89 : Guide94 := ⟨(-3,2),(1,2),0,(-2,2),(1,2)⟩

theorem play_longPrep94_89 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_89.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_89.w) (add45 z longPrep94_89.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_1,row94_29]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_1∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_29∈book94) (by omega) inside clock

def longPrep94_90 : Guide94 := ⟨(-2,1),(2,4),0,(-2,1),(2,1)⟩

theorem play_longPrep94_90 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_90.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_90.w) (add45 z longPrep94_90.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_40,longPrep94_89]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact play_longPrep94_40 (by omega) inside clock
  · exact play_longPrep94_89 (by omega) inside clock

def longPrep94_91 : Guide94 := ⟨(-3,1),(1,4),6,(-2,2),(1,4)⟩

theorem play_longPrep94_91 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_91.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_91.w) (add45 z longPrep94_91.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_21,longPrep94_25,longPrep94_28,longPrep94_32]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_21 (by omega) inside clock
  · exact play_longPrep94_25 (by omega) inside clock
  · exact play_longPrep94_28 (by omega) inside clock
  · exact play_longPrep94_32 (by omega) inside clock

def longPrep94_92 : Guide94 := ⟨(-3,1),(1,3),4,(-3,0),(1,3)⟩

theorem play_longPrep94_92 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_92.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_92.w) (add45 z longPrep94_92.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_87,longPrep94_88,longPrep94_90,longPrep94_91]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_87 (by omega) inside clock
  · exact play_longPrep94_88 (by omega) inside clock
  · exact play_longPrep94_90 (by omega) inside clock
  · exact play_longPrep94_91 (by omega) inside clock

def longPrep94_93 : Guide94 := ⟨(-2,2),(2,4),1,(-2,2),(2,1)⟩

theorem play_longPrep94_93 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_93.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_93.w) (add45 z longPrep94_93.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_26,row94_20,row94_28]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_26∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_20∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_28∈book94) (by omega) inside clock

def longPrep94_94 : Guide94 := ⟨(-2,1),(1,4),0,(-2,1),(1,2)⟩

theorem play_longPrep94_94 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_94.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_94.w) (add45 z longPrep94_94.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_0,longPrep94_1]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact play_longPrep94_0 (by omega) inside clock
  · exact play_longPrep94_1 (by omega) inside clock

def longPrep94_95 : Guide94 := ⟨(1,2),(4,3),1,(1,2),(-1,-2)⟩

theorem play_longPrep94_95 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_95.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_95.w) (add45 z longPrep94_95.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_35m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_35m∈book94) (by omega) inside clock

def longPrep94_96 : Guide94 := ⟨(0,2),(3,5),2,(0,2),(3,3)⟩

theorem play_longPrep94_96 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_96.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_96.w) (add45 z longPrep94_96.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_95,longPrep94_0,longPrep94_13,longPrep94_14]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_95 (by omega) inside clock
  · exact play_longPrep94_0 (by omega) inside clock
  · exact play_longPrep94_13 (by omega) inside clock
  · exact play_longPrep94_14 (by omega) inside clock

def longPrep94_97 : Guide94 := ⟨(-2,2),(1,5),0,(-2,2),(1,2)⟩

theorem play_longPrep94_97 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_97.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_97.w) (add45 z longPrep94_97.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_1,row94_29]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_1∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_29∈book94) (by omega) inside clock

def longPrep94_98 : Guide94 := ⟨(0,3),(3,6),5,(0,3),(3,-1)⟩

theorem play_longPrep94_98 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_98.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_98.w) (add45 z longPrep94_98.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_44m,row94_8,row94_42m,row94_17]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_44m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_42m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_17∈book94) (by omega) inside clock

def longPrep94_99 : Guide94 := ⟨(-1,3),(2,6),4,(-1,3),(2,-1)⟩

theorem play_longPrep94_99 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_99.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_99.w) (add45 z longPrep94_99.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_8,row94_43,row94_3]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3∈book94) (by omega) inside clock

def longPrep94_100 : Guide94 := ⟨(-2,3),(1,6),4,(-2,3),(1,-2)⟩

theorem play_longPrep94_100 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_100.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_100.w) (add45 z longPrep94_100.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_55,longPrep94_56,longPrep94_57]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_55 (by omega) inside clock
  · exact play_longPrep94_56 (by omega) inside clock
  · exact play_longPrep94_57 (by omega) inside clock

def longPrep94_101 : Guide94 := ⟨(-2,3),(2,5),4,(-1,2),(2,5)⟩

theorem play_longPrep94_101 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_101.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_101.w) (add45 z longPrep94_101.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_94,longPrep94_96,longPrep94_97,longPrep94_98,longPrep94_99,longPrep94_100]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_94 (by omega) inside clock
  · exact play_longPrep94_96 (by omega) inside clock
  · exact play_longPrep94_97 (by omega) inside clock
  · exact play_longPrep94_98 (by omega) inside clock
  · exact play_longPrep94_99 (by omega) inside clock
  · exact play_longPrep94_100 (by omega) inside clock

def longPrep94_102 : Guide94 := ⟨(-1,2),(2,5),0,(-1,2),(2,0)⟩

theorem play_longPrep94_102 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_102.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_102.w) (add45 z longPrep94_102.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_13,row94_27]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_13∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_27∈book94) (by omega) inside clock

def longPrep94_103 : Guide94 := ⟨(-3,3),(1,5),4,(-2,2),(1,5)⟩

theorem play_longPrep94_103 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_103.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_103.w) (add45 z longPrep94_103.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_94,longPrep94_102,longPrep94_99,longPrep94_100]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_94 (by omega) inside clock
  · exact play_longPrep94_102 (by omega) inside clock
  · exact play_longPrep94_99 (by omega) inside clock
  · exact play_longPrep94_100 (by omega) inside clock

def longPrep94_104 : Guide94 := ⟨(-4,3),(1,4),8,(-3,2),(1,4)⟩

theorem play_longPrep94_104 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_104.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_104.w) (add45 z longPrep94_104.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_86,longPrep94_92,longPrep94_93,longPrep94_101,longPrep94_103]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_86 (by omega) inside clock
  · exact play_longPrep94_92 (by omega) inside clock
  · exact play_longPrep94_93 (by omega) inside clock
  · exact play_longPrep94_101 (by omega) inside clock
  · exact play_longPrep94_103 (by omega) inside clock

def longPrep94_105 : Guide94 := ⟨(-1,2),(3,4),0,(-1,2),(1,2)⟩

theorem play_longPrep94_105 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_105.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_105.w) (add45 z longPrep94_105.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_39,row94_41]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_39∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_41∈book94) (by omega) inside clock

def longPrep94_106 : Guide94 := ⟨(-1,2),(3,5),2,(-1,2),(1,3)⟩

theorem play_longPrep94_106 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_106.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_106.w) (add45 z longPrep94_106.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_30,row94_10,row94_6]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_30∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_10∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_6∈book94) (by omega) inside clock

def longPrep94_107 : Guide94 := ⟨(1,3),(5,6),4,(1,3),(-2,-1)⟩

theorem play_longPrep94_107 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_107.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_107.w) (add45 z longPrep94_107.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_43m,row94_8m,row94_3m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3m∈book94) (by omega) inside clock

def longPrep94_108 : Guide94 := ⟨(0,3),(4,6),5,(0,3),(-3,-1)⟩

theorem play_longPrep94_108 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_108.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_108.w) (add45 z longPrep94_108.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_8m,row94_44,row94_17m,row94_42]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_44∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_17m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_42∈book94) (by omega) inside clock

def longPrep94_109 : Guide94 := ⟨(-1,3),(3,6),5,(-1,3),(3,-1)⟩

theorem play_longPrep94_109 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_109.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_109.w) (add45 z longPrep94_109.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_51,longPrep94_45,longPrep94_47,longPrep94_59]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_51 (by omega) inside clock
  · exact play_longPrep94_45 (by omega) inside clock
  · exact play_longPrep94_47 (by omega) inside clock
  · exact play_longPrep94_59 (by omega) inside clock

def longPrep94_110 : Guide94 := ⟨(0,3),(4,5),3,(0,2),(4,5)⟩

theorem play_longPrep94_110 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_110.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_110.w) (add45 z longPrep94_110.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_106,longPrep94_107,longPrep94_108,longPrep94_109]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_106 (by omega) inside clock
  · exact play_longPrep94_107 (by omega) inside clock
  · exact play_longPrep94_108 (by omega) inside clock
  · exact play_longPrep94_109 (by omega) inside clock

def longPrep94_111 : Guide94 := ⟨(0,3),(-3,-2),2,(0,2),(-3,-2)⟩

theorem play_longPrep94_111 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_111.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_111.w) (add45 z longPrep94_111.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_44,row94_17m,row94_3m,row94_42]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_44∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_17m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_42∈book94) (by omega) inside clock

def longPrep94_112 : Guide94 := ⟨(1,2),(-3,-2),1,(1,2),(-1,-2)⟩

theorem play_longPrep94_112 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_112.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_112.w) (add45 z longPrep94_112.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_35m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_35m∈book94) (by omega) inside clock

def longPrep94_113 : Guide94 := ⟨(-1,2),(-5,-2),1,(-1,2),(1,-2)⟩

theorem play_longPrep94_113 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_113.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_113.w) (add45 z longPrep94_113.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_35]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_35∈book94) (by omega) inside clock

def longPrep94_114 : Guide94 := ⟨(1,3),(-3,-1),2,(1,2),(-3,-1)⟩

theorem play_longPrep94_114 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_114.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_114.w) (add45 z longPrep94_114.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_19m,row94_4m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_19m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_4m∈book94) (by omega) inside clock

def longPrep94_115 : Guide94 := ⟨(0,3),(-4,-1),4,(0,3),(-2,-1)⟩

theorem play_longPrep94_115 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_115.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_115.w) (add45 z longPrep94_115.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_50m,row94_49,row94_11]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_50m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_49∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_11∈book94) (by omega) inside clock

def longPrep94_116 : Guide94 := ⟨(-1,3),(-5,-1),4,(-1,3),(2,-1)⟩

theorem play_longPrep94_116 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_116.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_116.w) (add45 z longPrep94_116.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_8,row94_43,row94_3]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3∈book94) (by omega) inside clock

def longPrep94_117 : Guide94 := ⟨(-1,3),(-4,-2),2,(0,2),(-4,-2)⟩

theorem play_longPrep94_117 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_117.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_117.w) (add45 z longPrep94_117.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_112,longPrep94_113,longPrep94_114,longPrep94_115,longPrep94_116]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_112 (by omega) inside clock
  · exact play_longPrep94_113 (by omega) inside clock
  · exact play_longPrep94_114 (by omega) inside clock
  · exact play_longPrep94_115 (by omega) inside clock
  · exact play_longPrep94_116 (by omega) inside clock

def longPrep94_118 : Guide94 := ⟨(1,4),(-2,-1),4,(0,3),(-2,-1)⟩

theorem play_longPrep94_118 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_118.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_118.w) (add45 z longPrep94_118.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_50m,row94_49,row94_11]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_50m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_49∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_11∈book94) (by omega) inside clock

def longPrep94_119 : Guide94 := ⟨(0,2),(-4,-2),0,(0,2),(-2,0)⟩

theorem play_longPrep94_119 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_119.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_119.w) (add45 z longPrep94_119.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_31m,row94_23]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_31m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_23∈book94) (by omega) inside clock

def longPrep94_120 : Guide94 := ⟨(-1,4),(-4,-1),5,(0,3),(-4,-1)⟩

theorem play_longPrep94_120 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_120.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_120.w) (add45 z longPrep94_120.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_112,longPrep94_119,longPrep94_113,longPrep94_114,longPrep94_116]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_112 (by omega) inside clock
  · exact play_longPrep94_119 (by omega) inside clock
  · exact play_longPrep94_113 (by omega) inside clock
  · exact play_longPrep94_114 (by omega) inside clock
  · exact play_longPrep94_116 (by omega) inside clock

def longPrep94_121 : Guide94 := ⟨(0,4),(4,6),6,(0,4),(-3,-1)⟩

theorem play_longPrep94_121 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_121.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_121.w) (add45 z longPrep94_121.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_111,longPrep94_117,longPrep94_118,longPrep94_120]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_111 (by omega) inside clock
  · exact play_longPrep94_117 (by omega) inside clock
  · exact play_longPrep94_118 (by omega) inside clock
  · exact play_longPrep94_120 (by omega) inside clock

def longPrep94_122 : Guide94 := ⟨(-1,4),(3,6),6,(-1,4),(3,-1)⟩

theorem play_longPrep94_122 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_122.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_122.w) (add45 z longPrep94_122.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_49,longPrep94_50,longPrep94_52,longPrep94_53]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_49 (by omega) inside clock
  · exact play_longPrep94_50 (by omega) inside clock
  · exact play_longPrep94_52 (by omega) inside clock
  · exact play_longPrep94_53 (by omega) inside clock

def longPrep94_123 : Guide94 := ⟨(-2,4),(2,6),8,(-2,4),(2,-1)⟩

theorem play_longPrep94_123 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_123.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_123.w) (add45 z longPrep94_123.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_50,longPrep94_58,longPrep94_60]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_50 (by omega) inside clock
  · exact play_longPrep94_58 (by omega) inside clock
  · exact play_longPrep94_60 (by omega) inside clock

def longPrep94_124 : Guide94 := ⟨(-2,4),(3,5),6,(-1,3),(3,5)⟩

theorem play_longPrep94_124 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_124.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_124.w) (add45 z longPrep94_124.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_105,longPrep94_93,longPrep94_110,longPrep94_101,longPrep94_121,longPrep94_122,longPrep94_123]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_105 (by omega) inside clock
  · exact play_longPrep94_93 (by omega) inside clock
  · exact play_longPrep94_110 (by omega) inside clock
  · exact play_longPrep94_101 (by omega) inside clock
  · exact play_longPrep94_121 (by omega) inside clock
  · exact play_longPrep94_122 (by omega) inside clock
  · exact play_longPrep94_123 (by omega) inside clock

def longPrep94_125 : Guide94 := ⟨(-3,2),(1,4),4,(-3,2),(1,3)⟩

theorem play_longPrep94_125 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_125.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_125.w) (add45 z longPrep94_125.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_22,longPrep94_36,longPrep94_33,longPrep94_34]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_22 (by omega) inside clock
  · exact play_longPrep94_36 (by omega) inside clock
  · exact play_longPrep94_33 (by omega) inside clock
  · exact play_longPrep94_34 (by omega) inside clock

def longPrep94_126 : Guide94 := ⟨(0,2),(2,-4),0,(0,2),(-2,0)⟩

theorem play_longPrep94_126 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_126.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_126.w) (add45 z longPrep94_126.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_31m,row94_23]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_31m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_23∈book94) (by omega) inside clock

def longPrep94_127 : Guide94 := ⟨(0,3),(2,-3),1,(0,2),(2,-3)⟩

theorem play_longPrep94_127 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_127.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_127.w) (add45 z longPrep94_127.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_38,row94_16m,row94_34]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_38∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_16m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_34∈book94) (by omega) inside clock

def longPrep94_128 : Guide94 := ⟨(-1,3),(1,-3),1,(-1,2),(1,-3)⟩

theorem play_longPrep94_128 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_128.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_128.w) (add45 z longPrep94_128.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_22,row94_34]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_22∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_34∈book94) (by omega) inside clock

def longPrep94_129 : Guide94 := ⟨(-1,2),(3,-2),1,(-1,2),(1,-4)⟩

theorem play_longPrep94_129 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_129.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_129.w) (add45 z longPrep94_129.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_126,longPrep94_127,longPrep94_128]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_126 (by omega) inside clock
  · exact play_longPrep94_127 (by omega) inside clock
  · exact play_longPrep94_128 (by omega) inside clock

def longPrep94_130 : Guide94 := ⟨(1,2),(5,-1),2,(1,2),(-3,-1)⟩

theorem play_longPrep94_130 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_130.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_130.w) (add45 z longPrep94_130.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_19m,row94_4m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_19m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_4m∈book94) (by omega) inside clock

def longPrep94_131 : Guide94 := ⟨(-1,2),(3,-1),0,(-1,2),(2,0)⟩

theorem play_longPrep94_131 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_131.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_131.w) (add45 z longPrep94_131.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_13,row94_27]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_13∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_27∈book94) (by omega) inside clock

def longPrep94_132 : Guide94 := ⟨(0,3),(4,-1),3,(0,2),(4,-1)⟩

theorem play_longPrep94_132 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_132.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_132.w) (add45 z longPrep94_132.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_130,longPrep94_131]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact play_longPrep94_130 (by omega) inside clock
  · exact play_longPrep94_131 (by omega) inside clock

def longPrep94_133 : Guide94 := ⟨(-2,3),(2,-1),4,(-2,3),(1,-2)⟩

theorem play_longPrep94_133 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_133.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_133.w) (add45 z longPrep94_133.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_55,longPrep94_56,longPrep94_57]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_55 (by omega) inside clock
  · exact play_longPrep94_56 (by omega) inside clock
  · exact play_longPrep94_57 (by omega) inside clock

def longPrep94_134 : Guide94 := ⟨(-1,3),(3,5),5,(-1,3),(3,-1)⟩

theorem play_longPrep94_134 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_134.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_134.w) (add45 z longPrep94_134.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_51,longPrep94_129,longPrep94_132,longPrep94_133]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_51 (by omega) inside clock
  · exact play_longPrep94_129 (by omega) inside clock
  · exact play_longPrep94_132 (by omega) inside clock
  · exact play_longPrep94_133 (by omega) inside clock

def longPrep94_135 : Guide94 := ⟨(-3,4),(1,6),8,(-3,4),(1,-2)⟩

theorem play_longPrep94_135 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_135.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_135.w) (add45 z longPrep94_135.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_62,longPrep94_63,longPrep94_67]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_62 (by omega) inside clock
  · exact play_longPrep94_63 (by omega) inside clock
  · exact play_longPrep94_67 (by omega) inside clock

def longPrep94_136 : Guide94 := ⟨(-3,4),(2,5),8,(-2,3),(2,5)⟩

theorem play_longPrep94_136 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_136.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_136.w) (add45 z longPrep94_136.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_105,longPrep94_93,longPrep94_125,longPrep94_134,longPrep94_103,longPrep94_122,longPrep94_123,longPrep94_135]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_105 (by omega) inside clock
  · exact play_longPrep94_93 (by omega) inside clock
  · exact play_longPrep94_125 (by omega) inside clock
  · exact play_longPrep94_134 (by omega) inside clock
  · exact play_longPrep94_103 (by omega) inside clock
  · exact play_longPrep94_122 (by omega) inside clock
  · exact play_longPrep94_123 (by omega) inside clock
  · exact play_longPrep94_135 (by omega) inside clock

def longPrep94_137 : Guide94 := ⟨(-4,4),(1,5),8,(-3,3),(1,5)⟩

theorem play_longPrep94_137 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_137.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_137.w) (add45 z longPrep94_137.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_93,longPrep94_125,longPrep94_101,longPrep94_123,longPrep94_135]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_93 (by omega) inside clock
  · exact play_longPrep94_125 (by omega) inside clock
  · exact play_longPrep94_101 (by omega) inside clock
  · exact play_longPrep94_123 (by omega) inside clock
  · exact play_longPrep94_135 (by omega) inside clock

def longPrep94_138 : Guide94 := ⟨(-4,4),(2,4),9,(-3,3),(2,4)⟩

theorem play_longPrep94_138 {n k : ℕ} {z : P45} (high : 9≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_138.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_138.w) (add45 z longPrep94_138.q) z := by
  apply checkedLong94 (H:=8) (kids:=[longPrep94_20,longPrep94_38,longPrep94_85,longPrep94_104,longPrep94_124,longPrep94_136,longPrep94_137]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_20 (by omega) inside clock
  · exact play_longPrep94_38 (by omega) inside clock
  · exact play_longPrep94_85 (by omega) inside clock
  · exact play_longPrep94_104 (by omega) inside clock
  · exact play_longPrep94_124 (by omega) inside clock
  · exact play_longPrep94_136 (by omega) inside clock
  · exact play_longPrep94_137 (by omega) inside clock

def longPrep94_139 : Guide94 := ⟨(-3,3),(2,4),6,(-3,3),(1,3)⟩

theorem play_longPrep94_139 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_139.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_139.w) (add45 z longPrep94_139.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_41,longPrep94_76,longPrep94_61,longPrep94_68]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_41 (by omega) inside clock
  · exact play_longPrep94_76 (by omega) inside clock
  · exact play_longPrep94_61 (by omega) inside clock
  · exact play_longPrep94_68 (by omega) inside clock

def longPrep94_140 : Guide94 := ⟨(-5,4),(1,4),8,(-4,3),(1,4)⟩

theorem play_longPrep94_140 {n k : ℕ} {z : P45} (high : 9≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_140.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_140.w) (add45 z longPrep94_140.q) z := by
  apply checkedLong94 (H:=8) (kids:=[longPrep94_20,longPrep94_38,longPrep94_139,longPrep94_136,longPrep94_137]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_20 (by omega) inside clock
  · exact play_longPrep94_38 (by omega) inside clock
  · exact play_longPrep94_139 (by omega) inside clock
  · exact play_longPrep94_136 (by omega) inside clock
  · exact play_longPrep94_137 (by omega) inside clock

def longPrep94_141 : Guide94 := ⟨(-6,4),(1,3),8,(-5,3),(1,3)⟩

theorem play_longPrep94_141 {n k : ℕ} {z : P45} (high : 10≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_141.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_141.w) (add45 z longPrep94_141.q) z := by
  apply checkedLong94 (H:=9) (kids:=[longPrep94_39,longPrep94_78,longPrep94_138,longPrep94_140]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_39 (by omega) inside clock
  · exact play_longPrep94_78 (by omega) inside clock
  · exact play_longPrep94_138 (by omega) inside clock
  · exact play_longPrep94_140 (by omega) inside clock

def longPrep94_142 : Guide94 := ⟨(-2,3),(3,2),4,(-2,3),(1,2)⟩

theorem play_longPrep94_142 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_142.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_142.w) (add45 z longPrep94_142.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_79,longPrep94_81,longPrep94_84]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_79 (by omega) inside clock
  · exact play_longPrep94_81 (by omega) inside clock
  · exact play_longPrep94_84 (by omega) inside clock

def longPrep94_143 : Guide94 := ⟨(-4,3),(1,2),4,(-4,2),(1,2)⟩

theorem play_longPrep94_143 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_143.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_143.w) (add45 z longPrep94_143.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_23,longPrep94_35,longPrep94_37]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_23 (by omega) inside clock
  · exact play_longPrep94_35 (by omega) inside clock
  · exact play_longPrep94_37 (by omega) inside clock

def longPrep94_144 : Guide94 := ⟨(-3,2),(3,2),2,(-3,2),(2,1)⟩

theorem play_longPrep94_144 {n k : ℕ} {z : P45} (high : 9≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_144.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_144.w) (add45 z longPrep94_144.q) z := by
  apply checkedLong94 (H:=8) (kids:=[longPrep94_5,longPrep94_142,longPrep94_143]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_5 (by omega) inside clock
  · exact play_longPrep94_142 (by omega) inside clock
  · exact play_longPrep94_143 (by omega) inside clock

def longPrep94_145 : Guide94 := ⟨(-3,0),(1,2),0,(-2,0),(1,2)⟩

theorem play_longPrep94_145 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_145.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_145.w) (add45 z longPrep94_145.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_21]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact play_longPrep94_21 (by omega) inside clock

def longPrep94_146 : Guide94 := ⟨(-3,-1),(2,1),0,(-2,-1),(2,1)⟩

theorem play_longPrep94_146 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_146.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_146.w) (add45 z longPrep94_146.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_145]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact play_longPrep94_145 (by omega) inside clock

def longPrep94_147 : Guide94 := ⟨(-2,0),(2,1),0,(-2,0),(1,2)⟩

theorem play_longPrep94_147 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_147.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_147.w) (add45 z longPrep94_147.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_21]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact play_longPrep94_21 (by omega) inside clock

def longPrep94_148 : Guide94 := ⟨(-3,1),(2,3),4,(-3,1),(1,2)⟩

theorem play_longPrep94_148 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_148.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_148.w) (add45 z longPrep94_148.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_147,longPrep94_36,longPrep94_24]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_147 (by omega) inside clock
  · exact play_longPrep94_36 (by omega) inside clock
  · exact play_longPrep94_24 (by omega) inside clock

def longPrep94_149 : Guide94 := ⟨(-4,1),(1,3),4,(-3,0),(1,3)⟩

theorem play_longPrep94_149 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_149.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_149.w) (add45 z longPrep94_149.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_87,longPrep94_88,longPrep94_90,longPrep94_91]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_87 (by omega) inside clock
  · exact play_longPrep94_88 (by omega) inside clock
  · exact play_longPrep94_90 (by omega) inside clock
  · exact play_longPrep94_91 (by omega) inside clock

def longPrep94_150 : Guide94 := ⟨(-4,1),(1,2),4,(-4,0),(1,2)⟩

theorem play_longPrep94_150 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_150.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_150.w) (add45 z longPrep94_150.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_146,longPrep94_148,longPrep94_149]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_146 (by omega) inside clock
  · exact play_longPrep94_148 (by omega) inside clock
  · exact play_longPrep94_149 (by omega) inside clock

def longPrep94_151 : Guide94 := ⟨(-5,3),(1,3),8,(-4,2),(1,3)⟩

theorem play_longPrep94_151 {n k : ℕ} {z : P45} (high : 9≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_151.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_151.w) (add45 z longPrep94_151.q) z := by
  apply checkedLong94 (H:=8) (kids:=[longPrep94_150,longPrep94_20,longPrep94_139,longPrep94_104]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_150 (by omega) inside clock
  · exact play_longPrep94_20 (by omega) inside clock
  · exact play_longPrep94_139 (by omega) inside clock
  · exact play_longPrep94_104 (by omega) inside clock

def longPrep94_152 : Guide94 := ⟨(-1,2),(4,3),1,(-1,2),(2,1)⟩

theorem play_longPrep94_152 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_152.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_152.w) (add45 z longPrep94_152.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_36,row94_32,row94_37]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_36∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_32∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_37∈book94) (by omega) inside clock

def longPrep94_153 : Guide94 := ⟨(1,2),(6,-3),1,(1,2),(-1,-3)⟩

theorem play_longPrep94_153 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_153.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_153.w) (add45 z longPrep94_153.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_22m,row94_34m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_22m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_34m∈book94) (by omega) inside clock

def longPrep94_154 : Guide94 := ⟨(-1,2),(4,-3),1,(-1,2),(1,-3)⟩

theorem play_longPrep94_154 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_154.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_154.w) (add45 z longPrep94_154.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_22,row94_34]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_22∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_34∈book94) (by omega) inside clock

def longPrep94_155 : Guide94 := ⟨(1,3),(6,-2),4,(1,3),(-1,-2)⟩

theorem play_longPrep94_155 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_155.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_155.w) (add45 z longPrep94_155.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_38m,row94_22m,row94_7m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_38m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_22m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_7m∈book94) (by omega) inside clock

def longPrep94_156 : Guide94 := ⟨(1,2),(6,-2),1,(1,2),(-1,-2)⟩

theorem play_longPrep94_156 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_156.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_156.w) (add45 z longPrep94_156.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_35m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_35m∈book94) (by omega) inside clock

def longPrep94_157 : Guide94 := ⟨(-1,2),(4,-2),0,(-1,2),(2,0)⟩

theorem play_longPrep94_157 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_157.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_157.w) (add45 z longPrep94_157.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_13,row94_27]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_13∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_27∈book94) (by omega) inside clock

def longPrep94_158 : Guide94 := ⟨(1,3),(6,-1),4,(1,3),(-2,-1)⟩

theorem play_longPrep94_158 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_158.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_158.w) (add45 z longPrep94_158.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_43m,row94_8m,row94_3m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3m∈book94) (by omega) inside clock

def longPrep94_159 : Guide94 := ⟨(0,3),(5,-1),4,(0,3),(2,-1)⟩

theorem play_longPrep94_159 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_159.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_159.w) (add45 z longPrep94_159.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_49m,row94_50,row94_11m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_49m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_50∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_11m∈book94) (by omega) inside clock

def longPrep94_160 : Guide94 := ⟨(-1,3),(4,-1),4,(-1,3),(2,-1)⟩

theorem play_longPrep94_160 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_160.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_160.w) (add45 z longPrep94_160.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_8,row94_43,row94_3]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3∈book94) (by omega) inside clock

def longPrep94_161 : Guide94 := ⟨(0,3),(5,-2),2,(0,2),(5,-2)⟩

theorem play_longPrep94_161 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_161.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_161.w) (add45 z longPrep94_161.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_156,longPrep94_157,longPrep94_158,longPrep94_159,longPrep94_160]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_156 (by omega) inside clock
  · exact play_longPrep94_157 (by omega) inside clock
  · exact play_longPrep94_158 (by omega) inside clock
  · exact play_longPrep94_159 (by omega) inside clock
  · exact play_longPrep94_160 (by omega) inside clock

def longPrep94_162 : Guide94 := ⟨(-1,3),(4,-2),2,(0,2),(4,-2)⟩

theorem play_longPrep94_162 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_162.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_162.w) (add45 z longPrep94_162.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_44,longPrep94_45,longPrep94_46,longPrep94_47,longPrep94_48]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_44 (by omega) inside clock
  · exact play_longPrep94_45 (by omega) inside clock
  · exact play_longPrep94_46 (by omega) inside clock
  · exact play_longPrep94_47 (by omega) inside clock
  · exact play_longPrep94_48 (by omega) inside clock

def longPrep94_163 : Guide94 := ⟨(0,3),(5,-3),2,(0,2),(5,-3)⟩

theorem play_longPrep94_163 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_163.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_163.w) (add45 z longPrep94_163.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_153,longPrep94_154,longPrep94_155,longPrep94_161,longPrep94_162]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_153 (by omega) inside clock
  · exact play_longPrep94_154 (by omega) inside clock
  · exact play_longPrep94_155 (by omega) inside clock
  · exact play_longPrep94_161 (by omega) inside clock
  · exact play_longPrep94_162 (by omega) inside clock

def longPrep94_164 : Guide94 := ⟨(1,2),(5,-3),1,(1,2),(-1,-3)⟩

theorem play_longPrep94_164 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_164.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_164.w) (add45 z longPrep94_164.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_22m,row94_34m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_22m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_34m∈book94) (by omega) inside clock

def longPrep94_165 : Guide94 := ⟨(1,3),(5,-2),2,(0,2),(5,-2)⟩

theorem play_longPrep94_165 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_165.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_165.w) (add45 z longPrep94_165.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_156,longPrep94_157,longPrep94_158,longPrep94_159,longPrep94_160]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_156 (by omega) inside clock
  · exact play_longPrep94_157 (by omega) inside clock
  · exact play_longPrep94_158 (by omega) inside clock
  · exact play_longPrep94_159 (by omega) inside clock
  · exact play_longPrep94_160 (by omega) inside clock

def longPrep94_166 : Guide94 := ⟨(-1,3),(4,-3),2,(0,2),(4,-3)⟩

theorem play_longPrep94_166 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_166.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_166.w) (add45 z longPrep94_166.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_164,longPrep94_165,longPrep94_49,longPrep94_50]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_164 (by omega) inside clock
  · exact play_longPrep94_165 (by omega) inside clock
  · exact play_longPrep94_49 (by omega) inside clock
  · exact play_longPrep94_50 (by omega) inside clock

def longPrep94_167 : Guide94 := ⟨(1,3),(2,-3),1,(0,2),(2,-3)⟩

theorem play_longPrep94_167 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_167.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_167.w) (add45 z longPrep94_167.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_38,row94_16m,row94_34]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_38∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_16m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_34∈book94) (by omega) inside clock

def longPrep94_168 : Guide94 := ⟨(0,3),(1,-3),1,(-1,2),(1,-3)⟩

theorem play_longPrep94_168 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_168.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_168.w) (add45 z longPrep94_168.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_22,row94_34]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_22∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_34∈book94) (by omega) inside clock

def longPrep94_169 : Guide94 := ⟨(1,4),(3,-1),5,(0,3),(3,-1)⟩

theorem play_longPrep94_169 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_169.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_169.w) (add45 z longPrep94_169.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_44m,row94_8,row94_42m,row94_17]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_44m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_42m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_17∈book94) (by omega) inside clock

def longPrep94_170 : Guide94 := ⟨(1,5),(2,-1),6,(0,4),(2,-1)⟩

theorem play_longPrep94_170 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_170.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_170.w) (add45 z longPrep94_170.q) z := by
  apply checkedLong94 (H:=5) (kids:=[row94_16m,row94_34,longPrep94_169]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_16m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_34∈book94) (by omega) inside clock
  · exact play_longPrep94_169 (by omega) inside clock

def longPrep94_171 : Guide94 := ⟨(0,4),(5,-2),5,(0,4),(1,-2)⟩

theorem play_longPrep94_171 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_171.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_171.w) (add45 z longPrep94_171.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_167,longPrep94_168,longPrep94_170]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_167 (by omega) inside clock
  · exact play_longPrep94_168 (by omega) inside clock
  · exact play_longPrep94_170 (by omega) inside clock

def longPrep94_172 : Guide94 := ⟨(-2,4),(3,-2),5,(-2,4),(1,-2)⟩

theorem play_longPrep94_172 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_172.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_172.w) (add45 z longPrep94_172.q) z := by
  apply checkedLong94 (H:=6) (kids:=[row94_15,longPrep94_82,longPrep94_83]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_15∈book94) (by omega) inside clock
  · exact play_longPrep94_82 (by omega) inside clock
  · exact play_longPrep94_83 (by omega) inside clock

def longPrep94_173 : Guide94 := ⟨(2,3),(-1,-2),1,(1,2),(-1,-2)⟩

theorem play_longPrep94_173 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_173.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_173.w) (add45 z longPrep94_173.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_35m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_35m∈book94) (by omega) inside clock

def longPrep94_174 : Guide94 := ⟨(0,4),(-3,-1),5,(0,3),(-3,-1)⟩

theorem play_longPrep94_174 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_174.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_174.w) (add45 z longPrep94_174.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_8m,row94_44,row94_17m,row94_42]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_44∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_17m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_42∈book94) (by omega) inside clock

def longPrep94_175 : Guide94 := ⟨(1,4),(6,-1),6,(1,4),(-2,-1)⟩

theorem play_longPrep94_175 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_175.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_175.w) (add45 z longPrep94_175.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_173,longPrep94_111,longPrep94_174]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_longPrep94_173 (by omega) inside clock
  · exact play_longPrep94_111 (by omega) inside clock
  · exact play_longPrep94_174 (by omega) inside clock

def longPrep94_176 : Guide94 := ⟨(-1,4),(4,-1),5,(0,3),(4,-1)⟩

theorem play_longPrep94_176 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_176.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_176.w) (add45 z longPrep94_176.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_44,longPrep94_51,longPrep94_45,longPrep94_46,longPrep94_48]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_44 (by omega) inside clock
  · exact play_longPrep94_51 (by omega) inside clock
  · exact play_longPrep94_45 (by omega) inside clock
  · exact play_longPrep94_46 (by omega) inside clock
  · exact play_longPrep94_48 (by omega) inside clock

def longPrep94_177 : Guide94 := ⟨(0,5),(5,-1),8,(0,4),(5,-1)⟩

theorem play_longPrep94_177 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_177.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_177.w) (add45 z longPrep94_177.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_155,longPrep94_161,longPrep94_162,longPrep94_175,longPrep94_176]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_155 (by omega) inside clock
  · exact play_longPrep94_161 (by omega) inside clock
  · exact play_longPrep94_162 (by omega) inside clock
  · exact play_longPrep94_175 (by omega) inside clock
  · exact play_longPrep94_176 (by omega) inside clock

def longPrep94_178 : Guide94 := ⟨(0,2),(5,-2),0,(0,2),(1,2)⟩

theorem play_longPrep94_178 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_178.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_178.w) (add45 z longPrep94_178.q) z := by
  apply checkedLong94 (H:=4) (kids:=[row94_5m,row94_9]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_5m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_9∈book94) (by omega) inside clock

def longPrep94_179 : Guide94 := ⟨(1,4),(5,-1),5,(0,3),(5,-1)⟩

theorem play_longPrep94_179 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_179.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_179.w) (add45 z longPrep94_179.q) z := by
  apply checkedLong94 (H:=5) (kids:=[longPrep94_156,longPrep94_178,longPrep94_157,longPrep94_158,longPrep94_160]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_156 (by omega) inside clock
  · exact play_longPrep94_178 (by omega) inside clock
  · exact play_longPrep94_157 (by omega) inside clock
  · exact play_longPrep94_158 (by omega) inside clock
  · exact play_longPrep94_160 (by omega) inside clock

def longPrep94_180 : Guide94 := ⟨(-1,5),(4,-1),6,(0,4),(4,-1)⟩

theorem play_longPrep94_180 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_180.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_180.w) (add45 z longPrep94_180.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_165,longPrep94_49,longPrep94_50,longPrep94_179,longPrep94_60]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_165 (by omega) inside clock
  · exact play_longPrep94_49 (by omega) inside clock
  · exact play_longPrep94_50 (by omega) inside clock
  · exact play_longPrep94_179 (by omega) inside clock
  · exact play_longPrep94_60 (by omega) inside clock

def longPrep94_181 : Guide94 := ⟨(-2,5),(3,-1),6,(-1,4),(3,-1)⟩

theorem play_longPrep94_181 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_181.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_181.w) (add45 z longPrep94_181.q) z := by
  apply checkedLong94 (H:=6) (kids:=[longPrep94_49,longPrep94_50,longPrep94_52,longPrep94_53]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_longPrep94_49 (by omega) inside clock
  · exact play_longPrep94_50 (by omega) inside clock
  · exact play_longPrep94_52 (by omega) inside clock
  · exact play_longPrep94_53 (by omega) inside clock

def longPrep94_182 : Guide94 := ⟨(-1,4),(4,5),6,(-1,4),(4,-2)⟩

theorem play_longPrep94_182 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_182.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_182.w) (add45 z longPrep94_182.q) z := by
  apply checkedLong94 (H:=7) (kids:=[longPrep94_163,longPrep94_166,longPrep94_171,longPrep94_172,longPrep94_177,longPrep94_180,longPrep94_181]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_163 (by omega) inside clock
  · exact play_longPrep94_166 (by omega) inside clock
  · exact play_longPrep94_171 (by omega) inside clock
  · exact play_longPrep94_172 (by omega) inside clock
  · exact play_longPrep94_177 (by omega) inside clock
  · exact play_longPrep94_180 (by omega) inside clock
  · exact play_longPrep94_181 (by omega) inside clock

def longPrep94_183 : Guide94 := ⟨(-3,4),(3,4),7,(-2,3),(3,4)⟩

theorem play_longPrep94_183 {n k : ℕ} {z : P45} (high : 9≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_183.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_183.w) (add45 z longPrep94_183.q) z := by
  apply checkedLong94 (H:=8) (kids:=[longPrep94_152,longPrep94_20,longPrep94_139,longPrep94_182,longPrep94_124,longPrep94_136]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_152 (by omega) inside clock
  · exact play_longPrep94_20 (by omega) inside clock
  · exact play_longPrep94_139 (by omega) inside clock
  · exact play_longPrep94_182 (by omega) inside clock
  · exact play_longPrep94_124 (by omega) inside clock
  · exact play_longPrep94_136 (by omega) inside clock

def longPrep94_184 : Guide94 := ⟨(-5,4),(2,3),9,(-4,3),(2,3)⟩

theorem play_longPrep94_184 {n k : ℕ} {z : P45} (high : 10≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+longPrep94_184.p≤(k:ℤ)) :
    Win n k (add45 z longPrep94_184.w) (add45 z longPrep94_184.q) z := by
  apply checkedLong94 (H:=9) (kids:=[longPrep94_144,longPrep94_39,longPrep94_151,longPrep94_183,longPrep94_138,longPrep94_140]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact play_longPrep94_144 (by omega) inside clock
  · exact play_longPrep94_39 (by omega) inside clock
  · exact play_longPrep94_151 (by omega) inside clock
  · exact play_longPrep94_183 (by omega) inside clock
  · exact play_longPrep94_138 (by omega) inside clock
  · exact play_longPrep94_140 (by omega) inside clock


local macro "geoBefore94" : tactic =>
  `(tactic| (simp [beforeCross94,raisedSeat94,Arm90.w,Arm90.q,Arm90.b,OnBoard,add45,Prod.ext_iff,
    KAdj,abs_le,wide94,margin94] at * <;> omega))

/-- Before the last cross, the same raised king handles all three
replies, including both descents that leave the old stem. -/
theorem raisedBeforeTight94 {r V : ℕ} (high : 12≤V) (band : 3*V+11≤2*r) :
    let c := beforeCross94 r V
    After (4*r+15) (3*V+3) c.w c.q c.b := by
  dsimp only
  let n := 4*r+15
  let c := beforeCross94 r V
  let z : P45 := (2*(r:ℤ)+10,(V:ℤ)-1)
  let J : ℕ := 3*V+3
  have w : c.w=add45 z (-6,3) := by dsimp [c,z];geoBefore94
  have q : c.q=add45 z (1,2) := by dsimp [c,z];geoBefore94
  have b : c.b=z := by dsimp [c,z];geoBefore94
  change After n J c.w c.q c.b
  rw [w,q,b]
  have listed : replies94 (-6,3) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
  refine ⟨?_,?_⟩
  · exact Or.inr ⟨add45 z (-1,1), replyShift94.mpr
      ⟨by dsimp [z,n];geoBefore94,by rw [listed];simp⟩⟩
  · intro raw bm
    let f := (raw.1-z.1,raw.2-z.2)
    have eq : add45 z f=raw := by simp [f,add45,Prod.ext_iff]
    rw [←eq] at bm ⊢
    have mem := (replyShift94.mp bm).2
    rw [listed] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with ff|ff|ff
    · rw [ff]
      refine ⟨fun bad=> (by decide : ((0,-1):P45)≠(1,2)) (shiftEq94.mp bad),?_⟩
      have room : wide94 n (3*V+2) margin94 (add45 z (0,-1)) := by dsimp [z,n];geoBefore94
      have h : 10≤(add45 z (0,-1)).2 := by dsimp [z];geoBefore94
      have p : 3*(add45 z (0,-1)).2+longPrep94_141.p≤((3*V+2:ℕ):ℤ) := by simp [z,add45,longPrep94_141] <;> omega
      have ww : add45 (0,-1) longPrep94_141.w=(-6,3) := by decide
      have qq : add45 (0,-1) longPrep94_141.q=(1,2) := by decide
      have tail := play_longPrep94_141 h room p
      exact liftBudget (by simpa only [←shiftAssoc94,ww,qq] using tail) (by dsimp [J];omega)
    · rw [ff]
      refine ⟨fun bad=> (by decide : ((-1,1):P45)≠(1,2)) (shiftEq94.mp bad),?_⟩
      let S := raisedSeat94 r V 0
      have moved : WMove n (add45 z (-6,3)) (add45 z (1,2)) (add45 z (-1,1)) S.w S.q := by
        left
        exact ⟨by dsimp [z,S];geoBefore94,by dsimp [n,z,S];geoBefore94,
          by dsimp [z,S];geoBefore94,by dsimp [z,S];geoBefore94,
          by dsimp [z,S];geoBefore94,by dsimp [z,S];geoBefore94⟩
      have window : After n (3*V+2) S.w S.q (add45 z (-1,1)) := by
        have coe : ((3*(V:ℤ)+2).toNat:ℤ)=3*(V:ℤ)+2 := by omega
        have room : wide94 n (3*(V:ℤ)+2).toNat (margin94+1) (2*(r:ℤ)+9,(V:ℤ)) := by
          simp [wide94,margin94,n,coe]
          omega
        have h := spliceGate0_94 (k:=3*V+2) (by omega) (by omega) room
        have wEq : 2*(r:ℤ)+9+(-4)=2*(r:ℤ)+5 := by omega
        have qEq : 2*(r:ℤ)+9+2=2*(r:ℤ)+11 := by omega
        have bEq : add45 z (-1,1)=(2*(r:ℤ)+9,(V:ℤ)) := by dsimp [z];geoBefore94
        rw [bEq]
        simpa [S,raisedSeat94,Arm90.w,Arm90.q,wEq,qEq] using h
      have age : 3*V+2+1=J := by rfl
      rw [←age]
      exact ⟨S.w,S.q,moved,window.1,window.2⟩
    · rw [ff]
      refine ⟨fun bad=> (by decide : ((-1,-1):P45)≠(1,2)) (shiftEq94.mp bad),?_⟩
      have room : wide94 n (3*V+3) margin94 (add45 z (-1,-1)) := by dsimp [z,n];geoBefore94
      have h : 10≤(add45 z (-1,-1)).2 := by dsimp [z];geoBefore94
      have p : 3*(add45 z (-1,-1)).2+longPrep94_184.p≤((3*V+3:ℕ):ℤ) := by simp [z,add45,longPrep94_184] <;> omega
      have ww : add45 (-1,-1) longPrep94_184.w=(-6,3) := by decide
      have qq : add45 (-1,-1) longPrep94_184.q=(1,2) := by decide
      have tail := play_longPrep94_184 h room p
      exact liftBudget (by simpa only [←shiftAssoc94,ww,qq] using tail) (by dsimp [J];omega)

theorem raisedBeforeAll94 {r V : ℕ} (high : 12≤V) (band : 3*V+11≤2*r) :
    let n := 4*r+15
    let a := earlyArm90 (2*r+8)
    let c := beforeCross94 r V
    RootLine38 n (0,0) (1,0) (((2*r+8:ℕ):ℤ),((2*r+8:ℕ):ℤ)) 4 0 a.w (1,0) a.b ∧
    WMove n a.w (1,0) a.b a.w a.q ∧
    WestTrace91 n (4*r+9-V) a c ∧
    upperT90 n=(4*r+14-V)+(2*r+V+6) ∧
    After n (2*r+V+6) c.w c.q c.b := by
  dsimp only
  have stem := beforeTrace94 (r:=r) (by omega : 9≤V) (by omega)
  have tail := raisedBeforeTight94 high band
  refine ⟨stem.1,stem.2.1,stem.2.2.1,stem.2.2.2,tail.1,?_⟩
  intro f bm
  exact ⟨(tail.2 f bm).1,liftBudget (tail.2 f bm).2 (by omega)⟩

#print axioms raisedBeforeTight94
#print axioms raisedBeforeAll94
end OMA.S_oeis_a225551.SolUpper94

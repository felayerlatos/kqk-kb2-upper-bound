import U94Transient

namespace OMA.S_oeis_a225551.SolUpper94
open KnightRun SolLower45 SolLower38 SolLower90 SolUpper91 SolUpper92
open EdgeBridge (After)
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def prep94_0 : Guide94 := ⟨(-1,2),(2,3),0,(-1,2),(1,2)⟩

theorem play_prep94_0 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_0.p≤(k:ℤ)) :
    Win n k (add45 z prep94_0.w) (add45 z prep94_0.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_39,row94_41]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_39∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_41∈book94) (by omega) inside clock

def prep94_1 : Guide94 := ⟨(-2,2),(1,3),0,(-2,2),(1,2)⟩

theorem play_prep94_1 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_1.p≤(k:ℤ)) :
    Win n k (add45 z prep94_1.w) (add45 z prep94_1.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_1,row94_29]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_1∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_29∈book94) (by omega) inside clock

def prep94_2 : Guide94 := ⟨(-2,1),(2,1),0,(-2,1),(1,2)⟩

theorem play_prep94_2 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_2.p≤(k:ℤ)) :
    Win n k (add45 z prep94_2.w) (add45 z prep94_2.q) z := by
  apply checkedLayer94 (H:=5) (kids:=[prep94_0,prep94_1]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact play_prep94_0 (by omega) inside clock
  · exact play_prep94_1 (by omega) inside clock

def prep94_3 : Guide94 := ⟨(0,2),(4,2),0,(0,2),(2,0)⟩

theorem play_prep94_3 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_3.p≤(k:ℤ)) :
    Win n k (add45 z prep94_3.w) (add45 z prep94_3.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_23m,row94_31]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_23m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_31∈book94) (by omega) inside clock

def prep94_4 : Guide94 := ⟨(0,2),(-1,-3),0,(0,2),(-1,2)⟩

theorem play_prep94_4 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_4.p≤(k:ℤ)) :
    Win n k (add45 z prep94_4.w) (add45 z prep94_4.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_9m,row94_5]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_9m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_5∈book94) (by omega) inside clock

def prep94_5 : Guide94 := ⟨(-1,2),(-2,-3),1,(0,2),(-2,-3)⟩

theorem play_prep94_5 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_5.p≤(k:ℤ)) :
    Win n k (add45 z prep94_5.w) (add45 z prep94_5.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_38m,row94_34m,row94_16]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_38m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_34m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_16∈book94) (by omega) inside clock

def prep94_6 : Guide94 := ⟨(-1,4),(-2,-1),4,(0,3),(-2,-1)⟩

theorem play_prep94_6 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_6.p≤(k:ℤ)) :
    Win n k (add45 z prep94_6.w) (add45 z prep94_6.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_50m,row94_49,row94_11]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_50m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_49∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_11∈book94) (by omega) inside clock

def prep94_7 : Guide94 := ⟨(0,3),(4,3),5,(0,3),(-1,-2)⟩

theorem play_prep94_7 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_7.p≤(k:ℤ)) :
    Win n k (add45 z prep94_7.w) (add45 z prep94_7.q) z := by
  apply checkedLayer94 (H:=5) (kids:=[prep94_4,prep94_5,prep94_6]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_prep94_4 (by omega) inside clock
  · exact play_prep94_5 (by omega) inside clock
  · exact play_prep94_6 (by omega) inside clock

def prep94_8 : Guide94 := ⟨(-2,1),(1,2),0,(-2,2),(1,2)⟩

theorem play_prep94_8 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_8.p≤(k:ℤ)) :
    Win n k (add45 z prep94_8.w) (add45 z prep94_8.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_1,row94_29]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_1∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_29∈book94) (by omega) inside clock

def prep94_9 : Guide94 := ⟨(0,3),(3,4),4,(0,3),(-2,-1)⟩

theorem play_prep94_9 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_9.p≤(k:ℤ)) :
    Win n k (add45 z prep94_9.w) (add45 z prep94_9.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_50m,row94_49,row94_11]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_50m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_49∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_11∈book94) (by omega) inside clock

def prep94_10 : Guide94 := ⟨(-1,3),(2,4),4,(-1,3),(2,-1)⟩

theorem play_prep94_10 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_10.p≤(k:ℤ)) :
    Win n k (add45 z prep94_10.w) (add45 z prep94_10.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_8,row94_43,row94_3]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3∈book94) (by omega) inside clock

def prep94_11 : Guide94 := ⟨(-2,3),(1,4),4,(-2,3),(1,-3)⟩

theorem play_prep94_11 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_11.p≤(k:ℤ)) :
    Win n k (add45 z prep94_11.w) (add45 z prep94_11.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_45,row94_47,row94_15,row94_46]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_45∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_47∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_15∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_46∈book94) (by omega) inside clock

def prep94_12 : Guide94 := ⟨(-2,3),(2,3),4,(-1,2),(2,3)⟩

theorem play_prep94_12 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_12.p≤(k:ℤ)) :
    Win n k (add45 z prep94_12.w) (add45 z prep94_12.q) z := by
  apply checkedLayer94 (H:=5) (kids:=[prep94_8,prep94_1,prep94_9,prep94_10,prep94_11]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_prep94_8 (by omega) inside clock
  · exact play_prep94_1 (by omega) inside clock
  · exact play_prep94_9 (by omega) inside clock
  · exact play_prep94_10 (by omega) inside clock
  · exact play_prep94_11 (by omega) inside clock

def prep94_13 : Guide94 := ⟨(-2,3),(3,2),4,(-1,2),(3,2)⟩

theorem play_prep94_13 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_13.p≤(k:ℤ)) :
    Win n k (add45 z prep94_13.w) (add45 z prep94_13.q) z := by
  apply checkedLayer94 (H:=6) (kids:=[prep94_2,prep94_3,prep94_7,prep94_12]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_prep94_2 (by omega) inside clock
  · exact play_prep94_3 (by omega) inside clock
  · exact play_prep94_7 (by omega) inside clock
  · exact play_prep94_12 (by omega) inside clock

def prep94_14 : Guide94 := ⟨(-2,2),(3,1),1,(-2,2),(2,1)⟩

theorem play_prep94_14 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_14.p≤(k:ℤ)) :
    Win n k (add45 z prep94_14.w) (add45 z prep94_14.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_26,row94_20,row94_28]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_26∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_20∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_28∈book94) (by omega) inside clock

def prep94_15 : Guide94 := ⟨(-3,3),(1,3),4,(-2,2),(1,3)⟩

theorem play_prep94_15 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_15.p≤(k:ℤ)) :
    Win n k (add45 z prep94_15.w) (add45 z prep94_15.q) z := by
  apply checkedLayer94 (H:=5) (kids:=[prep94_8,prep94_0,prep94_10,prep94_11]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_prep94_8 (by omega) inside clock
  · exact play_prep94_0 (by omega) inside clock
  · exact play_prep94_10 (by omega) inside clock
  · exact play_prep94_11 (by omega) inside clock

def prep94_16 : Guide94 := ⟨(-4,3),(1,2),4,(-3,2),(1,2)⟩

theorem play_prep94_16 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_16.p≤(k:ℤ)) :
    Win n k (add45 z prep94_16.w) (add45 z prep94_16.q) z := by
  apply checkedLayer94 (H:=6) (kids:=[prep94_2,prep94_12,prep94_15]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_prep94_2 (by omega) inside clock
  · exact play_prep94_12 (by omega) inside clock
  · exact play_prep94_15 (by omega) inside clock

def prep94_17 : Guide94 := ⟨(-1,2),(3,2),0,(-1,2),(1,2)⟩

theorem play_prep94_17 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_17.p≤(k:ℤ)) :
    Win n k (add45 z prep94_17.w) (add45 z prep94_17.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_39,row94_41]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_39∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_41∈book94) (by omega) inside clock

def prep94_18 : Guide94 := ⟨(-3,2),(1,2),0,(-2,1),(1,2)⟩

theorem play_prep94_18 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_18.p≤(k:ℤ)) :
    Win n k (add45 z prep94_18.w) (add45 z prep94_18.q) z := by
  apply checkedLayer94 (H:=5) (kids:=[prep94_0,prep94_1]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact play_prep94_0 (by omega) inside clock
  · exact play_prep94_1 (by omega) inside clock

def prep94_19 : Guide94 := ⟨(-2,1),(3,1),0,(-2,1),(2,1)⟩

theorem play_prep94_19 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_19.p≤(k:ℤ)) :
    Win n k (add45 z prep94_19.w) (add45 z prep94_19.q) z := by
  apply checkedLayer94 (H:=6) (kids:=[prep94_17,prep94_18]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact play_prep94_17 (by omega) inside clock
  · exact play_prep94_18 (by omega) inside clock

def prep94_20 : Guide94 := ⟨(-2,1),(1,3),2,(-1,2),(1,3)⟩

theorem play_prep94_20 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_20.p≤(k:ℤ)) :
    Win n k (add45 z prep94_20.w) (add45 z prep94_20.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_30,row94_10,row94_6]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_30∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_10∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_6∈book94) (by omega) inside clock

def prep94_21 : Guide94 := ⟨(-3,1),(1,2),0,(-2,0),(1,2)⟩

theorem play_prep94_21 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_21.p≤(k:ℤ)) :
    Win n k (add45 z prep94_21.w) (add45 z prep94_21.q) z := by
  apply checkedLayer94 (H:=5) (kids:=[prep94_20]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact play_prep94_20 (by omega) inside clock

def prep94_22 : Guide94 := ⟨(-3,1),(2,1),0,(-2,0),(2,1)⟩

theorem play_prep94_22 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_22.p≤(k:ℤ)) :
    Win n k (add45 z prep94_22.w) (add45 z prep94_22.q) z := by
  apply checkedLayer94 (H:=6) (kids:=[prep94_21]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact play_prep94_21 (by omega) inside clock

def prep94_23 : Guide94 := ⟨(-1,2),(4,2),0,(-1,2),(2,0)⟩

theorem play_prep94_23 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_23.p≤(k:ℤ)) :
    Win n k (add45 z prep94_23.w) (add45 z prep94_23.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_13,row94_27]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_13∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_27∈book94) (by omega) inside clock

def prep94_24 : Guide94 := ⟨(1,2),(5,3),1,(1,2),(-1,-3)⟩

theorem play_prep94_24 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_24.p≤(k:ℤ)) :
    Win n k (add45 z prep94_24.w) (add45 z prep94_24.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_22m,row94_34m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_22m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_34m∈book94) (by omega) inside clock

def prep94_25 : Guide94 := ⟨(1,3),(5,4),4,(1,3),(-1,-2)⟩

theorem play_prep94_25 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_25.p≤(k:ℤ)) :
    Win n k (add45 z prep94_25.w) (add45 z prep94_25.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_38m,row94_22m,row94_7m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_38m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_22m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_7m∈book94) (by omega) inside clock

def prep94_26 : Guide94 := ⟨(-1,2),(2,4),0,(-1,2),(2,0)⟩

theorem play_prep94_26 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_26.p≤(k:ℤ)) :
    Win n k (add45 z prep94_26.w) (add45 z prep94_26.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_13,row94_27]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_13∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_27∈book94) (by omega) inside clock

def prep94_27 : Guide94 := ⟨(1,3),(4,5),4,(1,3),(-2,-1)⟩

theorem play_prep94_27 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_27.p≤(k:ℤ)) :
    Win n k (add45 z prep94_27.w) (add45 z prep94_27.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_43m,row94_8m,row94_3m]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3m∈book94) (by omega) inside clock

def prep94_28 : Guide94 := ⟨(0,3),(3,5),5,(0,3),(-3,-1)⟩

theorem play_prep94_28 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_28.p≤(k:ℤ)) :
    Win n k (add45 z prep94_28.w) (add45 z prep94_28.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_8m,row94_44,row94_17m,row94_42]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_44∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_17m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_42∈book94) (by omega) inside clock

def prep94_29 : Guide94 := ⟨(-1,3),(2,5),4,(-1,3),(2,-1)⟩

theorem play_prep94_29 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_29.p≤(k:ℤ)) :
    Win n k (add45 z prep94_29.w) (add45 z prep94_29.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_8,row94_43,row94_3]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_8∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_43∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_3∈book94) (by omega) inside clock

def prep94_30 : Guide94 := ⟨(-1,3),(3,4),3,(0,2),(3,4)⟩

theorem play_prep94_30 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_30.p≤(k:ℤ)) :
    Win n k (add45 z prep94_30.w) (add45 z prep94_30.q) z := by
  apply checkedLayer94 (H:=5) (kids:=[prep94_26,prep94_27,prep94_28,prep94_29]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_prep94_26 (by omega) inside clock
  · exact play_prep94_27 (by omega) inside clock
  · exact play_prep94_28 (by omega) inside clock
  · exact play_prep94_29 (by omega) inside clock

def prep94_31 : Guide94 := ⟨(-1,3),(4,3),2,(0,2),(4,3)⟩

theorem play_prep94_31 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_31.p≤(k:ℤ)) :
    Win n k (add45 z prep94_31.w) (add45 z prep94_31.q) z := by
  apply checkedLayer94 (H:=6) (kids:=[prep94_24,prep94_25,prep94_30]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_prep94_24 (by omega) inside clock
  · exact play_prep94_25 (by omega) inside clock
  · exact play_prep94_30 (by omega) inside clock

def prep94_32 : Guide94 := ⟨(-3,2),(1,3),4,(-2,2),(1,3)⟩

theorem play_prep94_32 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_32.p≤(k:ℤ)) :
    Win n k (add45 z prep94_32.w) (add45 z prep94_32.q) z := by
  apply checkedLayer94 (H:=5) (kids:=[prep94_8,prep94_0,prep94_10,prep94_11]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_prep94_8 (by omega) inside clock
  · exact play_prep94_0 (by omega) inside clock
  · exact play_prep94_10 (by omega) inside clock
  · exact play_prep94_11 (by omega) inside clock

def prep94_33 : Guide94 := ⟨(0,2),(3,4),0,(0,2),(1,2)⟩

theorem play_prep94_33 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_33.p≤(k:ℤ)) :
    Win n k (add45 z prep94_33.w) (add45 z prep94_33.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_5m,row94_9]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_5m∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_9∈book94) (by omega) inside clock

def prep94_34 : Guide94 := ⟨(-2,2),(1,4),0,(-2,2),(1,2)⟩

theorem play_prep94_34 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_34.p≤(k:ℤ)) :
    Win n k (add45 z prep94_34.w) (add45 z prep94_34.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_1,row94_29]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_1∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_29∈book94) (by omega) inside clock

def prep94_35 : Guide94 := ⟨(-2,3),(1,5),4,(-2,3),(1,-3)⟩

theorem play_prep94_35 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_35.p≤(k:ℤ)) :
    Win n k (add45 z prep94_35.w) (add45 z prep94_35.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_45,row94_47,row94_15,row94_46]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_45∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_47∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_15∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_46∈book94) (by omega) inside clock

def prep94_36 : Guide94 := ⟨(-2,3),(2,4),6,(-1,2),(2,4)⟩

theorem play_prep94_36 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_36.p≤(k:ℤ)) :
    Win n k (add45 z prep94_36.w) (add45 z prep94_36.q) z := by
  apply checkedLayer94 (H:=5) (kids:=[prep94_20,prep94_33,prep94_34,prep94_28,prep94_29,prep94_35]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact play_prep94_20 (by omega) inside clock
  · exact play_prep94_33 (by omega) inside clock
  · exact play_prep94_34 (by omega) inside clock
  · exact play_prep94_28 (by omega) inside clock
  · exact play_prep94_29 (by omega) inside clock
  · exact play_prep94_35 (by omega) inside clock

def prep94_37 : Guide94 := ⟨(-3,3),(1,4),6,(-2,2),(1,4)⟩

theorem play_prep94_37 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_37.p≤(k:ℤ)) :
    Win n k (add45 z prep94_37.w) (add45 z prep94_37.q) z := by
  apply checkedLayer94 (H:=5) (kids:=[prep94_20,prep94_26,prep94_29,prep94_35]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_prep94_20 (by omega) inside clock
  · exact play_prep94_26 (by omega) inside clock
  · exact play_prep94_29 (by omega) inside clock
  · exact play_prep94_35 (by omega) inside clock

def prep94_38 : Guide94 := ⟨(-3,3),(2,3),5,(-2,2),(2,3)⟩

theorem play_prep94_38 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_38.p≤(k:ℤ)) :
    Win n k (add45 z prep94_38.w) (add45 z prep94_38.q) z := by
  apply checkedLayer94 (H:=6) (kids:=[prep94_21,prep94_32,prep94_30,prep94_36,prep94_37]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_prep94_21 (by omega) inside clock
  · exact play_prep94_32 (by omega) inside clock
  · exact play_prep94_30 (by omega) inside clock
  · exact play_prep94_36 (by omega) inside clock
  · exact play_prep94_37 (by omega) inside clock

def prep94_39 : Guide94 := ⟨(-3,3),(3,2),4,(-2,2),(3,2)⟩

theorem play_prep94_39 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_39.p≤(k:ℤ)) :
    Win n k (add45 z prep94_39.w) (add45 z prep94_39.q) z := by
  apply checkedLayer94 (H:=7) (kids:=[prep94_19,prep94_22,prep94_23,prep94_31,prep94_38]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact play_prep94_19 (by omega) inside clock
  · exact play_prep94_22 (by omega) inside clock
  · exact play_prep94_23 (by omega) inside clock
  · exact play_prep94_31 (by omega) inside clock
  · exact play_prep94_38 (by omega) inside clock

def prep94_40 : Guide94 := ⟨(-3,1),(2,1),1,(-2,2),(2,1)⟩

theorem play_prep94_40 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_40.p≤(k:ℤ)) :
    Win n k (add45 z prep94_40.w) (add45 z prep94_40.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_26,row94_20,row94_28]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_26∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_20∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_28∈book94) (by omega) inside clock

def prep94_41 : Guide94 := ⟨(-2,2),(3,2),0,(-2,2),(1,2)⟩

theorem play_prep94_41 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_41.p≤(k:ℤ)) :
    Win n k (add45 z prep94_41.w) (add45 z prep94_41.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_1,row94_29]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_1∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_29∈book94) (by omega) inside clock

def prep94_42 : Guide94 := ⟨(-3,2),(3,1),2,(-2,1),(3,1)⟩

theorem play_prep94_42 {n k : ℕ} {z : P45} (high : 6≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_42.p≤(k:ℤ)) :
    Win n k (add45 z prep94_42.w) (add45 z prep94_42.q) z := by
  apply checkedLayer94 (H:=5) (kids:=[prep94_40,prep94_23,prep94_41]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_prep94_40 (by omega) inside clock
  · exact play_prep94_23 (by omega) inside clock
  · exact play_prep94_41 (by omega) inside clock

def prep94_43 : Guide94 := ⟨(-2,2),(2,3),0,(-2,2),(1,2)⟩

theorem play_prep94_43 {n k : ℕ} {z : P45} (high : 5≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_43.p≤(k:ℤ)) :
    Win n k (add45 z prep94_43.w) (add45 z prep94_43.q) z := by
  apply checkedLayer94 (H:=4) (kids:=[row94_1,row94_29]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_1∈book94) (by omega) inside clock
  · exact guideWin94 checkBook94 (by decide) guideFinish94 (by decide : row94_29∈book94) (by omega) inside clock

def prep94_44 : Guide94 := ⟨(-4,3),(1,3),4,(-3,2),(1,3)⟩

theorem play_prep94_44 {n k : ℕ} {z : P45} (high : 7≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_44.p≤(k:ℤ)) :
    Win n k (add45 z prep94_44.w) (add45 z prep94_44.q) z := by
  apply checkedLayer94 (H:=6) (kids:=[prep94_21,prep94_43,prep94_36,prep94_37]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact play_prep94_21 (by omega) inside clock
  · exact play_prep94_43 (by omega) inside clock
  · exact play_prep94_36 (by omega) inside clock
  · exact play_prep94_37 (by omega) inside clock

def prep94_45 : Guide94 := ⟨(-5,3),(1,2),4,(-4,2),(1,2)⟩

theorem play_prep94_45 {n k : ℕ} {z : P45} (high : 8≤z.2)
    (room : wide94 n k margin94 z) (pay : 3*z.2+prep94_45.p≤(k:ℤ)) :
    Win n k (add45 z prep94_45.w) (add45 z prep94_45.q) z := by
  apply checkedLayer94 (H:=7) (kids:=[prep94_22,prep94_38,prep94_44]) (by decide) (by omega) room pay (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_prep94_22 (by omega) inside clock
  · exact play_prep94_38 (by omega) inside clock
  · exact play_prep94_44 (by omega) inside clock


theorem spliceGate1_94 {n k : ℕ} {x y : ℤ} (high : 9≤y) (budget : 3*y+1≤(k:ℤ))
    (room : wide94 n (3*y+1).toNat (margin94+1) (x,y)) :
    After n k (x+(-3),y+2) (x+2,y+1) (x,y) := by
  change After n k (add45 (x,y) (-3,2)) (add45 (x,y) (2,1)) (x,y)
  apply transientGate94 (H:=7) (lead:=1) (kids:=[prep94_13,prep94_14,prep94_16]) (by decide) (by omega)
    (by decide) room budget (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_prep94_13 (by omega) inside clock
  · exact play_prep94_14 (by omega) inside clock
  · exact play_prep94_16 (by omega) inside clock

theorem spliceGate0_94 {n k : ℕ} {x y : ℤ} (high : 9≤y) (budget : 3*y+2≤(k:ℤ))
    (room : wide94 n (3*y+2).toNat (margin94+1) (x,y)) :
    After n k (x+(-4),y+2) (x+2,y+1) (x,y) := by
  change After n k (add45 (x,y) (-4,2)) (add45 (x,y) (2,1)) (x,y)
  apply transientGate94 (H:=8) (lead:=2) (kids:=[prep94_39,prep94_42,prep94_45]) (by decide) (by omega)
    (by decide) room budget (by decide)
  intro j s c mem lower inside clock
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact play_prep94_39 (by omega) inside clock
  · exact play_prep94_42 (by omega) inside clock
  · exact play_prep94_45 (by omega) inside clock

/-- On the raised line no horizontal queen copies are required. The
same proof also admits one copy at its precisely inherited clock. -/
theorem raisedFirstActual94 {r V m : ℕ} (high : 9≤V) (early : m≤1) (band : 3*V+(11-m)≤2*r) :
    let n := 4*r+15
    let a := earlyArm90 (2*r+8)
    let z := raisedSeat94 r V m
    RootLine38 n (0,0) (1,0) (((2*r+8:ℕ):ℤ),((2*r+8:ℕ):ℤ)) 4 0 a.w (1,0) a.b ∧
    WMove n a.w (1,0) a.b a.w a.q ∧
    WestTrace91 n (stageTime92 r V m) a z ∧
    upperT90 n=5+stageTime92 r V m+stageLeft92 r V m ∧
    After n (stageLeft92 r V m) z.w z.q z.b := by
  dsimp only
  have pre := raisedPrelude94 (r:=r) high (m:=m) (by omega) (by omega)
  refine ⟨pre.1,pre.2.1,pre.2.2.1,pre.2.2.2,?_⟩
  have e : m=0 ∨ m=1 := by omega
  rcases e with rfl|rfl
  · let x : ℤ := 2*(r:ℤ)+9
    have c : ((3*(V:ℤ)+2).toNat:ℤ)=3*(V:ℤ)+2 := by omega
    have room : wide94 (4*r+15) (3*(V:ℤ)+2).toNat (margin94+1) (x,(V:ℤ)) := by
      simp [wide94,margin94,x,c]
      omega
    have tail := spliceGate0_94 (k:=stageLeft92 r V 0) (by omega)
      (by simp [stageLeft92];omega) room
    have wEq : x+(-4)=2*(r:ℤ)+5 := by dsimp [x];omega
    have qEq : x+2=2*(r:ℤ)+11-0 := by dsimp [x];omega
    have ww : (raisedSeat94 r V 0).w=(x+(-4),(V:ℤ)+2) := by simp [raisedSeat94,Arm90.w,wEq]
    have qq : (raisedSeat94 r V 0).q=(x+2,(V:ℤ)+1) := by simp [raisedSeat94,Arm90.q,qEq]
    have bb : (raisedSeat94 r V 0).b=(x,(V:ℤ)) := by simp [raisedSeat94,Arm90.b,x] <;> omega
    rw [ww,qq,bb]
    exact tail
  · let x : ℤ := 2*(r:ℤ)+8
    have c : ((3*(V:ℤ)+1).toNat:ℤ)=3*(V:ℤ)+1 := by omega
    have room : wide94 (4*r+15) (3*(V:ℤ)+1).toNat (margin94+1) (x,(V:ℤ)) := by
      simp [wide94,margin94,x,c]
      omega
    have tail := spliceGate1_94 (k:=stageLeft92 r V 1) (by omega)
      (by simp [stageLeft92];omega) room
    have wEq : x+(-3)=2*(r:ℤ)+5 := by dsimp [x];omega
    have qEq : x+2=2*(r:ℤ)+11-1 := by dsimp [x];omega
    have ww : (raisedSeat94 r V 1).w=(x+(-3),(V:ℤ)+2) := by simp [raisedSeat94,Arm90.w,wEq]
    have qq : (raisedSeat94 r V 1).q=(x+2,(V:ℤ)+1) := by simp [raisedSeat94,Arm90.q,qEq]
    have bb : (raisedSeat94 r V 1).b=(x,(V:ℤ)) := by simp [raisedSeat94,Arm90.b,x] <;> omega
    rw [ww,qq,bb]
    exact tail

#print axioms spliceGate0_94
#print axioms spliceGate1_94
#print axioms raisedFirstActual94
end OMA.S_oeis_a225551.SolUpper94

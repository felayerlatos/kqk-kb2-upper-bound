import U95Ledger

namespace OMA.S_oeis_a225551.SolUpper95
open KnightRun Shared SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper92 SolUpper94
open EdgeBridge (After)
open private crossRaised94 join94 copyRun94 from U94Root
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 4200000

def beforeCopy95 (r V : ℕ) : Arm90 := ⟨2*(r:ℤ)+4,(V:ℤ)+2,2*(r:ℤ)+11,(V:ℤ)+2,false⟩

local macro "rootGeo95" : tactic =>
  `(tactic| (simp [beforeCopy95,Arm90.w,Arm90.q,Arm90.b,Arm90.copy,earlyArm90,rampCross94,
    raise94,copies94,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] at * <;> omega))

theorem raiseRun95 {r V j : ℕ} (bound : j≤2*r) :
    WestTrace91 (4*r+15) j (earlyArm90 (2*r+8)) (raise94 r V j) := by
  induction j with
  | zero =>
    have eq : raise94 r V 0=earlyArm90 (2*r+8) := by
      simp [raise94,earlyArm90]
      omega
    rw [eq]
    exact WestTrace91.nil _
  | succ j ih =>
    let d : ℤ := (min (j+1) (V-2):ℕ)-(min j (V-2):ℕ)
    have delta : 0≤d ∧ d≤1 := by dsimp [d];omega
    have a : raise94 r V (j+1)=rampCross94 (raise94 r V j) d := by
      simp [raise94,rampCross94,d]
      by_cases p : j%2=1 <;> by_cases q : (j+1)%2=1 <;>
        simp [p,q] <;> omega
    have last : WestTrace91 (4*r+15) 1 (raise94 r V j) (raise94 r V (j+1)) := by
      rw [a]
      exact crossRaised94 delta (by rootGeo95) (by rootGeo95) (by dsimp [d];rootGeo95)
    exact join94 (ih (by omega)) last

/-- The legal raised trace is valid far beyond the old side-buffer
inequality, until the 2r advancing king moves no longer suffice. -/
theorem beforeCopyTrace95 {r V : ℕ} (high : 9≤V) (run : V≤2*r+2) :
    let n := 4*r+15
    let a := earlyArm90 (2*r+8)
    RootLine38 n (0,0) (1,0) (((2*r+8:ℕ):ℤ),((2*r+8:ℕ):ℤ)) 4 0 a.w (1,0) a.b ∧
    WMove n a.w (1,0) a.b a.w a.q ∧
    WestTrace91 n (4*r+8-V) a (beforeCopy95 r V) ∧
    upperT90 n=(4*r+13-V)+(2*r+V+7) := by
  dsimp only
  let n := 4*r+15
  let j := 2*r+8-V
  let b : Arm90 := ⟨2*(r:ℤ)+4,(V:ℤ)+2,2*(r:ℤ)+11,2*(r:ℤ)+10,false⟩
  have bEq : raise94 r V (2*r)=b := by
    simp [raise94,b,min_eq_right (show V-2≤2*r by omega)]
    omega
  have p : WestTrace91 n (2*r) (earlyArm90 (2*r+8)) b := by
    simpa only [bEq] using (raiseRun95 (r:=r) (V:=V) (j:=2*r) (by omega))
  have after : copies94 j b=beforeCopy95 r V := by
    simp [copies94,b,j,beforeCopy95,Arm90.copy]
    omega
  have q : WestTrace91 n j b (beforeCopy95 r V) := by
    rw [←after]
    apply copyRun94
    · rw [after]
      simp [b,beforeCopy95,n]
      omega
    · rw [after]
      simp [b,beforeCopy95]
      omega
  have both := join94 p q
  have total : 2*r+j=4*r+8-V := by dsimp [j];omega
  rw [total] at both
  have root := actualArmPrefix90 (n:=n) (t:=2*r+8) (by omega) (by dsimp [n]; omega)
  refine ⟨root.1,root.2,both,?_⟩
  simp [upperT90,n]
  omega

def wb95 (r V : ℕ) : P45 := (2*(r:ℤ)+10,V)

theorem beforeCopyCoords95 (r V : ℕ) :
    (beforeCopy95 r V).w=add45 (wb95 r V) (-6,2) ∧
    (beforeCopy95 r V).q=add45 (wb95 r V) (1,2) ∧
    (beforeCopy95 r V).b=wb95 r V := by
  simp [beforeCopy95,wb95,Arm90.w,Arm90.q,Arm90.b,add45,Prod.ext_iff]
  omega

/-- Exhaust all actual black moves. The only use of the board size
here is that the selected liveness reply is legal. -/
theorem beforeCopyAfter95 {n k : ℕ} {z : P45} (edge : OnBoard n (add45 z (0,-1)))
    (down : Win n k (add45 z (-6,2)) (add45 z (1,2)) (add45 z (0,-1)))
    (high : Win n k (add45 z (-6,2)) (add45 z (1,2)) (add45 z (-1,1)))
    (diag : Win n k (add45 z (-6,2)) (add45 z (1,2)) (add45 z (-1,-1))) :
    After n k (add45 z (-6,2)) (add45 z (1,2)) z := by
  have listed : replies94 (-6,2) (1,2)=[(0,-1),(-1,1),(-1,-1)] := by decide
  refine ⟨Or.inr ⟨add45 z (0,-1),replyShift94.mpr ⟨edge,by rw [listed];simp⟩⟩,?_⟩
  intro raw hit
  let f := (raw.1-z.1,raw.2-z.2)
  have eq : add45 z f=raw := by simp [f,add45,Prod.ext_iff]
  rw [←eq] at hit ⊢
  have mem := (replyShift94.mp hit).2
  rw [listed] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ff|ff|ff
  · rw [ff]
    exact ⟨fun bad=>(by decide : ((0,-1):P45)≠(1,2)) (shiftEq94.mp bad),down⟩
  · rw [ff]
    exact ⟨fun bad=>(by decide : ((-1,1):P45)≠(1,2)) (shiftEq94.mp bad),high⟩
  · rw [ff]
    exact ⟨fun bad=>(by decide : ((-1,-1):P45)≠(1,2)) (shiftEq94.mp bad),diag⟩

#print axioms beforeCopyTrace95
#print axioms beforeCopyAfter95
end OMA.S_oeis_a225551.SolUpper95

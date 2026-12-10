import U91Limit
import U91HighAtlas

namespace OMA.S_oeis_a225551.SolUpper91
open KnightRun SolLower38 SolLower45 SolLower90
open EdgeBridge (After tr)
open private pairPlayed90 yPlayed90 from L90Jam

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2300000

def EarlyReady91 (n k : ℕ) (a : Arm90) : Prop :=
  a.h=4 ∧ a.u-a.i=7 ∧ a.v=11 ∧ a.south=false ∧ Room91 n a.i ⟨-14,19,12⟩ ∧ 27≤k

theorem earlyReadyAfter91 {n k : ℕ} {a : Arm90} (atEarly : EarlyReady91 n k a) :
    After n k a.w a.q a.b := by
  obtain ⟨hh,gg,vv,face,room,clock⟩ := atEarly
  have w : tr a.i (0,4)=a.w := by simp [tr,Arm90.w,hh]
  have q : tr a.i (7,11)=a.q := by simp [tr,Arm90.q,vv];omega
  have b : tr a.i (6,9)=a.b := by simp [tr,Arm90.b,face,vv];omega
  simpa only [w,q,b] using moreAfter91 (highGate91_0 room) clock

def ReadyPlus91 (n k : ℕ) (a : Arm90) : Prop := Ready91 n k a ∨ EarlyReady91 n k a

theorem readyPlusAfter91 {n k : ℕ} {a : Arm90} (ready : ReadyPlus91 n k a) :
    After n k a.w a.q a.b :=
  ready.elim readyAfter91 earlyReadyAfter91

theorem readyPlusCap91 (n : ℕ) : RoofCap91 (ReadyPlus91 n) 11 := by
  intro j a flat yes
  rcases yes with old|early
  · have h := (roofBound91 flat old).1
    omega
  · obtain ⟨_,_,same,_,_,_⟩ := early
    omega

def ridge91 (r : ℕ) : Arm90 := ⟨2*(r:ℤ)+4,4,2*(r:ℤ)+11,11,false⟩

local macro "ridgeAt91" : tactic =>
  `(tactic| (simp [Arm90.w,Arm90.copy,Arm90.fit,OnBoard,Dock90,earlyArm90,ridge91,
    Prod.ext_iff] at * <;> omega))

/-- Same threatening line, before Black can choose the transverse
switch to West. No assumptions about the next Black reply. -/
theorem ridgePath91 {r : ℕ} (size : 2≤r) :
    PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 10 (4*r-1)
      (earlyArm90 (2*r+8)) (ridge91 r) := by
  let a := earlyArm90 (2*r+8)
  let b : Arm90 := {a with i:=a.i+2*(r:ℤ)}
  have pre : PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 10 (2*r) a b :=
    pairPlayed90 (by dsimp [a];ridgeAt91) (by omega) (by dsimp [a];ridgeAt91)
      (by dsimp [a];ridgeAt91) (by dsimp [a];ridgeAt91)
  have descend : PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 10 (2*r-1) b
      (b.copy 0 ((2*r-1:ℕ):ℤ)) :=
    yPlayed90 (by dsimp [b,a];ridgeAt91) rfl (by dsimp [b,a];ridgeAt91) (by dsimp [b,a];ridgeAt91)
  have loc : b.copy 0 ((2*r-1:ℕ):ℤ)=ridge91 r := by dsimp [b,a];ridgeAt91
  have len : 2*r+(2*r-1)=4*r-1 := by omega
  simpa only [loc,len] using appendPlayed90 pre descend

theorem originalPrefix91 {r : ℕ} (size : 2≤r) :
    let a := earlyArm90 (2*r+8)
    RootLine38 (4*r+15) (0,0) (1,0) (2*(r:ℤ)+8,2*(r:ℤ)+8) 4 0 a.w (1,0) a.b ∧
      WMove (4*r+15) a.w (1,0) a.b a.w a.q := by
  dsimp only
  have p := actualArmPrefix90 (n:=4*r+15) (t:=2*r+8) (by omega) (by omega)
  simpa using p

theorem roof11Receipt91 {r : ℕ} (size : 6≤r) :
    PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 10 (4*r-1)
      (earlyArm90 (2*r+8)) (ridge91 r) ∧
    upperT90 (4*r+15)-5=(4*r-1)+(2*r+16) ∧
    EarlyReady91 (4*r+15) (2*r+16) (ridge91 r) ∧
    After (4*r+15) (2*r+16) (ridge91 r).w (ridge91 r).q (ridge91 r).b := by
  have clocks : upperT90 (4*r+15)-5=(4*r-1)+(2*r+16) := by simp [upperT90];omega
  have ready : EarlyReady91 (4*r+15) (2*r+16) (ridge91 r) := by
    simp [EarlyReady91,ridge91,Room91]
    omega
  exact ⟨ridgePath91 (by omega),clocks,ready,earlyReadyAfter91 ready⟩

/-- The early receiver repairs the known row-10 trajectory, but not a
higher West detour. Here the actual original South threshold stays 10. -/
theorem nextCapMiss91 {r : ℕ} (size : 3≤r) :
    AvoidTest91 (ReadyPlus91 (4*r+15)) (4*r+15) (2*(r:ℤ)+6) 3 10 9 (6*r+6)
      (earlyArm90 (2*r+8)) (coldGate91 r 12) ∧
    upperT90 (4*r+15)-5=(6*r+6)+9 ∧
    BMove (4*r+15) (coldGate91 r 12).w (coldGate91 r 12).q (coldGate91 r 12).b (0,11) ∧
    ¬Win (4*r+15) 9 (coldGate91 r 12).w (coldGate91 r 12).q (0,11) := by
  have p := cappedRoofObstruction91 (r:=r) (V:=12) (southGate:=10)
    (by omega) (by decide) (readyPlusCap91 (4*r+15))
  have len : 6*r+18-12=6*r+6 := by omega
  simpa [len] using p

#print axioms earlyReadyAfter91
#print axioms readyPlusAfter91
#print axioms originalPrefix91
#print axioms roof11Receipt91
#print axioms nextCapMiss91
end OMA.S_oeis_a225551.SolUpper91

import L90Escort

namespace OMA.S_oeis_a225551.SolLower90
open KnightRun Shared SolLower38 SolLower45
open EdgeBridge (After)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2950000

def upperBoard90 (t : ℕ) (odd : Bool) := if odd then 2*t-1 else 2*t
def upperT90 (n : ℕ) := 2*n-3-n/2
def earlyArm90 (t : ℕ) : Arm90 := ⟨4,4,(t:ℤ)+3,(t:ℤ)+2,false⟩

local macro "root90" : tactic =>
  `(tactic| (simp [earlyArm90,Arm90.w,Arm90.q,Arm90.b,Arm90.fit,OnBoard,KAdj,abs_le,Prod.ext_iff,
    DefenseLine] at * <;> omega))

private theorem rootKingMove90 {n : ℕ} {s x y : ℤ}
    (p : 0≤s ∧ s+1<n ∧ s+3≤x ∧ s+3≤y) :
    WMove n (s,s) (1,0) (x,y) (s+1,s+1) (1,0) := by
  left
  exact ⟨rfl,by root90,by root90,by root90,by root90,by root90⟩

private theorem rootBlackMove90 {n : ℕ} {s x y f g : ℤ}
    (p : 3≤f ∧ 3≤g ∧ f<n ∧ g<n ∧ s+2≤f ∧ s+2≤g)
    (off : f-g≠1) (step : KAdj (x,y) (f,g)) :
    BMove n (s,s) (1,0) (x,y) (f,g) ∧ (f,g)≠(1,0) :=
  ⟨⟨by root90,step,by root90,by root90,Or.inr (centre_not_attacked (by root90))⟩,by root90⟩

/-- One real early exit after the diagonal two-round north-east
advance: Black crosses east then south, not a supplied position
with no root history. W's four Kings leave b1 untouched. -/
theorem actualArmPrefix90 {n t : ℕ} (big : 10≤t) (room : t+4≤n) :
    RootLine38 n (0,0) (1,0) ((t:ℤ),(t:ℤ)) 4 0
      (earlyArm90 t).w (1,0) (earlyArm90 t).b ∧
    WMove n (earlyArm90 t).w (1,0) (earlyArm90 t).b (earlyArm90 t).w (earlyArm90 t).q := by
  let T : ℤ := t
  have a := rootKingMove90 (n:=n) (s:=0) (x:=T) (y:=T) (by dsimp [T];omega)
  have b := rootBlackMove90 (n:=n) (s:=1) (x:=T) (y:=T) (f:=T+1) (g:=T+1)
    (by dsimp [T];omega) (by omega) (by root90)
  have c := rootKingMove90 (n:=n) (s:=1) (x:=T+1) (y:=T+1) (by dsimp [T];omega)
  have d := rootBlackMove90 (n:=n) (s:=2) (x:=T+1) (y:=T+1) (f:=T+2) (g:=T+2)
    (by dsimp [T];omega) (by omega) (by root90)
  have e := rootKingMove90 (n:=n) (s:=2) (x:=T+2) (y:=T+2) (by dsimp [T];omega)
  have f := rootBlackMove90 (n:=n) (s:=3) (x:=T+2) (y:=T+2) (f:=T+3) (g:=T+1)
    (by dsimp [T];omega) (by omega) (by root90)
  have g := rootKingMove90 (n:=n) (s:=3) (x:=T+3) (y:=T+1) (by dsimp [T];omega)
  have h := rootBlackMove90 (n:=n) (s:=4) (x:=T+3) (y:=T+1) (f:=T+2) (g:=T)
    (by dsimp [T];omega) (by omega) (by root90)
  have part : RootLine38 n (0,0) (1,0) (T,T) 4 0 (4,4) (1,0) (T+2,T) :=
    (((RootLine38.nil.king a b.1 b.2).king c d.1 d.2).king e f.1 f.2).king g h.1 h.2
  have bb : (earlyArm90 t).b=(T+2,T) := by dsimp [T];root90
  have path : RootLine38 n (0,0) (1,0) (T,T) 4 0 (earlyArm90 t).w (1,0) (earlyArm90 t).b := by
    rw [bb]
    exact part
  refine ⟨path,?_⟩
  right
  refine ⟨rfl,by root90,by root90,by root90,(1,1),by decide,t+2,by omega,?_,?_⟩
  · root90
  · intro j jp jt eq
    dsimp [earlyArm90,Arm90.w,Arm90.b] at eq
    simp [Prod.ext_iff] at eq
    omega

/-- The initial east/west or bottom row deficits grow with t.
At the unchanged conjectural root clock the king-file gate and
both potential edge gates are paid, keeping all leftover time. -/
theorem actualUpperEscort90 {t : ℕ} (big : 10≤t) (odd : Bool) :
    let n := upperBoard90 t odd
    let K := upperT90 n-5
    let a := earlyArm90 t
    RootLine38 n (0,0) (1,0) ((t:ℤ),(t:ℤ)) 4 0 a.w (1,0) a.b ∧
    WMove n a.w (1,0) a.b a.w a.q ∧
    Escort90 n (ReachBank90 n a K ((t:ℤ)-2) 3 9 (if odd then 6 else 7)) K a := by
  dsimp only
  have room : t+4≤upperBoard90 t odd := by cases odd <;> simp [upperBoard90] <;> omega
  have fit : (earlyArm90 t).fit (upperBoard90 t odd) := by root90
  have h : (earlyArm90 t).h+5≤9 := by change (4:ℤ)+5≤9;decide
  have time : escortBill90 ((t:ℤ)-2) 3 9 (earlyArm90 t)+(((if odd then 6 else 7):ℕ):ℤ)≤
      ((upperT90 (upperBoard90 t odd)-5:ℕ):ℤ)+2 := by
    cases odd <;> simp [upperT90,upperBoard90,escortBill90,earlyArm90] <;> omega
  have p := actualArmPrefix90 big room
  refine ⟨p.1,p.2,escortBank90 (I:=(t:ℤ)-2) (U:=3) (V:=9) ?_ (by decide) h fit time⟩
  omega

/-- The genuine West-edge replies at one gate already connect
to the known rail when the supporting king is not farther
from the real West edge than the time actually left. The
uncovered cross reply is not silently discarded. -/
theorem genuineWestGate90 {n k : ℕ} {i v y : ℤ}
    (room : 4≤i ∧ i<n ∧ 9≤v ∧ v+2<n)
    (yroom : 0≤y ∧ y≤v-1) (time : i≤(k:ℤ)+1 ∧ v-4≤(k:ℤ)) :
    Win n (k+1) (i,4) (3,v) (0,y) := by
  have rail : Win n (k+1) (4,i) (v,3) (y,0) :=
    EdgeDeadline.variableEdge (i:=4) (h:=i) (u:=v) (r:=3) (x:=y) (by omega)
      (Or.inr rfl) (by omega) (by intro f _;constructor <;> intro <;> omega)
  simpa only [Prod.swap] using swapWin rail

/-- After the diagonal West reply only, the Queen can land on
the rail in its current file. There is no need to carry the
two extra columns required by the higher West reply. -/
theorem shorterWestDiagonal90 {n k : ℕ} {i v : ℤ}
    (room : 4≤i ∧ i<n ∧ 9≤v ∧ v+2<n)
    (time : i≤(k:ℤ)+1 ∧ v-6≤(k:ℤ) ∧ 4≤k) :
    Win n (k+1) (i,4) (3,v) (0,v-2) := by
  have move : WMove n (4,i) (v,3) (v-2,0) (4,i) (v,1) := by
    right
    refine ⟨rfl,by root90,by root90,by root90,(0,-1),by decide,2,by decide,by root90,?_⟩
    intro j jp jl
    root90
  have rail : Win n (k+1) (4,i) (v,3) (v-2,0) :=
    EdgeDeadline.landOnRail move (by omega) (by omega) (by intro f _;constructor <;> intro <;> omega)
  simpa only [Prod.swap] using swapWin rail

#print axioms actualArmPrefix90
#print axioms actualUpperEscort90
#print axioms genuineWestGate90
#print axioms shorterWestDiagonal90
end OMA.S_oeis_a225551.SolLower90

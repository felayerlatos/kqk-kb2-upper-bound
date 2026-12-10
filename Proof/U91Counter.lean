import U91Base

namespace OMA.S_oeis_a225551.SolUpper91
open Shared SolLower42 SolLower45 SolLower88 SolLower90
open private pairPlayed90 xPlayed90 yPlayed90 from L90Jam

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3900000

def coldGate91 (r V : ℕ) : Arm90 := ⟨2*(r:ℤ)+5,4,3,(V:ℤ),true⟩
def warmGate91 (r V : ℕ) : Arm90 := ⟨2*(r:ℤ)+5,4,4,(V:ℤ)+1,true⟩

local macro "st91" : tactic =>
  `(tactic| (simp [Arm90.w,Arm90.q,Arm90.b,Arm90.cross,Arm90.copy,Arm90.fit,
    upperBoard90,upperT90,earlyArm90,coldGate91,warmGate91,OnBoard,Dock90,Prod.ext_iff,KAdj,abs_le,
    DefenseLine,Eligible42,sideDist42] at * <;> omega))

/-- West and South can hit their gates on the same genuine
diagonal copy. Thus merely raising the height gate, while
keeping the late file and the same steering, does not suffice. -/
theorem fixedGateLead91 {r V : ℕ} (size : 9≤V ∧ V≤2*r+6) :
    PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) (6*r+17-V)
      (earlyArm90 (2*r+8)) (warmGate91 r V) ∧
    PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) 1 (warmGate91 r V) (coldGate91 r V) := by
  let a := earlyArm90 (2*r+8)
  let b : Arm90 := {a with i:=a.i+2*(r:ℤ)}
  let m : ℕ := 2*r+9-V
  let c := b.copy 0 (m:ℤ)
  let x := c.cross
  let y := x.copy ((2*r+7:ℕ):ℤ) 0
  have p : PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) (2*r) a b :=
    pairPlayed90 (by dsimp [a];st91) (by omega) (by dsimp [a];st91)
      (by dsimp [a];st91) (by dsimp [a];st91)
  have bfit : b.fit (4*r+15) := by dsimp [b,a];st91
  have q : PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) m b c :=
    yPlayed90 bfit rfl (by dsimp [b,a];st91) (by dsimp [m,b,a];st91)
  have cp : c=⟨2*(r:ℤ)+4,4,2*(r:ℤ)+11,(V:ℤ)+1,false⟩ := by
    dsimp [c,b,a,m]
    st91
  have cf : c.fit (4*r+15) := by rw [cp];st91
  have noC : ¬Dock90 (2*(r:ℤ)+6) 3 (V:ℤ) c := by rw [cp];st91
  obtain ⟨wm,xf⟩ := kingOnCross90 cf (by rw [cp];st91)
  have goX : PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) 1 c x :=
    .step noC ((armedReplies90 cf).2 (Or.inl rfl)) wm (Or.inl rfl) (.nil _)
  have xp : x=⟨2*(r:ℤ)+5,4,2*(r:ℤ)+11,(V:ℤ)+1,true⟩ := by dsimp [x];rw [cp];st91
  have goY : PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) (2*r+7) x y :=
    xPlayed90 xf (by rw [xp]) (by rw [xp];st91) (by rw [xp];st91)
  have yp : y=⟨2*(r:ℤ)+5,4,4,(V:ℤ)+1,true⟩ := by dsimp [y];rw [xp];st91
  have yf : y.fit (4*r+15) := by rw [yp];st91
  have dbl : Back90 y 1 1 := Or.inl ⟨rfl,rfl⟩
  obtain ⟨wm,fin⟩ := queenOnBack90 yf dbl (by rw [yp]) (by rw [yp];st91)
  have final : PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) 1 y (coldGate91 r V) := by
    have z : y.copy 1 1=coldGate91 r V := by rw [yp];st91
    rw [←z]
    exact .step (by rw [yp];st91) ((armedReplies90 yf).2 (Or.inr ⟨1,1,dbl,rfl⟩)) wm
      (Or.inr ⟨1,1,dbl,rfl⟩) (.nil _)
  have before := appendPlayed90 (appendPlayed90 (appendPlayed90 p q) goX) goY
  have exactTime : 2*r+m+1+(2*r+7)=6*r+17-V := by dsimp [m];omega
  have yy : y=warmGate91 r V := yp
  exact ⟨by simpa only [yy,exactTime] using before,by simpa only [yy] using final⟩

theorem fixedGatePath91 {r V : ℕ} (size : 9≤V ∧ V≤2*r+6) :
    PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 (V:ℤ) (6*r+18-V)
      (earlyArm90 (2*r+8)) (coldGate91 r V) := by
  obtain ⟨p,q⟩ := fixedGateLead91 size
  have exactTime : (6*r+17-V)+1=6*r+18-V := by omega
  simpa only [exactTime] using appendPlayed90 p q

theorem fixedGateDead91 {r V : ℕ} (size : 9≤V ∧ V≤2*r+6) :
    upperT90 (4*r+15)-5=(6*r+18-V)+(V-3) ∧
    BMove (4*r+15) (coldGate91 r V).w (coldGate91 r V).q (coldGate91 r V).b (0,(V:ℤ)-1) ∧
    ¬Win (4*r+15) (V-3) (coldGate91 r V).w (coldGate91 r V).q (0,(V:ℤ)-1) := by
  have fit : (coldGate91 r V).fit (4*r+15) := by st91
  have mate := @armedReplies90 (4*r+15) (coldGate91 r V) (0,(V:ℤ)-1) fit
  have wall : BMove (4*r+15) (coldGate91 r V).w (coldGate91 r V).q (coldGate91 r V).b (0,(V:ℤ)-1) :=
    mate.2 (Or.inr ⟨1,0,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩),by st91⟩)
  have st : Start (4*r+15) (coldGate91 r V).w (coldGate91 r V).q (0,(V:ℤ)-1) :=
    ⟨by st91,by st91,by st91,by st91,by st91,by st91,by st91,centre_not_attacked (by st91)⟩
  refine ⟨by st91,wall,noLiveNoWin88 (by omega) st ?_⟩
  intro s bad
  cases s <;> st91

#print axioms fixedGateLead91
#print axioms fixedGatePath91
#print axioms fixedGateDead91
end OMA.S_oeis_a225551.SolUpper91

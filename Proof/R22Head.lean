module
public import R21Hold
@[expose] public section
namespace OMA.S_oeis_a225551.SolRim22
open KnightRun Shared SolRim20 SolRim21
set_option linter.unnecessarySeqFocus false
local macro "geo" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] <;> omega))

private def safe (q f : ℤ×ℤ) : Prop := f=q ∨ ¬DefenseLine q f

private theorem deny {q f : ℤ×ℤ} (h : ¬safe q f) :
    f≠q ∧ DefenseLine q f := by
  constructor
  · exact fun e => h (Or.inl e)
  · by_contra off
    exact h (Or.inr off)

/-- With the supporting king too far along x, at least one of the five
    non-descending neighbors survives every queen placement. -/
private theorem northPlan {u v x y : ℤ} (ne : (u,v)≠(x,y)) :
    ∃ f g : ℤ, x-1≤f ∧ f≤x+1 ∧ y≤g ∧ g≤y+1 ∧
      (f,g)≠(x,y) ∧ safe (u,v) (f,g) := by
  by_cases a : safe (u,v) (x-1,y+1)
  · exact ⟨x-1,y+1,by omega,by omega,by omega,by omega,by geo,a⟩
  by_cases b : safe (u,v) (x,y+1)
  · exact ⟨x,y+1,by omega,by omega,by omega,by omega,by geo,b⟩
  by_cases c : safe (u,v) (x+1,y+1)
  · exact ⟨x+1,y+1,by omega,by omega,by omega,by omega,by geo,c⟩
  by_cases d : safe (u,v) (x-1,y)
  · exact ⟨x-1,y,by omega,by omega,by omega,by omega,by geo,d⟩
  by_cases e : safe (u,v) (x+1,y)
  · exact ⟨x+1,y,by omega,by omega,by omega,by omega,by geo,e⟩
  have A := deny a
  have B := deny b
  have C := deny c
  have D := deny d
  have E := deny e
  simp [DefenseLine,Prod.ext_iff] at A B C D E ne
  exfalso
  omega

/-- Reuse the five-neighbor geometric plan, with separation supplied
    by height rather than by being several files west of Black. -/
theorem overRoofHold {n : ℕ} {i h u v x y : ℤ}
    (above : y+3≤h) (room : 1≤x ∧ x+1<n ∧ 0≤y ∧ y+1<n)
    (ne : (u,v)≠(x,y)) :
    ∃ f g : ℤ, BMove n (i,h) (u,v) (x,y) (f,g) ∧ x-1≤f ∧ f≤x+1 ∧ y≤g ∧ g≤y+1 := by
  obtain ⟨f,g,a,b,c,d,neq,p⟩ := northPlan (u:=u) (v:=v) ne
  have plan : (f,g)=(u,v) ∨ ¬DefenseLine (u,v) (f,g) := p
  have step : KAdj (x,y) (f,g) := ⟨Ne.symm neq,by geo,by geo⟩
  refine ⟨f,g,⟨by geo,step,by geo,by geo,plan.imp id (fun no => centre_not_attacked no)⟩,a,b,c,d⟩

def overRoofRoom (n d r : ℕ) (w b : ℤ×ℤ) : Prop :=
  (d:ℤ)+r≤b.1 ∧ b.1+(d:ℤ)+r<n ∧ (d:ℤ)≤b.2 ∧ b.2+(d:ℤ)+r<n ∧
  b.2+2*(r:ℤ)+2≤w.2

private theorem afterWhiteHeight {n : ℕ} {w q b W Q : ℤ×ℤ} (on : OnBoard n q) (ne : q≠b)
    (m : WMove n w q b W Q) :
    w.2-1≤W.2 ∧ OnBoard n Q ∧ Q≠b := by
  rcases m with ⟨rfl,_,step,_⟩|⟨rfl,room,_,neq,_⟩
  · exact ⟨by simp [KAdj,abs_le] at step;omega,on,ne⟩
  · exact ⟨by omega,room,neq⟩

/-- The original high royal escort is also a source of *negative*
    information: for r moves a high king lets Black refuse to lose
    depth d against arbitrary king or queen moves. -/
theorem overRoofNoTime {n d r : ℕ} {w q b : ℤ×ℤ} (pos : 1≤d)
    (on : OnBoard n q) (ne : q≠b) (hold : overRoofRoom n d r w b) :
    ¬Win n (d+r) w q b := by
  induction r generalizing w q b with
  | zero =>
    unfold overRoofRoom at hold
    simpa using depthBlocked (n:=n) (k:=d) on ne
      (by unfold covers;omega) (by unfold depth;omega)
  | succ r ih =>
    rintro ⟨W,Q,wm,_,all⟩
    have G := afterWhiteHeight on ne wm
    obtain ⟨x,y⟩ := b
    obtain ⟨i,h⟩ := W
    obtain ⟨u,v⟩ := Q
    unfold overRoofRoom at hold
    obtain ⟨f,g,m,a1,a2,b1,b2⟩ :=
      overRoofHold (n:=n) (i:=i) (h:=h) (u:=u) (v:=v) (x:=x) (y:=y)
        (by dsimp at G hold;omega) (by dsimp at hold;omega) G.2.2
    have tail := all (f,g) m
    exact (ih G.2.1 (Ne.symm tail.1)
      (by unfold overRoofRoom;dsimp at G hold ⊢;omega)) tail.2

#print axioms overRoofHold
#print axioms overRoofNoTime
end OMA.S_oeis_a225551.SolRim22

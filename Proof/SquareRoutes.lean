import SquareResult
namespace OMA.S_oeis_a225551.SquareCrossing
open KnightRun Upstream Delayed KeeperDescent
open EdgeBridge (offset tr up)
open private extend orient from SourceTree
open private swapWhite from RunLib
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- One chosen turn keeps the queen fixed and switches its two wall coordinates.
Iterating this only constructs a reachable history. -/
private theorem shuttle {n m a0 a c r K U D t : ℕ} {w q b : Sq}
    (pr : Pre m a0 a c r K U D)
    (seen : Seen n w q b t (pair a a) (pair c r) (turnB c r))
    (board : a < n ∧ 3 ≤ c ∧ c < n ∧ 3 ≤ r ∧ r < n)
    (j : ℕ) (slack : min c r+j < a) :
    ∃ C R, ((C=c ∧ R=r) ∨ (C=r ∧ R=c)) ∧
      Pre m a0 (a-j) C R (K+j) U D ∧
      Seen n w q b (t+j) (pair (a-j) (a-j)) (pair C R) (turnB C R) := by
  induction j with
  | zero => exact ⟨c,r,Or.inl ⟨rfl,rfl⟩,by simpa using pr,by simpa using seen⟩
  | succ j ih =>
    obtain ⟨C,R,shape,path,atJ⟩ := ih (by omega)
    let p:=a-(j+1)
    have pred : a-j=p+1 := by dsimp [p];omega
    have rear1 : rear (pair p p) C R := by unfold rear pair;dsimp [p];omega
    have rear2 : rear (pair p p) R C := by unfold rear pair;dsimp [p];omega
    have sw := @switch_step n (pair (a-j) (a-j)) (pair p p) C R (by simp [pair,p,OnBoard];omega)
      (by simp [KAdj,pair,Prod.ext_iff,p,abs_le];omega) rear1
    have bm := (@replies n (pair p p) R C ((R:ℤ)-2) ((C:ℤ)-1) rear2).2
      ⟨by simp [OnBoard];omega,Or.inl ⟨rfl,rfl⟩⟩
    refine ⟨R,C,by omega,?_,?_⟩
    · apply Pre.turn; rw [← pred];exact path
    · exact extend (orient atJ) (swapWhite sw) bm

private theorem unitQ {n : ℕ} {w q b z d : Sq} (on : OnBoard n z)
    (ne : z≠w ∧ z≠b) (dir : d∈dirs) (eq : z=(q.1+d.1,q.2+d.2)) :
    WMove n w q b w z := by
  right;refine ⟨rfl,on,ne.1,ne.2,d,dir,1,by decide,by simpa using eq,?_⟩
  intro j hj low;omega

private theorem quiet {n : ℕ} {w q b z : Sq} (on : OnBoard n z)
    (step : KAdj b z) (wf : z≠w ∧ ¬KAdj z w)
    (off : z.1≠q.1 ∧ z.2≠q.2 ∧ z.1-q.1≠z.2-q.2 ∧ z.1-q.1≠q.2-z.2) : BMove n w q b z := by
  refine ⟨on,step,wf.1,wf.2,Or.inr ?_⟩;intro hit
  have := rayShape hit;omega

local macro "coords" : tactic => `(tactic| (simp [shift,offset,tr,up,pair,turnB,OnBoard,KAdj,Prod.ext_iff,abs_le,dim,A] <;> omega))

theorem square_reached {m h : ℕ} (hm : 16 ≤ m) (hh : h ≤ m) :
    Pre m (A m h) (m+2) (m+1) (m+1) (5+3*h) 1 0 ∧
    Seen (dim m h) (pair (A m h+1) (A m h+1)) (pair (m+1) (m+2)) (pair m m)
      (7+3*h) (pair (m+2) (m+2)) (pair (m+1) (m+1)) (turnB (m+1) (m+1)) := by
  let a:=A m h
  have pr : Pre m a a (m+1) (m+1) 0 1 0 := Pre.straight Pre.start
  have start : Seen (dim m h) (pair (a+1) (a+1)) (pair (m+1) (m+2)) (pair m m)
      2 (pair a a) (pair (m+1) (m+1)) (turnB (m+1) (m+1)) := by
    dsimp only [a];left
    apply Line.step (u:=pair (A m h) (A m h)) (v:=pair (m+1) (m+2)) (z:=shift m (0,-1))
    · left;coords
    · apply quiet <;> coords
    apply Line.step (u:=pair (A m h) (A m h)) (v:=pair (m+1) (m+1)) (z:=turnB (m+1) (m+1))
    · apply unitQ (d:=(0,-1)) <;> first | decide | coords
    · apply quiet <;> coords
    exact .nil _ _ _
  obtain ⟨C,R,sh,path,route⟩ := shuttle pr start (by dsimp [a,A,dim];omega) (5+3*h) (by dsimp [a,A];omega)
  have ec : C=m+1 := by omega
  have er : R=m+1 := by omega
  have ea : a-(5+3*h)=m+2 := by dsimp [a,A];omega
  subst C;subst R;rw [ea] at path route
  exact ⟨by simpa using path,by convert route using 1 <;> omega⟩

theorem gap_three_reached {m h : ℕ} (hm : 16 ≤ m) (hh : h ≤ m) :
    ∃ c r, ((c=m-1 ∧ r=m+2) ∨ (c=m+2 ∧ r=m-1)) ∧
      Pre m (A m h) m c r (7+3*h) 2 0 ∧
      Seen (dim m h) (pair (A m h+1) (A m h+1)) (pair (m+1) (m+2)) (pair m m)
        (10+3*h) (pair m m) (pair c r) (turnB c r) ∧
      (10+3*h)+(3*m+1)=target (dim m h) := by
  let a:=A m h-1
  have pr : Pre m (A m h) a (m+2) (m-1) 1 2 0 := by
    apply Pre.straight;apply Pre.straight;apply Pre.turn
    rw [show a+1=A m h by dsimp [a,A];omega,show m-1+1+1=m+1 by omega]
    exact Pre.start
  have start : Seen (dim m h) (pair (A m h+1) (A m h+1)) (pair (m+1) (m+2)) (pair m m) 4
      (pair a a) (pair (m+2) (m-1)) (turnB (m+2) (m-1)) := by
    right;dsimp only [a]
    apply Line.step (u:=pair (A m h) (A m h)) (v:=pair (m+1) (m+2)) (z:=shift m (-1,1))
    · left;coords
    · apply quiet <;> coords
    apply Line.step (u:=pair (A m h-1) (A m h-1)) (v:=pair (m+1) (m+2)) (z:=shift m (-2,1))
    · left;coords
    · apply quiet <;> coords
    apply Line.step (u:=pair (A m h-1) (A m h-1)) (v:=shift m (0,2)) (z:=shift m (-3,1))
    · apply unitQ (d:=(-1,0)) <;> first | decide | coords
    · apply quiet <;> coords
    apply Line.step (u:=pair (A m h-1) (A m h-1)) (v:=shift m (-1,2)) (z:=shift m (-2,0))
    · apply unitQ (d:=(-1,0)) <;> first | decide | coords
    · apply quiet <;> coords
    convert Line.nil (n:=dim m h) (pair (A m h-1) (A m h-1)) (shift m (-1,2)) (shift m (-2,0)) using 1 <;>
      simp [pair,turnB,shift,offset,tr,up,Prod.swap,Prod.ext_iff] <;> omega
  obtain ⟨c,r,sh,path,route⟩ := shuttle pr start (by dsimp [a,A,dim];omega) (6+3*h) (by dsimp [a,A];omega)
  have ea : a-(6+3*h)=m := by dsimp [a,A];omega
  rw [ea] at path route
  refine ⟨c,r,by omega,by convert path using 1 <;> omega,by convert route using 1 <;> omega,by unfold target dim;omega⟩

#print axioms square_reached
#print axioms gap_three_reached
end OMA.S_oeis_a225551.SquareCrossing
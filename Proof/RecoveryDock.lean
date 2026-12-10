import RecoveryRemote

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper110 NearWestTrial
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 30000000
set_option maxRecDepth 15000

theorem switchCorner {n k : ℕ} {s : ℤ} {w q b : P}
    (board : (n:ℤ)=2*s+3) (size : 36≤s) (wo : OnBoard n w) (qo : OnBoard n q)
    (bo : OnBoard n b) (strip : stripNW q b) (qx : s+3≤q.1)
    (edge : b.1≤10) (safe : b.1=10 → q.2≤b.2-2) (dx : |w.1-b.1|≤2)
    (dy : 6≤w.2-b.2) (top : w.2≤s) (cash : w.2+20≤(k:ℤ)) :
    Win n k w q b := by
  let v : P := (min (b.1+2) 11,q.2)
  have st := strip
  simp only [stripNW] at st
  have left : b.1<v.1 := by dsimp [v];omega
  have low : v.2<b.2 := by dsimp [v];omega
  have east : v.1≤11 := by dsimp [v];omega
  have V : OnBoard n v := by
    simp only [v,OnBoard,Prod.fst,Prod.snd]
    have Q := qo.2.2
    have B := bo.1
    omega
  have nc : ¬KAdj b v := by simp only [KAdj,abs_le,v,Prod.fst,Prod.snd];omega
  have M : WMove n w q b w v := by
    right
    refine ⟨rfl,V,?_,?_,(-1,0),by decide,(q.1-v.1).toNat,by omega,?_,?_⟩
    · simp [v,Prod.ext_iff];omega
    · simp [v,Prod.ext_iff];omega
    · simp [v,Prod.ext_iff] <;> omega
    · intro j lo hi
      simp [v,Prod.ext_iff];omega
  have active := stripLiveNW (w:=w) bo V left low (by omega) (by omega)
  cases k with
  | zero => have z:=bo.2.2.1;omega
  | succ k =>
    refine ⟨w,v,M,Or.inr active,?_⟩
    intro f fb
    obtain ⟨no,S⟩ := stripBlackNW left low (by omega) nc fb
    have h := fb.2.1
    simp only [KAdj,abs_le] at h
    let L : ℕ := (w.2-v.2-7).toNat
    have win := walkStripNW v w.2 (n:=n) (K:=25)
      (fun w0 b0 wo0 v0 b00 s0 bnd dx0 dg1 dg2=>
        relayCornerNW (by omega) wo0 v0 b00 s0 east dx0 dg1 dg2
          (by have t:=s0.2.1;omega))
      L wo V fb.1 S (by omega) (by simp only [abs_le] at dx ⊢;omega)
      (by omega) (by dsimp [L];omega)
    exact ⟨no,liftBudget win (by dsimp [L];have g:=V.2.2.1;omega)⟩

theorem normalizedArrival {n k : ℕ} {s : ℤ} {w q b : P}
    (board : (n:ℤ)=2*s+3) (size : 36≤s) (wo : OnBoard n w) (qo : OnBoard n q)
    (bo : OnBoard n b) (strip : stripNW q b) (qx : s+3≤q.1 ∧ q.1≤s+5)
    (edge : 10≤b.1) (dx : |w.1-b.1|≤3) (dy : 5≤w.2-b.2 ∧ w.2-b.2≤8)
    (top : w.2≤s) (yp : -3≤q.2-b.2)
    (p5 : w.2-b.2=5 → q.2-b.2≠-1)
    (p8 : w.2-b.2=8 → q.2-b.2=-1 ∧ q.1-b.1≤2)
    (absCash : w.2+23≤(k:ℤ)) (relCash : 2*w.2-2≤(k:ℤ)) (cap : k≤n-3) :
    Win n k w q b := by
  let x:=b.1
  let y:=b.2
  let j:=w.1-b.1
  let g:=w.2-b.2
  let c:=q.1-b.1
  let p:=q.2-b.2
  have st := strip
  simp only [stripNW] at st
  have j3 := abs_le.mp dx
  have py := qo.2.2.1
  by_cases low : b.2≤16
  · have A := floorApply (n:=n) (k:=k) (x:=x) (y:=y) (g:=g) (j:=j) (p:=p) (c:=c)
      (by omega) edge (by dsimp [x,c];omega) (by dsimp [x];omega) (by dsimp [y];omega)
      (by dsimp [y];omega) dy (by dsimp [j];omega) (by dsimp [p];omega)
      (by dsimp [c];omega) (by unfold floorNeeded;dsimp [g,c,p,y] at *;omega)
      cap (by dsimp [y,g];omega)
    simpa [x,y,j,c,p,g,shift110,zero110,Prod.ext_iff] using A
  by_cases west : b.1≤14
  · have A := remoteApply (n:=n) (k:=k) (x:=x) (y:=y) (g:=g) (j:=j) (p:=p) (c:=c)
      (by omega) (by dsimp [x,y];omega) (by dsimp [j];omega) (by dsimp [g] at *;omega)
      (by dsimp [c];omega) (by dsimp [p];omega) p5 (by dsimp [y,g];omega) cap
    simpa [x,y,j,c,p,g,shift110,zero110,Prod.ext_iff] using A
  · have A := actualDeepApply (n:=n) (k:=k) (x:=x) (y:=y) (g:=g) (j:=j) (p:=p) (c:=c)
      (by simp [modRoom,x,y];omega) dy (by dsimp [j];omega) (by dsimp [p];omega)
      (by dsimp [c];omega) (by dsimp [c,p];omega) (fun e=> (p8 e).1)
      (by omega) cap (by dsimp [y,g];omega)
    simpa [x,y,j,c,p,g,shift110,zero110,Prod.ext_iff] using A

theorem fullArrival {n k : ℕ} {s : ℤ} {w q b : P}
    (board : (n:ℤ)=2*s+3) (size : 36≤s) (wo : OnBoard n w) (qo : OnBoard n q)
    (bo : OnBoard n b) (strip : stripNW q b) (qx : s+3≤q.1 ∧ q.1≤s+5)
    (dx : |w.1-b.1|≤2) (dy : 6≤w.2-b.2 ∧ w.2-b.2≤7)
    (top : w.2≤s) (floorCash : w.2+24≤(k:ℤ))
    (bank : 2*w.2-2≤(k:ℤ)) (more : q.2-b.2 < -3 → 2*w.2-1≤(k:ℤ))
    (cap : k≤n-3) :
    Win n k w q b := by
  have st := strip
  simp only [stripNW] at st
  by_cases corner : b.1≤9
  · exact switchCorner board size wo qo bo strip qx.1 (by omega) (by omega) dx dy.1 top (by omega)
  by_cases close : -3≤q.2-b.2
  · exact normalizedArrival board size wo qo bo strip qx (by omega) (by omega)
      ⟨by omega,by omega⟩ top close (by omega) (by omega) (by omega) bank cap
  by_cases corner2 : b.1=10
  · exact switchCorner board size wo qo bo strip qx.1 (by omega) (by omega) dx dy.1 top (by omega)
  let c:=q.1-b.1
  let a : ℤ := if c=1 then 2 else 1
  let v : P := (q.1,b.2-a)
  have av : a=1 ∨ a=2 := by dsimp [a];split <;> omega
  have V : OnBoard n v := by simp [v,OnBoard] at qo bo ⊢;omega
  have VL : b.1<v.1 := by dsimp [v];omega
  have VR : v.2<b.2 := by dsimp [v];omega
  have nc0 : ¬KAdj b v := by
    simp only [KAdj,abs_le,v,Prod.fst,Prod.snd]
    dsimp only [a]
    split <;> dsimp [c] at * <;> omega
  have M : WMove n w q b w v := by
    right
    refine ⟨rfl,V,?_,?_,(0,1),by decide,(b.2-a-q.2).toNat,by omega,?_,?_⟩
    · simp [v,Prod.ext_iff];omega
    · simp [v,Prod.ext_iff];omega
    · simp [v,Prod.ext_iff] <;> omega
    · intro j lo hi
      simp [v,Prod.ext_iff];omega
  have live := stripLiveNW (w:=w) bo V VL VR (by omega) (by omega)
  have richer := more (by omega)
  cases k with
  | zero => have z:=bo.2.2.1;omega
  | succ k =>
    refine ⟨w,v,M,Or.inr live,?_⟩
    intro f fm
    obtain ⟨no,S⟩ := stripBlackNW VL VR (by omega) nc0 fm
    have st0 := S
    simp only [stripNW,v,Prod.fst,Prod.snd] at st0
    have H := fm.2.1
    simp only [KAdj,abs_le] at H
    have qxx : s+3≤v.1 ∧ v.1≤s+5 := qx
    refine ⟨no,normalizedArrival board size wo V fm.1 S qxx (by omega)
      (by simp only [abs_le] at dx ⊢;omega) (by omega) top
      (by dsimp [v];omega) ?_ ?_ (by omega) (by omega) (by omega)⟩
    · dsimp [v];omega
    · intro h
      have A : a=2 := by omega
      have C : c=1 := by dsimp [a] at A;split at A <;> omega
      dsimp [v]
      dsimp [c] at C
      omega

#print axioms switchCorner
#print axioms fullArrival
end OMA.S_oeis_a225551.NearWestRecovery

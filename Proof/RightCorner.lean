import RightWest
import RecoveryDock

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper98 SolUpper100 SolUpper110 SolUpper112 NearWestTrial
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 30000000

theorem cornerTail {n k : ℕ} {s : ℤ} {w q b : P}
    (board : (n:ℤ)=2*s+3) (size : 36≤s) (wo : OnBoard n w)
    (qo : OnBoard n q) (bo : OnBoard n b) (st : stripNW q b)
    (left : q.1≤11) (dx : |w.1-b.1|≤3) (dy : 5≤w.2-b.2)
    (top : w.2≤s+1) (cash : w.2+20≤(k:ℤ)) : Win n k w q b := by
  let L : ℕ := (w.2-q.2-7).toNat
  have nw := walkStripNW q w.2 (n:=n) (K:=25)
    (fun w0 b0 wo0 q0 b00 s0 bnd dx0 dg1 dg2=>
      relayCornerNW (by omega) wo0 q0 b00 s0 left dx0 dg1 dg2 (by omega))
      L wo qo bo st (by omega) dx dy (by dsimp [L];omega)
  exact liftBudget nw (by dsimp [L];have z:=qo.2.2.1;have h:=bo.2.2.1;omega)

theorem rightCornerCut {n : ℕ} {s x y j : ℤ}
    (board : (n:ℤ)=2*s+3) (size : 36≤s) (ym : 1≤y)
    (depth : 8≤s-y) (xm : 1≤x) (xe : x≤8) (lag : -2≤j ∧ j≤1)
    (wo : OnBoard n (x+j,s+1)) :
    Win n (2*s-1).toNat (x+j,s+1) (s+4,s) (x,y) := by
  let h := s-y
  let c := s+4-x
  let K := (2*s-3).toNat
  let w := shift110 x y (j,h+1)
  let q1 := shift110 x y (c,-1)
  let B := shift110 x y zero110
  have W : (x+j,s+1)=w := by simp [w,h,shift110,Prod.ext_iff] <;> omega
  have WO : OnBoard n w := by rwa [←W]
  have cv : (2*s-1).toNat=K+1+1 := by dsimp [K];omega
  have Q : (s+4,s)=shift110 x y (c,h) := by simp [c,h,shift110,Prod.ext_iff] <;> omega
  have b0 : (x,y)=B := by simp [B,shift110,zero110]
  have far : 2≤c := by dsimp [c];omega
  have cB : x+c<n := by dsimp [c];omega
  have h0 : 3≤h := by dsimp [h];omega
  have x0 : 1≤x := by omega
  have y0 : 1≤y := by omega
  have Wheight : w.2=s+1 := by simp [w,shift110,h];omega
  have QO : OnBoard n q1 := by simp [q1,OnBoard,shift110];omega
  have BO : OnBoard n B := by simp [B,OnBoard,shift110,zero110];omega
  have l1 : B.1<q1.1 := by simp [B,q1,shift110,zero110];omega
  have a1 : q1.2<B.2 := by simp [B,q1,shift110,zero110]
  have c1 : ¬KAdj B q1 := by simp [B,q1,shift110,zero110,KAdj,abs_le];omega
  have gw : B.2+3≤w.2 := by simp [B,shift110,zero110,Wheight];omega
  have active := stripLiveNW (w:=w) BO QO l1 a1 (by simp [B,shift110,zero110];omega) gw
  rw [W,Q,b0,cv]
  refine ⟨w,q1,rightWideDrop x0 y0 far h0 lag cB (by omega),Or.inr active,?_⟩
  intro fst m
  obtain ⟨nc,st⟩ := stripBlackNW l1 a1 (by omega) c1 m
  refine ⟨nc,?_⟩
  obtain ⟨d,rfl⟩ := unshift110 x y fst
  have dRoom := m.2.1
  simp only [B,KAdj,abs_le,shift110,zero110,Prod.fst,Prod.snd] at dRoom
  have dlow : 0≤d.2 := by simp only [stripNW,q1,shift110,Prod.snd] at st;omega
  let v := shift110 x y (settle112 d)
  let b := shift110 x y d
  have vB : v.2=y-1 := rfl
  have vX : 0≤v.1 ∧ v.1≤x+3 := by simp only [v,settle112,shift110,Prod.fst];omega
  have vb : OnBoard n v := by simp [OnBoard];omega
  have boundedFollow {q0 b0 : P}
      (qb : OnBoard n q0) (bb : OnBoard n b0) (str : stripNW q0 b0)
      (Y : q0.2=y-1) (X : q0.1≤x+3)
      (xl : x-2≤b0.1) (xr : b0.1≤x+2) (yt : b0.2≤y+2)
      (extreme : b0.1=x+2 → b0.2≤y+1) :
      Win n K w q0 b0 := by
    by_cases gap : |w.1-b0.1|≤3
    · exact cornerTail board size WO qb bb str (by omega) gap (by omega) (by omega)
        (by dsimp [K];omega)
    have j0 := lag
    simp only [w,shift110,Prod.fst,abs_le] at gap
    have edge : b0.1=x+2 := by omega
    have height := extreme edge
    let u : P := (w.1+1,w.2-1)
    have U : OnBoard n u := by
      have lo:=WO.1
      dsimp [w,shift110] at lo
      simp [u,OnBoard,w,shift110]
      omega
    have M : WMove n w q0 b0 u q0 := by
      left
      refine ⟨rfl,U,?_,?_,?_,?_⟩
      · simp [u,KAdj,abs_le,Prod.ext_iff]
      · intro p;have f:=congrArg Prod.snd p;dsimp [u] at f;omega
      · intro p;have f:=congrArg Prod.snd p;dsimp [u] at f;omega
      · simp [u,KAdj,abs_le];omega
    have active := stripLiveNW (w:=u) bb qb str.1 str.2.1 (by omega) (by dsimp [u];omega)
    let J := (2*s-4).toNat
    have E : K=J+1 := by dsimp [K,J];omega
    rw [E]
    refine ⟨u,q0,M,Or.inr active,?_⟩
    intro r rm
    obtain ⟨nr,st0⟩ := stripBlackNW str.1 str.2.1 (by dsimp [u];omega)
      (stripNotAdjNW str) rm
    have d0 := rm.2.1
    simp only [KAdj,abs_le] at d0
    have F := st0.1
    refine ⟨nr,cornerTail board size U qb rm.1 st0 (by omega) ?_ ?_ ?_ ?_⟩
    · simp [u,abs_le,w,shift110];omega
    · dsimp [u];omega
    · dsimp [u];omega
    · dsimp [u,J];omega
  have stay : c≠(settle112 d).1 := by simp only [settle112,Prod.fst,c];omega
  have m1 := wideReline (j:=j) h0 dlow stay vb
  have oldb : OnBoard n b := m.1
  have bz : v.2<b.2 := by simp only [v,b,shift110,settle112,Prod.fst,Prod.snd];omega
  have bl : b.1<v.1 := by simp only [v,b,shift110,settle112,Prod.fst,Prod.snd];omega
  have behind : b.2+3≤w.2 := by simp [b,shift110,Wheight];omega
  have active := stripLiveNW (w:=w) oldb vb bl bz (by simp [b,shift110];omega) behind
  have forbid : ¬KAdj b v := by
    simp only [KAdj,abs_le,b,v,shift110,settle112,Prod.fst,Prod.snd]
    omega
  refine ⟨w,v,m1,Or.inr active,?_⟩
  intro f valid
  obtain ⟨no,sg⟩ := stripBlackNW bl bz (by omega) forbid valid
  have bb := valid.2.1
  simp only [KAdj,abs_le,b,shift110,Prod.fst,Prod.snd] at bb
  refine ⟨no,boundedFollow vb valid.1 sg vB vX.2 (by omega) (by omega) (by omega) ?_⟩
  intro ex
  have sl := sg.1
  simp only [b,v,settle112,shift110,Prod.fst,Prod.snd] at sl
  omega


#print axioms rightCornerCut
end OMA.S_oeis_a225551.NearWestRecovery

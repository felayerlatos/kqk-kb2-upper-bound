import NearWestCornerBook
import NearWestDeep

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper98 SolUpper100 SolUpper110 SolUpper112
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 24000000

theorem poseReceiveCornerNW {n : ℕ} (large : 42≤n) {w q b : P}
    (wo : OnBoard n w) (qo : OnBoard n q) (bo : OnBoard n b)
    (s : stripNW q b) (east : q.1≤11) (yq : b.2-q.2≤3)
    (hx : |w.1-b.1|≤4) (hy : 4≤w.2-b.2 ∧ w.2-b.2≤7)
    (high : b.2+17<n) : Win n 24 w q b := by
  let x := b.1.toNat
  let y := b.2.toNat
  have xeq : (x:ℤ)=b.1 := by
    dsimp [x]
    have := bo.1
    omega
  have yeq : (y:ℤ)=b.2 := by
    dsimp [y]
    have := bo.2.2.1
    omega
  have yl : 0≤(y:ℤ)+(minus110 q b).2 := by
    have := qo.2.2.1
    simp only [minus110,Prod.snd]
    omega
  have ys : y+17<n := by omega
  have west := s
  simp only [stripNW] at west
  have xx : x<11 := by omega
  have wx : -4≤(minus110 w b).1 ∧ (minus110 w b).1≤4 ∧
      4≤(minus110 w b).2 ∧ (minus110 w b).2≤7 := by
    exact ⟨(abs_le.mp hx).1,(abs_le.mp hx).2,hy⟩
  have qx : 1≤(minus110 q b).1 ∧ (minus110 q b).1≤11 ∧
      -3≤(minus110 q b).2 ∧ (minus110 q b).2≤-1 := by
    simp only [minus110,Prod.fst,Prod.snd]
    have := bo.1
    omega
  have ok : deepGateNW x (minus110 w b) (minus110 q b) := by
    simp only [deepGateNW,minus110,Prod.fst,Prod.snd]
    have := wo.1
    omega
  have prove := cornerReceiveNW (y:=y) large xx wx qx ok yl ys
  rw [xeq,yeq] at prove
  simpa [minus110,shift110] using prove

/-- With White's king six or fewer ranks behind, reset the queen on
its fixed file two ranks above Black. If it is already there the relay
cost is zero. If we move, all actual black replies are charged. -/
theorem relayCornerNW {n : ℕ} (large : 42≤n) {w q b : P}
    (wo : OnBoard n w) (qo : OnBoard n q) (bo : OnBoard n b)
    (s : stripNW q b) (east : q.1≤11)
    (hx : |w.1-b.1|≤3) (hy : 5≤w.2-b.2) (cap : w.2-b.2≤6)
    (high : b.2+18<n) :
    Win n 25 w q b := by
  have side := s
  simp only [stripNW] at side
  have minY : 1≤b.2 := by have := qo.2.2.1;omega
  by_cases lip : b.2=1
  · have q0 : q.2=0 := by have := qo.2.2.1;omega
    exact liftBudget
      (poseReceiveCornerNW large wo qo bo s east (by omega) (by omega)
        ⟨by omega,by omega⟩ (by omega)) (by decide)
  let v : P := (q.1,b.2-2)
  by_cases stay : v=q
  · have ye := congrArg Prod.snd stay
    have H : |w.1-b.1|≤4 := by omega
    have end' := poseReceiveCornerNW large wo qo bo s east
      (by dsimp [v] at ye;omega) H ⟨by omega,by omega⟩ (by omega)
    exact liftBudget end' (by decide)
  have V : OnBoard n v := by simp [v,OnBoard] at qo bo ⊢;omega
  have mv : WMove n w q b w v := by
    right
    refine ⟨rfl,V,?_,?_,?_⟩
    · intro e
      have yf := congrArg Prod.snd e
      dsimp [v] at yf
      omega
    · intro e
      have yf := congrArg Prod.snd e
      dsimp [v] at yf
      omega
    · have neq : q.2≠b.2-2 := by
        intro e
        exact stay (by simp [v,Prod.ext_iff,e])
      by_cases down : q.2 < b.2-2
      · refine ⟨(0,1),by decide,(b.2-2-q.2).toNat,by omega,?_,?_⟩
        · simp [v,Prod.ext_iff] <;> omega
        · intro j jl jh
          simp only [Prod.fst,Prod.snd,Int.mul_one,Int.mul_zero,add_zero,Prod.ext_iff,not_or]
          omega
      · refine ⟨(0,-1),by decide,(q.2-(b.2-2)).toNat,by omega,?_,?_⟩
        · simp [v,Prod.ext_iff] <;> omega
        · intro j jl jh
          simp only [Prod.fst,Prod.snd,Int.mul_neg,Int.mul_one,Int.mul_zero,add_zero,Prod.ext_iff,not_or]
          omega
  have noCap : ¬KAdj b v := by simp [v,KAdj,abs_le]
  have before : v.2<b.2 := by dsimp [v];omega
  have left : b.1<v.1 := side.1
  have live := stripLiveNW (w:=w) bo V left before (by omega) (by omega)
  refine ⟨w,v,mv,Or.inr live,?_⟩
  intro f reply
  obtain ⟨nc,sf⟩ := stripBlackNW left before (by omega) noCap reply
  have adj := reply.2.1
  simp only [KAdj,abs_le] at adj
  have fY : f.2-v.2≤3 := by dsimp [v];omega
  have fX : |w.1-f.1|≤4 := by simp only [abs_le] at hx ⊢;omega
  exact ⟨nc,poseReceiveCornerNW large wo V reply.1 sf east fY fX ⟨by omega,by omega⟩ (by omega)⟩

/-- Two exact queen moves, followed by a width-at-most-eleven strip
walk and a true-west receiver. This covers arbitrarily deep heights
h, not just a fixed menu of rows near the roof. -/
theorem allDepthCorridorNW {n : ℕ} {x y h j : ℤ} (size : 36≤y+h)
    (boards : (n:ℤ)=2*(y+h)+3) (x0 : 1≤x) (x8 : x≤8)
    (gh : 6≤h) (y0 : 1≤y) (gj : |j|≤1)
    (wo : OnBoard n (shift110 x y (j,h+1))) :
    Win n (h+22).toNat (shift110 x y (j,h+1)) (y+h+3,y+h) (x,y) := by
  let c := y+h+3-x
  let L := (h-5).toNat
  let K := 25+L
  let w := shift110 x y (j,h+1)
  have far : 8≤c := by dsimp [c];omega
  have col : x+c<n := by dsimp [c];omega
  have cw : (h+22).toNat=K+1+1 := by dsimp [K,L];omega
  have Q : (y+h+3,y+h)=shift110 x y (c,h) := by simp [c,shift110,Prod.ext_iff] <;> omega
  have O : (x,y)=shift110 x y zero110 := by simp [shift110,zero110]
  rw [cw,Q,O]
  have m1 (d : P) := firstMenuNW (n:=n) (x:=x) (y:=y) (c:=c) (h:=h) (j:=j)
    x0 (by omega) (by omega) far (by omega) d
  refine ⟨_,_,slideDownNW x0 (by omega) far (by omega) gj col (by omega),?_,?_⟩
  · exact Or.inr ⟨shift110 x y (-1,0),(m1 (-1,0)).2 (by decide)⟩
  · intro D m
    obtain ⟨d,rfl⟩ := unshift110 x y D
    have dm := (m1 d).1 m
    have db := firstBoundsNW dm
    have nc : d≠(c,-1) := by intro t;rw [t] at db;simp only [Prod.fst,Prod.snd] at db;omega
    let v := shift110 x y (settle112 d)
    let b := shift110 x y d
    have qbounds : 1≤v.1 ∧ v.1≤11 ∧ v.2=y-1 := by
      simp only [v,settle112,shift110,Prod.fst,Prod.snd]
      omega
    have QV : OnBoard n v := by simp [OnBoard];omega
    have BO : OnBoard n b := m.1
    have oldKing : b.2+3≤w.2 := by simp only [b,w,shift110,Prod.fst,Prod.snd];omega
    have BO1 : b.2+1<n := by simp only [b,shift110,Prod.fst,Prod.snd];omega
    have va : v.2<b.2 := by simp only [v,b,shift110,settle112,Prod.fst,Prod.snd];omega
    have vl : b.1<v.1 := by simp only [v,b,shift110,settle112,Prod.fst,Prod.snd];omega
    have alive := stripLiveNW BO QV vl va BO1 oldKing
    have noncap : ¬KAdj b v := by
      simp only [KAdj,abs_le,v,b,shift110,settle112,Prod.fst,Prod.snd]
      omega
    refine ⟨fun eq=>nc (shiftInj110.mp eq),_,_,slideAcrossNW x0 (by omega) (by omega) far col (by omega) dm,Or.inr alive,?_⟩
    intro f valid
    obtain ⟨non,st⟩ := stripBlackNW vl va (by dsimp [w] at oldKing ⊢;omega) noncap valid
    have close := valid.2.1
    simp only [KAdj,abs_le,b,shift110,Prod.fst,Prod.snd] at close
    have lag : |w.1-f.1|≤3 := by
      simp only [w,shift110,Prod.fst,abs_le] at gj ⊢
      omega
    have hgap : 5≤w.2-f.2 := by simp only [w,shift110,Prod.snd];omega
    have bound : w.2≤v.2+7+(L:ℤ) := by
      simp only [w,shift110,Prod.snd,L]
      omega
    refine ⟨non,walkStripNW (K:=25) v (y+h+1) ?_ L wo QV valid.1 st ?_ lag hgap bound⟩
    swap
    · simp [shift110] <;> omega
    intro u p uo vo po ps cu hu gu gg
    have ps' := ps
    simp only [stripNW] at ps'
    exact relayCornerNW (by omega) uo vo po ps qbounds.2.1 hu gu gg (by omega)

def allDepthSkipNW (t : ℕ) (_ x y : ℤ) : Prop :=
  1≤x ∧ x≤8 ∧ 1≤y ∧ y≤(t:ℤ)-8

theorem allDepthBoardNW {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (hc : allDepthSkipNW t i x y)
    (wo : OnBoard (board98 t) (i,(t:ℤ)-1)) (near : |i-x|≤1) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y) := by
  let h := (t:ℤ)-2-y
  have board : (board98 t:ℤ)=2*(y+h)+3 := by simp [board98,h];omega
  obtain ⟨x0,x8,y0,gt⟩ := hc
  have Wo : OnBoard (board98 t) (shift110 x y (i-x,h+1)) := by
    have id : shift110 x y (i-x,h+1)=(i,(t:ℤ)-1) := by simp [shift110,h,Prod.ext_iff];omega
    rwa [id]
  have w := allDepthCorridorNW (n:=board98 t) (h:=h) (j:=i-x)
    (by dsimp [h];omega) board x0 x8 (by dsimp [h];omega) y0 near Wo
  have r := liftBudget w (l:=2*t-4) (by dsimp [h];omega)
  convert r using 1 <;> simp [shift110,h,Prod.ext_iff] <;> omega

theorem leftAllDepthCombinedNW {t : ℕ} (big : 38≤t) (R : leftRemainderSkipNW t (allDepthSkipNW t)) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  exact leftCombinedSkipNW big _ (fun i x y wo lag _ _ skip=>allDepthBoardNW big skip wo lag) R

#print axioms relayCornerNW
#print axioms allDepthCorridorNW
#print axioms allDepthBoardNW
#print axioms leftAllDepthCombinedNW
end OMA.S_oeis_a225551.NearWestTrial

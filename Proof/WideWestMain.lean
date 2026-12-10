import ModerateSeam
import WideWestMarch

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper98 SolUpper100 SolUpper110 SolUpper112 NearWestFifth
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 28000000

/-- Widen the deep strip through the last interior queen files.
If the second queen is already aimed at the prescribed file, skip
that move rather than mistaking an illegal null move for a pass. -/
theorem widerWestCut {n : ℕ} {s x y j : ℤ}
    (board : (n:ℤ)=2*s+3) (size : 36≤s) (ym : x+14≤y)
    (depth : 6≤s-y) (xm : 1≤x) (xe : x≤18) (lag : |j|≤1)
    (wo : OnBoard n (x+j,s+1)) :
    Win n (2*s).toNat (x+j,s+1) (s+3,s) (x,y) := by
  let h := s-y
  let c := s+3-x
  let K := (2*s-2).toNat
  let w := shift110 x y (j,h+1)
  let q1 := shift110 x y (c,-1)
  let B := shift110 x y zero110
  have W : (x+j,s+1)=w := by simp [w,h,shift110,Prod.ext_iff] <;> omega
  have WO : OnBoard n w := by rwa [←W]
  have cv : (2*s).toNat=K+1+1 := by dsimp [K];omega
  have Q : (s+3,s)=shift110 x y (c,h) := by simp [c,h,shift110,Prod.ext_iff] <;> omega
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
  refine ⟨w,q1,wideDrop x0 y0 far h0 lag cB (by omega),Or.inr active,?_⟩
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
      (xl : x-2≤b0.1) (xr : b0.1≤x+2) (yt : b0.2≤y+2) :
      Win n K w q0 b0 := by
    refine wideWestMarch board size ym xe qb Y X K WO bb str ?_ ?_ ?_ ?_ ?_
    · simp only [w,shift110,Prod.fst,abs_le] at lag ⊢
      omega
    · omega
    · omega
    · omega
    · dsimp [K];omega
  by_cases stay : c=(settle112 d).1
  · have eq : c≤3 := by
      simp only [settle112,Prod.fst] at stay
      omega
    have q0Y : q1.2=y-1 := rfl
    have q0X : q1.1≤x+3 := by simp [q1,shift110];omega
    have sub := boundedFollow QO m.1 st q0Y q0X
      (by simp [shift110];omega) (by simp [shift110];omega) (by simp [shift110];omega)
    exact liftBudget sub (by omega)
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
  exact ⟨no,boundedFollow vb valid.1 sg vB vX.2 (by omega) (by omega) (by omega)⟩

def widerWestSkip (t : ℕ) (_ x y : ℤ) : Prop :=
  1≤x ∧ x≤18 ∧ x+14≤y ∧ 6≤(t:ℤ)-2-y

theorem widerWestBoard {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (use : widerWestSkip t i x y) (wo : OnBoard (board98 t) (i,(t:ℤ)-1))
    (lag : |i-x|≤1) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y) := by
  let s : ℤ := (t:ℤ)-2
  have bd : ((board98 t:ℕ):ℤ)=2*s+3 := by simp [s,board98];omega
  have size : 36≤s := by dsimp [s];omega
  obtain ⟨lo,hi,bg,dep⟩ := use
  have WO : OnBoard (board98 t) (x+(i-x),s+1) := by
    have q : (x+(i-x),s+1)=(i,(t:ℤ)-1) := by simp [s,Prod.ext_iff];omega
    rwa [q]
  have R := widerWestCut bd size bg dep lo hi lag WO
  convert R using 1 <;> simp [s,Prod.ext_iff] <;> omega

#print axioms widerWestCut
#print axioms widerWestBoard
end OMA.S_oeis_a225551.NearWestTrial

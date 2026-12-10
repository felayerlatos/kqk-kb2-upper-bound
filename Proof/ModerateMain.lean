import ModerateMarch
import NearWestJoint

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper98 SolUpper100 SolUpper110 SolUpper112 NearWestFifth
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 24000000

/-- Uniform deep interior band. We charge the two white queen slides
and every ensuing reply. The Black king remains safely in reach of
the checked North axis, unless outside the stated margins. -/
theorem moderateCut {n : ℕ} {s x y j : ℤ}
    (board : (n:ℤ)=2*s+3) (size : 36≤s) (ym : 11≤y)
    (depth : 23≤s-y) (xm : s-y+10≤x) (xe : x≤s-5) (lag : |j|≤1)
    (wo : OnBoard n (x+j,s+1)) :
    Win n (2*s).toNat (x+j,s+1) (s+3,s) (x,y) := by
  let h := s-y
  let c := s+3-x
  let K := (2*s-2).toNat
  let w := shift110 x y (j,h+1)
  have W : (x+j,s+1)=w := by simp [w,h,shift110,Prod.ext_iff] <;> omega
  have WO : OnBoard n w := by rwa [←W]
  have cv : (2*s).toNat=K+1+1 := by dsimp [K];omega
  have Q : (s+3,s)=shift110 x y (c,h) := by simp [c,h,shift110,Prod.ext_iff] <;> omega
  have B : (x,y)=shift110 x y zero110 := by simp [shift110,zero110]
  have far : 8≤c := by dsimp [c];omega
  have cB : x+c<n := by dsimp [c];omega
  have h0 : 3≤h := by dsimp [h];omega
  have x0 : 1≤x := by omega
  have y0 : 1≤y := by omega
  rw [W,cv,Q,B]
  have first (d : P) := firstMenuNW (n:=n) (x:=x) (y:=y) (c:=c) (h:=h) (j:=j)
    x0 y0 h0 far (by omega) d
  refine ⟨_,_,slideDownNW x0 y0 far h0 lag cB (by omega),?_,?_⟩
  · exact Or.inr ⟨shift110 x y (-1,0),(first (-1,0)).2 (by decide)⟩
  · intro b m
    obtain ⟨d,rfl⟩ := unshift110 x y b
    have dM := (first d).mp m
    have DB := firstBoundsNW dM
    have NC : d≠(c,-1) := by intro e;rw [e] at DB;simp only [Prod.fst,Prod.snd] at DB;omega
    let v := shift110 x y (settle112 d)
    let b := shift110 x y d
    have qx : 0≤v.1 ∧ v.1≤x+3 := by simp only [v,settle112,shift110,Prod.fst];omega
    have qy : v.2=y-1 := rfl
    have QV : OnBoard n v := by simp [OnBoard];omega
    have BO : OnBoard n b := m.1
    have behind : b.2+3≤w.2 := by simp only [b,w,shift110,Prod.fst,Prod.snd];omega
    have B1 : b.2+1<n := by simp only [b,shift110,Prod.fst,Prod.snd];omega
    have va : v.2<b.2 := by simp only [v,b,shift110,settle112,Prod.fst,Prod.snd];omega
    have vl : b.1<v.1 := by simp only [v,b,shift110,settle112,Prod.fst,Prod.snd];omega
    have live := stripLiveNW BO QV vl va B1 behind
    have no : ¬KAdj b v := by
      simp only [KAdj,abs_le,v,b,shift110,settle112,Prod.fst,Prod.snd]
      omega
    refine ⟨fun eq=>NC (shiftInj110.mp eq),_,_,slideAcrossNW x0 y0 h0 far cB (by omega) dM,Or.inr live,?_⟩
    intro f fm
    have wk := behind
    dsimp [w] at wk
    obtain ⟨nc,st⟩ := stripBlackNW vl va (by omega) no fm
    have cl := fm.2.1
    simp only [KAdj,abs_le,b,shift110,Prod.fst,Prod.snd] at cl
    refine ⟨nc,moderateMarch board size ym depth xm (by omega) QV qy qx.2 K WO fm.1 st ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simp only [w,shift110,Prod.fst,abs_le] at lag ⊢
      omega
    · simp only [w,shift110,Prod.snd];omega
    · simp only [w,shift110,Prod.snd];omega
    · simp only [w,shift110,Prod.snd];omega
    · simp only [w,shift110,Prod.snd];omega
    · simp only [w,shift110,Prod.snd];omega
    · simp only [w,shift110,Prod.snd,K];omega

def moderateSkip (t : ℕ) (_ x y : ℤ) : Prop :=
  11≤y ∧ 23≤(t:ℤ)-2-y ∧ (t:ℤ)-2-y+10≤x ∧ x≤(t:ℤ)-7

theorem moderateBoard {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (sweep : moderateSkip t i x y)
    (wo : OnBoard (board98 t) (i,(t:ℤ)-1)) (lag : |i-x|≤1) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y) := by
  let s := (t:ℤ)-2
  obtain ⟨ym,dep,west,east⟩ := sweep
  have WO : OnBoard (board98 t) (x+(i-x),s+1) := by
    have q : (x+(i-x),s+1)=(i,(t:ℤ)-1) := by simp [s,Prod.ext_iff];omega
    rwa [q]
  have seq := moderateCut (n:=board98 t) (s:=s)
    (by simp [s,board98];omega) (by dsimp [s];omega) ym dep west
    (by dsimp [s];omega) lag WO
  convert seq using 1 <;> simp [s,Prod.ext_iff] <;> omega

def newJointSkip (t : ℕ) (i x y : ℤ) : Prop :=
  jointSkipNW t i x y ∨ moderateSkip t i x y

theorem leftModern {t : ℕ} (big : 38≤t) (R : leftRemainderSkipNW t (newJointSkip t)) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  refine leftCombinedSkipNW big (newJointSkip t) ?_ R
  intro i x y on near sw cap incl
  rcases incl with (eq|deep)|md
  · change y=(t:ℤ)-7 at eq
    subst y
    exact fifthWholeBoard98 (by omega) on near cap sw
  · exact allDepthBoardNW big deep on near
  · exact moderateBoard big md on near

#print axioms moderateCut
#print axioms moderateBoard
#print axioms leftModern
end OMA.S_oeis_a225551.NearWestTrial

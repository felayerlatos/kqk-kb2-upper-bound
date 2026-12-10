import FastNorthBook
import WideWestMain
import WestRelayMain

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper98 SolUpper100 SolUpper105 SolUpper110 SolUpper112 NearWestFifth
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000

/-- At the sixth or seventh rank the clock is too tight for the
standard king march to a generic gap-three receiver. Charge every
actual black y step at 2 per rank and choose a fast checked feeder.
On the fifth-adjacent seam the first drop must be two ranks. -/
theorem fastShallowCut {n : ℕ} {s x h j : ℤ}
    (board : (n:ℤ)=2*s+3) (size : 36≤s) (wide : 16≤x) (lag : |j|≤1)
    (frame : ((h=6 ∨ h=7) ∧ x≤s+1) ∨ (h=6 ∧ x=s+2 ∧ j=-1)) :
    Win n (2*s).toNat (x+j,s+1) (s+3,s) (x,s-h) := by
  let y := s-h
  let c := s+3-x
  let a := if c=1 then (-2:ℤ) else -1
  let K := (2*s-1).toNat
  let w := shift110 x y (j,h+1)
  let v := shift110 x y (c,a)
  let b := shift110 x y zero110
  have hh : h=6 ∨ h=7 := by omega
  have hm : 6≤h ∧ h≤7 := by omega
  have cpos : 1≤c := by dsimp [c];omega
  have gap : a=-2 ∨ a=-1 := by by_cases eq : c=1 <;> simp [a,eq]
  have sep : 2≤c ∨ a=-2 := by dsimp [a];split <;> omega
  have E : (x+j,s+1)=w := by simp [w,y,shift110,Prod.ext_iff] <;> omega
  have Q : (s+3,s)=shift110 x y (c,h) := by simp [c,y,shift110,Prod.ext_iff] <;> omega
  have B : (x,s-h)=b := by simp [b,y,shift110,zero110]
  have V : OnBoard n v := by simp [v,y,c,shift110,OnBoard];omega
  have BO : OnBoard n b := by simp [b,y,shift110,zero110,OnBoard];omega
  have L : b.1<v.1 := by simp [b,v,shift110,zero110];omega
  have A : v.2<b.2 := by simp [b,v,shift110,zero110];omega
  have P : b.2+3≤w.2 := by simp [b,w,shift110,zero110];omega
  have N : ¬KAdj b v := by simp [b,v,shift110,zero110,KAdj,abs_le];omega
  have M : WMove n w (shift110 x y (c,h)) b w v := by
    right
    refine ⟨rfl,V,?_,?_,(0,-1),by decide,(h-a).toNat,by omega,?_,?_⟩
    · simp [v,w,shift110,Prod.ext_iff] <;> omega
    · simp [v,b,shift110,zero110,Prod.ext_iff] <;> omega
    · simp [v,shift110,Prod.ext_iff] <;> omega
    · intro k lo hi
      simp [w,b,shift110,zero110,Prod.ext_iff] <;> omega
  have active := stripLiveNW (w:=w) BO V L A (by simp [b,y,shift110,zero110];omega) P
  have clk : (2*s).toNat=K+1 := by dsimp [K];omega
  rw [E,Q,B,clk]
  refine ⟨w,v,M,Or.inr active,?_⟩
  intro f fm
  obtain ⟨nc,S⟩ := stripBlackNW L A (by omega) N fm
  refine ⟨nc,?_⟩
  obtain ⟨d,rfl⟩ := unshift110 x y f
  have close := fm.2.1
  simp only [KAdj,abs_le,b,shift110,zero110,Prod.fst,Prod.snd] at close
  simp only [stripNW,v,shift110,Prod.fst,Prod.snd] at S
  let W := minus110 (j,h+1) d
  let C := c-d.1
  let p := a-d.2
  have room : modRoom n 8 (x+d.1) (y+d.2) := by simp [modRoom,y];omega
  have R : -3≤p ∧ p≤-1 := by dsimp [p];omega
  have wk : 2≤W.2 := by dsimp [W,minus110];omega
  have cap : K≤n-3 := by dsimp [K];omega
  have time : 8≤K := by dsimp [K];omega
  have money : 2*(y+d.2)+(2*h-1-2*d.2)≤(K:ℤ) := by dsimp [y,K];omega
  have J : -1≤j ∧ j≤1 := abs_le.mp lag
  have CHECK : checkNorthChoice W p (min C 10) (2*h-1-2*d.2) (pickNorth W p (min C 10))=true := by
    by_cases cm : c=1
    · have ev : a=-2 := by simp [a,cm]
      have hx : x=s+2 := by dsimp [c] at cm;omega
      have hg : h=6 := by omega
      have near : j=-1 := by omega
      dsimp [W,C,p,minus110]
      rw [ev,hg,near]
      exact northSeamValidate (by omega) (by omega) (by omega) (by omega)
    · have ev : a=-1 := by simp [a,cm]
      dsimp [W,C,p,minus110]
      rw [ev]
      exact northOrdValidate hh (by omega) (by omega) (by omega) (by omega)
  have v0 := northChoiceSound room wk R time cap money CHECK
  change Win n K (shift110 (x+d.1) (y+d.2) (minus110 (j,h+1) d))
    (shift110 (x+d.1) (y+d.2) (minus110 (c,a) d))
    (shift110 (x+d.1) (y+d.2) zero110) at v0
  rw [linkShift110,linkShift110] at v0
  convert v0 using 1 <;> simp [w,v,shift110,zero110]

/-- A full additional row, not just the wide-x sampled portion. -/
theorem sixthWholeBoard75 {t : ℕ} (big : 38≤t) {i x : ℤ}
    (wo : OnBoard (board98 t) (i,(t:ℤ)-1)) (lag : |i-x|≤1) (cap : i≤(t:ℤ)-1)
    (sw : sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x ((t:ℤ)-8)) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,(t:ℤ)-8) := by
  let s : ℤ := (t:ℤ)-2
  have bd : ((board98 t:ℕ):ℤ)=2*s+3 := by simp [s,board98];omega
  have size : 36≤s := by dsimp [s];omega
  have xp := sw.1.1
  by_cases zero : x=0
  · exact knownReceivers105 (by omega) wo lag sw (Or.inr (Or.inl zero))
  have J := abs_le.mp lag
  by_cases left : x≤16
  · apply widerWestBoard big (i:=i) (x:=x) (y:=(t:ℤ)-8) ?_ wo lag
    unfold widerWestSkip
    omega
  · have frame : ((6:ℤ)=6 ∨ (6:ℤ)=7) ∧ x≤s+1 ∨ (6:ℤ)=6 ∧ x=s+2 ∧ i-x=-1 := by
      dsimp [s];omega
    have r := fastShallowCut bd size (by omega : 16≤x) lag frame
    convert r using 1 <;> simp [s,Prod.ext_iff] <;> omega

def postSixthSkip (t : ℕ) (i x y : ℤ) : Prop :=
  jointSkipNW t i x y ∨ y=(t:ℤ)-8 ∨ middleAndSeamSkip t i x y ∨
    hybridSkip t i x y ∨ widerWestSkip t i x y

theorem leftAfterSixth75 {t : ℕ} (big : 38≤t) (R : leftRemainderSkipNW t (postSixthSkip t)) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  refine leftCombinedSkipNW big (postSixthSkip t) ?_ R
  intro i x y on close sw cap ok
  rcases ok with (eq|deep)|eq|middle|hybrid|west
  · change y=(t:ℤ)-7 at eq
    subst y
    exact fifthWholeBoard98 (by omega) on close cap sw
  · exact allDepthBoardNW big deep on close
  · subst y
    exact sixthWholeBoard75 big on close cap sw
  · exact middleAndSeamBoard big middle on close cap
  · exact hybridBoard big hybrid on close cap
  · exact widerWestBoard big west on close

#print axioms fastShallowCut
#print axioms sixthWholeBoard75
#print axioms leftAfterSixth75
end OMA.S_oeis_a225551.NearWestTrial

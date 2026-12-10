import FastNorthWin
import FastNorthSeamData

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper98 SolUpper100 SolUpper105 SolUpper110 SolUpper112 NearWestFifth
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 22000000
set_option maxRecDepth 16000

def pickSeven (w : P) (p c : ℤ) : FastNorthChoice :=
  let r := seamHeads7.find? fun r=>decide (r.1=w ∧ r.2.1=p ∧ r.2.2.1=c)
  (r.map fun v=>v.2.2.2).getD (.hold (.leaf false SolUpper111.NAxis111))

def seventhSeamPack : Bool :=
  ([-1,0] : List ℤ).all fun j =>
    ([0,1] : List ℤ).all fun dy =>
    ([1,2] : List ℤ).all fun c =>
      decide (c=2+dy) ||
      checkNorthChoice (j,8-dy) (-2-dy) c (13-2*dy) (pickSeven (j,8-dy) (-2-dy) c)

theorem seventhSeamPacked : seventhSeamPack=true := by native_decide

theorem pickSevenOK {j dy c : ℤ} (jj : -1≤j ∧ j≤0)
    (yy : 0≤dy ∧ dy≤1) (cc : 1≤c ∧ c≤2) (diag : c≠2+dy) :
    checkNorthChoice (j,8-dy) (-2-dy) (min c 10) (13-2*dy)
      (pickSeven (j,8-dy) (-2-dy) (min c 10))=true := by
  have J : j∈([-1,0]:List ℤ) := by simp;omega
  have Y : dy∈([0,1]:List ℤ) := by simp;omega
  have X : c∈([1,2]:List ℤ) := by simp;omega
  rw [min_eq_left (by omega : c≤10)]
  have V := seventhSeamPacked
  unfold seventhSeamPack at V
  have Z := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp V j J) dy Y) c X
  simpa only [decide_eq_false_iff_not.mpr diag,Bool.false_or] using Z

/-- The problematic seventh-row seam reply makes the gap nine.
White walks one rank first; every black reply stays at this rank or
farther from the target edge because the existing queen rank bars retreat. -/
theorem seventhSeamRecover {n k : ℕ} {x y : ℤ} (room : modRoom n 9 x y)
    (time : 9≤k) (cap : k≤n-3) (money : 2*y+15≤(k:ℤ)) :
    Win n k (shift110 x y (0,9)) (shift110 x y (2,-1)) (shift110 x y zero110) := by
  let b := shift110 x y zero110
  let q := shift110 x y (2,-1)
  let w := shift110 x y (0,8)
  have rm := room
  simp only [modRoom] at rm
  have BO : OnBoard n b := by simp [OnBoard,b,shift110,zero110];omega
  have QO : OnBoard n q := by simp [OnBoard,q,shift110];omega
  have WO : OnBoard n w := by simp [OnBoard,w,shift110];omega
  have lt : b.1<q.1 := by simp [b,q,shift110,zero110]
  have ly : q.2<b.2 := by simp [b,q,shift110,zero110]
  have safe : ¬KAdj b q := by simp [b,q,shift110,zero110,KAdj,abs_le]
  have active := stripLiveNW (w:=w) BO QO lt ly (by simp [b,shift110,zero110];omega)
    (by simp [b,w,shift110,zero110] <;> omega)
  cases k with
  | zero => omega
  | succ k =>
    have step : WMove n (shift110 x y (0,9)) q b w q := by
      left
      simp [b,w,shift110,zero110,q,WO,OnBoard,KAdj,abs_le,Prod.ext_iff] <;> omega
    refine ⟨w,q,step,Or.inr active,?_⟩
    intro f fm
    obtain ⟨nc,S⟩ := stripBlackNW lt ly (by simp [b,w,shift110,zero110] <;> omega) safe fm
    refine ⟨nc,?_⟩
    obtain ⟨d,rfl⟩ := unshift110 x y f
    have close := fm.2.1
    simp only [KAdj,abs_le,b,shift110,zero110,Prod.fst,Prod.snd] at close
    simp only [stripNW,q,shift110,Prod.fst,Prod.snd] at S
    let J := -d.1
    let C := 2-d.1
    let p := -1-d.2
    have R : modRoom n 8 (x+d.1) (y+d.2) := by simp [modRoom];omega
    have expr := northOrdValidate (h:=7) (j:=J) (dy:=d.2) (c:=C) (Or.inr rfl)
      (by dsimp [J];omega) (by omega) (by dsimp [C];omega) (by dsimp [C];omega)
    have z := northChoiceSound (k:=k) R (by dsimp;omega) (by omega) (by omega) (by omega)
      (by omega : 2*(y+d.2)+(2*(7:ℤ)-1-2*d.2)≤(k:ℤ)) expr
    have weq : (J,(7:ℤ)+1-d.2)=minus110 (0,8) d := by simp [J,minus110]
    rw [weq] at z
    change Win n k (shift110 (x+d.1) (y+d.2) (minus110 (0,8) d))
      (shift110 (x+d.1) (y+d.2) (minus110 (2,-1) d))
      (shift110 (x+d.1) (y+d.2) zero110) at z
    rw [linkShift110,linkShift110] at z
    convert z using 1 <;> simp [w,q,shift110,zero110]

theorem seventhSeamCut {n : ℕ} {s : ℤ} (board : (n:ℤ)=2*s+3) (size : 36≤s) :
    Win n (2*s).toNat (s+1,s+1) (s+3,s) (s+2,s-7) := by
  let x := s+2
  let y := s-7
  let K := (2*s-1).toNat
  let w : P := (s+1,s+1)
  let q : P := (s+3,y-2)
  let b : P := (x,y)
  have BO : OnBoard n b := by simp [OnBoard,b,x,y];omega
  have QO : OnBoard n q := by simp [OnBoard,q,y];omega
  have L : b.1<q.1 := by dsimp [b,q,x];omega
  have A : q.2<b.2 := by dsimp [q,b];omega
  have king : b.2+3≤w.2 := by dsimp [b,w,y];omega
  have safe : ¬KAdj b q := by simp [KAdj,abs_le,b,q,x]
  have first : WMove n w (s+3,s) b w q := by
    right
    refine ⟨rfl,QO,?_,?_,(0,-1),by decide,9,by decide,?_,?_⟩
    · simp [q,w,Prod.ext_iff] <;> omega
    · simp [q,b,Prod.ext_iff] <;> omega
    · simp [q,y,Prod.ext_iff] <;> omega
    · intro k lo hi
      simp [w,b,x,Prod.ext_iff] <;> omega
  have act := stripLiveNW (w:=w) BO QO L A (by dsimp [b,y];omega) king
  have tick : (2*s).toNat=K+1 := by dsimp [K];omega
  rw [tick]
  change Win n (K+1) w (s+3,s) b
  refine ⟨w,q,first,Or.inr act,?_⟩
  intro f fm
  obtain ⟨nc,S⟩ := stripBlackNW L A (by omega) safe fm
  refine ⟨nc,?_⟩
  obtain ⟨d,rfl⟩ := unshift110 x y f
  have close := fm.2.1
  simp only [KAdj,abs_le,b,shift110,Prod.fst,Prod.snd] at close
  simp only [stripNW,q,shift110,Prod.fst,Prod.snd] at S
  have xx : -1≤d.1 ∧ d.1≤0 := by dsimp [x] at *;omega
  have yy : -1≤d.2 ∧ d.2≤1 := by omega
  have cash : 2*(y+d.2)+(13-2*d.2)≤(K:ℤ) := by dsimp [K,y];omega
  by_cases up : d.2=-1
  · have dx : d.1=-1 := by dsimp [x] at *;omega
    have rm : modRoom n 9 (x+d.1) (y+d.2) := by simp [modRoom,x,y];omega
    have r := seventhSeamRecover (k:=K) rm (by dsimp [K];omega)
      (by dsimp [K];omega) (by omega)
    convert r using 1 <;> simp [w,q,shift110,zero110,x,y,Prod.ext_iff,dx,up] <;> omega
  have rm : modRoom n 8 (x+d.1) (y+d.2) := by simp [modRoom,x,y];omega
  have r := northChoiceSound (k:=K) rm (by dsimp;omega) (by omega)
    (by dsimp [K];omega) (by dsimp [K];omega) cash
    (pickSevenOK (j:= -1-d.1) (dy:=d.2) (c:=1-d.1) (by omega) (by omega)
      (by omega) (by dsimp [x] at *;omega))
  convert r using 1 <;> simp [w,q,shift110,zero110,x,y,Prod.ext_iff] <;> omega

/-- A full seventh row at the original clock, including the one-file seam. -/
theorem seventhWholeBoard75 {t : ℕ} (big : 38≤t) {i x : ℤ}
    (wo : OnBoard (board98 t) (i,(t:ℤ)-1)) (lag : |i-x|≤1) (cap : i≤(t:ℤ)-1)
    (sw : sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x ((t:ℤ)-9)) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,(t:ℤ)-9) := by
  let s : ℤ := (t:ℤ)-2
  have bd : ((board98 t:ℕ):ℤ)=2*s+3 := by simp [s,board98];omega
  have size : 36≤s := by dsimp [s];omega
  have xp := sw.1.1
  have J := abs_le.mp lag
  by_cases zero : x=0
  · exact knownReceivers105 (by omega) wo lag sw (Or.inr (Or.inl zero))
  by_cases left : x≤15
  · apply widerWestBoard big (i:=i) (x:=x) (y:=(t:ℤ)-9) ?_ wo lag
    unfold widerWestSkip
    omega
  by_cases far : x≤s+1
  · have frame : ((7:ℤ)=6 ∨ (7:ℤ)=7) ∧ x≤s+1 ∨ (7:ℤ)=6 ∧ x=s+2 ∧ i-x=-1 := by omega
    have r := fastShallowCut bd size (by omega : 16≤x) lag frame
    convert r using 1 <;> simp [s,Prod.ext_iff] <;> omega
  · have X : x=s+2 := by dsimp [s] at *;omega
    have I : i=s+1 := by dsimp [s] at *;omega
    have r := seventhSeamCut bd size
    convert r using 1 <;> simp [s,Prod.ext_iff,X,I] <;> omega

def postSeventhSkip (t : ℕ) (i x y : ℤ) : Prop :=
  postSixthSkip t i x y ∨ y=(t:ℤ)-9

theorem leftAfterSeventh75 {t : ℕ} (big : 38≤t) (R : leftRemainderSkipNW t (postSeventhSkip t)) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  refine leftCombinedSkipNW big (postSeventhSkip t) ?_ R
  intro i x y on close sw cap ok
  rcases ok with ((eq|deep)|eq|middle|hybrid|west)|eq
  · change y=(t:ℤ)-7 at eq
    subst y
    exact fifthWholeBoard98 (by omega) on close cap sw
  · exact allDepthBoardNW big deep on close
  · subst y
    exact sixthWholeBoard75 big on close cap sw
  · exact middleAndSeamBoard big middle on close cap
  · exact hybridBoard big hybrid on close cap
  · exact widerWestBoard big west on close
  · subst y
    exact seventhWholeBoard75 big on close cap sw

#print axioms seventhSeamRecover
#print axioms seventhSeamCut
#print axioms seventhWholeBoard75
#print axioms leftAfterSeventh75
end OMA.S_oeis_a225551.NearWestTrial

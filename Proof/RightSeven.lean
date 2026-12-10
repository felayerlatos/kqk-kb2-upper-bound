import RightSevenBook
import RightBandScope

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper98 SolUpper100 SolUpper109 SolUpper110 NearWestTrial
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 30000000

theorem rightSevenCut {n : ℕ} {s x y i : ℤ} (board : (n:ℤ)=2*s+3)
    (size : 36≤s) (h : s-y=7) (wide : 16≤x)
    (east : x≤s+3) (Y : 1≤y) (seam : x=s+3 → 2≤y)
    (lo : x-2≤i) (hi : i≤x+1) (wo : OnBoard n (i,s+1)) :
    Win n (2*s-1).toNat (i,s+1) (s+4,s) (x,y) := by
  let w : P := (i,s+1)
  let b : P := (x,y)
  let p : ℤ := if x=s+3 then 2 else 1
  let q : P := (s+4,y-p)
  let K := (2*s-2).toNat
  have P0 : p=1 ∨ p=2 := by dsimp only [p];split <;> omega
  have H : 0≤y-p := by
    by_cases last : x=s+3
    · have A := seam last
      simp [p,last];omega
    · simp [p,last];omega
  have BO : OnBoard n b := by simp [b,OnBoard];omega
  have QO : OnBoard n q := by simp [q,OnBoard];omega
  have left : b.1<q.1 := by dsimp [b,q];omega
  have low : q.2<b.2 := by dsimp [b,q];omega
  have safe : ¬KAdj b q := by simp only [b,q,KAdj,abs_le,Prod.fst,Prod.snd];dsimp only [p];split <;> omega
  have M : WMove n w (s+4,s) b w q := by
    right
    refine ⟨rfl,QO,?_,?_,(0,-1),by decide,(s-y+p).toNat,by omega,?_,?_⟩
    · simp [q,w,Prod.ext_iff];omega
    · simp [q,b,Prod.ext_iff];omega
    · simp [q,Prod.ext_iff] <;> omega
    · intro j j0 j1
      simp [q,w,b,Prod.ext_iff];omega
  have live := stripLiveNW (w:=w) BO QO left low (by dsimp [b];omega) (by dsimp [b,w];omega)
  have ck : (2*s-1).toNat=K+1 := by dsimp [K];omega
  rw [ck]
  change Win n (K+1) w (s+4,s) b
  refine ⟨w,q,M,Or.inr live,?_⟩
  intro f fm
  obtain ⟨no,S⟩ := stripBlackNW left low (by dsimp [w,b];omega) safe fm
  have F := fm.2.1
  simp only [b,KAdj,abs_le,Prod.fst,Prod.snd] at F
  have qY : q.2=y-1 ∨ q.2=y-2 ∧ x=s+3 := by
    by_cases E : x=s+3
    · right; simp [q,p,E]
    · left; simp [q,p,E]
  refine ⟨no,?_⟩
  by_cases back : f.2=y+1
  · let j := w.1-f.1
    let p0 := q.2-f.2
    let c := q.1-f.1
    have S0 := S
    simp only [stripNW] at S0
    have V := rightPayTen (n:=n) (k:=K) (x:=f.1) (y:=f.2) (j:=j) (p:=p0) (c:=c)
      (by omega) (by dsimp [q] at S0;omega) (by dsimp [j,w];omega)
      (by dsimp [p0,q];omega) (by dsimp [c];omega) (by dsimp [c,p0];omega)
      (by dsimp [K];omega) (by dsimp [K];omega)
    convert V using 1 <;> simp [shift110,zero110,j,p0,c,w,Prod.ext_iff] <;> omega
  · refine rightWalkBand (y0:=y) (x0:=x) board size (by omega) (by omega)
      qY QO rfl K wo fm.1 S ?_ ?_ (Or.inl ?_) ?_ ?_ ?_ ?_
    · simp only [rightContact,w,abs_le,Prod.fst,Prod.snd];omega
    · dsimp [w];omega
    · dsimp [w];omega
    · dsimp [w];omega
    · dsimp [w];omega
    · dsimp [w];omega
    · dsimp [K,w];omega


theorem rightWholeSeventh75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (on : OnBoard (board98 t) (i,(t:ℤ)-1)) (lo : x-2≤i) (hi : i≤x+1)
    (frame : sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y)
    (X : 1≤x) (row : (t:ℤ)-2-y=7) :
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y) := by
  by_cases left : x≤15
  · exact rightWestBoard big on lo hi ⟨X,by omega⟩ (by omega) (by omega)
  let s : ℤ := (t:ℤ)-2
  have Bd : ((board98 t):ℤ)=2*s+3 := by simp [s,board98];omega
  have A : 36≤s := by dsimp [s];omega
  have e : x≤s+3 := by have b:=frame.2.1;dsimp [s];omega
  have ck : (2*s-1).toNat=arriveClock109 t 4 := by dsimp [s,arriveClock109];omega
  have wy : s+1=(t:ℤ)-1 := by dsimp [s];omega
  have Q : (s+4,s)=((t:ℤ)+2,(t:ℤ)-2) := by simp [s,Prod.ext_iff];omega
  have win := rightSevenCut (n:=board98 t) (s:=s) (x:=x) (y:=y) (i:=i)
    Bd A row (by omega) e (by dsimp [s] at *;omega) (by dsimp [s] at *;omega)
    lo hi (by rwa [wy])
  simpa [ck,wy,Q] using win

theorem actualOldH7Stopper75 : Win 75 70 (15,37) (40,28) (15,30) := by
  have win := rightPayTen (n:=75) (k:=70) (x:=15) (y:=30) (j:=0) (p:=-2) (c:=25)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa [shift110,zero110] using win

def rightLowRoofRemaining75 (t : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) → x-2≤i → i≤x+1 → i≤(t:ℤ)-1 →
    sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y → 1≤x → 1≤y →
    (t:ℤ)-2-y≤6 →
    ¬((t:ℤ)-2-y=5 ∨ (t:ℤ)-2-y=6 ∧ (x≤15 ∨ (t:ℤ)+2-x<10)) →
    Win (board98 t) (arriveClock109 t 4) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y)

theorem rightRootFromLowRoof75 {t : ℕ} (big : 38≤t) (P : rightLowRoofRemaining75 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (1,-1)) := by
  refine rightRootFromRoof75 big ?_
  intro i x y ON lo hi cap sw x0 y0 H known
  by_cases row : (t:ℤ)-2-y=7
  · exact rightWholeSeventh75 big ON lo hi sw x0 row
  · exact P i x y ON lo hi cap sw x0 y0 (by omega) known

#print axioms rightWholeSeventh75
#print axioms rightRootFromLowRoof75
#print axioms actualOldH7Stopper75
end OMA.S_oeis_a225551.NearWestRecovery

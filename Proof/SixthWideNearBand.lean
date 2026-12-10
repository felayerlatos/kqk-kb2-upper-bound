import SixthWideBand
namespace OMA.S_oeis_a225551.SixthRecovery
open KnightRun SolUpper98 SolUpper100 SolUpper109 SolUpper110 NearWestTrial NearWestRecovery
set_option maxHeartbeats 38000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
theorem wideFiveBandDropNear {n : ℕ} {s x y i : ℤ} (board : (n:ℤ)=2*s+3)
    (size : 36≤s) (h : 8≤s-y ∧ s-y≤11) (wide : 12≤x)
    (east : x≤s+4) (Y : 2≤y) (lag : x-2≤i ∨ (x=s+4 ∧ i=s+1)) (hi : i≤x+1) (wo : OnBoard n (i,s+1)) :
    Win n (2*s-1).toNat (i,s+1) (s+5,s) (x,y) := by
  let w : P := (i,s+1)
  let b : P := (x,y)
  let p : ℤ := if x=s+4 then 2 else 1
  let q : P := (s+5,y-p)
  let ax := if x=s+4 then x-1 else x
  let K := (2*s-2).toNat
  have P0 : p=1 ∨ p=2 := by dsimp only [p];split <;> omega
  have H : 0≤y-p := by
    dsimp [p];split <;> omega
  have BO : OnBoard n b := by simp [b,OnBoard];omega
  have QO : OnBoard n q := by simp [q,OnBoard];omega
  have left : b.1<q.1 := by dsimp [b,q];omega
  have low : q.2<b.2 := by dsimp [b,q];omega
  have safe : ¬KAdj b q := by simp only [b,q,KAdj,abs_le,Prod.fst,Prod.snd];dsimp only [p];split <;> omega
  have M : WMove n w (s+5,s) b w q := by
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
  change Win n (K+1) w (s+5,s) b
  refine ⟨w,q,M,Or.inr live,?_⟩
  intro f fm
  obtain ⟨no,S⟩ := stripBlackNW left low (by dsimp [w,b];omega) safe fm
  have F := fm.2.1
  simp only [b,KAdj,abs_le,Prod.fst,Prod.snd] at F
  have qY : q.2=y-1 ∨ q.2=y-2 ∧ ax=s+3 := by
    by_cases E : x=s+4
    · right; simp [q,p,ax,E];omega
    · left; simp [q,p,E]
  refine ⟨no,wideFiveWalkBand (y0:=y) (x0:=ax) board size (by omega) (by dsimp [ax];split <;> omega) qY QO rfl K wo fm.1 S
    ?_ ?_ (Or.inl ?_) ?_ ?_ ?_ ?_⟩
  · have FX := S.1
    simp only [q,Prod.fst] at FX
    simp only [rightContact,w,abs_le,Prod.fst,Prod.snd]
    dsimp only [ax];split <;> omega
  · dsimp [w];omega
  · dsimp [w];omega
  · dsimp [w];omega
  · dsimp [w];omega
  · dsimp [w,ax];split <;> omega
  · dsimp [w,K];omega

#print axioms wideFiveBandDropNear
end OMA.S_oeis_a225551.SixthRecovery

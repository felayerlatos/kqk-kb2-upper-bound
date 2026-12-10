import RightDeepMarch

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun Shared SolUpper98 SolUpper100 SolUpper103 SolUpper110 SolUpper112 NearWestTrial
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000

/-- Split the last-file y=1 start by two actual queen moves. The
first moves east two files; its full Black menu is not pruned by a ray.
The second goes to the true north edge. -/
theorem rightLastSeamAtOne {n : ℕ} {s : ℤ} (board : (n:ℤ)=2*s+3) (size : 36≤s) :
    Win n (2*s-1).toNat (s+1,s+1) (s+4,s) (s+3,1) := by
  let w : P := (s+1,s+1)
  let o : P := (s+4,s)
  let r : P := (s+6,s)
  let q : P := (s+6,0)
  let b : P := (s+3,1)
  let K : ℕ := (2*s-3).toNat
  have WO : OnBoard n w := by simp [OnBoard,w];omega
  have RO : OnBoard n r := by simp [OnBoard,r];omega
  have QO : OnBoard n q := by simp [OnBoard,q];omega
  have first : WMove n w o b w r := by
    right
    refine ⟨rfl,RO,?_,?_,(1,0),by decide,2,by decide,?_,?_⟩
    · simp [r,w,Prod.ext_iff] <;> omega
    · simp [r,b,Prod.ext_iff] <;> omega
    · simp [r,o,Prod.ext_iff] <;> omega
    · intro k low hi
      simp [r,o,w,b,Prod.ext_iff];omega
  have live0 : BMove n w r b (s+3,0) := by
    refine ⟨?_,?_,?_,?_,Or.inr ?_⟩
    · simp [OnBoard];omega
    · simp [b,KAdj,abs_le,Prod.ext_iff]
    · simp [w,Prod.ext_iff]
    · simp [w,KAdj,abs_le] <;> omega
    · apply centre_not_attacked
      simp [r,DefenseLine];omega
  have tick : (2*s-1).toNat=(K+1)+1 := by dsimp [K];omega
  rw [tick]
  change Win n ((K+1)+1) w o b
  refine ⟨w,r,first,Or.inr ⟨_,live0⟩,?_⟩
  intro f fm
  have fd := fm.2.1
  simp only [b,KAdj,abs_le,Prod.fst,Prod.snd] at fd
  have fl := fm.1.2.2.1
  have safe0 : f≠r := by intro p;rw [p] at fd;dsimp [r] at fd;omega
  refine ⟨safe0,w,q,?_,?_,?_⟩
  · right
    refine ⟨rfl,QO,?_,?_,(0,-1),by decide,s.toNat,by omega,?_,?_⟩
    · simp [q,w,Prod.ext_iff] <;> omega
    · intro h
      rw [←h] at fd
      dsimp [q] at fd
      omega
    · simp [q,r,Prod.ext_iff];omega
    · intro j lo hi
      simp [r,q,w,Prod.ext_iff];omega
  · have loc (g : P) (on : OnBoard n g) (adj : KAdj f g) (different : g≠w)
        (dist : ¬KAdj g w) (nr : ¬DefenseLine q g) : BMove n w q f g :=
      ⟨on,adj,different,dist,Or.inr (centre_not_attacked nr)⟩
    right
    by_cases bad : s+6-f.1=f.2+1
    · refine ⟨(f.1+1,f.2+1),loc _ ?_ ?_ ?_ ?_ ?_⟩
      · simp [OnBoard];omega
      · simp [KAdj,abs_le,Prod.ext_iff]
      · simp [w,Prod.ext_iff];omega
      · simp [w,KAdj,abs_le] <;> omega
      · simp [q,DefenseLine];omega
    · refine ⟨(f.1,f.2+1),loc _ ?_ ?_ ?_ ?_ ?_⟩
      · simp [OnBoard];omega
      · simp [KAdj,abs_le,Prod.ext_iff]
      · simp [w,Prod.ext_iff];omega
      · simp [w,KAdj,abs_le] <;> omega
      · simp [q,DefenseLine];omega
  · intro g gm
    have gd:=gm.2.1
    simp only [KAdj,abs_le] at gd
    have g0 := gm.1.2.2.1
    have no : g≠q := by intro h;rw [h] at gd;dsimp [q] at gd;omega
    have lr : ¬DefenseLine q g := by
      intro ray
      exact (gm.2.2.2.2.resolve_left no)
        (defense_attack_box ray no (Or.inr (by dsimp [q,w];omega)))
    have S : stripNW q g := by simp only [DefenseLine,not_or] at lr;simp only [stripNW,q,Prod.fst,Prod.snd] at *;omega
    refine ⟨no,?_⟩
    by_cases extreme : g.1=s+5
    · let u : P := (s+2,s)
      let J : ℕ := (2*s-4).toNat
      have U : OnBoard n u := by simp [u,OnBoard];omega
      have M : WMove n w q g u q := by
        left
        refine ⟨rfl,U,?_,?_,?_,?_⟩
        · simp [w,u,KAdj,abs_le,Prod.ext_iff]
        · simp [u,q,Prod.ext_iff]
        · simp [u,Prod.ext_iff] <;> omega
        · simp [u,KAdj,abs_le] <;> omega
      have sq := S
      simp only [stripNW] at sq
      have live := stripLiveNW (w:=u) gm.1 QO sq.1 sq.2.1 (by omega) (by dsimp [u];omega)
      have eq : K=J+1 := by dsimp [K,J];omega
      rw [eq]
      refine ⟨u,q,M,Or.inr live,?_⟩
      intro f1 bf
      obtain ⟨nc,strip⟩ := stripBlackNW sq.1 sq.2.1 (by dsimp [u];omega)
          (stripNotAdjNW S) bf
      have d0 := bf.2.1
      simp only [KAdj,abs_le] at d0
      have sx := strip.1
      refine ⟨nc,rightWalkDeep (y0:=2) (x0:=10) (mode:=4) board size (by omega) (by omega)
          (Or.inr ⟨rfl,rfl⟩) QO (by dsimp [q];omega)
          J U bf.1 strip ?_ ?_ ?_ ?_ ?_⟩
      · simp only [rightContact,u,abs_le,Prod.fst,Prod.snd]
        dsimp [q] at sx
        omega
      · dsimp [u];omega
      · dsimp [u];omega
      · dsimp [u];omega
      · dsimp [u,J];omega
    · refine rightWalkDeep (y0:=2) (x0:=10) (mode:=4) board size (by omega) (by omega)
        (Or.inr ⟨rfl,rfl⟩) QO (by dsimp [q];omega) K WO gm.1 S ?_ ?_ ?_ ?_ ?_
      · simp only [rightContact,w,abs_le,Prod.fst,Prod.snd];omega
      · dsimp [w];omega
      · dsimp [w];omega
      · dsimp [w];omega
      · dsimp [w,K];omega

#print axioms rightLastSeamAtOne
end OMA.S_oeis_a225551.NearWestRecovery

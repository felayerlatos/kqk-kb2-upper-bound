import RightDeepDock
import RecoveryMarch

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper98 SolUpper100 SolUpper110 SolUpper112 NearWestTrial
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 34000000
set_option maxRecDepth 16000

def rightContact (s x0 : ℤ) (w b : P) : Prop :=
  |w.1-b.1|≤2 ∨ w.1-b.1=-3 ∧ x0+s+2≤b.1+w.2

theorem rightWalkDeep {n : ℕ} {s y0 x0 mode : ℤ} {q : P}
    (board : (n:ℤ)=2*s+3) (size : 36≤s)
    (h : 12≤s-y0) (wide : 9≤x0 ∧ (10≤x0 ∨ 14≤s-y0))
    (M : mode=3 ∨ mode=4 ∧ y0=2)
    (Q : OnBoard n q) (qx : s+3≤q.1 ∧ q.1≤s+6) :
    ∀ k : ℕ, ∀ {w b : P}, OnBoard n w → OnBoard n b → stripNW q b →
      rightContact s x0 w b → 6≤w.2-b.2 → w.2≤s+1 →
      w.2+b.2≤s+y0+2 → (s+w.2-mode).toNat=k → Win n k w q b := by
  have m0 : 3≤mode ∧ mode≤4 := by omega
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w b wo bo strip dx dy top sum tick
    have S := strip
    simp only [stripNW] at S
    have by0 := bo.2.2
    by_cases dock : w.2-b.2≤7
    · have C : (k:ℤ)=s+w.2-mode := by omega
      have debit : w.2≤s-mode+1 := by rcases M with a|a <;> omega
      have j : |w.1-b.1|≤2 ∨ w.1-b.1=-3 ∧ 14≤b.1 := by
        rcases dx with a|⟨a,b⟩
        · exact Or.inl a
        · exact Or.inr ⟨a,by omega⟩
      exact rightDeepArrival board size wo Q bo strip qx j ⟨dy,dock⟩ (by omega)
        (by omega) (by omega) (by omega) (by omega)
    · let u : P := (pressFile100 w.1 b.1,w.2-1)
      have J : |w.1-b.1|≤3 := by rcases dx with a|⟨a,b⟩;omega;simp [a]
      have dc := pressWideNW J
      have lo : 0≤min w.1 b.1 := le_min wo.1 bo.1
      have hi : max w.1 b.1<(n:ℤ) := max_lt wo.2.1 bo.2.1
      have U : OnBoard n u := by simp only [u,OnBoard,Prod.fst,Prod.snd];omega
      have M : WMove n w q b u q := by
        left
        simp [u,U,KAdj,abs_le,Prod.ext_iff]
        simp only [abs_le] at dc
        omega
      have live := stripLiveNW (w:=u) bo Q S.1 S.2.1 (by omega) (by dsimp [u];omega)
      cases k with
      | zero => omega
      | succ k =>
        refine ⟨u,q,M,Or.inr live,?_⟩
        intro f fm
        obtain ⟨no,st⟩ := stripBlackNW S.1 S.2.1 (by dsimp [u];omega)
          (stripNotAdjNW strip) fm
        have F := fm.2.1
        simp only [KAdj,abs_le] at F
        have contact : rightContact s x0 u f := by
          rcases dx with a|⟨a,e⟩
          · have p := pressTwoGeom a
            refine Or.inl ?_
            simp only [u,abs_le,Prod.fst] at p ⊢
            omega
          have p : pressFile100 w.1 b.1=w.1+1 := by
            simp [pressFile100,min_def,max_def]
            split <;> split <;> omega
          unfold rightContact
          simp only [u,p,abs_le,Prod.fst,Prod.snd]
          omega
        refine ⟨no,ih k (by omega) U fm.1 st contact ?_ ?_ ?_ ?_⟩ <;> dsimp [u] <;> omega

theorem rightDeepDrop {n : ℕ} {s x y i : ℤ} (board : (n:ℤ)=2*s+3)
    (size : 36≤s) (h : 12≤s-y) (wide : 9≤x ∧ (10≤x ∨ 14≤s-y))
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
  refine ⟨no,rightWalkDeep (y0:=y) (x0:=x) (mode:=3) board size h wide (Or.inl rfl)
    QO (by dsimp [q];omega) K wo fm.1 S ?_ ?_ ?_ ?_ ?_⟩
  · simp only [rightContact,w,abs_le,Prod.fst,Prod.snd]
    omega
  · dsimp [w];omega
  · dsimp [w];omega
  · dsimp [w];omega
  · dsimp [w,K];omega

#print axioms rightDeepDrop
end OMA.S_oeis_a225551.NearWestRecovery

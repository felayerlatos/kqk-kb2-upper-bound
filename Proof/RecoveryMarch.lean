import RecoveryDock

namespace OMA.S_oeis_a225551.NearWestRecovery
open KnightRun SolUpper98 SolUpper100 SolUpper105 SolUpper110 SolUpper112 NearWestTrial
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 30000000
set_option maxRecDepth 15000

/-- On the original clock, march the king north until its gap is six or seven.
The sum fence also carries the extra credit required by a vertical Queen reset.
Mode 3 is reserved for the last-file detour, whose two launch moves give y0=2. -/
theorem walkArrival {n : ℕ} {s y0 mode : ℤ} {q : P}
    (board : (n:ℤ)=2*s+3) (size : 36≤s) (QO : OnBoard n q)
    (qx : s+3≤q.1 ∧ q.1≤s+5)
    (M : mode=2 ∧ q.2=y0-1 ∨ 1≤y0 ∧ y0≤16 ∧ (mode=2 ∨ mode=3)) :
    ∀ k : ℕ, ∀ {w b : P}, OnBoard n w → OnBoard n b → stripNW q b →
      |w.1-b.1|≤2 → 6≤w.2-b.2 → (8≤w.2-b.2 ∨ w.2≤s) →
      w.2≤s+1 → w.2+b.2≤s+y0+2 → (s+w.2-mode).toNat=k →
      Win n k w q b := by
  have mode0 : 2≤mode ∧ mode≤3 := by rcases M with a|a <;> omega
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w b wo bo st dx dy start upper sum clock
    have S := st
    simp only [stripNW] at S
    have B := bo.2.2
    by_cases stop : w.2-b.2≤7
    · have top : w.2≤s := by omega
      have K : (k:ℤ)=s+w.2-mode := by omega
      have save : w.2≤s-mode+2 := by rcases M with a|a <;> omega
      have extra : q.2-b.2 < -3 → w.2≤s-mode+1 := by
        intro c
        rcases M with a|a <;> omega
      exact fullArrival board size wo QO bo st qx dx ⟨dy,stop⟩ top
        (by omega) (by omega) (by intro p;have z:=extra p;omega) (by omega)
    · let u : P := (pressFile100 w.1 b.1,w.2-1)
      have dc := pressTwoGeom dx
      have lo : 0≤min w.1 b.1 := le_min wo.1 bo.1
      have hi : max w.1 b.1<(n:ℤ) := max_lt wo.2.1 bo.2.1
      have U : OnBoard n u := by
        simp only [u,OnBoard,Prod.fst,Prod.snd]
        omega
      have mv : WMove n w q b u q := by
        left
        simp [u,U,KAdj,abs_le,Prod.ext_iff]
        simp only [abs_le] at dc
        omega
      have active := stripLiveNW (w:=u) bo QO S.1 S.2.1 (by omega) (by dsimp [u];omega)
      cases k with
      | zero => omega
      | succ k =>
        refine ⟨u,q,mv,Or.inr active,?_⟩
        intro f fm
        obtain ⟨no,S2⟩ := stripBlackNW S.1 S.2.1 (by dsimp [u];omega)
          (stripNotAdjNW st) fm
        have adj := fm.2.1
        simp only [KAdj,abs_le] at adj
        refine ⟨no,ih k (by omega) U fm.1 S2 ?_ ?_ (Or.inr ?_) ?_ ?_ ?_⟩
        · simp only [u,abs_le,Prod.fst]
          simp only [abs_le] at dc
          omega
        · dsimp [u];omega
        · dsimp [u];omega
        · dsimp [u];omega
        · dsimp [u];omega
        · dsimp [u];omega

theorem normalOrLowSeam {n : ℕ} {s i x y : ℤ}
    (board : (n:ℤ)=2*s+3) (size : 36≤s) (x0 : 1≤x) (x1 : x≤s+2)
    (y0 : 1≤y) (h : 8≤s-y) (lag : |i-x|≤1)
    (wo : OnBoard n (i,s+1)) (branch : x=s+2 → 2≤y ∧ y≤16) :
    Win n (2*s).toNat (i,s+1) (s+3,s) (x,y) := by
  let w : P := (i,s+1)
  let b : P := (x,y)
  let p : ℤ := if x=s+2 then 2 else 1
  let q : P := (s+3,y-p)
  let K := (2*s-1).toNat
  have P0 : p=1 ∨ p=2 := by dsimp only [p];split <;> omega
  have Y : 0≤y-p := by by_cases j : x=s+2 <;> simp [p,j] <;> have z:=branch <;> omega
  have BO : OnBoard n b := by simp [b,OnBoard];omega
  have QO : OnBoard n q := by simp [q,OnBoard];omega
  have left : b.1<q.1 := by dsimp [b,q];omega
  have low : q.2<b.2 := by dsimp [b,q];omega
  have safe : ¬KAdj b q := by
    simp only [b,q,KAdj,abs_le,Prod.fst,Prod.snd]
    dsimp only [p];split <;> omega
  have first : WMove n w (s+3,s) b w q := by
    right
    refine ⟨rfl,QO,?_,?_,(0,-1),by decide,(s-y+p).toNat,by omega,?_,?_⟩
    · simp [q,w,Prod.ext_iff];omega
    · simp [q,b,Prod.ext_iff];omega
    · simp [q,Prod.ext_iff] <;> omega
    · intro k lo hi
      simp [q,w,b,Prod.ext_iff];omega
  have active := stripLiveNW (w:=w) BO QO left low (by dsimp [b];omega) (by dsimp [w,b];omega)
  have tick : (2*s).toNat=K+1 := by dsimp [K];omega
  rw [tick]
  change Win n (K+1) w (s+3,s) b
  refine ⟨w,q,first,Or.inr active,?_⟩
  intro f fm
  obtain ⟨no,S⟩ := stripBlackNW left low (by dsimp [b,w];omega) safe fm
  have adj := fm.2.1
  simp only [b,KAdj,abs_le,Prod.fst,Prod.snd] at adj
  have room : (2:ℤ)=2 ∧ q.2=y-1 ∨ 1≤y ∧ y≤16 ∧ ((2:ℤ)=2 ∨ (2:ℤ)=3) := by
    by_cases last : x=s+2
    · exact Or.inr ⟨y0,(branch last).2,Or.inl rfl⟩
    · left
      simp [q,p,last]
  have L := abs_le.mp lag
  refine ⟨no,walkArrival (y0:=y) (mode:=2) board size QO (by dsimp [q];omega)
    room K wo fm.1 S (by dsimp [w];simp only [abs_le];omega) (by dsimp [w];omega)
    (Or.inl (by dsimp [w];omega)) (by dsimp [w];omega) (by dsimp [w];omega)
    (by dsimp [w,K];omega)⟩

#print axioms walkArrival
#print axioms normalOrLowSeam
end OMA.S_oeis_a225551.NearWestRecovery

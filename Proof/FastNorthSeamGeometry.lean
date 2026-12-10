import FastNorthGeometry
import FastNorthP4Book

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper98 SolUpper100 SolUpper105 SolUpper110 SolUpper112 NearWestFifth
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 28000000
set_option maxRecDepth 16000

/-- Every white king step returns one unit of north slack relative
to twice the king gap: k−2*b.y−2*(w.y−b.y)=k−2*w.y.
It is valid against every drift, not only the diagonally retreating reply. -/
theorem fastDeepWalkSeamWith (dock : FastDock) {n : ℕ} {s y : ℤ} (board : (n:ℤ)=2*s+3)
    (size : 36≤s) (ym : 16≤y)
    {q : P} (qo : OnBoard n q) (qY : q.2=y-1) (qX : q.1=s+3) :
    ∀ k : ℕ, ∀ {w b : P}, OnBoard n w → OnBoard n b → stripNW q b →
      |w.1-b.1|≤3 → 6≤w.2-b.2 → (8≤w.2-b.2 ∨ w.2≤s) →
      y+7≤w.2 → w.2≤s+1 → w.2+b.2≤s+y+3 → w.2≤b.1 →
      (s+w.2-2).toNat=k → Win n k w q b := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w b wo bo strip dx dy start front upper sum horizon clock
    have strip0 := strip
    simp only [stripNW] at strip0
    by_cases small : w.2-b.2≤7
    · have wLe : w.2≤s := by omega
      let j := w.1-b.1
      let g := w.2-b.2
      let c := q.1-b.1
      let e := q.2-b.2
      have R : modRoom n 9 b.1 b.2 := by simp [modRoom];omega
      by_cases ext : e=-4 ∧ w.2=s
      · have rm : modRoom n 7 b.1 b.2 := by simp [modRoom];omega
        have v := p4Apply (k:=k) (j:=j) (g:=g) (c:=c) rm ⟨dy,small⟩ dx
          (by dsimp [c];omega) (by omega) (by omega) (by dsimp [g];omega)
        simpa [j,g,c,e,shift110,zero110,Prod.ext_iff] using
          (show Win n k (shift110 b.1 b.2 (j,g)) (shift110 b.1 b.2 (c,e))
            (shift110 b.1 b.2 zero110) by rw [ext.1];exact v)
      · have a := dock (k:=k) (j:=j) (g:=g) (c:=c) (e:=e) R dx ⟨dy,small⟩
          (by dsimp [c];omega) (by dsimp [e];omega) (by dsimp [c,e];omega)
          (by dsimp [c];have := qo.2.1;omega) (by omega) (by omega)
          (by dsimp [g];omega) (by dsimp [g,e];omega)
        simpa [j,g,c,e,shift110,zero110,Prod.ext_iff] using a
    · let u : P := (pressFile100 w.1 b.1,w.2-1)
      have dc := pressWideNW dx
      have lo : 0≤min w.1 b.1 := le_min wo.1 bo.1
      have hi : max w.1 b.1<(n:ℤ) := max_lt wo.2.1 bo.2.1
      have U : OnBoard n u := by
        simp only [u,OnBoard,Prod.fst,Prod.snd]
        omega
      have move : WMove n w q b u q := by
        left
        simp [u,U,KAdj,abs_le,Prod.ext_iff]
        simp only [abs_le] at dc
        omega
      have go := stripLiveNW (w:=u) bo qo strip0.1 strip0.2.1 (by omega) (by dsimp [u];omega)
      cases k with
      | zero => omega
      | succ k =>
        refine ⟨u,q,move,Or.inr go,?_⟩
        intro f fm
        obtain ⟨nc,st⟩ := stripBlackNW strip0.1 strip0.2.1 (by dsimp [u];omega)
          (stripNotAdjNW strip) fm
        have near := fm.2.1
        simp only [KAdj,abs_le] at near
        have ck : (s+u.2-2).toNat=k := by dsimp [u];omega
        refine ⟨nc,ih k (by omega) U fm.1 st ?_ ?_ (Or.inr (by dsimp [u];omega)) ?_ ?_ ?_ ?_ ck⟩
        · simp [u,abs_le];simp only [abs_le] at dc;omega
        · dsimp [u];omega
        · dsimp [u];omega
        · dsimp [u];omega
        · dsimp [u];omega
        · dsimp [u];omega

theorem deepSeamCutWith (dock : FastDock) {n : ℕ} {s y : ℤ} (board : (n:ℤ)=2*s+3) (size : 36≤s)
    (floor : 17≤y) (depth : 8≤s-y) :
    Win n (2*s).toNat (s+1,s+1) (s+3,s) (s+2,y) := by
  let x := s+2
  let K := (2*s-1).toNat
  let w : P := (s+1,s+1)
  let q : P := (s+3,y-2)
  let b : P := (x,y)
  have BO : OnBoard n b := by simp [OnBoard,b,x];omega
  have QO : OnBoard n q := by simp [OnBoard,q];omega
  have L : b.1<q.1 := by dsimp [b,q,x];omega
  have A : q.2<b.2 := by dsimp [q,b];omega
  have king : b.2+3≤w.2 := by dsimp [b,w];omega
  have safe : ¬KAdj b q := by simp [KAdj,abs_le,b,q,x]
  have first : WMove n w (s+3,s) b w q := by
    right
    refine ⟨rfl,QO,?_,?_,(0,-1),by decide,(s-y+2).toNat,by omega,?_,?_⟩
    · simp [q,w,Prod.ext_iff] <;> omega
    · simp [q,b,Prod.ext_iff] <;> omega
    · simp [q,Prod.ext_iff] <;> omega
    · intro k lo hi
      simp [w,b,x,Prod.ext_iff] <;> omega
  have act := stripLiveNW (w:=w) BO QO L A (by dsimp [b];omega) king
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

  have wy : w.2=s+1 := rfl
  have WO : OnBoard n w := by simp [OnBoard,w];omega
  have QY : q.2=(y-1)-1 := by dsimp [q];omega
  have QX : q.1=s+3 := rfl
  have Str : stripNW q (shift110 x y d) := by
    simp only [stripNW]
    simpa [q,shift110] using S
  refine fastDeepWalkSeamWith dock (y:=y-1) board size (by omega) QO QY QX K
    WO fm.1 Str ?_ ?_ (Or.inl ?_) ?_ ?_ ?_ ?_ ?_
  · simp [w,x,shift110,abs_le];omega
  · simp [w,shift110];omega
  · simp [w,shift110];omega
  · dsimp [w];omega
  · dsimp [w];omega
  · simp [w,shift110];omega
  · simp [w,x,shift110];omega
  · dsimp [K,w];omega

def fastSeamSkipGeom (t : ℕ) (_ x y : ℤ) : Prop :=
  x=(t:ℤ) ∧ 17≤y ∧ 8≤(t:ℤ)-2-y

theorem fastSeamBoardWith (dock : FastDock) {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (sw : fastSeamSkipGeom t i x y) (lag : |i-x|≤1) (cap : i≤(t:ℤ)-1) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y) := by
  let s : ℤ := (t:ℤ)-2
  obtain ⟨X,floor,depth⟩ := sw
  have I : i=s+1 := by simp [abs_le] at lag;dsimp [s];omega
  have V := deepSeamCutWith dock (n:=board98 t) (s:=s) (by simp [s,board98];omega)
    (by dsimp [s];omega) floor (by dsimp [s];omega)
  convert V using 1 <;> simp [s,Prod.ext_iff,X,I] <;> omega

#print axioms fastDeepWalkSeamWith
#print axioms deepSeamCutWith
#print axioms fastSeamBoardWith
end OMA.S_oeis_a225551.NearWestTrial

import ModerateShift
import WestRelayWin
import U100Parallel

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper100 SolUpper110
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 24000000

/-- Generalized strip chase with its actual remaining clock s+W_y−3,
which is the original 2s−2 minus the number of white king steps already
played. The two linear sliding envelopes track all black replies
without assuming that Black moves in a preferred direction. -/
theorem hybridMarch {n : ℕ} {s y x0 extra : ℤ} (board : (n:ℤ)=2*s+3)
    (size : 36≤s) (ym : 21≤y) (depth : 23+extra≤s-y)
    (xe : x0≤s+2)
    {q : P} (qo : OnBoard n q) (qY : q.2=y-1) (qX : q.1≤x0+3) :
    ∀ k : ℕ, ∀ {w b : P}, OnBoard n w → OnBoard n b → stripNW q b →
      |w.1-b.1|≤3 → 3≤w.2-b.2 → y+4≤w.2 → w.2≤s+1 →
      w.2+b.2≤s+y+3+extra → (s+w.2-3).toNat=k →
      Win n k w q b := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w b wo bo strip dx dy front upper sum clock
    have s0 := strip
    simp only [stripNW] at s0
    by_cases finish : w.2-b.2≤4
    · let g := w.2-b.2
      let j := w.1-b.1
      let c := q.1-b.1
      let e := q.2-b.2
      have hg : 3≤g ∧ g≤4 := ⟨dy,finish⟩
      by_cases far : 11≤b.1
      · have room : modRoom n 4 b.1 b.2 := by simp [modRoom];omega
        have cap : k≤n-3 := by omega
        have cash : 2*b.2+12≤(k:ℤ) := by
          dsimp [g] at hg
          rcases (show w.2-b.2=3 ∨ w.2-b.2=4 by omega) with H|H <;> omega
        have v := moderateRelay (j:=j) (g:=g) (c:=c) (e:=e) room dx hg
          (by dsimp [c];omega) (by dsimp [e];omega) (by dsimp [c,e];omega)
          (by dsimp [c];have := qo.2.1;omega) cap cash
        simpa [j,g,c,e,zero110,shift110,Prod.ext_iff] using v
      · have v := westRelay (n:=n) (x:=b.1) (y:=b.2) (j:=j) (g:=g) (c:=c) (e:=e)
          (by omega) (by have := bo.1;omega) dx hg
          (by dsimp [c];omega) (by dsimp [e];omega) (by dsimp [c,e];omega)
          (by dsimp [c];have := qo.2.1;omega) (by dsimp [j];have := wo.1;omega)
          (by omega) (by omega)
        have V := liftBudget v (by omega : 31≤k)
        simpa [j,g,c,e,zero110,shift110,Prod.ext_iff] using V
    · let u : P := (pressFile100 w.1 b.1,w.2-1)
      have dc := pressWideNW dx
      have low : 0≤min w.1 b.1 := le_min wo.1 bo.1
      have top : max w.1 b.1<(n:ℤ) := max_lt wo.2.1 bo.2.1
      have U : OnBoard n u := by
        simp only [u,OnBoard,Prod.fst,Prod.snd]
        omega
      have m : WMove n w q b u q := by
        left
        simp [u,U,KAdj,abs_le,Prod.ext_iff]
        simp only [abs_le] at dc
        omega
      have active := stripLiveNW (w:=u) bo qo s0.1 s0.2.1
        (by omega) (by dsimp [u];omega)
      cases k with
      | zero => omega
      | succ k =>
        refine ⟨_,_,m,Or.inr active,?_⟩
        intro f fm
        obtain ⟨nc,st⟩ := stripBlackNW s0.1 s0.2.1 (by dsimp [u];omega)
          (stripNotAdjNW strip) fm
        have near := fm.2.1
        simp only [KAdj,abs_le] at near
        have clock' : (s+u.2-3).toNat=k := by dsimp [u];omega
        refine ⟨nc,ih k (by omega) U fm.1 st ?_ ?_ ?_ ?_ ?_ clock'⟩
        · simp [u,abs_le]
          simp only [abs_le] at dc
          omega
        · dsimp [u];omega
        · dsimp [u];omega
        · dsimp [u];omega
        · dsimp [u];omega
#print axioms hybridMarch
end OMA.S_oeis_a225551.NearWestTrial

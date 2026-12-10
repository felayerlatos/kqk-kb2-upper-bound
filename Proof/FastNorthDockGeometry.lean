import FastNorthSwitchGeometry

namespace OMA.S_oeis_a225551.NearWestTrial
open KnightRun SolUpper98 SolUpper100 SolUpper105 SolUpper110 SolUpper112 NearWestFifth
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 28000000
set_option maxRecDepth 16000

/-- The fast north connector has a known linear tariff. At a six/seven
king gap, normalize a long queen rank gap only if one additional turn
can be paid. Rank compatibility after the extra drop comes for free:
if a reply expands the gap to eight, the new queen rank is exactly -1. -/
theorem fastDeepDockWith (applyNorth : ApplyDeep) {n k : ℕ} {x y j g c e : ℤ} (room : modRoom n 9 x y)
    (jx : |j|≤3) (gy : 6≤g ∧ g≤7) (cx : 1≤c) (ey : e≤-1) (diag : c≠-e)
    (col : x+c<n) (nonzero : 9≤k) (cap : k≤n-3) (cash : 2*(y+g)-2≤(k:ℤ))
    (bank : e < -3 → 2*(y+g)-1≤(k:ℤ)) :
    Win n k (shift110 x y (j,g)) (shift110 x y (c,e)) (shift110 x y zero110) := by
  have rr := room
  simp only [modRoom] at rr
  have jj := abs_le.mp jx
  by_cases close : -3≤e
  · exact applyNorth (by simp only [modRoom];omega) (by omega) (by omega)
      ⟨close,ey⟩ cx diag (by omega) (by omega) cap cash
  let a : ℤ := if c=1 then -2 else -1
  let w := shift110 x y (j,g)
  let v := shift110 x y (c,a)
  let b := shift110 x y zero110
  have A : a=-2 ∨ a=-1 := by by_cases t : c=1 <;> simp [a,t]
  have B : 2≤c ∨ a=-2 := by dsimp [a];split <;> omega
  have BO : OnBoard n b := by simp [OnBoard,b,shift110,zero110];omega
  have V : OnBoard n v := by simp [OnBoard,v,shift110];omega
  have left : b.1<v.1 := by simp [b,v,shift110,zero110];omega
  have low : v.2<b.2 := by simp [b,v,shift110,zero110];omega
  have safe : ¬KAdj b v := by simp [b,v,shift110,zero110,KAdj,abs_le];omega
  have ahead : b.2+3≤w.2 := by simp [b,w,shift110,zero110];omega
  have M : WMove n w (shift110 x y (c,e)) b w v := by
    right
    refine ⟨rfl,V,?_,?_,(0,1),by decide,(a-e).toNat,by omega,?_,?_⟩
    · simp [w,v,shift110,Prod.ext_iff] <;> omega
    · simp [v,b,shift110,zero110,Prod.ext_iff] <;> omega
    · simp [v,shift110,Prod.ext_iff] <;> omega
    · intro Z zl zr
      simp [w,b,shift110,zero110,Prod.ext_iff] <;> omega
  have ready := bank (by omega)
  cases k with
  | zero => omega
  | succ k =>
    have go := stripLiveNW (w:=w) BO V left low (by simp [b,shift110,zero110];omega) ahead
    refine ⟨w,v,M,Or.inr go,?_⟩
    intro f fm
    obtain ⟨nc,S⟩ := stripBlackNW left low (by omega) safe fm
    refine ⟨nc,?_⟩
    obtain ⟨d,rfl⟩ := unshift110 x y f
    have ne := fm.2.1
    simp only [KAdj,abs_le,b,shift110,zero110,Prod.fst,Prod.snd] at ne
    simp only [stripNW,v,shift110,Prod.fst,Prod.snd] at S
    let W := minus110 (j,g) d
    let Q := minus110 (c,a) d
    have R : modRoom n 8 (x+d.1) (y+d.2) := by simp [modRoom];omega
    have v0 := applyNorth (k:=k) (j:=W.1) (g:=W.2) (p:=Q.2) (c:=Q.1) R
      (by dsimp [W,minus110];omega) (by dsimp [W,minus110];omega)
      (by dsimp [Q,minus110];omega) (by dsimp [Q,minus110];omega)
      (by dsimp [Q,minus110];omega) (by dsimp [Q,W,minus110];omega)
      (by omega) (by omega) (by dsimp [W,minus110];omega)
    change Win n k (shift110 (x+d.1) (y+d.2) W)
      (shift110 (x+d.1) (y+d.2) Q)
      (shift110 (x+d.1) (y+d.2) zero110) at v0
    rw [linkShift110,linkShift110] at v0
    convert v0 using 1 <;> simp [v,w,shift110,zero110]


theorem fastDockFromNorth (p : ApplyDeep) : FastDock := @fastDeepDockWith p

#print axioms fastDockFromNorth
end OMA.S_oeis_a225551.NearWestTrial

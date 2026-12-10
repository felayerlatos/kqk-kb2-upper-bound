import U110Drift
import U110Packed

namespace OMA.S_oeis_a225551.SolUpper110
open KnightRun
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 6000000

theorem translatedReceiver110 {n k i : ℕ} {x y : ℤ}
    (space : 3*(k:ℤ)+84<4*(n:ℤ)) (idx : i<NDrift110)
    (fx : 7≤x) (fy : 7≤y)
    (paid : 4*(x+y)+((drift110 i).rank:ℤ)+12≤3*(k:ℤ)) :
    Win n k (shift110 x y (drift110 i).w) (shift110 x y (drift110 i).q) (x,y) :=
  driftWin110 drift110 tail110 NDrift110 NTail110 verifiedDrift110 verifiedTail110 space
    k (i:=i) (x:=x) (y:=y) idx (le_refl k) fx fy paid

/-- The shared cut spends at most the tighter right-branch clock.
The translated drift phase is used only from a=5; earlier sizes use
the same one-true-edge verifier at their actual distinct ranks. -/
theorem highDiagTight110 {a : ℕ} (big : 3≤a) :
    let x : ℤ := 2*(a:ℤ)-2
    Win (8*a+7) (6*a+1) (x,x+5) (x+2,x+4) (x,x-1) := by
  obtain ⟨⟨di,dr,dw,dq⟩,⟨bi,br,bx,by0,bw,bq⟩,⟨ci,cr,cx,cy,cw,cq⟩⟩ := verifiedStarts110
  by_cases eq3 : a=3
  · subst a
    have h := tails110 tail110 NTail110 verifiedTail110 31 14
      (j:=side31Root110) (x:=4) (y:=3) ci cr (by rw [cx];decide) (by rw [cy];rfl) (by decide) (by decide)
    rw [cw,cq] at h
    exact liftBudget h (by decide)
  by_cases eq4 : a=4
  · subst a
    have h := tails110 tail110 NTail110 verifiedTail110 39 18
      (j:=side39Root110) (x:=6) (y:=5) bi br (by rw [bx];decide) (by rw [by0];rfl) (by decide) (by decide)
    rw [bw,bq] at h
    exact liftBudget h (by decide)
  have scale : 5≤a := by omega
  let x : ℤ := 2*(a:ℤ)-2
  have h := translatedReceiver110 (n:=8*a+7) (k:=6*a+1) (i:=driftRoot110)
    (x:=x) (y:=x-1) (by omega) di (by dsimp [x];omega) (by dsimp [x];omega)
    (by rw [dr];dsimp [x];omega)
  rw [dw,dq] at h
  change Win (8*a+7) (6*a+1) (x,x+5) (x+2,x+4) (x,x-1)
  convert h using 1 <;> simp [shift110,Prod.ext_iff] <;> omega

theorem highDiagLeft110 {a : ℕ} (big : 3≤a) :
    let x : ℤ := 2*(a:ℤ)-2
    Win (8*a+7) (6*a+2) (x,x+5) (x+2,x+4) (x,x-1) :=
  liftBudget (highDiagTight110 big) (by omega)

theorem control343110 :
    Win 343 253 (82,87) (84,86) (82,81) :=
  highDiagTight110 (a:=42) (by decide)

theorem control655110 :
    Win 655 487 (160,165) (162,164) (160,159) :=
  highDiagTight110 (a:=81) (by decide)

#print axioms control343110
#print axioms control655110
#print axioms translatedReceiver110
#print axioms highDiagTight110
#print axioms highDiagLeft110
end OMA.S_oeis_a225551.SolUpper110

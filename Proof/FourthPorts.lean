import RightThird
import RecoveryRoot
import U109Certificate

namespace OMA.S_oeis_a225551.FourthRecovery
open KnightRun Shared SolLower45 SolUpper94 SolUpper98 SolUpper100 SolUpper105
open SolUpper106 SolUpper109 SolUpper112 NearWestTrial NearWestFifth NearWestRecovery
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

/-- The reusable fully checked left landing, not merely an assertion about
the two original first Black replies of that method. -/
theorem leftLand75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (W : OnBoard (board98 t) (i,(t:ℤ)-1)) (lag : |i-x|≤1) (cap : i≤(t:ℤ)-1)
    (S : sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2) x y) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,y) := by
  by_cases known : closedAt105 ((t:ℤ)-2) i x y
  · exact knownReceivers105 (by omega) W lag S known
  by_cases high : (t:ℤ)-4≤y
  · exact highMissingClosed106 (by omega) i x y W lag S high known
  by_cases cut : cutRowsNW t y
  · exact closeRowsNW big cut W lag cap S
  have y1 : 1≤y := by have Y:=S.1.2.2.1; exact (by
    by_contra bad; exact known (Or.inl (by omega)))
  have x1 : 1≤x := by have X:=S.1.1;exact (by
    by_contra bad; exact known (Or.inr (Or.inl (by omega))))
  unfold cutRowsNW at cut
  by_cases h5 : y=(t:ℤ)-7
  · subst y
    exact fifthWholeBoard98 (by omega) W lag cap S
  by_cases h6 : y=(t:ℤ)-8
  · subst y
    exact sixthWholeBoard75 big W lag cap S
  by_cases h7 : y=(t:ℤ)-9
  · subst y
    exact seventhWholeBoard75 big W lag cap S
  exact allDeepBoard75 big W lag cap S (by omega) x1 y1

/-- Right landing including the two real edges. The guard is retained. -/
theorem rightLand75 {t : ℕ} (big : 38≤t) {i x y : ℤ}
    (W : OnBoard (board98 t) (i,(t:ℤ)-1)) (lo : x-2≤i) (hi : i≤x+1) (cap : i≤(t:ℤ)-1)
    (B : sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2) x y)
    (avoid : ¬(i=(t:ℤ)-1 ∧ x=(t:ℤ)-2)) :
    Win (board98 t) (2*t-5) (i,(t:ℤ)-1) ((t:ℤ)+2,(t:ℤ)-2) (x,y) := by
  let s : ℤ := (t:ℤ)-2
  have S : (14:ℤ)≤s ∧ ((board98 t):ℤ)=2*s+3 ∧ (3:ℤ)≤4 ∧ (4:ℤ)≤4 := by
    dsimp [board98,s];omega
  have ck : (2*s+3-4).toNat=arriveClock109 t 4 := by simp [arriveClock109,s];omega
  have H : s+1=(t:ℤ)-1 := by dsimp [s];omega
  have Q : s+4=(t:ℤ)+2 := by dsimp [s];omega
  have clockFix : arriveClock109 t 4=2*t-5 := by simp [arriveClock109];omega
  by_cases north : y=0
  · subst y
    have v := sharedNorthEdge109 (s:=s) (p:=4) S (by rwa [H]) ⟨by omega,hi⟩
      ⟨B.1.1,by have b:=B.2.1;omega⟩
    simpa only [ck,H,Q,s,clockFix] using v
  by_cases west : x=0
  · subst x
    have v := sharedWestEdge109 (s:=s) (p:=4) S ⟨W.1,by omega⟩
      ⟨B.1.2.2.1,by have e:=B.2.2.1;dsimp [s];omega⟩
    simpa only [ck,H,Q,s,clockFix] using v
  have v := rightGuardedInterior75 big i x y W lo hi cap B
    (by have a:=B.1.1;omega) (by have a:=B.1.2.2.1;omega) avoid
  simpa only [clockFix] using v

/-- Relative North sector at the unchanged real-board edges. -/
def northSector (p : ℤ) (b : P45) : Prop :=
  box94 8 b ∧ b.1<p ∧ 0<b.2 ∧ b.1+b.2≠p

instance (p : ℤ) (b : P45) : Decidable (northSector p b) := by unfold northSector;infer_instance

theorem leftNorthWide75 {t : ℕ} (big : 38≤t) {a : ℤ} (A : 1≤a∧a≤5)
    {b : P45} (B : northSector 1 b) :
    Win (board98 t) (3*t-(a.toNat+5)) (a,a) (at98 t (1,0)) (at98 t b) := by
  let L : ℕ := t-1-a.toNat
  let h : ℤ := (t:ℤ)-2+1+(L:ℤ)
  have lEq : (L:ℤ)=(t:ℤ)-1-a := by dsimp [L];omega
  have hEq : h=(board98 t:ℤ)-1-a := by simp [board98,h,lEq];omega
  have leq : (t:ℤ)-2+1=(t:ℤ)-1 := by omega
  obtain ⟨bx,xx,yy,nd⟩ := B
  have frame : sw100 (board98 t) ((t:ℤ)+1) ((t:ℤ)-2)
      ((t:ℤ)+b.1) ((t:ℤ)-2-b.2) := by
    simp [sw100,OnBoard,board98,box94] at *
    omega
  have start : OnBoard (board98 t) (a,h) := by rw [hEq];simp [OnBoard,board98];omega
  have base : Win (board98 t) (2*t-4+L) (a,h)
      ((t:ℤ)+1,(t:ℤ)-2) ((t:ℤ)+b.1,(t:ℤ)-2-b.2) := by
    exact followNorthCapped112 (n:=board98 t) (k:=2*t-4) (u:=(t:ℤ)+1) (v:=(t:ℤ)-2)
      (c:=(t:ℤ)-1) (M:=(t:ℤ)-1) (by simp [board98];omega)
      (by intro i x y w g z cap; rw [leq] at w ⊢; exact leftLand75 big w g cap z)
      (by omega) L (i:=a) (x:=(t:ℤ)+b.1) (y:=(t:ℤ)-2-b.2)
      start
      (by exact (min_le_left ..).trans (by omega)) (by
        simp [box94] at bx;omega) (by omega) frame
  have out := swapWin (DeepArrival.FileMirror.rotateWin (swapWin base))
  convert out using 1 <;>
    (try simp [Prod.swap,DeepArrival.FileMirror.rot,at98,add45,board98,L,Prod.ext_iff,lEq,hEq] at *) <;> omega

theorem rightNorthWide75 {t : ℕ} (big : 38≤t) {a : ℤ} (A : 1≤a∧a≤5)
    {b : P45} (B : northSector 2 b) :
    Win (board98 t) (3*t-(a.toNat+6)) (a,a) (at98 t (2,0)) (at98 t b) := by
  let L : ℕ := t-1-a.toNat
  let h : ℤ := (t:ℤ)-2+1+(L:ℤ)
  have lEq : (L:ℤ)=(t:ℤ)-1-a := by dsimp [L];omega
  have hEq : h=(board98 t:ℤ)-1-a := by simp [board98,h,lEq];omega
  have leq : (t:ℤ)-2+1=(t:ℤ)-1 := by omega
  obtain ⟨bx,xx,yy,nd⟩ := B
  have frame : sw100 (board98 t) ((t:ℤ)+2) ((t:ℤ)-2)
      ((t:ℤ)+b.1) ((t:ℤ)-2-b.2) := by
    simp [sw100,OnBoard,board98,box94] at *
    omega
  have start : OnBoard (board98 t) (a,h) := by rw [hEq];simp [OnBoard,board98];omega
  have base : Win (board98 t) (2*t-5+L) (a,h)
      ((t:ℤ)+2,(t:ℤ)-2) ((t:ℤ)+b.1,(t:ℤ)-2-b.2) := by
    exact followRightAvoidCapped (n:=board98 t) (k:=2*t-5) (u:=(t:ℤ)+2) (v:=(t:ℤ)-2)
      (c:=(t:ℤ)-1) (M:=(t:ℤ)-1) (by simp [board98];omega)
      (by intro i x y w g r z cap G; rw [leq] at w ⊢; exact rightLand75 big w g r cap z (by simpa only [show (t:ℤ)-1-1=(t:ℤ)-2 by omega] using G))
      (by omega) L (i:=a) (x:=(t:ℤ)+b.1) (y:=(t:ℤ)-2-b.2)
      start
      (Or.inl (by exact (min_le_left ..).trans (by omega))) (by
        simp [box94] at bx;omega) (by omega) frame (by omega)
  have out := swapWin (DeepArrival.FileMirror.rotateWin (swapWin base))
  convert out using 1 <;>
    (try simp [Prod.swap,DeepArrival.FileMirror.rot,at98,add45,board98,L,Prod.ext_iff,lEq,hEq] at *) <;> omega

theorem northWideGoal75 {t : ℕ} (big : 38≤t) {a : ℤ} (A : 1≤a ∧ a≤5)
    {j : ℕ} {b : P45} {p : ℤ} (P : p=1 ∨ p=2)
    (B : northSector p b) (cash : j≤a.toNat+p.toNat+4) :
    Goal109 t ⟨a,j,(p,0),b⟩ := by
  rcases P with rfl|rfl
  · exact liftBudget (leftNorthWide75 big A B) (show 3*t-(a.toNat+5)≤3*t-j from by omega)
  · exact liftBudget (rightNorthWide75 big A B) (show 3*t-(a.toNat+6)≤3*t-j from by omega)

theorem northWideSwapGoal75 {t : ℕ} (big : 38≤t) {a : ℤ} (A : 1≤a ∧ a≤5)
    {j : ℕ} {b : P45} {p : ℤ} (P : p=1 ∨ p=2)
    (B : northSector p b.swap) (cash : j≤a.toNat+p.toNat+4) :
    Goal109 t ⟨a,j,(0,p),b⟩ := by
  have w := northWideGoal75 (j:=j) big A P B cash
  have z := swapWin w
  simpa [Goal109,Prod.swap,at98,add45] using z

#print axioms leftNorthWide75
#print axioms rightNorthWide75
#print axioms northWideSwapGoal75
end OMA.S_oeis_a225551.FourthRecovery

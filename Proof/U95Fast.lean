import U95FastBook
import U95Root

namespace OMA.S_oeis_a225551.SolUpper95
open KnightRun SolLower38 SolLower45 SolLower90 SolUpper91 SolUpper94
open EdgeBridge (After)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

/-- All three actual black replies at the earlier copy fork. -/
theorem beforeCopyFast95 {r V : ℕ} (high : 11≤V) (budget : V+15≤2*r) :
    let z := beforeCopy95 r V
    After (4*r+15) (2*V+22) z.w z.q z.b := by
  dsimp only
  obtain ⟨w,q,bb⟩ := beforeCopyCoords95 r V
  rw [w,q,bb]
  refine beforeCopyAfter95 ?_ ?_ ?_ ?_
  · simp [OnBoard,wb95,add45] <;> omega
  · have id : fast95Row423∈fast95Book95.toList := by decide
    have inside : room95 (4*r+15) (add45 (wb95 r V) (0,-1)) fast95Row423 := by
      simp [room95,wb95,add45,fast95Row423] <;> omega
    have pay : 2*(add45 (wb95 r V) (0,-1)).2+fast95Row423.g.p≤((2*V+22:ℕ):ℤ) := by
      simp [wb95,add45,fast95Row423] <;> omega
    have wx : add45 (0,-1) fast95Row423.g.w=(-6,2) := by decide
    have qx : add45 (0,-1) fast95Row423.g.q=(1,2) := by decide
    simpa only [←shiftAssoc94,wx,qx] using fastWin95 id inside pay
  · have id : fast95Row426∈fast95Book95.toList := by decide
    have inside : room95 (4*r+15) (add45 (wb95 r V) (-1,1)) fast95Row426 := by
      simp [room95,wb95,add45,fast95Row426] <;> omega
    have pay : 2*(add45 (wb95 r V) (-1,1)).2+fast95Row426.g.p≤((2*V+22:ℕ):ℤ) := by
      simp [wb95,add45,fast95Row426] <;> omega
    have wx : add45 (-1,1) fast95Row426.g.w=(-6,2) := by decide
    have qx : add45 (-1,1) fast95Row426.g.q=(1,2) := by decide
    simpa only [←shiftAssoc94,wx,qx] using fastWin95 id inside pay
  · have id : fast95Row427∈fast95Book95.toList := by decide
    have inside : room95 (4*r+15) (add45 (wb95 r V) (-1,-1)) fast95Row427 := by
      simp [room95,wb95,add45,fast95Row427] <;> omega
    have pay : 2*(add45 (wb95 r V) (-1,-1)).2+fast95Row427.g.p≤((2*V+22:ℕ):ℤ) := by
      simp [wb95,add45,fast95Row427] <;> omega
    have wx : add45 (-1,-1) fast95Row427.g.w=(-6,2) := by decide
    have qx : add45 (-1,-1) fast95Row427.g.q=(1,2) := by decide
    simpa only [←shiftAssoc94,wx,qx] using fastWin95 id inside pay

theorem earlierCopyFastActual95 {r V : ℕ} (high : 11≤V) (budget : V+15≤2*r) :
    let n := 4*r+15
    let a := earlyArm90 (2*r+8)
    let z := beforeCopy95 r V
    RootLine38 n (0,0) (1,0) (((2*r+8:ℕ):ℤ),((2*r+8:ℕ):ℤ)) 4 0 a.w (1,0) a.b ∧
    WMove n a.w (1,0) a.b a.w a.q ∧
    WestTrace91 n (4*r+8-V) a z ∧
    upperT90 n=(4*r+13-V)+(2*r+V+7) ∧
    After n (2*r+V+7) z.w z.q z.b := by
  dsimp only
  have pre := beforeCopyTrace95 (r:=r) (V:=V) (by omega) (by omega)
  have tail := beforeCopyFast95 (r:=r) high budget
  refine ⟨pre.1,pre.2.1,pre.2.2.1,pre.2.2.2,tail.1,?_⟩
  intro f bm
  exact ⟨(tail.2 f bm).1,liftBudget (tail.2 f bm).2 (by omega)⟩

#print axioms beforeCopyFast95
#print axioms earlierCopyFastActual95

/-- The sharper physical room requirement is separate from the
number of moves in the chosen time certificate. -/
theorem fastCopyRooms95 (r V : ℕ) :
    (room95 (4*r+15) (add45 (wb95 r V) (0,-1)) fast95Row423 ∧
    room95 (4*r+15) (add45 (wb95 r V) (-1,1)) fast95Row426 ∧
    room95 (4*r+15) (add45 (wb95 r V) (-1,-1)) fast95Row427) ↔ 11≤V ∧ V+6≤2*r := by
  simp [room95,wb95,add45,fast95Row423,fast95Row426,fast95Row427] <;> omega

theorem fastCopyBudget95 (r V : ℕ) :
    2*V+22≤2*r+V+7 ↔ V+15≤2*r := by omega

#print axioms fastCopyRooms95
#print axioms fastCopyBudget95

/-- A growing, rooted family rejected both by the old lateral padding
and by the three-moves-per-row timing estimate. Here the new clock fits exactly. -/
theorem fastGrowingFamily95 {r : ℕ} (large : 17≤r) :
    let V := 2*r-15
    let z := beforeCopy95 r V
    2*r<3*V+11 ∧ 2*r+V+7<3*V+5 ∧
    2*V+22=2*r+V+7 ∧
    After (4*r+15) (2*r+V+7) z.w z.q z.b := by
  dsimp only
  exact ⟨by omega,by omega,by omega,
    (earlierCopyFastActual95 (r:=r) (V:=2*r-15) (by omega) (by omega)).2.2.2.2⟩

#print axioms fastGrowingFamily95
end OMA.S_oeis_a225551.SolUpper95

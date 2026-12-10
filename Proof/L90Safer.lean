import L90Jam

namespace OMA.S_oeis_a225551.SolLower90
open KnightRun Shared SolLower45

/-- Move the south gate up by one. This prevents the demonstrated
late West failure WITHOUT taxing the original clock. Other stops
may still require different receivers; this is not a Win theorem. -/
theorem saferRootGate90 {t : ℕ} (big : 10≤t) (odd : Bool) :
    let n := upperBoard90 t odd
    let K := upperT90 n-5
    Escort90 n (ReachBank90 n (earlyArm90 t) K ((t:ℤ)-2) 3 10 (if odd then 7 else 8)) K (earlyArm90 t) := by
  dsimp only
  have fit : (earlyArm90 t).fit (upperBoard90 t odd) := by
    cases odd <;> simp [Arm90.fit,Arm90.w,earlyArm90,OnBoard,upperBoard90] <;> omega
  have h : (earlyArm90 t).h+5≤10 := by change (4:ℤ)+5≤10;decide
  have cap : escortBill90 ((t:ℤ)-2) 3 10 (earlyArm90 t)+(((if odd then 7 else 8):ℕ):ℤ)≤
      ((upperT90 (upperBoard90 t odd)-5:ℕ):ℤ)+2 := by
    cases odd <;> simp [upperT90,upperBoard90,escortBill90,earlyArm90] <;> omega
  apply escortBank90 (I:=(t:ℤ)-2) (U:=3) (V:=10) ?_ (by decide) h fit cap
  cases odd <;> simp [upperBoard90] <;> omega

theorem earlierJamBudget90 {r : ℕ} (big : 2≤r) :
    PlayedEscort90 (4*r+15) (2*(r:ℤ)+6) 3 10 (4*r) (earlyArm90 (2*r+8)) (beforeJam90 r) ∧
    Dock90 (2*(r:ℤ)+6) 3 10 (beforeJam90 r) ∧
    upperT90 (4*r+15)-5=4*r+(2*r+15) := by
  refine ⟨earlyRoofPath90 big (by decide),Or.inr (Or.inr (by change (10:ℤ)≤10;omega)),?_⟩
  unfold upperT90
  omega

theorem earlierRoofReplies90 {r : ℕ} (big : 2≤r) (f : P45) :
    BMove (4*r+15) (beforeJam90 r).w (beforeJam90 r).q (beforeJam90 r).b f ↔
    f=(2*(r:ℤ)+9,7) ∨ f=(2*(r:ℤ)+10,7) ∨ f=(2*(r:ℤ)+9,9) := by
  have fit : (beforeJam90 r).fit (4*r+15) := by
    simp [Arm90.fit,Arm90.w,OnBoard,beforeJam90]
    omega
  rw [armedReplies90 fit]
  rcases f with ⟨x,y⟩
  simp [beforeJam90,Arm90.b,Arm90.cross,Arm90.copy,Back90,Prod.ext_iff]
  constructor
  · rintro (a|⟨d,e,g,b⟩)
    · omega
    · omega
  · rintro (⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩)
    · right
      exact ⟨1,1,by omega⟩
    · right
      exact ⟨0,1,by omega⟩
    · left
      omega

#print axioms saferRootGate90
#print axioms earlierJamBudget90
#print axioms earlierRoofReplies90
end OMA.S_oeis_a225551.SolLower90

import U105Root

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45
set_option maxHeartbeats 7600000
set_option linter.unnecessarySeqFocus false

/-- Height is variable, but the receiving rail lies on the real edge. -/
theorem angledRealNorth106 {n k : ℕ} {i h c v f : ℤ}
    (white : OnBoard n (i,h)) (queen : OnBoard n (c,v))
    (geo : 2≤v ∧ v<h ∧ 0≤f ∧ f+2≤c+v-1 ∧ 3≤c+v-1 ∧ c+v-1<n)
    (bill : h-1≤(k:ℤ) ∧ i≤k ∧ c+v-3-i≤k) :
    Win n (k+1) (i,h) (c,v) (f,0) := by
  let R : ℤ := c+v-1
  have sliding : WMove n (i,h) (c,v) (f,0) (i,h) (R,1) := by
    right
    refine ⟨rfl,by simp [R,OnBoard];omega,by simp [Prod.ext_iff];omega,
      by simp, (1,-1),by decide,(v-1).toNat,by omega,by simp [R,Prod.ext_iff];omega,?_⟩
    intro j low high E
    simp [Prod.ext_iff] at E
    omega
  refine EdgeDeadline.landOnRail sliding ?_ bill.1 (fun _ _=>⟨fun _=>bill.2.1,fun _=>?_⟩)
  · simp [R,OnBoard] at white ⊢
    omega
  · dsimp [R]
    omega

/-- North may be used after a deep recut even if the queen is far up
the board. Choose the horizontal half using the actual file of Black;
the side the king must chase is never charged beyond the old clock. -/
theorem trueNorthDeep106 {n : ℕ} {s v j c f : ℤ}
    (size : 14≤s ∧ (n:ℤ)=2*s+3) (V : 7≤v ∧ v≤s-1)
    (W : OnBoard n (j,v+1)) (C : 3≤c ∧ c<(n:ℤ))
    (F : 0≤f ∧ 1≤c-f ∧ c-f≤4 ∧ |j-f|≤3) :
    Win n (s+v-2).toNat (j,v+1) (c,v) (f,0) := by
  let k := (s+v-3).toNat
  change Win n (s+v-2).toNat _ _ _
  rw [show (s+v-2).toNat=k+1 by dsimp [k];omega]
  by_cases west : f≤s
  · exact angledRealNorth106 W (by simp [OnBoard];omega) (by omega)
      (by dsimp [k];simp [abs_le] at F;omega)
  let m : ℤ := (n:ℤ)-1
  have w : Win n (k+1) (m-j,v+1) (m-c,v) (m-f,0) := by
    refine angledRealNorth106 ?_ ?_ ?_ ?_
    · dsimp [m]
      simp [OnBoard] at W ⊢
      omega
    · dsimp [m]
      simp [OnBoard]
      omega
    · dsimp [m]
      omega
    · dsimp [m,k]
      simp [abs_le] at F
      omega
  convert DeepArrival.FileMirror.rotateWin w using 1 <;>
      simp [DeepArrival.FileMirror.rot,m,Prod.ext_iff] <;> omega

#print axioms angledRealNorth106
#print axioms trueNorthDeep106
end OMA.S_oeis_a225551.SolUpper106

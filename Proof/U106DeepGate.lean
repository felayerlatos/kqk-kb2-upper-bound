import U106DeepAlt
import U106ForcedWest
import U106InwardQueen
import U96Foot0300
import U105Root

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper91 SolUpper96 SolUpper98 SolUpper100 SolUpper105
open StraightTurn (white_of)
open EdgeBridge (After tr)
set_option maxHeartbeats 14500000
set_option linter.unnecessarySeqFocus false

/-- At the tight deep seat the king cannot buy an earlier rank of cover
by walking down one. Two landing squares touch Black and the third
is occupied by the unmoved queen. -/
theorem blockedKingLead106 {n : ℕ} {v i : ℤ} :
    ¬ WMove n (2,v+1) (3,v) (1,v-1) (i,v) (3,v) := by
  intro m
  rcases m with ⟨_,_,adj,nq,_,far⟩|⟨same,_,_,_,_,_,_,_,_,_⟩
  · simp [KAdj,abs_le,Prod.ext_iff] at *
    omega
  · simp [Prod.ext_iff] at same

/-- The forward queen slide backs the old king cover. All actual
Black replies are on real West. Both the rook-like start c=3 and
the diagonal start c=5 reach the same protected checking geometry. -/
theorem deepPin106 {n : ℕ} {v j c : ℤ} (vroom : 3≤v ∧ v+3<n ∧ 5<n)
    (J : j=1 ∨ j=2 ∨ j=3) (C : c=3 ∨ c=5) :
    Win n 6 (j,v+1) (c,v) (1,v-1) := by
  let a := v-2
  have fit : Room91 n a ⟨-1,5,5⟩ := by simp [Room91,a];omega
  have mv : WMove n (tr a (3,j)) (tr a (2,c)) (tr a (1,1))
      (tr a (3,j)) (tr a (0,3)) := by
    rcases J with rfl|rfl|rfl <;> rcases C with rfl|rfl <;>
      exact white_of (windowFits91 fit) (by decide)
  have tails : After n 5 (tr a (3,j)) (tr a (0,3)) (tr a (1,1)) := by
    rcases J with rfl|rfl|rfl
    · apply checkedAfter91 (children:=[(1,0)]) fit (by decide)
      exact ⟨pinFoot106_1_1 fit,True.intro⟩
    · apply checkedAfter91 (children:=[(2,0),(1,0)]) fit (by decide)
      exact ⟨pinFoot106_2_2 fit,pinFoot106_2_1 fit,True.intro⟩
    · apply checkedAfter91 (children:=[(2,0),(1,0)]) fit (by decide)
      exact ⟨pinFoot106_3_2 fit,pinFoot106_3_1 fit,True.intro⟩
  have z : Win n 6 (tr a (3,j)) (tr a (2,c)) (tr a (1,1)) := ⟨_,_,mv,tails⟩
  convert swapWin z using 1 <;> simp [tr,Prod.swap,Prod.ext_iff,a] <;> omega

/-- If the original horizontal check was played and Black escaped
inward, the second queen move (4,v−3) changes which side is sealed.
All three replies enter old real-West seats, not a fake edge. -/
theorem secondWhiteInward106 {n : ℕ} {v : ℤ} (vroom : 6≤v ∧ v+5<n) :
    Win n 12 (2,v+1) (1,v) (2,v-2) := by
  let a := v-2
  have fit : Room91 n a ⟨-4,6,7⟩ := by simp [Room91,a];omega
  have z : Win n 12 (tr a (3,2)) (tr a (2,1)) (tr a (0,2)) := by
    apply checkedMove91 (k:=11) (u:=(3,2)) (t:=(-1,4))
      (children:=[(0,1),(1,1),(1,3)]) fit (by decide) (by decide)
    exact ⟨inwardFoot106_0_1 fit,inwardFoot106_1_1 fit,inwardFoot106_1_3 fit,True.intro⟩
  convert swapWin z using 1 <;> simp [tr,Prod.swap,Prod.ext_iff,a] <;> omega

theorem horizontalThenSecond106 {n : ℕ} {v : ℤ} (geo : 6≤v ∧ v+5<n) :
    Win n 13 (2,v+1) (3,v) (1,v-1) := by
  let a := v-2
  have fit : Room91 n a ⟨-4,6,7⟩ := by simp [Room91,a];omega
  have inside : Win n 12 (tr a (3,2)) (tr a (2,1)) (tr a (0,2)) := by
    convert swapWin (secondWhiteInward106 geo) using 1 <;> simp [tr,Prod.swap,Prod.ext_iff,a] <;> omega
  have edge : Win n 12 (tr a (3,2)) (tr a (2,1)) (tr a (0,0)) := by
    apply checkedMove91 (k:=11) (u:=(2,2)) (t:=(2,1))
      (children:=[(-1,0)]) fit (by decide) (by decide)
    refine ⟨?_,True.intro⟩
    simpa [place91] using
      (link91 (k:=11) (d:= -1) (m:=true) (c:=⟨-3,2,2⟩)
        fit (by decide) (by decide) (fun _ g => seat96_975 g))
  have z : Win n 13 (tr a (3,2)) (tr a (2,3)) (tr a (1,1)) := by
    apply checkedMove91 (k:=12) (u:=(3,2)) (t:=(2,1))
      (children:=[(0,0),(0,2)]) fit (by decide) (by decide)
    exact ⟨edge,inside,True.intro⟩
  convert swapWin z using 1 <;> simp [tr,Prod.swap,Prod.ext_iff,a] <;> omega

/-- All roof-adjacent one-file states with either extreme king lag or
the intermediate queen file; orientation is genuine physical West. -/
theorem deepOneFileLip106 {n : ℕ} {s v j c : ℤ}
    (size : 14≤s ∧ (n:ℤ)=2*s+3) (V : 9≤v ∧ v≤s-1)
    (J : 0≤j ∧ j≤4) (C : 3≤c ∧ c≤5) :
    Win n (s+v-2).toNat (j,v+1) (c,v) (1,v-1) := by
  let a := v-2
  have fit : Room91 n a ⟨-7,10,12⟩ := by simp [Room91,a];omega
  have jc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  have cc : c=3 ∨ c=4 ∨ c=5 := by omega
  have z : Win n 14 (tr a (3,j)) (tr a (2,c)) (tr a (1,1)) := by
    rcases jc with rfl|rfl|rfl|rfl|rfl <;> rcases cc with rfl|rfl|rfl
    · exact altWest106_0_3 fit
    · exact altWest106_0_4 fit
    · exact altWest106_0_5 fit
    · exact altWest106_1_3 fit
    · exact altWest106_1_4 fit
    · exact altWest106_1_5 fit
    · exact altWest106_2_3 fit
    · exact altWest106_2_4 fit
    · exact altWest106_2_5 fit
    · exact altWest106_3_3 fit
    · exact altWest106_3_4 fit
    · exact altWest106_3_5 fit
    · exact altWest106_4_3 fit
    · exact altWest106_4_4 fit
    · exact altWest106_4_5 fit
  have out := liftBudget z (l:=(s+v-2).toNat) (by omega)
  convert swapWin out using 1 <;> simp [tr,Prod.swap,Prod.ext_iff,a] <;> omega

#print axioms blockedKingLead106
#print axioms deepPin106
#print axioms secondWhiteInward106
#print axioms horizontalThenSecond106
#print axioms deepOneFileLip106
end OMA.S_oeis_a225551.SolUpper106

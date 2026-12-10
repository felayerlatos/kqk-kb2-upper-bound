import U106HighClosure
import U106DeepGate
import U106ThinDock
import U106LowDeep
import U106NorthEdge

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper98 SolUpper100 SolUpper105
set_option maxHeartbeats 10000000
set_option linter.unnecessarySeqFocus false

/-- The complete one-file zone of the recut receiver. Deep f=1 is
not just the 343- and 655-board witness with g=v−1. -/
theorem oneFileClosed106 {n : ℕ} {s v j c g : ℤ}
    (size : 14≤s ∧ (n:ℤ)=2*s+3)
    (V : 3≤v ∧ v≤s-1) (J : 0≤j ∧ j≤4) (C : 3≤c ∧ c≤5)
    (G : 0≤g ∧ g≤v-1) :
    Win n (s+v-2).toNat (j,v+1) (c,v) (1,g) := by
  by_cases near : g=v-1
  · subst g
    by_cases hi : 9≤v
    · exact deepOneFileLip106 size ⟨hi,V.2⟩ J C
    · exact oneFileSmallLip106 size ⟨V.1,by omega⟩ J C
  · exact oneFileFar106 size V J ⟨C.1,by omega⟩ ⟨G.1,by omega⟩

/-- The original residual, now with the entire high branch, true
West, the adjoining West file, and all tall true-North receivers removed. -/
def innerMissing106 (t : ℕ) : Prop :=
  ∀ y : ℤ, 1≤y → y≤(t:ℤ)-5 → ∀ j c f g : ℤ,
    OnBoard (board98 t) (j,y+3) →
    3≤c → c<(board98 t:ℤ) → 1≤c-f → c-f≤4 → |j-f|≤3 →
    sw100 (board98 t) c (y+2) f g → 2≤f → (g≠0 ∨ y+2≤6) →
    (t:ℤ)-4-y≤(((t:ℤ)-2+y).toNat:ℤ)-2*g →
    Win (board98 t) ((t:ℤ)-2+y).toNat (j,y+3) (c,y+2) (f,g)

theorem rootLeftInner106 {t : ℕ} (large : 16≤t) (tail : innerMissing106 t) :
    Win (board98 t) (3*t-5) (1,1) (1,0) (at98 t (-1,0)) := by
  refine rootWestSplit105 large (highMissingClosed106 large) ?_
  intro y lo hi j c f g W C C' df df' lag pos fn pay
  let s : ℤ := (t:ℤ)-2
  let v : ℤ := y+2
  have geom : 14≤s ∧ (board98 t:ℤ)=2*s+3 := by dsimp [s,board98];omega
  have V : 3≤v ∧ v≤s-1 := by dsimp [v,s];omega
  have h : v+1=y+3 := by dsimp [v];omega
  have k : (s+v-2).toNat=((t:ℤ)-2+y).toNat := by dsimp [s,v];omega
  have gr : 0≤g ∧ g≤v-1 := ⟨pos.1.2.2.1,by have z:=pos.2.2.1;dsimp [v];omega⟩
  by_cases atWest : f=1
  · subst f
    have J : 0≤j ∧ j≤4 := ⟨W.1,by simp [abs_le] at lag;omega⟩
    have a := oneFileClosed106 geom V J ⟨C,by omega⟩ gr
    simpa only [h,k] using a
  by_cases atNorth : g=0 ∧ 7≤v
  · obtain ⟨rfl,vh⟩ := atNorth
    have a := trueNorthDeep106 geom ⟨vh,V.2⟩ (by rwa [h]) ⟨C,C'⟩ ⟨pos.1.1,df,df',lag⟩
    simpa only [h,k] using a
  have fx : 2≤f := by have z:=pos.1.1;omega
  have ny : g≠0 ∨ y+2≤6 := by dsimp [v] at atNorth;omega
  exact tail y lo hi j c f g W C C' df df' lag pos fx ny pay

#print axioms oneFileClosed106
#print axioms rootLeftInner106
end OMA.S_oeis_a225551.SolUpper106

import U105Recut
import U105Edges

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper103
open EdgeBridge (After)
set_option maxHeartbeats 7600000
set_option linter.unnecessarySeqFocus false

local macro "l105" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,sw100] at * <;> omega))

theorem recutWestEdge105 {n k : ℕ} {v j g : ℤ}
    (room : 3≤v ∧ v+2<n) (wk : 0≤j ∧ j≤3) (bk : 0≤g ∧ g≤v-1)
    (cash : v+4≤(k:ℤ)) : Win n k (j,v+1) (3,v) (0,g) := by
  let a : ℕ := (v+1).toNat
  suffices out : Win n k (v+1,j) (v,3) (g,0) by
    exact swapWin out
  by_cases acceptable : j≤2
  · let r : ℕ := (2-j).toNat
    have move : WMove n (v+1,j) (v,3) (g,0) (v+1,j) (v,1) := by
      right
      exact ⟨rfl,by l105,by l105,by l105,(0,-1),by decide,2,by decide,by l105,by intro z lo hi;l105⟩
    have after : After n (a+r) (v+1,j) (v,1) (g,0) := by
      apply westRailHead105 (by omega) bk
      intro f fl fh
      have w := westRailRaise105 (v:=v) (b:=f) (n:=n) (k:=a) (by omega)
        ⟨fl,fh⟩ (by dsimp [a];omega) r (by dsimp [r];omega)
      rwa [show 2-(r:ℤ)=j by dsimp [r];omega] at w
    have out : Win n (a+r+1) (v+1,j) (v,3) (g,0) := ⟨_,_,move,after⟩
    exact liftBudget out (by dsimp [a,r];omega)
  · have j3 : j=3 := by omega
    subst j
    have move : WMove n (v+1,3) (v,3) (g,0) (v+1,3) (v+2,1) := by
      right
      exact ⟨rfl,by l105,by l105,by l105,(1,-1),by decide,2,by decide,by l105,by intro z lo hi;l105⟩
    have out := EdgeDeadline.landOnRail (k:=a) move (by omega) (by dsimp [a];omega)
      (fun f _=>⟨by intro;dsimp [a];omega,by intro;dsimp [a];omega⟩)
    exact liftBudget out (by dsimp [a];omega)

/-- At the deep roof exit, the only remaining receiver is Black still
off true West. The new wall fixes c=3 when Black has made West. -/
theorem dropRecutNotWest105 {n : ℕ} {s i x y : ℤ}
    (size : 14≤s ∧ (n:ℤ)=2*s+3) (wo : OnBoard n (i,s+1)) (near : |i-x|≤1)
    (band : sw100 n (s+3) s x y) (depth : 1≤y ∧ y≤s-3)
    (tail : ∀ j c f g : ℤ, OnBoard n (j,y+3) → 3≤c → c<(n:ℤ) → 1≤c-f → c-f≤4 →
      |j-f|≤3 → sw100 n c (y+2) f g → f≠0 →
      s-y-2≤((s+y).toNat:ℤ)-2*g →
      Win n (s+y).toNat (j,y+3) (c,y+2) (f,g)) :
    Win n (2*s).toNat (i,s+1) (s+3,s) (x,y) := by
  refine dropRecutNorth105 size wo near band depth ?_
  intro j c f g w cl ch dl dh jn west b surplus
  by_cases onWest : f=0
  · obtain rfl := onWest
    obtain rfl := west rfl
    have out := recutWestEdge105 (n:=n) (k:=(s+y).toNat) (v:=y+2) (j:=j) (g:=g)
      (by omega) (by simp [abs_le] at jn;exact ⟨w.1,by omega⟩)
      ⟨b.1.2.2.1,by have t:=b.2.2.1;omega⟩ (by omega)
    convert out using 1 <;> simp [Prod.ext_iff] <;> omega
  · exact tail j c f g w cl ch dl dh jn b onWest surplus

#print axioms recutWestEdge105
#print axioms dropRecutNotWest105
end OMA.S_oeis_a225551.SolUpper105

import U100Port

namespace OMA.S_oeis_a225551.SolUpper101
open KnightRun Shared SolLower45 SolUpper98 SolUpper99 SolUpper100
open EdgeBridge (After)
set_option maxHeartbeats 8000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "wideGeo101" : tactic =>
  `(tactic| (simp [sw100,se100,OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] at * <;> omega))

/-- For all five near-West files use the same new queen roof.
An initial check on its diagonal is allowed; the only capturing opening
at the endpoint (5,3) is excluded before switching axes. -/
theorem fixedWestRoof101 {n : ℕ} {s x y : ℤ} (size : 14≤s ∧ 2*s+3≤n)
    (area : 1≤x ∧ x≤5 ∧ 3≤y ∧ y≤s-1)
    (safe : x<5 ∨ 4≤y) :
    Win n (2*s-1).toNat (s,s+1) (s+4,s) (x,y) := by
  let l : ℕ := (s-7).toNat
  have walk : (5:ℤ)+2+(l:ℤ)=s := by dsimp [l];omega
  have q : WMove n (s+1,s) (s,s+4) (y,x) (s+1,s) (2,6) := by
    right
    refine ⟨rfl,by wideGeo101,by wideGeo101,by wideGeo101,
      (-1,-1),by decide,(s-2).toNat,by omega,by wideGeo101,?_⟩
    intro j lo hi
    wideGeo101
  have reply {f g : ℤ} (m : BMove n (s+1,s) (2,6) (y,x) (f,g)) :
      (f,g)≠((2,6):ℤ×ℤ) ∧ se100 n 2 6 f g ∧ KAdj (y,x) (f,g) := by
    obtain ⟨on,adj,_,_,ray⟩ := m
    have off : (f,g)≠((2,6):ℤ×ℤ) := by wideGeo101
    have nx : ¬DefenseLine (2,6) (f,g) :=
      fun t => (ray.resolve_left off) (defense_attack_box t off (Or.inr (by wideGeo101)))
    exact ⟨off,by wideGeo101,adj⟩
  have alive : Attacked (s+1,s) (2,6) (y,x) ∨
      ∃ f, BMove n (s+1,s) (2,6) (y,x) f := by
    by_cases eq : y+x=8
    · exact Or.inl (defense_attack_box (by wideGeo101) (by wideGeo101) (Or.inr (by wideGeo101)))
    · have start : se100 n 2 6 y x := by wideGeo101
      obtain ⟨f,g,next⟩ := seLive100 (by omega) start
      exact Or.inr ⟨(f,g),(seReplies100 (by omega : (6:ℤ)<s) start).2 next⟩
  have d : westDockSpec100 n 5 :=
    fun _ _ _ rm i h => westDock5_100 rm i h
  have corner := westCorner5_100 (n:=n) (by omega)
  have rot : Win n (2*s-1).toNat (s+1,s) (s,s+4) (y,x) := by
    rw [show (2*s-1).toNat=(s+5).toNat+l+1 by dsimp [l];omega]
    refine ⟨_,_,q,alive,?_⟩
    rintro ⟨f,g⟩ m
    obtain ⟨nc,c,adj⟩ := reply m
    have drift : s+1≤max (f+3) (8+(l:ℤ)) := le_trans (by omega) (le_max_right ..)
    have p := westTrack100 (d:=5) size (by omega) d corner l
      (i:=s+1) (x:=f) (y:=g)
      (by rw [walk];wideGeo101) (by wideGeo101) (by wideGeo101) drift c
    exact ⟨nc,by simpa only [walk,show (5:ℤ)-3=2 by decide,show (5:ℤ)+1=6 by decide] using p⟩
  simpa [Prod.swap] using swapWin rot

theorem topWestRim101 {n s : ℕ} {x : ℤ} (big : 15≤s) (size : 2*s+3≤n)
    (edge : 1≤x ∧ x≤5) : clockBox100 n s x ((s:ℤ)-1) := by
  have p := fixedWestRoof101 (n:=n) (s:=(s:ℤ)) (x:=x) (y:=(s:ℤ)-1)
    (by omega) (by omega) (by omega)
  unfold clockBox100
  convert p using 1 <;> omega

#print axioms fixedWestRoof101
#print axioms topWestRim101
end OMA.S_oeis_a225551.SolUpper101


import U105Drop

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper103
open EdgeBridge (After)
set_option maxHeartbeats 7600000
set_option linter.unnecessarySeqFocus false

local macro "r105" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,sw100] at * <;> omega))

/-- A far queen file need not survive the first deep cut. Moving on the
new roof is unblocked by either king. The rook-like wall still excludes
capture and stalemate, including when the recut gives check. -/
theorem recutRoof105 {n k : ℕ} {i u v x y : ℤ}
    (wall : 3≤v ∧ v<n ∧ 3≤u ∧ u<n ∧ x+3<n)
    (wo : OnBoard n (i,v+1)) (near : |i-x|≤2)
    (before : sw100 n u v x y)
    (tail : ∀ c f g : ℤ, 3≤c → c<(n:ℤ) → 1≤c-f → c-f≤4 → |i-f|≤3 → (f=0 → c=3) →
      sw100 n c v f g → Win n k (i,v+1) (c,v) (f,g)) :
    Win n (k+1) (i,v+1) (u,v) (x,y) := by
  let c := max 3 (x+2)
  have cb : 3≤c ∧ c<n ∧ x+2≤c ∧ c≤x+3 := by
    have lo := before.1.1
    simp [c,max_def]
    split <;> omega
  by_cases noMove : c=u
  · have w := tail c x y cb.1 cb.2.1 (by omega) (by omega) (by r105)
        (by intro e; simp [c,e]) (by simpa only [noMove] using before)
    rw [noMove] at w
    exact liftBudget w (by omega)
  have cOn : OnBoard n (c,v) := by r105
  have noKing : (c,v)≠((i,v+1):P45) := by r105
  have noBlack : (c,v)≠((x,y):P45) := by r105
  have mv := slideRank103 (n:=n) (i:=i) (h:=v+1) (x:=x) (y:=y) (u:=u) (v:=v) (z:=c)
    cOn (by omega) (by have e:=before.2.2.1;omega) (Ne.symm noMove)
  refine ⟨_,_,mv,startSw105 (by omega) (by omega)
    ⟨before.1,by omega,before.2.2.1⟩ (Or.inl (by omega)) ?_⟩
  intro f g step nb
  have edge : f=0 → c=3 := by
    intro ef
    have ht : x+2≤3 := by r105
    exact max_eq_left ht
  exact tail c f g cb.1 cb.2.1 (by r105) (by r105) (by r105) edge nb

/-- After the long drop and this recut, the receiver no longer has
a far queen column. The reserve is unreset and includes both queen
turns. On every reply its north credit k−2g is at least s−v. -/
theorem dropRecutNorth105 {n : ℕ} {s i x y : ℤ}
    (size : 14≤s ∧ (n:ℤ)=2*s+3) (wo : OnBoard n (i,s+1)) (near : |i-x|≤1)
    (band : sw100 n (s+3) s x y) (depth : 1≤y ∧ y≤s-3)
    (tail : ∀ j c f g : ℤ, OnBoard n (j,y+3) → 3≤c → c<(n:ℤ) → 1≤c-f → c-f≤4 →
      |j-f|≤3 → (f=0 → c=3) → sw100 n c (y+2) f g →
      s-y-2≤((s+y).toNat:ℤ)-2*g →
      Win n (s+y).toNat (j,y+3) (c,y+2) (f,g)) :
    Win n (2*s).toNat (i,s+1) (s+3,s) (x,y) := by
  refine dropNorth105 (by omega) wo near band depth ?_
  intro j f g w close newer
  rw [show (s+y+1).toNat=(s+y).toNat+1 by omega]
  have fBound : f+3<(n:ℤ) := by
    have e := newer.2.1
    omega
  rw [show y+3=y+2+1 by omega] at w ⊢
  apply recutRoof105 (by omega) w close newer
  intro c B C cl ch fl fh h edge nb
  have r : C≤y+1 := by
    have e := nb.2.2.1
    omega
  rw [show y+2+1=y+3 by omega]
  exact tail j c B C (by convert w using 1 <;> simp [Prod.ext_iff] <;> omega) cl ch fl fh h edge nb (by omega)

#print axioms recutRoof105
#print axioms dropRecutNorth105
end OMA.S_oeis_a225551.SolUpper105

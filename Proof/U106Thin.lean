import U105Root

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolLower45 SolUpper100 SolUpper103 SolUpper105
open EdgeBridge (After)
set_option maxHeartbeats 9500000
set_option linter.unnecessarySeqFocus false

local macro "thin106" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,sw100] at * <;> omega))

theorem twoRankLive106 {n : ℕ} {u x y : ℤ} (room : 3≤u ∧ u<n)
    (here : sw100 n u 2 x y) :
    ∃ f g, KAdj (x,y) (f,g) ∧ sw100 n u 2 f g := by
  by_cases Y : y=0
  · by_cases R : x=u-1
    · exact ⟨x-1,1,by thin106⟩
    · exact ⟨x,1,by thin106⟩
  · by_cases R : x=u-2
    · exact ⟨x-1,1,by thin106⟩
    · exact ⟨x,0,by thin106⟩

/-- Either the king is above the two-rank strip, or beyond its queen
file. In both cases neither true-wall ray is blocked by White. -/
theorem thinReplies106 {n : ℕ} {u i h x y f g : ℤ}
    (kingClear : u<i ∨ 2<h)
    (old : OnBoard n (x,y) ∧ x<u ∧ y<2) (noHead : x≤u-2 ∨ y=0) :
    BMove n (i,h) (u,2) (x,y) (f,g) ↔
      KAdj (x,y) (f,g) ∧ sw100 n u 2 f g := by
  constructor
  · rintro ⟨ob,adj,_,_,safe⟩
    have nq : (f,g)≠((u,2):P45) := by thin106
    have ray : ¬DefenseLine (u,2) (f,g) := fun e =>
      (safe.resolve_left nq) (defense_attack_box e nq (by
        rcases kingClear with a|a
        · exact Or.inl (by thin106)
        · exact Or.inr (by thin106)))
    exact ⟨adj,by thin106⟩
  · rintro ⟨adj,b⟩
    exact ⟨b.1,adj,by thin106,by thin106,
      Or.inr (centre_not_attacked (by thin106))⟩

theorem thinAfter106 {n k : ℕ} {u i h x y : ℤ}
    (room : 3≤u ∧ u<n) (kingClear : u<i ∨ 2<h)
    (old : OnBoard n (x,y) ∧ x<u ∧ y<2) (noHead : x≤u-2 ∨ y=0)
    (tail : ∀ f g, sw100 n u 2 f g → Win n k (i,h) (u,2) (f,g)) :
    After n k (i,h) (u,2) (x,y) := by
  have live : Attacked (i,h) (u,2) (x,y) ∨
      ∃ f : P45, BMove n (i,h) (u,2) (x,y) f := by
    by_cases d : x-y=u-2
    · have out : (u<i ∧ x<i) ∨ (2<h ∧ y<h) := by
        rcases kingClear with a|a
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      exact Or.inl (defense_attack_box (by thin106) (by thin106) out)
    · obtain ⟨f,g,adj,b⟩ := twoRankLive106 room ⟨old.1,old.2.1,old.2.2,d⟩
      exact Or.inr ⟨(f,g),(thinReplies106 kingClear old noHead).2 ⟨adj,b⟩⟩
  refine ⟨live,?_⟩
  rintro ⟨f,g⟩ bm
  have next := ((thinReplies106 kingClear old noHead).1 bm).2
  exact ⟨by thin106,tail f g next⟩

/-- Catch the lateral file while holding the old queen wall.
The number of royal steps is bounded by i−1, not by i plus depth. -/
theorem thinChase106 {n k : ℕ} {u : ℤ} (room : 3≤u ∧ u<n)
    (dock : ∀ i x y, OnBoard n (i,3) → |i-x|≤1 →
      sw100 n u 2 x y → Win n k (i,3) (u,2) (x,y))
    (fuel : ℕ) {i x y : ℤ} (wo : OnBoard n (i,3)) (lead : x≤i)
    (clock : i≤(fuel:ℤ)+1) (band : sw100 n u 2 x y) :
    Win n (k+fuel) (i,3) (u,2) (x,y) := by
  induction fuel generalizing i x y with
  | zero =>
    exact liftBudget (dock i x y wo (by thin106) band) (by omega)
  | succ r ih =>
    by_cases atDock : i≤x+1
    · exact liftBudget (dock i x y wo (by thin106) band) (by omega)
    let j := i-1
    have place : OnBoard n (j,3) := by dsimp [j];thin106
    have mv : WMove n (i,3) (u,2) (x,y) (j,3) (u,2) := by
      left
      dsimp [j]
      thin106
    have above : (2:ℤ)<3 := by decide
    refine ⟨_,_,mv,?_⟩
    obtain ⟨F,G,ex⟩ := twoRankLive106 room band
    refine ⟨Or.inr ⟨(F,G),(swReplies100 above band).2 ex⟩,?_⟩
    rintro ⟨f,g⟩ bm
    obtain ⟨d,b⟩ := (swReplies100 above band).1 bm
    exact ⟨by thin106,ih place (by dsimp [j];thin106) (by dsimp [j];omega) b⟩

/-- Raising or lowering the perpendicular king coordinate costs
at most three turns; its horizontal coordinate is retained. -/
theorem thinKingRank106 {n k : ℕ} {u : ℤ}
    (room : 3≤u ∧ u+1<n ∧ 4<n)
    (tail : ∀ x y, sw100 n u 2 x y → Win n k (u+1,3) (u,2) (x,y))
    (fuel : ℕ) {h x y : ℤ} (height : 0≤h ∧ h≤4 ∧ |h-3|≤(fuel:ℤ))
    (band : sw100 n u 2 x y) :
    Win n (k+fuel) (u+1,h) (u,2) (x,y) := by
  induction fuel generalizing h x y with
  | zero =>
    have a : h=3 := by thin106
    subst h
    exact liftBudget (tail x y band) (by omega)
  | succ j ih =>
    by_cases here : h=3
    · subst h
      exact liftBudget (tail x y band) (by omega)
    let jh : ℤ := if h<3 then h+1 else h-1
    have H : 0≤jh ∧ jh≤4 ∧ |jh-3|≤(j:ℤ) := by
      dsimp [jh]
      split <;> thin106
    have mv : WMove n (u+1,h) (u,2) (x,y) (u+1,jh) (u,2) := by
      left
      dsimp [jh]
      split <;> thin106
    exact ⟨_,_,mv,thinAfter106 (by omega) (Or.inl (by omega))
      ⟨band.1,band.2.1,band.2.2.1⟩ (by thin106)
      (fun f g nb=>ih H nb)⟩

/-- True West becomes rank zero. A distant interior seat f=1,
g≤v−2 enters the same two-rank receiver. No fictitious end is used.
This theorem still requires a covered dock (a separate small problem). -/
theorem thinWestFar106 {n k : ℕ} {v j c g : ℤ}
    (room : 3≤v ∧ v+1<n ∧ 5<n ∧ 3≤c ∧ c<n)
    (w : 0≤j ∧ j≤4) (b : 0≤g ∧ g≤v-2)
    (dock : ∀ i x y, OnBoard n (i,3) → |i-x|≤1 →
      sw100 n v 2 x y → Win n k (i,3) (v,2) (x,y)) :
    Win n (k+v.toNat+4) (j,v+1) (c,v) (1,g) := by
  have mv : WMove n (v+1,j) (v,c) (g,1) (v+1,j) (v,2) := by
    right
    refine ⟨rfl,by thin106,by thin106,by thin106,(0,-1),by decide,(c-2).toNat,by omega,
      by thin106,?_⟩
    intro r l h
    thin106
  have tails : After n (k+v.toNat+3) (v+1,j) (v,2) (g,1) := by
    apply thinAfter106 (by omega) (Or.inl (by omega))
      ⟨by thin106,by omega,by omega⟩ (Or.inl b.2)
    intro x y near
    refine thinKingRank106 (by omega) (fun f F nb=>?_) 3 (by thin106) near
    exact thinChase106 (by omega) dock v.toNat (by thin106) (by have dx:=nb.2.1;omega) (by omega) nb
  have w : Win n ((k+v.toNat+3)+1) (v+1,j) (v,c) (g,1) := ⟨_,_,mv,tails⟩
  exact swapWin w

#print axioms twoRankLive106
#print axioms thinChase106
#print axioms thinKingRank106
#print axioms thinWestFar106
end OMA.S_oeis_a225551.SolUpper106

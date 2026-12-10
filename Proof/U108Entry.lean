import U108Hook
import U103Wall

namespace OMA.S_oeis_a225551.SolUpper108
open KnightRun Shared SolUpper100 SolUpper103
set_option maxHeartbeats 10500000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

private theorem vertical108 {n : ℕ} {i h c r x y u : ℤ}
    (room : OnBoard n (c,u)) (up : u<r ∧ r<h) (split : c≠x) :
    WMove n (i,h) (c,r) (x,y) (i,h) (c,u) := by
  right
  refine ⟨rfl,room,by simp [Prod.ext_iff];omega,
    by simp [Prod.ext_iff];omega,(0,-1),by decide,(r-u).toNat,by omega,?_,?_⟩
  · simp [Prod.ext_iff];omega
  · intro j lo hi
    simp [Prod.ext_iff];omega

theorem directHook108 {n M k : ℕ} {S i h c r x y : ℤ}
    (m : Bool) (room : railRoom108 n M S i h)
    (interior : 1≤x ∧ 1≤y ∧ x+y≤S)
    (file : c=(hookQueen108 m x y).1)
    (depth : (hookQueen108 m x y).2<r ∧ r<h)
    (cash : hookClock108 m x y+M+1≤(k:ℤ)) :
    Win n k (i,h) (c,r) (x,y) := by
  have bigger := room.2.2.2.1
  have set : WMove n (i,h) (c,r) (x,y) (i,h) (hookQueen108 m x y) := by
    cases m
    · simp [hookQueen108] at file depth ⊢
      subst c
      exact vertical108 (by simp [OnBoard];omega) depth (by omega)
    · simp [hookQueen108] at file depth ⊢
      subst c
      exact vertical108 (by simp [OnBoard];omega) depth (by omega)
  exact hookWin108 m room interior set cash

/-- Uniform entry from files f+1..f+4. At the two outer files
the first queen move cuts one rank above Black. On each possible
reply the exact resulting alignment chooses the next hook. -/
theorem enterHooks108 {n M k : ℕ} {i h c r x y : ℤ}
    (room : railRoom108 n M (x+y+1) i h)
    (geo : 2≤x ∧ 2≤y ∧ 1≤c-x ∧ c-x≤4 ∧ y+3≤r ∧ r<h ∧ x+y+5<i+h)
    (cash : x+2*y+M+4≤(k:ℤ) ∧ 2*x+y+M+4≤(k:ℤ)) :
    Win n k (i,h) (c,r) (x,y) := by
  rcases geo with ⟨x0,y0,lo,hi,r0,h0,far⟩
  by_cases a : c=x+1
  · exact directHook108 true room ⟨by omega,by omega,by omega⟩ (by simp [hookQueen108,a])
      (by simp [hookQueen108];omega) (by simp [hookClock108];omega)
  by_cases b : c=x+2
  · exact directHook108 false room ⟨by omega,by omega,by omega⟩ (by simp [hookQueen108,b])
      (by simp [hookQueen108];omega) (by simp [hookClock108];omega)
  have cb : c=x+3 ∨ c=x+4 := by omega
  have ⟨W,I,H,space,outer,iM,hM,Si,Sh⟩ := room
  have on : OnBoard n (c,y+1) := by simp [OnBoard];omega
  have wm : WMove n (i,h) (c,r) (x,y) (i,h) (c,y+1) :=
    vertical108 on (by omega) (by omega)
  have p : sw100 n c (y+1) x y := ⟨by simp [OnBoard];omega,by omega,by omega,by omega⟩
  have spec := fun f g => sumReplies108 (i:=i) (h:=h) (f:=f) (g:=g) (by omega) p
  have live : BMove n (i,h) (c,y+1) (x,y) (x-1,y) := (spec (x-1) y).2
    ⟨by simp [KAdj,abs_le,ne_eq,Prod.ext_iff];omega,
      ⟨by simp [OnBoard];omega,by omega,by omega,by omega⟩⟩
  rw [show k=k-1+1 by omega]
  refine ⟨_,_,wm,Or.inr ⟨(x-1,y),live⟩,?_⟩
  rintro ⟨f,g⟩ legal
  obtain ⟨adj,B⟩ := (spec f g).1 legal
  have gg := B.2.2.1
  simp [KAdj,abs_le,ne_eq,Prod.ext_iff] at adj
  have bound : 1≤f ∧ 1≤g ∧ f+g≤x+y+1 := by omega
  refine ⟨by simp [Prod.ext_iff];omega,?_⟩
  by_cases down : g=y-1
  · have target : OnBoard n (f+1,y+1) := by simp [OnBoard];omega
    have slide := slideRank103 (i:=i) (h:=h) (u:=c) (x:=f) (y:=g) target
      (by omega) (by omega) (by omega)
    have eq : g+2=y+1 := by omega
    exact hookWin108 true room bound (by simpa [hookQueen108,eq] using slide)
      (by simp [hookClock108];omega)
  by_cases shift : f+2=c
  · have gy : g=y := by omega
    have target : OnBoard n (f+1,g+2) := by simp [OnBoard];omega
    have qp : KAdj (c,y+1) (f+1,g+2) := by simp [KAdj,abs_le,ne_eq,Prod.ext_iff,gy,shift];omega
    have slide := queenUnit108 (w:=(i,h)) (b:=(f,g)) target qp
      (by simp [Prod.ext_iff];omega) (by simp [Prod.ext_iff])
    exact hookWin108 true room bound (by simpa [hookQueen108] using slide)
      (by simp [hookClock108];omega)
  have gy : g=y := by omega
  have target : OnBoard n (f+2,y+1) := by simp [OnBoard];omega
  have slide := slideRank103 (i:=i) (h:=h) (u:=c) (x:=f) (y:=g) target
    (by omega) (by omega) (by omega)
  exact hookWin108 false room bound (by simpa [hookQueen108,gy] using slide)
    (by simp [hookClock108];omega)

theorem balancedTime108 {a : ℕ} (big : 4≤a) :
    Win (8*a+7) (5*a+4) ((a:ℤ),2*(a:ℤ)+3) ((a:ℤ)+2,2*(a:ℤ)+2) ((a:ℤ),(a:ℤ)) := by
  refine directHook108 (M:=2*a+3) (S:=2*(a:ℤ)) false ?_
    ⟨by omega,by omega,by omega⟩ (by simp [hookQueen108])
    (by simp [hookQueen108];omega) (by simp [hookClock108];omega)
  unfold railRoom108
  simp [OnBoard]
  omega

theorem balancedClosed108 {a : ℕ} (big : 4≤a) :
    Win (8*a+7) (6*a+2) ((a:ℤ),2*(a:ℤ)+3) ((a:ℤ)+2,2*(a:ℤ)+2) ((a:ℤ),(a:ℤ)) :=
  liftBudget (balancedTime108 big) (by omega)

/-- A whole ring around the actual width obstruction. In particular
this covers every Black reply of all four formerly unproved real
343/655 re-cuts, without fixing the end at West. -/
theorem westBand108 {a : ℕ} {j c f g : ℤ} (big : 11≤a)
    (J : (a:ℤ)-2≤j ∧ j≤(a:ℤ)+2)
    (F : (a:ℤ)-2≤f ∧ f≤(a:ℤ)+2)
    (G : (a:ℤ)-2≤g ∧ g≤(a:ℤ)+2)
    (C : 1≤c-f ∧ c-f≤4) :
    Win (8*a+7) (6*a+2) (j,2*(a:ℤ)+3) (c,2*(a:ℤ)+2) (f,g) := by
  refine enterHooks108 (M:=2*a+3) ?_ ?_ ?_
  · unfold railRoom108
    simp [OnBoard]
    omega
  · omega
  · omega

#print axioms directHook108
#print axioms enterHooks108
#print axioms balancedTime108
#print axioms balancedClosed108
#print axioms westBand108
end OMA.S_oeis_a225551.SolUpper108

import U102Pair

namespace OMA.S_oeis_a225551.SolUpper103
open KnightRun Shared SolUpper100 SolUpper102
open EdgeBridge (After)
set_option maxHeartbeats 4600000
set_option linter.unnecessarySeqFocus false

local macro "geo103" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,DefenseLine,Prod.ext_iff] at * <;> omega))

/-- Vertical and horizontal segments above Black have no hidden blocker.
The unobstructed side of the rank, not the extent of a local window, matters. -/
theorem slideRank103 {n : ℕ} {i h u v x y z : ℤ}
    (board : OnBoard n (z,v)) (above : v<h) (below : y<v) (different : u≠z) :
    WMove n (i,h) (u,v) (x,y) (i,h) (z,v) := by
  right
  refine ⟨rfl,board,by geo103,by geo103,?_⟩
  by_cases p : u<z
  · refine ⟨(1,0),by decide,(z-u).toNat,by omega,by geo103,?_⟩
    intro j a b
    geo103
  · refine ⟨(-1,0),by decide,(u-z).toNat,by omega,by geo103,?_⟩
    intro j a b
    geo103

/-- One-rank downward slide with the white king still above the old roof. -/
theorem slideDown103 {n : ℕ} {i h u v x y : ℤ}
    (board : OnBoard n (u,v-1)) (above : v<h) (below : y<v-1) :
    WMove n (i,h) (u,v) (x,y) (i,h) (u,v-1) := by
  right
  exact ⟨rfl,board,by geo103,by geo103,(0,-1),by decide,1,by decide,
    by geo103,by intro j a b;omega⟩

theorem deepWallAfter103 {n k : ℕ} {i h u v x y : ℤ}
    (board : OnBoard n (u,v)) (black : OnBoard n (x,y))
    (tall : 3≤v) (above : v<h) (below : y+2≤v) (lane : u≠x)
    (tail : ∀ f g, OnBoard n (f,g) → KAdj (x,y) (f,g) →
      ((x<u ∧ f<u) ∨ (u<x ∧ u<f)) → Win n k (i,h) (u,v) (f,g)) :
    After n k (i,h) (u,v) (x,y) := by
  have safeReply {f g} (on : OnBoard n (f,g)) (close : KAdj (x,y) (f,g))
      (off : ¬DefenseLine (u,v) (f,g)) : BMove n (i,h) (u,v) (x,y) (f,g) :=
    ⟨on,close,by geo103,by geo103,Or.inr (centre_not_attacked off)⟩
  refine ⟨?_,?_⟩
  · by_cases hi : ¬DefenseLine (u,v) (x,y+1)
    · exact Or.inr ⟨_,safeReply (by geo103) (by geo103) hi⟩
    by_cases yy : 1≤y
    · exact Or.inr ⟨(x,y-1),safeReply (by geo103) (by geo103) (by geo103)⟩
    by_cases dir : x<u
    · exact Or.inr ⟨(x+1,y+1),safeReply (by geo103) (by geo103) (by geo103)⟩
    · exact Or.inr ⟨(x-1,y+1),safeReply (by geo103) (by geo103) (by geo103)⟩
  · rintro ⟨f,g⟩ bm
    obtain ⟨on,adj,_,_,escape⟩ := bm
    have neq : (f,g)≠((u,v):ℤ×ℤ) := by geo103
    have nr : ¬DefenseLine (u,v) (f,g) := fun ray =>
      (escape.resolve_left neq) (defense_attack_box ray neq (Or.inr (by geo103)))
    exact ⟨neq,tail f g on adj (by geo103)⟩

/-- Recut against horizontal flight, then lower the queen and match the
lowered roof with the king. The rank gap may be arbitrary.
If the forward file is the true edge, the recut need not be played. -/
theorem recutStep103 {n k : ℕ} {a i u x y : ℤ}
    (White : OnBoard n (i,a+2)) (Queen : OnBoard n (u,a+1))
    (Black : OnBoard n (x,y)) (nonFile : u≠x) (deep : y≤a-4)
    (neark : |i-x|≤5)
    (tail : ∀ j c f g, OnBoard n (j,a+1) → OnBoard n (c,a) →
      OnBoard n (f,g) → c≠f → g≤a-1 → |j-f|≤5 →
      |x-f|≤3 → |i-j|≤1 → ((i≤x → f≤x) ∧ (x<i → x≤f)) → Win n k (j,a+1) (c,a) (f,g)) :
    Win n (k+3) (i,a+2) (u,a+1) (x,y) := by
  classical
  let d := if i≤x then x+1 else x-1
  let c := if OnBoard n (d,a+1) then d else u
  have cBoard : OnBoard n (c,a+1) := by
    dsimp [c]
    split <;> assumption
  have cFile : c≠x := by
    unfold c
    split
    · dsimp [d];split <;> omega
    · exact nonFile
  have onside (f : ℤ) (bd : OnBoard n (f,0))
      (side : (x<c ∧ f<c) ∨ (c<x ∧ c<f)) :
      (i≤x → f≤x) ∧ (x<i → x≤f) := by
    by_cases existsFile : OnBoard n (d,a+1)
    · simp only [c,if_pos existsFile] at side
      dsimp [d] at side
      split at side <;> omega
    · dsimp [d] at existsFile
      split at existsFile <;> geo103
  have lowering {f g : ℤ}
      (ob : OnBoard n (f,g)) (dy : g≤y+1) (dx : |x-f|≤1)
      (side : (x<c ∧ f<c) ∨ (c<x ∧ c<f)) :
      Win n (k+2) (i,a+2) (c,a+1) (f,g) := by
    have nc : OnBoard n (c,a) := by geo103
    have qm : WMove n (i,a+2) (c,a+1) (f,g) (i,a+2) (c,a) := by
      have t := slideDown103 (i:=i) (h:=a+2) (u:=c) (v:=a+1) (x:=f) (y:=g)
        (by geo103) (by omega) (by omega)
      simpa using t
    refine ⟨_,_,qm,deepWallAfter103 nc ob (by geo103) (by omega) (by omega) (by omega) ?_⟩
    intro F G new adj bside
    have near2 : |x-F|≤2 := by geo103
    have zone := onside F (by geo103) (by omega)
    have hom : |i-F|≤5 := by geo103
    let j := pressFile100 i F
    have jbounds : min i F≤j ∧ j≤max i F ∧ i-1≤j ∧ j≤i+1 ∧ |j-F|≤4 := by
      simp [j,pressFile100,max_def,min_def]
      split <;> split <;> simp [abs_le] at * <;> omega
    have jlo : 0≤min i F := le_min White.1 new.1
    have jhi : max i F<(n:ℤ) := max_lt White.2.1 new.2.1
    have jo : OnBoard n (j,a+1) := by geo103
    have winKing : WMove n (i,a+2) (c,a) (F,G) (j,a+1) (c,a) := by
      left
      geo103
    refine ⟨_,_,winKing,deepWallAfter103 nc new (by geo103) (by omega) (by geo103) (by omega) ?_⟩
    intro f' g' next adj' side'
    have sideFinal : (x<c ∧ f'<c) ∨ (c<x ∧ c<f') := by omega
    exact tail j c f' g' jo nc next (by omega) (by geo103) (by geo103) (by geo103)
      (by geo103) (onside f' (by geo103) sideFinal)
  by_cases still : u=c
  · have win := lowering Black (by omega) (by simp) (by omega)
    rw [←still] at win
    exact liftBudget win (by omega)
  · have move := slideRank103 (i:=i) (h:=a+2) (u:=u) (x:=x) (y:=y) cBoard (by omega) (by omega) still
    exact ⟨_,_,move,deepWallAfter103 cBoard Black (by geo103) (by omega) (by omega) cFile
      (fun f g on adj side => lowering on (by geo103) (by geo103) side)⟩

#print axioms deepWallAfter103
#print axioms recutStep103
end OMA.S_oeis_a225551.SolUpper103

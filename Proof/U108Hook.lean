import U106NorthEdge

namespace OMA.S_oeis_a225551.SolUpper108
open KnightRun Shared SolUpper100 SolUpper106
set_option maxHeartbeats 9000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-- It is sufficient that the white king lies beyond the sum of the
queen's coordinates. It need not be above the old horizontal wall. -/
theorem sumReplies108 {n : ℕ} {i h u v x y f g : ℤ}
    (outside : u+v<i+h) (old : sw100 n u v x y) :
    BMove n (i,h) (u,v) (x,y) (f,g) ↔ KAdj (x,y) (f,g) ∧ sw100 n u v f g := by
  constructor
  · rintro ⟨on,adj,_,_,safe⟩
    have close := adj
    simp [KAdj,abs_le,Prod.ext_iff] at close
    obtain ⟨ob,bx,by0,dg⟩ := old
    have ne : (f,g)≠(u,v) := by simp [Prod.ext_iff];omega
    have nr : ¬DefenseLine (u,v) (f,g) := fun ray =>
      (safe.resolve_left ne) (defense_attack_box ray ne (by dsimp;omega))
    refine ⟨adj,on,?_,?_,?_⟩ <;> (simp [DefenseLine] at nr;omega)
  · rintro ⟨adj,on,bx,by0,dg⟩
    refine ⟨on,adj,?_,?_,Or.inr (centre_not_attacked ?_)⟩
    all_goals simp [KAdj,abs_le,Prod.ext_iff,DefenseLine] <;> omega

def hookQueen108 (m : Bool) (x y : ℤ) : ℤ × ℤ :=
  if m then (x+1,y+2) else (x+2,y+1)

def hookClock108 (m : Bool) (x y : ℤ) : ℤ :=
  if m then 2*x+y else x+2*y

def hookMenu108 (m : Bool) (x y f g : ℤ) : Prop :=
  if m then (f=x-1 ∧ g=y+1) ∨ (f=x ∧ g=y-1) ∨ (f=x-1 ∧ g=y-1)
  else (f=x+1 ∧ g=y-1) ∨ (f=x-1 ∧ g=y) ∨ (f=x-1 ∧ g=y-1)

def railRoom108 (n M : ℕ) (S i h : ℤ) : Prop :=
  OnBoard n (i,h) ∧ 4≤i ∧ 4≤h ∧ S+3<n ∧ S+3<i+h ∧
  i≤M ∧ h≤M ∧ S-i≤M ∧ S-h≤M

theorem hookReplies108 {n : ℕ} {i h x y f g : ℤ}
    (m : Bool) (old : OnBoard n (x,y)) (outside : x+y+3<i+h) :
    BMove n (i,h) (hookQueen108 m x y) (x,y) (f,g) ↔
    OnBoard n (f,g) ∧ hookMenu108 m x y f g := by
  cases m
  · change BMove n (i,h) (x+2,y+1) (x,y) (f,g) ↔ _
    have E : BMove n (i,h) (x+2,y+1) (x,y) (f,g) ↔
        KAdj (x,y) (f,g) ∧ sw100 n (x+2) (y+1) f g :=
      sumReplies108 (by omega) ⟨old,by omega,by omega,by omega⟩
    rw [E]
    constructor
    · rintro ⟨adj,on,fx,gy,off⟩
      refine ⟨on,?_⟩
      simp only [hookMenu108,Bool.false_eq_true,if_false]
      simp only [KAdj,ne_eq,Prod.ext_iff,abs_le] at adj
      omega
    · rintro ⟨on,pat⟩
      simp only [hookMenu108,Bool.false_eq_true,if_false] at pat
      refine ⟨?_,on,by omega,by omega,by omega⟩
      simp only [KAdj,ne_eq,Prod.ext_iff,abs_le]
      omega
  · change BMove n (i,h) (x+1,y+2) (x,y) (f,g) ↔ _
    have E : BMove n (i,h) (x+1,y+2) (x,y) (f,g) ↔
        KAdj (x,y) (f,g) ∧ sw100 n (x+1) (y+2) f g :=
      sumReplies108 (by omega) ⟨old,by omega,by omega,by omega⟩
    rw [E]
    constructor
    · rintro ⟨adj,on,fx,gy,off⟩
      refine ⟨on,?_⟩
      simp only [hookMenu108,if_true]
      simp only [KAdj,ne_eq,Prod.ext_iff,abs_le] at adj
      omega
    · rintro ⟨on,pat⟩
      simp only [hookMenu108,if_true] at pat
      refine ⟨?_,on,by omega,by omega,by omega⟩
      simp only [KAdj,ne_eq,Prod.ext_iff,abs_le]
      omega

theorem eachHook108 {x y f g : ℤ} {m : Bool} (move : hookMenu108 m x y f g) :
    f+g≤x+y ∧ hookClock108 m f g+1≤hookClock108 m x y := by
  cases m <;> simp [hookMenu108,hookClock108] at * <;> omega

theorem queenUnit108 {n : ℕ} {w q b z : ℤ × ℤ}
    (on : OnBoard n z) (qz : KAdj q z) (nw : z≠w) (nb : z≠b) :
    WMove n w q b w z := by
  rcases q with ⟨u,v⟩
  rcases z with ⟨c,r⟩
  right
  refine ⟨rfl,on,nw,nb,(c-u,r-v),?_,1,by decide,?_,?_⟩
  · simp [KAdj,abs_le,Prod.ext_iff] at qz
    simp [dirs,Prod.ext_iff]
    omega
  · simp [Prod.ext_iff]
  · intro j p l
    omega

private theorem northRail108 {n M k : ℕ} {S i h c v f : ℤ}
    (room : railRoom108 n M S i h) (Q : OnBoard n (c,v))
    (geo : 2≤v ∧ v≤3 ∧ 0≤f ∧ f+2≤c+v-1 ∧ 3≤c+v-1 ∧ c+v≤S+3)
    (cash : M+1≤k) : Win n k (i,h) (c,v) (f,0) := by
  rcases room with ⟨W,Hi,Hh,L,outer,iM,hM,Si,Sh⟩
  rcases geo with ⟨vlo,vhi,ff,d,rail,s⟩
  exact liftBudget (angledRealNorth106 (k:=M) W Q
    ⟨vlo,by omega,ff,d,rail,by omega⟩ ⟨by omega,iM,by omega⟩) cash

private theorem westRail108 {n M k : ℕ} {S i h c v g : ℤ}
    (room : railRoom108 n M S i h) (Q : OnBoard n (c,v))
    (geo : 2≤c ∧ c≤3 ∧ 0≤g ∧ g+2≤c+v-1 ∧ 3≤c+v-1 ∧ c+v≤S+3)
    (cash : M+1≤k) : Win n k (i,h) (c,v) (0,g) := by
  have flip : railRoom108 n M S h i := by
    rcases room with ⟨W,Hi,Hh,L,outer,iM,hM,Si,Sh⟩
    exact ⟨⟨W.2.2.1,W.2.2.2,W.1,W.2.1⟩,Hh,Hi,L,by omega,hM,iM,Sh,Si⟩
  have q : OnBoard n (v,c) := ⟨Q.2.2.1,Q.2.2.2,Q.1,Q.2.1⟩
  have a := northRail108 flip q (by rcases geo with ⟨b,d,e,f,g,h⟩;exact
    ⟨b,d,e,by omega,by omega,by omega⟩) cash
  exact swapWin a

/-- Fix the white king, translate the hook by the actual Black king
step and stop immediately at either true edge. Every legal response
drops the same weighted distance before choosing the terminal edge. -/
theorem hookWin108 {n M k : ℕ} {S i h c v x y : ℤ}
    (m : Bool) (room : railRoom108 n M S i h)
    (interior : 1≤x ∧ 1≤y ∧ x+y≤S)
    (now : WMove n (i,h) (c,v) (x,y) (i,h) (hookQueen108 m x y))
    (cash : hookClock108 m x y+M+1≤(k:ℤ)) :
    Win n k (i,h) (c,v) (x,y) := by
  induction k generalizing c v x y with
  | zero =>
    have a := room.2.2.2.2.2.1
    have b := room.2.1
    cases m <;> simp [hookClock108] at cash <;> omega
  | succ k ih =>
    have ⟨W,Hi,Hh,L,outer,iM,hM,Si,Sh⟩ := room
    have Q : OnBoard n (hookQueen108 m x y) := by
      cases m <;> simp [OnBoard,hookQueen108] <;> omega
    have old : OnBoard n (x,y) := by simp [OnBoard];omega
    have spec := fun f g => hookReplies108 (i:=i) (h:=h) (f:=f) (g:=g) m old (by omega)
    have live : ∃ b, BMove n (i,h) (hookQueen108 m x y) (x,y) b := by
      cases m
      · exact ⟨(x-1,y),(spec (x-1) y).2 ⟨by simp [OnBoard];omega,by simp [hookMenu108]⟩⟩
      · exact ⟨(x,y-1),(spec x (y-1)).2 ⟨by simp [OnBoard];omega,by simp [hookMenu108]⟩⟩
    refine ⟨_,_,now,Or.inr live,?_⟩
    rintro ⟨f,g⟩ legal
    obtain ⟨board,menu⟩ := (spec f g).1 legal
    have ⟨nest,small⟩ := eachHook108 menu
    have paid : hookClock108 m f g+M+1≤(k:ℤ) := by omega
    have orig := legal.2.1
    have step : f≤x+1 ∧ x≤f+1 ∧ g≤y+1 ∧ y≤g+1 := by
      simp [KAdj,abs_le,Prod.ext_iff] at orig
      omega
    have nonneg : 0≤f ∧ 0≤g := ⟨board.1,board.2.2.1⟩
    have ne : (f,g)≠hookQueen108 m x y := by
      cases m <;> simp [hookMenu108] at menu <;> simp [hookQueen108,Prod.ext_iff] <;> omega
    refine ⟨ne,?_⟩
    have endcash : M+1≤k := by cases m <;> simp [hookClock108] at paid <;> omega
    by_cases north : g=0
    · subst g
      cases m
      · exact northRail108 room Q (by simp [hookQueen108] at Q ⊢;omega) endcash
      · exact northRail108 room Q (by simp [hookQueen108] at Q ⊢;omega) endcash
    by_cases west : f=0
    · subst f
      cases m
      · exact westRail108 room Q (by simp [hookQueen108] at Q ⊢;omega) endcash
      · exact westRail108 room Q (by simp [hookQueen108] at Q ⊢;omega) endcash
    have nw : hookQueen108 m f g≠(i,h) := by
      cases m <;> simp [hookQueen108,Prod.ext_iff] <;> omega
    have nb : hookQueen108 m f g≠(f,g) := by
      cases m <;> simp [hookQueen108,Prod.ext_iff]
    have ob : OnBoard n (hookQueen108 m f g) := by
      cases m <;> simp [OnBoard,hookQueen108] <;> omega
    have adj : KAdj (hookQueen108 m x y) (hookQueen108 m f g) := by
      cases m <;> simp [KAdj,abs_le,Prod.ext_iff,hookQueen108] at orig ⊢ <;> exact orig
    have win := queenUnit108 ob adj nw nb
    exact ih ⟨by omega,by omega,by omega⟩ win paid

#print axioms sumReplies108
#print axioms hookReplies108
#print axioms eachHook108
#print axioms hookWin108
end OMA.S_oeis_a225551.SolUpper108

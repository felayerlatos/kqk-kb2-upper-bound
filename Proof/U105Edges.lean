import U105Walk

namespace OMA.S_oeis_a225551.SolUpper105
open KnightRun Shared SolUpper98 SolUpper100 SolUpper103
open EdgeBridge (After)
set_option maxHeartbeats 9400000
set_option linter.unnecessarySeqFocus false

local macro "e105" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,DefenseLine,abs_le,Prod.ext_iff,board98] at * <;> omega))

/-- When Black has touched true North, use a real rail. When Black
fills the old right-hand corner, the diagonal reaches the actual
far rank-zero file, not the artificial box edge. -/
theorem northEdge105 {t : ℕ} {i x : ℤ} (big : 16≤t)
    (white : OnBoard (board98 t) (i,(t:ℤ)-1)) (near : |i-x|≤1)
    (black : 0≤x ∧ x≤t) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,0) := by
  let n := board98 t
  let v : ℤ := if x<t then (t:ℤ)+1 else (n:ℤ)-1
  have room : 3≤v ∧ v<n ∧ x+2≤v := by dsimp [v,n];split <;> e105
  have bill : 2*t-4=(2*t-5)+1 := by omega
  have mv : WMove n (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (x,0) (i,(t:ℤ)-1) (v,1) := by
    unfold v
    split
    · right
      refine ⟨rfl,by dsimp [n];e105,by e105,by e105,(0,-1),by decide,t-3,by omega,by e105,?_⟩
      intro j l h
      e105
    · right
      refine ⟨rfl,by dsimp [n];e105,by e105,by e105,(1,-1),by decide,t-3,by omega,by dsimp [n];e105,?_⟩
      intro j l h
      e105
  apply Eq.mpr (congrArg (fun a=>Win n a _ _ _) bill)
  apply EdgeDeadline.landOnRail mv (by dsimp [n] at *;e105) (by omega)
  intro f replies
  have bank : i≤(2*t-5:ℕ) ∧ v-2-i≤(2*t-5:ℕ) := by
    by_cases nearWall : x<t
    · have ev : v=(t:ℤ)+1 := if_pos nearWall
      rw [ev]
      e105
    · have ev : v=(n:ℤ)-1 := if_neg nearWall
      rw [ev]
      dsimp [n]
      e105
  exact ⟨fun _=>bank.1,fun _=>bank.2⟩

/-- White is beyond the queen's end of the rail, so a White king at
height 0 or 1 does not obscure the barrier. Even the checking head
b=v−1 cannot capture the queen because that king covers her square. -/
theorem westRailHead105 {n k : ℕ} {v H b : ℤ}
    (room : 3≤v ∧ v+1<n ∧ 0≤H ∧ H≤2)
    (start : 0≤b ∧ b≤v-1)
    (tail : ∀ f : ℤ, 0≤f → f+2≤v → Win n k (v+1,H) (v,1) (f,0)) :
    After n k (v+1,H) (v,1) (b,0) := by
  have clean (f : ℤ) (range : 0≤f ∧ f+2≤v) (adj : KAdj (b,0) (f,0)) :
      BMove n (v+1,H) (v,1) (b,0) (f,0) :=
    ⟨by e105,adj,by e105,by e105,Or.inr (centre_not_attacked (by e105))⟩
  have live : ∃ f : ℤ, BMove n (v+1,H) (v,1) (b,0) (f,0) := by
    by_cases right : b+1≤v-2
    · exact ⟨b+1,clean (b+1) (by omega) (by e105)⟩
    · exact ⟨b-1,clean (b-1) (by omega) (by e105)⟩
  obtain ⟨z,m⟩ := live
  refine ⟨Or.inr ⟨(z,0),m⟩,?_⟩
  rintro ⟨f,g⟩ move
  obtain ⟨ob,adj,_,far,safe⟩ := move
  have neq : (f,g)≠((v,1):ℤ×ℤ) := by
    intro e
    exact far (by rw [e];e105)
  have line : ¬DefenseLine (v,1) (f,g) := fun e =>
    (safe.resolve_left neq) (defense_attack_box e neq (Or.inl (by e105)))
  have rq : g=0 ∧ 0≤f ∧ f+2≤v := by e105
  obtain ⟨rfl,lo,hi⟩ := rq
  exact ⟨neq,tail f lo hi⟩

theorem westRailRaise105 {n k : ℕ} {v b : ℤ}
    (room : 3≤v ∧ v+1<n) (black : 0≤b ∧ b+2≤v)
    (bank : v+1≤(k:ℤ)) (start : ℕ) (cap : start≤2) :
    Win n (k+start) (v+1,2-(start:ℤ)) (v,1) (b,0) := by
  induction start generalizing b with
  | zero =>
    have w := CentralRail.chase (n:=n) (v:=v) (by omega) k (v+1) 2 b (by omega) (by omega)
      (by intro;omega) (by intro;omega)
    simpa using w
  | succ d ih =>
    let H : ℤ := 2-(d:ℤ)
    have wm : WMove n (v+1,2-((d+1:ℕ):ℤ)) (v,1) (b,0) (v+1,H) (v,1) := by
      left
      simp [H,OnBoard,KAdj,abs_le,Prod.ext_iff] at *
      omega
    have step := westRailHead105 (v:=v) (H:=H) (b:=b) (k:=k+d)
      (by dsimp [H];omega) (by omega)
      (fun f lo hi=>ih ⟨lo,hi⟩ (by omega))
    exact ⟨_,_,wm,step⟩

/-- The same royal march gives a West-edge exit, even though its
king may initially be on file zero or one. Seal first and raise the
perpendicular king coordinate before invoking the old rail. -/
theorem westEdge105 {t : ℕ} {i y : ℤ}
    (big : 16≤t) (lag : 0≤i ∧ i≤1) (depth : 0≤y ∧ y≤(t:ℤ)-3) :
    Win (board98 t) (2*t-4) (i,(t:ℤ)-1) ((t:ℤ)+1,(t:ℤ)-2) (0,y) := by
  let n := board98 t
  let v : ℤ := (t:ℤ)-2
  let k : ℕ := t-1
  let r : ℕ := (2-i).toNat
  have m : WMove n (v+1,i) (v,(t:ℤ)+1) (y,0) (v+1,i) (v,1) := by
    right
    refine ⟨rfl,by dsimp [n,v];e105,by dsimp [v];e105,by dsimp [v];e105,
      (0,-1),by decide,t,by omega,by e105,?_⟩
    intro j lo hi stop
    simp [Prod.ext_iff] at stop
    omega
  have all : After n (k+r) (v+1,i) (v,1) (y,0) := by
    apply westRailHead105 (by dsimp [n,v];e105) (by dsimp [v];omega)
    intro f lo hi
    have w := westRailRaise105 (n:=n) (v:=v) (k:=k) (b:=f) (by dsimp [n,v];e105)
      ⟨lo,hi⟩ (by dsimp [k,v];omega) r (by dsimp [r];omega)
    rw [show 2-(r:ℤ)=i by dsimp [r];omega] at w
    exact w
  have w : Win n (k+r+1) (v+1,i) (v,(t:ℤ)+1) (y,0) := ⟨_,_,m,all⟩
  have rr := liftBudget w (l:=2*t-4) (by dsimp [r,k];omega)
  convert swapWin rr using 1 <;> (try simp [Prod.swap,Prod.ext_iff,v]) <;> omega

#print axioms northEdge105
#print axioms westRailHead105
#print axioms westEdge105
end OMA.S_oeis_a225551.SolUpper105

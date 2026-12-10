import U109North
import U105LowWest
import U107Final

namespace OMA.S_oeis_a225551.SolUpper109
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper103 SolUpper105 SolUpper106
open SolUpper107 SolUpper108
open EdgeBridge (After)
set_option maxHeartbeats 12000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "wide109" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,sw100,Prod.ext_iff] at * <;> omega))

private theorem followDeep109 {n k : ℕ} {u v : ℤ}
    (wall : 3≤u ∧ 3≤v ∧ u<n ∧ v<n)
    (dock : ∀ i x y, OnBoard n (i,v+1) → |i-x|≤3 → sw100 n u v x y →
      Win n k (i,v+1) (u,v) (x,y))
    (m : ℕ) {i x y : ℤ} (W : OnBoard n (i,v+1+(m:ℤ)))
    (near : |i-x|≤3) (B : sw100 n u v x y) :
    Win n (k+m) (i,v+1+(m:ℤ)) (u,v) (x,y) := by
  induction m generalizing i x y with
  | zero => simpa using dock i x y (by simpa using W) near B
  | succ m ih =>
    let j := pressFile100 i x
    have c : |j-i|≤1 ∧ min i x≤j ∧ j≤max i x := pressBounds107
    have m0 : 0≤min i x := le_min W.1 B.1.1
    have m1 : max i x<n := max_lt W.2.1 B.1.2.1
    have wo : OnBoard n (j,v+1+(m:ℤ)) := by wide109
    have move : WMove n (i,v+1+((m+1:ℕ):ℤ)) (u,v) (x,y) (j,v+1+(m:ℤ)) (u,v) := by
      left;wide109
    obtain ⟨f,g,adj,ok⟩ := swLive100 wall B
    have view : v<v+1+(m:ℤ) := by omega
    refine ⟨_,_,move,Or.inr ⟨(f,g),(swReplies100 view B).2 ⟨adj,ok⟩⟩,?_⟩
    rintro ⟨F,G⟩ moveB
    obtain ⟨next,box⟩ := (swReplies100 view B).1 moveB
    exact ⟨by wide109,ih wo (pressLag107 (by decide) near (by wide109)) box⟩

/-- One move to refit the wall column. The right approach permits
one additional file of lag; that file is not consumed for free. -/
theorem refit109 {n k : ℕ} {u v i x y : ℤ}
    (wall : 3≤v ∧ v<n ∧ 3≤u ∧ u<n ∧ x+3<n)
    (W : OnBoard n (i,v+1)) (near : |i-x|≤3) (B : sw100 n u v x y)
    (dock : ∀ c f g : ℤ, 3≤c → c<n → 1≤c-f → c-f≤4 → |i-f|≤4 →
      (f=0 → c=3) → sw100 n c v f g → Win n k (i,v+1) (c,v) (f,g)) :
    Win n (k+1) (i,v+1) (u,v) (x,y) := by
  let c := max 3 (x+2)
  have cb : 3≤c ∧ c<n ∧ x+2≤c ∧ c≤x+3 := by
    have x0 := B.1.1
    simp [c,max_def];split <;> omega
  by_cases hold : c=u
  · have a := dock c x y cb.1 cb.2.1 (by omega) (by omega)
      (by simp [abs_le] at near ⊢;omega) (by intro e;simp [c,e])
      (by simpa only [hold] using B)
    rw [hold] at a
    exact liftBudget a (by omega)
  have mov := slideRank103 (n:=n) (i:=i) (h:=v+1) (x:=x) (y:=y) (u:=u) (v:=v) (z:=c)
    (by wide109) (by omega) (by have r:=B.2.2.1;omega) (Ne.symm hold)
  refine ⟨_,_,mov,startSw105 (by omega) (by omega)
    ⟨B.1,by omega,B.2.2.1⟩ (Or.inl (by omega)) ?_⟩
  intro f g adj b
  have edge : f=0 → c=3 := by
    intro f0
    exact max_eq_left (by wide109)
  exact dock c f g cb.1 cb.2.1 (by wide109) (by wide109) (by wide109) edge b

def recutClock109 (s v p : ℤ) := (s+v+1-p).toNat

/-- The two approaches now reach literally the same short-roof
geometry. There is still an actual one-White-move difference. -/
theorem sharedDrop109 {n : ℕ} {s p i x y : ℤ}
    (geom : 14≤s ∧ (n:ℤ)=2*s+3 ∧ 3≤p ∧ p≤4)
    (W : OnBoard n (i,s+1)) (lag : x-(p-2)≤i ∧ i≤x+1)
    (B : sw100 n (s+p) s x y) (depth : 1≤y ∧ y≤s-3)
    (dock : ∀ j c f g : ℤ, OnBoard n (j,y+3) → 3≤c → c<n → 1≤c-f → c-f≤4 →
      |j-f|≤4 → (f=0 → c=3) → sw100 n c (y+2) f g →
      Win n (recutClock109 s (y+2) p) (j,y+3) (c,y+2) (f,g)) :
    Win n (2*s+3-p).toNat (i,s+1) (s+p,s) (x,y) := by
  let v := y+2
  let L := (s-v).toNat
  let q := recutClock109 s v p
  have window : 3≤s+p ∧ 3≤v ∧ s+p<n ∧ v<n := by dsimp [v];omega
  have mv : WMove n (i,s+1) (s+p,s) (x,y) (i,s+1) (s+p,v) := by
    right
    refine ⟨rfl,by dsimp [v];wide109,by dsimp [v];wide109,by dsimp [v];wide109,
      (0,-1),by decide,L,by dsimp [L,v];omega,by dsimp [L,v];wide109,?_⟩
    intro j lo hi
    dsimp [L,v] at *
    wide109
  have hh : v+1+(L:ℤ)=s+1 := by dsimp [L,v];omega
  rw [show (2*s+3-p).toNat=(q+1+L)+1 by dsimp [q,L,v,recutClock109];omega]
  refine ⟨_,_,mv,startSw105 window (by dsimp [v];omega)
    ⟨B.1,B.2.1,by dsimp [v];omega⟩ (Or.inr (by dsimp [v];omega)) ?_⟩
  intro f g adj nb
  have r := followDeep109 (k:=q+1) window (fun j f g w near B => by
    apply refit109 (by have b:=B.2.1;dsimp [v];omega) w near B
    intro c F G cl ch d0 d1 j0 trueEdge newer
    have align : v+1=y+3 := by dsimp [v];omega
    rw [align]
    exact dock j c F G (by simpa only [align] using w) cl ch d0 d1 j0 trueEdge newer)
    L (by rwa [hh]) (by wide109) nb
  simpa only [hh] using r

private theorem recutWest109 {n k : ℕ} {v j g : ℤ}
    (room : 3≤v ∧ v+2<n) (wk : 0≤j ∧ j≤4) (bk : 0≤g ∧ g≤v-1)
    (cash : v+4≤(k:ℤ)) : Win n k (j,v+1) (3,v) (0,g) := by
  by_cases j3 : j≤3
  · exact recutWestEdge105 room ⟨wk.1,j3⟩ bk cash
  have eq : j=4 := by omega
  subst j
  have w : Win n (k-1+1) (v+1,4) (v,3) (g,0) :=
    angledRealNorth106 (by wide109) (by wide109) (by omega) (by omega)
  rw [show k-1+1=k by omega] at w
  exact swapWin w

private theorem recutNorth109 {n : ℕ} {s v p j c f : ℤ}
    (G : 14≤s ∧ (n:ℤ)=2*s+3 ∧ 3≤p ∧ p≤4)
    (roof : 9≤v ∧ v≤s-1) (W : OnBoard n (j,v+1)) (C : 3≤c ∧ c<n)
    (F : 0≤f ∧ 1≤c-f ∧ c-f≤4 ∧ |j-f|≤4) :
    Win n (recutClock109 s v p) (j,v+1) (c,v) (f,0) := by
  let k := (s+v-p).toNat
  rw [show recutClock109 s v p=k+1 by dsimp [recutClock109,k];omega]
  by_cases direct : f≤s
  · exact angledRealNorth106 W (by simp [OnBoard];omega) (by omega)
      (by dsimp [k];simp [abs_le] at F;omega)
  let m : ℤ := (n:ℤ)-1
  have w : Win n (k+1) (m-j,v+1) (m-c,v) (m-f,0) := by
    refine angledRealNorth106 ?_ ?_ ?_ ?_
    · dsimp [m];simp [OnBoard] at W ⊢;omega
    · dsimp [m];simp [OnBoard];omega
    · dsimp [m];omega
    · dsimp [m,k];simp [abs_le] at F;omega
  convert DeepArrival.FileMirror.rotateWin w using 1 <;>
    simp [DeepArrival.FileMirror.rot,m,Prod.ext_iff] <;> omega

/-- Reuse the verified edges and the two most recent scalable
receivers on both sides, with the respective original clock. -/
def recutOpen109 (n k : ℕ) (v j c f g : ℤ) : Prop :=
  0<f ∧ (g≠0 ∨ v<9) ∧ ¬ pivotReady107 n k v j f g ∧ ¬ hookReady108 n k v j c f g

def sharedRemainder109 (t p : ℕ) : Prop :=
  (∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) →
      x-((p:ℤ)-2)≤i → i≤x+1 →
      sw100 (board98 t) ((t:ℤ)-2+(p:ℤ)) ((t:ℤ)-2) x y →
      0<x → (t:ℤ)-4≤y →
      Win (board98 t) (arriveClock109 t p) (i,(t:ℤ)-1)
        ((t:ℤ)-2+(p:ℤ),(t:ℤ)-2) (x,y)) ∧
  (∀ v j c f g : ℤ, 3≤v → v≤(t:ℤ)-3 → OnBoard (board98 t) (j,v+1) →
      3≤c → c<board98 t → 1≤c-f → c-f≤4 → |j-f|≤4 →
      sw100 (board98 t) c v f g →
      recutOpen109 (board98 t) (recutClock109 ((t:ℤ)-2) v (p:ℤ)) v j c f g →
      Win (board98 t) (recutClock109 ((t:ℤ)-2) v (p:ℤ)) (j,v+1) (c,v) (f,g))

theorem commonFromRemainder109 {t p : ℕ} (big : 16≤t) (P : 3≤p ∧ p≤4)
    (tail : sharedRemainder109 t p) : northPort109 t p := by
  apply northRealEdges109 big P
  intro i x y W il ir box xp yp
  by_cases high : (t:ℤ)-4≤y
  · exact tail.1 i x y W il ir box xp high
  let s : ℤ := (t:ℤ)-2
  have S : 14≤s ∧ (board98 t:ℤ)=2*s+3 ∧ 3≤(p:ℤ) ∧ (p:ℤ)≤4 := by
    dsimp [board98,s];omega
  have H : s+1=(t:ℤ)-1 := by dsimp [s];omega
  have clock : (2*s+3-(p:ℤ)).toNat=arriveClock109 t p := by dsimp [s,arriveClock109];omega
  rw [←clock,←H]
  apply sharedDrop109 (s:=s) (p:=(p:ℤ)) S (by rwa [H]) ⟨il,ir⟩ box (by dsimp [s];omega)
  intro j c f g W0 c0 cn l1 l2 near edge B
  let v := y+2
  let k := recutClock109 s v (p:ℤ)
  have V : 3≤v ∧ v≤s-1 := by dsimp [s,v];omega
  have h : y+3=v+1 := by dsimp [v];omega
  change Win (board98 t) k (j,y+3) (c,v) (f,g)
  rw [h]
  change sw100 (board98 t) c v f g at B
  rw [h] at W0
  by_cases west : f=0
  · have eq := edge west
    subst c
    subst f
    exact recutWest109 (by omega) (by simp [abs_le] at near;exact ⟨W0.1,by omega⟩)
      ⟨B.1.2.2.1,by have b:=B.2.2.1;omega⟩ (by dsimp [k,recutClock109];omega)
  by_cases north : g=0 ∧ 9≤v
  · obtain ⟨rfl,R⟩ := north
    exact recutNorth109 S ⟨R,V.2⟩ W0 ⟨c0,cn⟩ ⟨B.1.1,l1,l2,near⟩
  by_cases pivot : pivotReady107 (board98 t) k v j f g
  · exact pivotClosed107 W0 (Or.inl B) pivot
  by_cases hook : hookReady108 (board98 t) k v j c f g
  · exact wingWin108 W0 hook
  exact tail.2 v j c f g V.1 (by dsimp [s] at V;omega) W0 c0 cn l1 l2 near B
    ⟨by have f0:=B.1.1;omega,by omega,pivot,hook⟩

#print axioms refit109
#print axioms sharedDrop109
#print axioms commonFromRemainder109
end OMA.S_oeis_a225551.SolUpper109

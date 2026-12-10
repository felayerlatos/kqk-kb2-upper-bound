import U105Edges
import U106NorthEdge
import U108Root

namespace OMA.S_oeis_a225551.SolUpper109
open KnightRun Shared SolLower45 SolUpper98 SolUpper100 SolUpper105 SolUpper106
open EdgeBridge (After)
set_option maxHeartbeats 12000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "geo109n" : tactic =>
  `(tactic| (simp [board98,OnBoard,KAdj,abs_le,sw100,Prod.ext_iff] at * <;> omega))

/-- The right queen file is one farther away. The tracking invariant
does not invent a horizontal move at the end: the left lag is allowed
to be two, while the right lag is still one. -/
theorem approachWide109 {n k : ℕ} {u v c lag : ℤ}
    (wall : 3≤u ∧ 3≤v ∧ u<n ∧ v<n)
    (take : ∀ i x y, OnBoard n (i,v+1) → x-lag≤i → i≤x+1 →
      sw100 n u v x y → Win n k (i,v+1) (u,v) (x,y))
    (limit : 1≤lag ∧ u-1-lag≤c) (walk : ℕ) {i x y : ℤ}
    (wo : OnBoard n (i,v+1+(walk:ℤ)))
    (lo : min (c-(walk:ℤ)) (x-1)≤i) (hi : i≤x+1) (B : sw100 n u v x y) :
    Win n (k+walk) (i,v+1+(walk:ℤ)) (u,v) (x,y) := by
  induction walk generalizing i x y with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero] at lo wo ⊢
    have half : x-lag≤min c (x-1) := le_min (by have b:=B.2.1;omega) (by omega)
    exact take i x y wo (le_trans half lo) hi B
  | succ J ih =>
    let j := pressFile100 i x
    have step : |i-j|≤1 ∧ min i x≤j ∧ j≤max i x := by
      simp [j,pressFile100,min_def,max_def]
      repeat split
      all_goals (simp [abs_le];omega)
    have minj : 0≤min i x := le_min wo.1 B.1.1
    have maxj : max i x<(n:ℤ) := max_lt wo.2.1 B.1.2.1
    have jw : OnBoard n (j,v+1+(J:ℤ)) := by geo109n
    have king : WMove n (i,v+1+((J+1:ℕ):ℤ)) (u,v) (x,y) (j,v+1+(J:ℤ)) (u,v) := by
      left
      geo109n
    have above : v<v+1+(J:ℤ) := by omega
    obtain ⟨f,g,adj,ok⟩ := swLive100 wall B
    refine ⟨_,_,king,Or.inr ⟨(f,g),(swReplies100 above B).2 ⟨adj,ok⟩⟩,?_⟩
    rintro ⟨F,G⟩ m
    obtain ⟨close,nb⟩ := (swReplies100 above B).1 m
    have track := pressCatch105 (f:=F) (by geo109n) lo hi
    have rule : c-((J+1:ℕ):ℤ)+1=c-(J:ℤ) := by omega
    rw [rule] at track
    exact ⟨by geo109n,ih jw track.1 track.2 nb⟩

def arriveClock109 (t p : ℕ) := 2*t-4-(p-3)

def northPort109 (t p : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) →
    x-((p:ℤ)-2)≤i → i≤x+1 →
    sw100 (board98 t) ((t:ℤ)-2+(p:ℤ)) ((t:ℤ)-2) x y →
    Win (board98 t) (arriveClock109 t p) (i,(t:ℤ)-1)
      ((t:ℤ)-2+(p:ℤ),(t:ℤ)-2) (x,y)

/-- Same actual North march, with p=3 for the previous left root
and p=4 for the new early check. The clocks differ by one from the
start to the finish; there is no clock reset on the reflected board. -/
theorem northApproach109 {t p : ℕ} (big : 16≤t) (P : 3≤p ∧ p≤4)
    (tail : northPort109 t p) {d : ℤ} (D : (p:ℤ)-5≤d ∧ d≤(p:ℤ)-4) :
    Win (board98 t) (3*t-6-(p-3)) (1,1) (at98 t ((p:ℤ)-2,0)) (at98 t (d,1)) := by
  let J : ℕ := t-2
  let h : ℤ := (t:ℤ)-2+1+(J:ℤ)
  have h0 : h=(board98 t:ℤ)-2 := by dsimp [h,J,board98];omega
  have h1 : (t:ℤ)-2+1=(t:ℤ)-1 := by omega
  have base : Win (board98 t) (arriveClock109 t p+J) (1,h)
      ((t:ℤ)-2+(p:ℤ),(t:ℤ)-2) ((t:ℤ)+d,(t:ℤ)-3) := by
    apply approachWide109 (u:=(t:ℤ)-2+(p:ℤ)) (v:=(t:ℤ)-2)
      (c:=(t:ℤ)-1) (lag:=(p:ℤ)-2) (by simp [board98];omega) ?take
      (by omega) J
    · change OnBoard (board98 t) (1,h); rw [h0];simp [OnBoard,board98];omega
    · apply le_trans (min_le_left ..); dsimp [J];omega
    · omega
    · simp [sw100,OnBoard,board98];omega
    case take => intro i x y A B C E; rw [h1] at A ⊢;exact tail i x y A B C E
  have out := swapWin (DeepArrival.FileMirror.rotateWin (swapWin base))
  convert out using 1 <;>
    (try simp [Prod.swap,DeepArrival.FileMirror.rot,at98,add45,board98,J,h,arriveClock109,Prod.ext_iff] at *) <;> omega

/-- True North: use the vertical rail normally, and its true file
reflection for the last live file when the right queen has no spare
diagonal on the original side. -/
theorem sharedNorthEdge109 {n : ℕ} {s p i x : ℤ}
    (size : 14≤s ∧ (n:ℤ)=2*s+3 ∧ 3≤p ∧ p≤4) (wk : OnBoard n (i,s+1))
    (near : x-(p-2)≤i ∧ i≤x+1) (bx : 0≤x ∧ x<s+p) :
    Win n (2*s+3-p).toNat (i,s+1) (s+p,s) (x,0) := by
  let k : ℕ := (2*s+2-p).toNat
  rw [show (2*s+3-p).toNat=k+1 by dsimp [k];omega]
  by_cases normal : x+2≤s+p
  · have mv : WMove n (i,s+1) (s+p,s) (x,0) (i,s+1) (s+p,1) := by
      right
      refine ⟨rfl,by geo109n,by geo109n,by geo109n,(0,-1),by decide,
        (s-1).toNat,by omega,by geo109n,?_⟩
      intro j a b
      geo109n
    exact EdgeDeadline.landOnRail mv (by geo109n) (by dsimp [k];omega)
      (fun _ _=>⟨fun _=>by dsimp [k];omega,fun _=>by dsimp [k];geo109n⟩)
  let m : ℤ := (n:ℤ)-1
  have w : Win n (k+1) (m-i,s+1) (m-(s+p),s) (m-x,0) :=
    angledRealNorth106 (by dsimp [m];geo109n) (by dsimp [m];geo109n)
      (by dsimp [m];omega) (by dsimp [m,k];omega)
  convert DeepArrival.FileMirror.rotateWin w using 1 <;>
    simp [DeepArrival.FileMirror.rot,m,Prod.ext_iff] <;> omega

theorem sharedWestEdge109 {n : ℕ} {s p i y : ℤ}
    (size : 14≤s ∧ (n:ℤ)=2*s+3 ∧ 3≤p ∧ p≤4)
    (ix : 0≤i ∧ i≤1) (by0 : 0≤y ∧ y≤s-1) :
    Win n (2*s+3-p).toNat (i,s+1) (s+p,s) (0,y) := by
  let a : ℕ := (s+1).toNat
  let R : ℕ := (2-i).toNat
  have mv : WMove n (s+1,i) (s,s+p) (y,0) (s+1,i) (s,1) := by
    right
    refine ⟨rfl,by geo109n,by geo109n,by geo109n,(0,-1),by decide,
      (s+p-1).toNat,by omega,by geo109n,?_⟩
    intro j lo hi
    geo109n
  have after : After n (a+R) (s+1,i) (s,1) (y,0) := by
    apply westRailHead105 (by omega) (by omega)
    intro f lo hi
    have w := westRailRaise105 (v:=s) (b:=f) (n:=n) (k:=a) (by omega)
      ⟨lo,hi⟩ (by dsimp [a];omega) R (by dsimp [R];omega)
    rwa [show 2-(R:ℤ)=i by dsimp [R];omega] at w
  have w : Win n (a+R+1) (s+1,i) (s,s+p) (y,0) := ⟨_,_,mv,after⟩
  exact liftBudget (swapWin w) (by dsimp [a,R];omega)

def interiorNorth109 (t p : ℕ) : Prop :=
  ∀ i x y : ℤ, OnBoard (board98 t) (i,(t:ℤ)-1) →
    x-((p:ℤ)-2)≤i → i≤x+1 →
    sw100 (board98 t) ((t:ℤ)-2+(p:ℤ)) ((t:ℤ)-2) x y → 0<x → 0<y →
    Win (board98 t) (arriveClock109 t p) (i,(t:ℤ)-1)
      ((t:ℤ)-2+(p:ℤ),(t:ℤ)-2) (x,y)

theorem northRealEdges109 {t p : ℕ} (big : 16≤t) (P : 3≤p ∧ p≤4)
    (body : interiorNorth109 t p) : northPort109 t p := by
  intro i x y W lo hi B
  let s : ℤ := (t:ℤ)-2
  have S : 14≤s ∧ (board98 t:ℤ)=2*s+3 ∧ 3≤(p:ℤ) ∧ (p:ℤ)≤4 := by
    dsimp [board98,s];omega
  have clock : (2*s+3-(p:ℤ)).toNat=arriveClock109 t p := by dsimp [s,arriveClock109];omega
  have H : s+1=(t:ℤ)-1 := by dsimp [s];omega
  by_cases north : y=0
  · subst y
    have b := sharedNorthEdge109 (s:=s) (p:=(p:ℤ)) S (by rwa [H]) ⟨lo,hi⟩ ⟨B.1.1,B.2.1⟩
    simpa only [clock,H] using b
  by_cases west : x=0
  · subst x
    have b := sharedWestEdge109 (s:=s) (p:=(p:ℤ)) S ⟨W.1,by omega⟩
      ⟨B.1.2.2.1,by have e:=B.2.2.1;dsimp [s];omega⟩
    simpa only [clock,H] using b
  · exact body i x y W lo hi B (by have e:=B.1.1;omega) (by have e:=B.1.2.2.1;omega)

#print axioms approachWide109
#print axioms northApproach109
#print axioms sharedNorthEdge109
#print axioms sharedWestEdge109
#print axioms northRealEdges109
end OMA.S_oeis_a225551.SolUpper109

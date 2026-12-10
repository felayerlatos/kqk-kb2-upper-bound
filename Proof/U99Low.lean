import U99Corner
import U99Advance
import SolRoof
import SolWest

namespace OMA.S_oeis_a225551.SolUpper99
open KnightRun Shared SolLower45 SolHandoff SolUpper91 SolUpper94 SolUpper98 EvenWindow DeepArrival
open EdgeBridge (After)
set_option maxHeartbeats 7000000
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

local macro "lowGeo99" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine,SouthTurn.Replies,
    Strip,Band] at * <;> omega))

/-- Moving the supporting king to f6 (zero-based (5,5)) still leaves
the three-reply knight-offset geometry exact until the low stop. -/
theorem westRepliesFive99 {n : ℕ} {u v f g : ℤ}
    (room : 3≤u ∧ 5≤v ∧ u+v≤(n:ℤ)+3 ∧ v+2<n ∧ 26≤u+2*v) :
    BMove n (5,5) (u,v) (u-2,v-1) (f,g) ↔ SouthTurn.Replies u v (f,g) := by
  constructor
  · rintro ⟨on,adj,_,_,safe⟩
    have off : (f,g)≠(u,v) := by lowGeo99
    have nr : ¬DefenseLine (u,v) (f,g) := fun ray =>
      (safe.resolve_left off) (centre_attack_leftBelow ray off (by lowGeo99))
    lowGeo99
  · rintro (h|h|h) <;>
      exact ⟨by lowGeo99,by lowGeo99,by lowGeo99,by lowGeo99,
        Or.inr (centre_not_attacked (by lowGeo99))⟩

private theorem floorWalk99 {n k : ℕ} {u x y i h : ℤ}
    (room : 16≤u ∧ u≤(n:ℤ)-2 ∧ 6≤i ∧ i≤8 ∧ 2≤h ∧ h≤4)
    (lead : u-5≤x ∧ 1≤y) (cell : Strip u x y)
    (receive : ∀ f g, x-1≤f → y-1≤g → Strip u f g → Win n k (i,h) (u,5) (f,g)) :
    Win n (k+1) (i-1,h+1) (u,5) (x,y) := by
  have wm : WMove n (i-1,h+1) (u,5) (x,y) (i,h) (u,5) := by
    left
    lowGeo99
  have live : BMove n (i,h) (u,5) (x,y) (x-1,y-1) :=
    ⟨by lowGeo99,by lowGeo99,by lowGeo99,by lowGeo99,
      Or.inr (centre_not_attacked (by lowGeo99))⟩
  refine ⟨_,_,wm,Or.inr ⟨_,live⟩,?_⟩
  rintro ⟨f,g⟩ ⟨on,adj,ne,nadj,safe⟩
  have no : (f,g)≠((u,5):P45) := by lowGeo99
  have ray : ¬DefenseLine (u,5) (f,g) := fun ray =>
    (safe.resolve_left no) (centre_attack_leftBelow ray no (Or.inl (by lowGeo99)))
  exact ⟨no,receive f g (by lowGeo99) (by lowGeo99) (by lowGeo99)⟩

/-- At the genuine south roof, a further diagonal King tempo gives
two more files of approach, so the old rail is reached one move sooner. -/
theorem floorLead99 {n : ℕ} {u x y : ℤ} (big : 31≤n)
    (room : 16≤u ∧ u≤(n:ℤ)-2) (start : u-6≤x) (cell : Strip u x y) :
    Win n (u-6).toNat (8,2) (u,5) (x,y) := by
  let a : ℤ := (n:ℤ)-2-u
  let h : ℤ := u-7
  let f : ℤ := u+1-x
  have desc : Band 5 f y := by dsimp [f];lowGeo99
  have p : Win n (h+1).toNat (a+h,2) (a+1,5) (a+f,y) := by
    by_cases edge : a=0
    · exact SouthD4.trackEdge (n:=n) (by omega) a 5 (Or.inr rfl) (h-8).toNat h f y
        (by unfold Strip at cell;dsimp [a,h,f] at *;omega) desc
    · exact WestClock.track (n:=n) (by omega) a 5 (Or.inr rfl) (h-8).toNat h f y
        (by unfold Strip at cell;dsimp [a,h,f] at *;omega) desc
  have w := FileMirror.rotateWin p
  simp only [FileMirror.rot] at w
  convert w using 1 <;> (try simp [Prod.ext_iff]) <;> dsimp [a,h,f] <;> omega

theorem floorFiveFast99 {n : ℕ} {u : ℤ} (big : 31≤n)
    (room : 16≤u ∧ u≤(n:ℤ)-2) :
    After n (u-3).toNat (5,5) (u,5) (u-2,4) := by
  let k := (u-6).toNat
  have spec {f g : ℤ} :=
    westRepliesFive99 (n:=n) (u:=u) (v:=5) (f:=f) (g:=g) (by omega)
  refine ⟨Or.inr ⟨(u-3,3),spec.mpr (Or.inl rfl)⟩,?_⟩
  rintro ⟨x,y⟩ rep
  have fan := spec.mp rep
  refine ⟨by lowGeo99,?_⟩
  rw [show (u-3).toNat=k+1+1+1 by dsimp [k];omega]
  refine floorWalk99 (u:=u) (x:=x) (y:=y) (i:=6) (h:=4) (by omega) (by lowGeo99) (by lowGeo99) ?_
  intro f g lo hi cell
  refine floorWalk99 (u:=u) (x:=f) (y:=g) (i:=7) (h:=3) (by omega) (by lowGeo99) cell ?_
  intro a b lo' hi' cell'
  refine floorWalk99 (u:=u) (x:=a) (y:=b) (i:=8) (h:=2) (by omega) (by lowGeo99) cell' ?_
  intro F G lo'' hi'' cell''
  exact floorLead99 big room (by lowGeo99) cell''

private theorem westCopyFive99 {n : ℕ} {u v f g : ℤ}
    (p : SouthTurn.Replies u v (f,g)) (room : 0≤f ∧ 4≤g ∧ f+2<n ∧ g+1<n)
    (open_ : f+2≠5 ∨ g+1≠5) :
    WMove n (5,5) (u,v) (f,g) (5,5) (f+2,g+1) := by
  simp only [SouthTurn.Replies,Prod.mk.injEq] at p
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals
    right
    refine ⟨rfl,by lowGeo99,by lowGeo99,by lowGeo99,?_⟩
  · exact ⟨(-1,-1),by decide,1,by decide,by lowGeo99,by intro j _ _;omega⟩
  · exact ⟨(1,-1),by decide,1,by decide,by lowGeo99,by intro j _ _;omega⟩
  · exact ⟨(-1,0),by decide,1,by decide,by lowGeo99,by intro j _ _;omega⟩

private theorem leftFinishFive99 {n k : ℕ} {v g : ℤ}
    (room : 10≤v ∧ v+2<n ∧ 0≤g ∧ g≤v-1)
    (time : v-5≤(k:ℤ) ∧ 5≤k) : Win n (k+1) (5,5) (3,v) (0,g) := by
  have p := EdgeDeadline.variableEdge (n:=n) (k:=k) (i:=5) (h:=5) (u:=v) (r:=3) (x:=g)
    (by omega) (Or.inr rfl) (by omega) (by intro f hf;constructor <;> intro <;> omega)
  simpa using swapWin p

/-- Fast southwest descent after Kf6. The old bill at e5 is u+2v−12.
The new bill is u+2v−13 and every legal Black reply is handled. -/
theorem westDescentFive99 {n : ℕ} (big : 31≤n) (k : ℕ) (u v : ℤ)
    (room : 3≤u ∧ 5≤v ∧ u+v≤(n:ℤ)+3 ∧ v+2<n)
    (deep : 26≤u+2*v) (budget : u+2*v-13≤(k:ℤ)) :
    After n k (5,5) (u,v) (u-2,v-1) := by
  induction k generalizing u v with
  | zero => omega
  | succ k ih =>
    by_cases floor : v=5
    · subst v
      exact moreAfter91 (floorFiveFast99 big (by omega)) (by omega)
    by_cases small : u+2*v≤28
    · exact moreAfter91 (cornerFive99 big (by omega)) (by omega)
    have spec {f g : ℤ} := westRepliesFive99 (n:=n) (u:=u) (v:=v) (f:=f) (g:=g)
      ⟨room.1,room.2.1,room.2.2.1,room.2.2.2,deep⟩
    refine ⟨Or.inr ⟨(u-3,v-2),spec.mpr (Or.inl rfl)⟩,?_⟩
    rintro ⟨f,g⟩ move
    have fan := spec.mp move
    refine ⟨by lowGeo99,?_⟩
    by_cases left : f=0
    · have eq : u=3 := by lowGeo99
      subst u; subst f
      exact leftFinishFive99 (by lowGeo99) (by lowGeo99)
    have wm := westCopyFive99 (n:=n) fan (by lowGeo99) (by lowGeo99)
    have cont := ih (f+2) (g+1) (by lowGeo99) (by lowGeo99) (by lowGeo99)
    refine ⟨_,_,wm,?_⟩
    change After n k (5,5) (f+2,g+1) (f,g)
    simpa only [add_sub_cancel_right] using cont

/-- The only optimal 19-board first move for the straight-down reply
is now a parameterized win, in the actual inherited clock. -/
theorem centerDown99 {t : ℕ} (big : 16≤t) :
    Win (board98 t) (3*t-10) (4,4) (at98 t (2,0)) (at98 t (0,-1)) := by
  have wm : WMove (board98 t) (4,4) (at98 t (2,0)) (at98 t (0,-1)) (5,5) (at98 t (2,0)) := by
    left
    simp [board98,at98,add45,OnBoard,KAdj,abs_le,Prod.ext_iff];omega
  have s : 31≤board98 t := by simp [board98];omega
  have done_ := westDescentFive99 s (3*t-11) ((t:ℤ)+2) (t:ℤ)
    (by simp [board98];omega) (by omega) (by omega)
  rw [show 3*t-10=(3*t-11)+1 by omega]
  refine ⟨_,_,wm,?_⟩
  change After (board98 t) (3*t-11) (5,5) (at98 t (2,0)) (at98 t (0,-1))
  convert done_ using 1 <;> simp [at98,add45,Prod.ext_iff] <;> omega

#print axioms westRepliesFive99
#print axioms floorFiveFast99
#print axioms westDescentFive99
#print axioms centerDown99
end OMA.S_oeis_a225551.SolUpper99

import BCases
import BGeometry
namespace OMA.S_oeis_a225551.EvenShared
open KnightRun Shared
open private swapWhite from RunLib
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private def Pay (n : ℕ) (k : ℕ) (u v : ℤ) :=
  (3≤u ∧ 5≤v ∧ v+2<n ∧ u+v≤(n:ℤ)+2 ∧ 2*v+u-10≤(k:ℤ)) ∨
  ((v=3 ∧ u=7 ∨ v=4 ∧ 5≤u ∧ u≤8) ∧ 10≤k)

private theorem paid {n k : ℕ} {u v : ℤ} (big : 11<n) (price : Pay n k u v) :
    After n k (2,2) (u,v) (u-2,v-1) := by
  rcases price with ⟨a,b,c,d,e⟩|⟨loc,hk⟩
  · exact WestClock.descent big k u v (by omega) e
  · have p : After n 10 (2,2) (u,v) (u-2,v-1) := by
      rcases loc with ⟨rfl,rfl⟩|⟨rfl,lo,hi⟩
      · exact low7_3 big
      · interval_cases u <;> first | exact low5_4 big | exact low6_4 big | exact low7_4 big | exact low8_4 big
    exact ⟨p.1,fun z bm => ⟨(p.2 z bm).1,liftBudget (p.2 z bm).2 hk⟩⟩

private theorem straight {n : ℕ} {t f g : ℤ} {q : Sq} (board : (n:ℤ)=2*t ∨ ((n:ℤ)=2*t-1 ∧ 7≤t)) (size : 6≤t)
    (pay : Pay n (2*n-3-n/2-5) (f+2) (g+1))
    (mv : WMove n (2,2) q (f,g) (2,2) (f+2,g+1)) :
    Win n (2*n-3-n/2-4) (2,2) q (f,g) := by
  rw [show 2*n-3-n/2-4=(2*n-3-n/2-5)+1 by omega]
  have p:=paid (by omega) pay
  refine ⟨_,_,mv,?_⟩
  change After n (2*n-3-n/2-5) (2,2) (f+2,g+1) (f,g)
  simpa only [add_sub_cancel_right] using p

private theorem sideways {n : ℕ} {t f g : ℤ} {q : Sq} (board : (n:ℤ)=2*t ∨ ((n:ℤ)=2*t-1 ∧ 7≤t)) (size : 6≤t)
    (pay : Pay n (2*n-3-n/2-5) (g+2) (f+1))
    (mv : WMove n (2,2) q (f,g) (2,2) (f+1,g+2)) :
    Win n (2*n-3-n/2-4) (2,2) q (f,g) := by
  have p:=straight board size pay (q:=q.swap) (swapWhite mv)
  simpa using swapWin p

private theorem fifth {n : ℕ} (t u v : ℤ) (board : (n:ℤ)=2*t ∨ ((n:ℤ)=2*t-1 ∧ 7≤t)) (size : 6≤t)
    (wall : Walls t u v) (z : Sq) (path : Eight u v z) :
    Win n (2*n-3-n/2-4) (2,2) (u,v) z := by
  unfold Walls at wall
  rcases path with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply straight (t:=t) board size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (-1,-1),by decide,2,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · apply sideways (t:=t) board size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (-1,0),by decide,3,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · apply straight (t:=t) board size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (-1,0),by decide,2,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · apply straight (t:=t) board size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (-1,0),by decide,1,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · apply straight (t:=t) board size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (0,-1),by decide,2,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · apply sideways (t:=t) board size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (-1,1),by decide,1,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · apply straight (t:=t) board size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (-1,-1),by decide,1,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
  · apply sideways (t:=t) board size (by unfold Pay;omega)
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff] <;> omega,
      (0,-1),by decide,1,by decide,by simp [Prod.ext_iff] <;> omega,
      by intro j _ _;simp [Prod.ext_iff] <;> omega⟩

theorem afterPlant {n : ℕ} (t u v : ℤ) (board : (n:ℤ)=2*t ∨ ((n:ℤ)=2*t-1 ∧ 7≤t)) (size : 5≤t) (wall : Walls t u v) :
    After n (2*n-3-n/2-3) (1,1) (u,v) (u-2,v-1) := by
  have coords:=wall
  unfold Walls at coords
  by_cases large : 6≤t
  · have geo : 6≤u ∧ 6≤v ∧ u<n ∧ v<n := by omega
    have spec:=firstBlack u v geo
    refine ⟨Or.inr ⟨_,(spec _).2 (Or.inl rfl)⟩,?_⟩
    rintro ⟨f,g⟩ bm
    have p:=(spec _).1 bm
    have can:=advance u v f g geo p
    obtain ⟨live,all⟩:=secondBlack u v f g geo p
    refine ⟨by rcases p with h|h|h <;> simp [h,Prod.ext_iff],?_⟩
    rw [show 2*n-3-n/2-3=(2*n-3-n/2-4)+1 by omega]
    refine ⟨_,_,can,Or.inr live,?_⟩
    intro z m
    obtain ⟨safe,route⟩:=all z m
    exact ⟨safe,fifth t u v board large wall z route⟩
  · have mid : t=5 := by omega
    have dim : n=10 := by omega
    subst n;subst t
    rcases coords with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ten5_6
    · exact ten6_5

theorem b2 {n : ℕ} (t u v : ℤ) (board : (n:ℤ)=2*t ∨ ((n:ℤ)=2*t-1 ∧ 7≤t)) (size : 5≤t) (wall : Walls t u v) :
    Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) (u-2,v-1) := by
  rw [show 2*n-3-n/2-2=(2*n-3-n/2-3)+1 by omega]
  refine ⟨_,_,plant t u v (by omega) size wall,?_⟩
  change After n (2*n-3-n/2-3) (1,1) (u,v) (u-2,v-1)
  exact afterPlant t u v board size wall

/-- The same third queen placement solves this pair on both parities. -/
theorem pair {n : ℕ} (t u v : ℤ) (board : (n:ℤ)=2*t ∨ (n:ℤ)=2*t-1)
    (size : 5≤t) (wall : Walls t u v) :
    Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) (u-2,v-1) := by
  by_cases ok : (n:ℤ)=2*t ∨ ((n:ℤ)=2*t-1 ∧ 7≤t)
  · exact b2 t u v ok size wall
  rw [show 2*n-3-n/2-2=(2*n-3-n/2-3)+1 by omega]
  refine ⟨_,_,plant t u v (by omega) size wall,?_⟩
  change After n (2*n-3-n/2-3) (1,1) (u,v) (u-2,v-1)
  have small : (n=9 ∧ t=5) ∨ (n=11 ∧ t=6) := by omega
  rcases small with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases wall with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact nine5_6
  · exact nine6_5
  · exact eleven6_7
  · exact eleven7_6

theorem sharedReply {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) :
    Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) (t-1,t) := by
  apply EvenTight.sharedCut t even size
  rintro z (rfl|rfl)
  · have h:=b2 t t (t+1) (Or.inl even) size (Or.inl ⟨rfl,rfl⟩)
    simpa only [add_sub_cancel_right] using h
  · have h:=b2 t (t+1) t (Or.inl even) size (Or.inr ⟨rfl,rfl⟩)
    rwa [show t+1-2=t-1 by omega] at h

theorem roots {n : ℕ} (t e : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) (off : e=0 ∨ e=1)
    (other : ∀ z, CenterEntry.FarReply t e z → z≠(t-1,t) →
      Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) z) :
    Start n (0,0) (1,0) (t,t+e) ∧ Win n (2*n-3-n/2) (0,0) (1,0) (t,t+e) := by
  have h:=CenterEntry.farCut (n:=n) (by omega) e off
  dsimp only at h
  rw [show (((n+1)/2:ℕ):ℤ)=t by omega] at h
  refine ⟨h.1,h.2 ?_⟩
  intro z hz
  by_cases eq : z=(t-1,t)
  · subst z;exact sharedReply t even size
  · exact other _ hz eq

#print axioms pair
#print axioms sharedReply
#print axioms roots
end OMA.S_oeis_a225551.EvenShared

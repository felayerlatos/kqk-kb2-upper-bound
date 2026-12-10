import EvenShared
namespace OMA.S_oeis_a225551.EvenShared
open KnightRun Shared
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false

private theorem crossed {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) :
    Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) (t,t-2) := by
  have endgame:=afterPlant t t (t+1) (Or.inl even) size (Or.inl ⟨rfl,rfl⟩)
  simp only [add_sub_cancel_right] at endgame
  have mv : WMove n (1,1) (t+1,t+2) (t-2,t) (1,1) (t,t+1) := by
    right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff],
      (-1,-1),by decide,1,by decide,by simp [Prod.ext_iff] <;> omega,by intro j _ _;omega⟩
  have won : Win n ((2*n-3-n/2-3)+1) (1,1) (t+1,t+2) (t-2,t) := ⟨_,_,mv,endgame⟩
  have h:=swapWin won
  rwa [show (2*n-3-n/2-3)+1=2*n-3-n/2-2 by omega] at h

private theorem afterKing {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) :
    Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) (t+1,t-2) := by
  have mv : WMove n (1,1) (t+2,t+1) (t+1,t-2) (2,2) (t+2,t+1) := by
    left;exact ⟨rfl,by simp [OnBoard] <;> omega,by norm_num [KAdj,Prod.ext_iff],by simp [Prod.ext_iff] <;> omega,
      by simp [Prod.ext_iff] <;> omega,by simp [KAdj,abs_le,Prod.ext_iff] <;> omega⟩
  rw [show 2*n-3-n/2-2=(2*n-3-n/2-3)+1 by omega]
  refine ⟨_,_,mv,?_⟩
  change After n (2*n-3-n/2-3) (2,2) (t+2,t+1) (t+1,t-2)
  by_cases small : n=10
  · have mid : t=5 := by omega
    subst n;subst t;exact ten7_6
  have big : 11<n := by omega
  have live : BMove n (2,2) (t+2,t+1) (t+1,t-2) (t+1,t-1) := by
    exact ⟨by simp [OnBoard] <;> omega,by simp [KAdj,abs_le,Prod.ext_iff],by simp [Prod.ext_iff] <;> omega,
      by simp [KAdj,abs_le,Prod.ext_iff] <;> omega,Or.inr (centre_not_attacked (by simp [DefenseLine] <;> omega))⟩
  refine ⟨Or.inr ⟨_,live⟩,?_⟩
  rintro ⟨x,y⟩ ⟨_,adj,_,_,safe⟩
  simp [KAdj,abs_le,Prod.ext_iff] at adj
  have ne : (x,y)≠(t+2,t+1) := by simp [Prod.ext_iff] <;> omega
  have miss : ¬DefenseLine (t+2,t+1) (x,y) := fun h =>
    (safe.resolve_left ne) (centre_attack_leftBelow h ne (by dsimp;omega))
  simp [DefenseLine] at miss
  refine ⟨ne,?_⟩
  have loc : (x=t ∧ y=t-3) ∨ (x=t ∧ y=t-2) ∨ (x=t+1 ∧ y=t-3) ∨ (x=t+1 ∧ y=t-1) := by omega
  rcases loc with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩ <;> subst x <;> subst y
  all_goals try exact WestClock.evenFourth t even size
  all_goals rw [show 2*n-3-n/2-3=(2*n-3-n/2-4)+1 by omega]
  · have wm : WMove n (2,2) (t+2,t+1) (t,t-3) (2,2) (t+2,t-2) := by
      right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff],
        (0,-1),by decide,3,by decide,by simp [Prod.ext_iff] <;> omega,by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
    refine ⟨_,_,wm,?_⟩
    change After n (2*n-3-n/2-4) (2,2) (t+2,t-2) (t,t-3)
    by_cases low : t=6
    · subst t;have p:=low8_4 big
      exact ⟨p.1,fun z bm => ⟨(p.2 z bm).1,liftBudget (p.2 z bm).2 (by omega)⟩⟩
    have p:=WestClock.descent big (2*n-3-n/2-4) (t+2) (t-2) (by omega) (by omega)
    convert p using 1 <;> simp [Prod.ext_iff] <;> omega
  · have wm : WMove n (2,2) (t+2,t+1) (t,t-2) (2,2) (t+2,t-1) := by
      right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff],
        (0,-1),by decide,2,by decide,by simp [Prod.ext_iff] <;> omega,by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
    refine ⟨_,_,wm,?_⟩
    change After n (2*n-3-n/2-4) (2,2) (t+2,t-1) (t,t-2)
    have p:=WestClock.descent big (2*n-3-n/2-4) (t+2) (t-1) (by omega) (by omega)
    convert p using 1 <;> simp [Prod.ext_iff] <;> omega
  · have wm : WMove n (2,2) (t+1,t+2) (t-3,t+1) (2,2) (t-1,t+2) := by
      right;exact ⟨rfl,by simp [OnBoard] <;> omega,by simp [Prod.ext_iff] <;> omega,by simp [Prod.ext_iff],
        (-1,0),by decide,2,by decide,by simp [Prod.ext_iff] <;> omega,by intro j _ _;simp [Prod.ext_iff] <;> omega⟩
    have p:=WestClock.descent big (2*n-3-n/2-4) (t-1) (t+2) (by omega) (by omega)
    rw [show t-1-2=t-3 by omega,show t+2-1=t+1 by omega] at p
    exact swapWin (show Win n ((2*n-3-n/2-4)+1) _ _ _ from ⟨_,_,wm,p⟩)

/-- The southeastern unshared first reply of the e=0 root. -/
theorem eastReply {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t) :
    Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) (t+1,t-1) := by
  have km : WMove n (0,0) (t+2,t+1) (t+1,t-1) (1,1) (t+2,t+1) := by
    left;exact ⟨rfl,by simp [OnBoard] <;> omega,by norm_num [KAdj,Prod.ext_iff],by simp [Prod.ext_iff] <;> omega,
      by simp [Prod.ext_iff] <;> omega,by simp [KAdj,abs_le,Prod.ext_iff] <;> omega⟩
  have sh:=fun f g => @Shared.shape n 1 (t+2) (t+1) f g (Or.inr rfl) (by omega)
  rw [show t+2-1=t+1 by omega,show t+1-2=t-1 by omega] at sh
  rw [show 2*n-3-n/2-1=(2*n-3-n/2-2)+1 by omega]
  refine ⟨_,_,km,Or.inr ⟨_,(sh t t).2 ⟨by simp [OnBoard] <;> omega,by omega,by unfold Step;omega⟩⟩,?_⟩
  rintro ⟨f,g⟩ bm
  have loc:=((sh f g).1 bm).2.2
  unfold Step at loc
  refine ⟨by simp [Prod.ext_iff] <;> omega,?_⟩
  have cell : (f=t ∧ g=t) ∨ (f=t ∧ g=t-2) ∨ (f=t+1 ∧ g=t-2) := by omega
  rcases cell with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact EvenTight.tight _ even size
  · exact crossed _ even size
  · exact afterKing _ even size

/-- The diagonal even root has one remaining first reply. -/
theorem diagonalRoot {n : ℕ} (t : ℤ) (even : (n:ℤ)=2*t) (size : 5≤t)
    (last : Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) (t-1,t-1)) :
    Start n (0,0) (1,0) (t,t) ∧ Win n (2*n-3-n/2) (0,0) (1,0) (t,t) := by
  have base:=roots t 0 even size (Or.inl rfl)
  simp only [add_zero] at base
  apply base
  intro z possible fresh
  rcases possible with hit|⟨_,hit|hit⟩|⟨never,_⟩
  · exact False.elim (fresh hit)
  · simpa only [hit] using last
  · simpa only [hit] using eastReply t even size
  · omega

#print axioms eastReply
#print axioms diagonalRoot
end OMA.S_oeis_a225551.EvenShared

import SharedOrigins
import TurnSupport
namespace OMA.S_oeis_a225551.TurnSupport
open KnightRun Shared
open EdgeBridge (After)
set_option linter.unnecessarySeqFocus false

def KingReply (t : ℤ) (z : Sq) : Prop :=
  z=(t-2,t-1) ∨ z=(t-2,t) ∨ z=(t-1,t-1) ∨ z=(t,t)

theorem kingReplies {n : ℕ} {t : ℤ} (room : 5 ≤ t ∧ t+2<n) (z : Sq) :
    BMove n (1,1) (t+2,t+1) (t-1,t) z ↔ KingReply t z := by
  rcases z with ⟨f,g⟩
  constructor
  · rintro ⟨_,adj,_,_,safe⟩
    simp [KAdj,Prod.ext_iff,abs_le] at adj
    have ne : (f,g)≠(t+2,t+1) := by simp [Prod.ext_iff];omega
    have miss : ¬DefenseLine (t+2,t+1) (f,g) := fun h =>
      (safe.resolve_left ne) (centre_attack_leftBelow h ne (Or.inr (by dsimp;omega)))
    simp [DefenseLine] at miss
    simp [KingReply,Prod.ext_iff];omega
  · rintro (h|h|h|h) <;> simp [Prod.ext_iff] at h <;>
      exact ⟨by simp [OnBoard];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
        by simp [Prod.ext_iff];omega,by simp [KAdj,abs_le,Prod.ext_iff];omega,
        Or.inr (centre_not_attacked (by simp [DefenseLine];omega))⟩

private theorem mount {n : ℕ} {t : ℤ} (room : 5 ≤ t ∧ t+2<n) :
    WMove n (1,1) (t+2,t+1) (t-2,t-1) (1,1) (t-1,t+1) := by
  right;refine ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],
    (-1,0),by decide,3,by decide,by simp [Prod.ext_iff];omega,?_⟩
  intro j _ _;simp [Prod.ext_iff];omega

/-- The southwest black reply after the king-first repair is completely paid
on every even board, with the mounting queen move included. -/
theorem evenSouthwest {n : ℕ} {t : ℤ} (size : 5 ≤ t) (even : (n:ℤ)=2*t) :
    Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) (t-2,t-1) := by
  let k:=2*n-3-n/2-3
  rw [show 2*n-3-n/2-2=k+1 by dsimp [k];omega]
  refine ⟨_,_,mount (by omega),?_⟩
  have h:=cornerCopy (n:=n) (by omega) (Or.inr (rfl: (1:ℤ)=1)) k (t-1) (t+1)
    (by omega) (by omega) (by dsimp [k];omega)
  change After n k (1,1) (t-1,t+1) (t-2,t-1)
  rwa [show (t-1)-1=t-2 by omega,show (t+1)-2=t-1 by omega] at h

/-- After the same mount, one southwest reply is already funded also on odd boards.
Two genuine reply coordinates remain for this particular continuation. -/
theorem oddSouthwest {n : ℕ} {t : ℤ} (size : 6 ≤ t) (odd : (n:ℤ)+1=2*t)
    (other : ∀ z : Sq, (z=(t-3,t) ∨ z=(t-2,t-2)) →
      Win n (2*n-3-n/2-3) (1,1) (t-1,t+1) z) :
    Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) (t-2,t-1) := by
  let k:=2*n-3-n/2-3
  rw [show 2*n-3-n/2-2=k+1 by dsimp [k];omega]
  refine ⟨_,_,mount (by omega),?_⟩
  have spec:=fun f g => @shape n 1 (t-1) (t+1) f g (Or.inr rfl) (by omega)
  have bk : ((t-1)-1,(t+1)-2)=(t-2,t-1) := by simp [Prod.ext_iff];omega
  simp only [bk] at spec
  refine ⟨Or.inr ⟨_,(spec (t-3) t).2 ⟨by simp [OnBoard];omega,by omega,by unfold Step;omega⟩⟩,?_⟩
  rintro ⟨f,g⟩ bm
  have st:=((spec f g).1 bm).2.2
  unfold Step at st
  refine ⟨by simp [Prod.ext_iff];omega,?_⟩
  by_cases done : (f,g)=(t-3,t) ∨ (f,g)=(t-2,t-2)
  · exact other _ done
  have fr : f=t-3 ∧ g=t-2 := by simp [Prod.ext_iff] at done;omega
  obtain ⟨rfl,rfl⟩:=fr
  let l:=k-1
  rw [show k=l+1 by dsimp [l,k];omega]
  have mv : WMove n (1,1) (t-1,t+1) (t-3,t-2) (1,1) (t-2,t) := by
    right;exact ⟨rfl,by simp [OnBoard];omega,by simp [Prod.ext_iff];omega,by simp [Prod.ext_iff],
      (-1,-1),by decide,1,by decide,by simp [Prod.ext_iff];omega,by intro j _ _;omega⟩
  refine ⟨_,_,mv,?_⟩
  have h:=cornerCopy (n:=n) (by omega) (Or.inr (rfl: (1:ℤ)=1)) l (t-2) t
    (by omega) (by omega) (by dsimp [l,k];omega)
  change After n l (1,1) (t-2,t) (t-3,t-2)
  rwa [show (t-2)-1=t-3 by omega] at h

/-- A different move on the shared cut, before committing to the square wall. -/
theorem kingFirst {n : ℕ} (size : 10 ≤ n)
    (finish : let t : ℤ:=((n+1)/2:ℕ)
              ∀ z, KingReply t z → ((n%2=0 ∧ z=(t-2,t-1)) → False) →
                Win n (2*n-3-n/2-2) (1,1) (t+2,t+1) z) :
    let t : ℤ:=((n+1)/2:ℕ)
    Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) (t-1,t) := by
  let t : ℤ:=((n+1)/2:ℕ)
  change Win n (2*n-3-n/2-1) (0,0) (t+2,t+1) (t-1,t)
  change ∀ z, KingReply t z → _ → _ at finish
  have room : 5 ≤ t ∧ t+2<n := by dsimp [t];omega
  have wm : WMove n (0,0) (t+2,t+1) (t-1,t) (1,1) (t+2,t+1) := by
    left;exact ⟨rfl,by simp [OnBoard];omega,by norm_num [KAdj,Prod.ext_iff],by simp [Prod.ext_iff];omega,
      by simp [Prod.ext_iff];omega,by simp [KAdj,Prod.ext_iff,abs_le];omega⟩
  rw [show 2*n-3-n/2-1=(2*n-3-n/2-2)+1 by omega]
  refine ⟨_,_,wm,Or.inr ⟨_,(kingReplies room _).2 (Or.inl rfl)⟩,?_⟩
  intro z bm
  have sh:=(kingReplies room _).1 bm
  refine ⟨by rcases sh with h|h|h|h <;> simp [h,Prod.ext_iff] <;> omega,?_⟩
  by_cases skip : n%2=0 ∧ z=(t-2,t-1)
  · obtain ⟨ev,rfl⟩:=skip
    exact evenSouthwest room.1 (by dsimp [t];omega)
  · exact finish _ sh skip

#print axioms kingReplies
#print axioms evenSouthwest
#print axioms oddSouthwest
#print axioms kingFirst
end OMA.S_oeis_a225551.TurnSupport
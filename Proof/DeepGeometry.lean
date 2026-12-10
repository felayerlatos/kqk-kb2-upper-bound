module
public import R4Rules
@[expose] public section

namespace OMA.S_oeis_a225551.SolRim4
open KnightRun Shared
set_option linter.unnecessarySeqFocus false

local macro "geo" : tactic =>
  `(tactic| (simp [OnBoard,KAdj,abs_le,Prod.ext_iff,DefenseLine] <;> omega))
local macro "bk" : tactic =>
  `(tactic| exact ⟨by geo,by geo,by geo,by geo,Or.inr (centre_not_attacked (by geo))⟩)

theorem flipY {n k : ℕ} {W Q B : Sq} (t : Win n k W Q B) :
    Win n k (W.1,(n:ℤ)-1-W.2) (Q.1,(n:ℤ)-1-Q.2) (B.1,(n:ℤ)-1-B.2) :=
  swapWin (DeepArrival.FileMirror.rotateWin (swapWin t))

theorem fifthSeal {n : ℕ} (big : 25≤n) :
    WMove n (6,(n:ℤ)-7) (6,15) (4,16) (6,(n:ℤ)-7) (5,14) := by
  right
  refine ⟨rfl,by geo,by geo,by geo,(-1,-1),by decide,1,by decide,rfl,?_⟩
  intro j lo hi
  omega

theorem fifthSealReplies {n : ℕ} {f g : ℤ} (big : 25≤n) :
    BMove n (6,(n:ℤ)-7) (5,14) (4,16) (f,g) ↔
      (f=3 ∧ (g=15 ∨ g=17)) ∨ (f=4 ∧ g=17) := by
  constructor
  · intro a
    obtain ⟨xb,gl,gn,gy,off⟩ := keepLine (by decide) (by decide : (0:ℤ)≤4 ∧ (4:ℤ)<5)
      (by decide : (14:ℤ)+1≤16) (by decide) a
    have near := a.2.1
    simp [DefenseLine] at off
    simp [KAdj,abs_le,Prod.ext_iff] at near
    omega
  · intro z
    bk

theorem fifthContactReplies {n : ℕ} {h x y f g : ℤ} (_big : 25≤n)
    (lower : 15≤y) (upper : y+5<n) (inside : 0≤x ∧ x≤4)
    (near : h-1≤y ∧ y≤h+1) :
    BMove n (6,h) (5,y) (x,y) (f,g) ↔
      (0≤f ∧ f≤3) ∧ (g=y-1 ∨ g=y+1) ∧ |x-f|≤1 := by
  constructor
  · rintro ⟨on,st,_,noK,noc⟩
    simp [OnBoard] at on
    simp [KAdj,abs_le,Prod.ext_iff] at st noK ⊢
    have ne : (f,g) ≠ ((5:ℤ),y) := by geo
    have free : ¬DefenseLine (5,y) (f,g) := fun l =>
      (noc.resolve_left ne) (defense_attack_box l ne (Or.inl (by dsimp;omega)))
    simp [DefenseLine] at free
    omega
  · rintro ⟨xb,gy,dx⟩
    simp [abs_le] at dx
    bk

def DeepTail (n k : ℕ) : Prop :=
  ∀ {h y f g : ℤ}, 15≤y → y+5<n → (h-1≤y ∧ y≤h+1) →
    (0≤f ∧ f≤3) → (g=y-1 ∨ g=y+1) → Win n k (6,h) (5,y) (f,g)

theorem fifthContact {n k : ℕ} {h x y : ℤ} (big : 25≤n) (tail : DeepTail n k)
    (inside : 0≤x ∧ x≤4) (low : 15≤y) (high : y+5<n) (near : h-1≤y ∧ y≤h+1) :
    Win n (k+1) (6,h) (5,14) (x,y) := by
  have mv : WMove n (6,h) (5,14) (x,y) (6,h) (5,y) := by
    right
    refine ⟨rfl,by geo,by geo,by geo,(0,1),by decide,(y-14).toNat,by omega,?_,?_⟩
    · geo
    · intro j jl jh
      geo
  have ch : Attacked (6,h) (5,y) (x,y) :=
    defense_attack_box (by simp [DefenseLine]) (by geo) (Or.inl (by dsimp;omega))
  refine ⟨_,_,mv,Or.inl ch,?_⟩
  rintro ⟨f,g⟩ ans
  have a := (fifthContactReplies big low high inside near).1 ans
  exact ⟨by geo,tail low high near a.1 a.2.1⟩

theorem fifthMarch {n k : ℕ} (big : 25≤n) (tail : DeepTail n k)
    (m : ℕ) {x y : ℤ}
    (hi : 15+(m:ℤ)≤(n:ℤ)-7)
    (inside : 0≤x ∧ x≤4) (ys : 15≤y ∧ y<n ∧ y≤15+(m:ℤ)+1)
    (off : ¬DefenseLine (5,14) (x,y)) :
    Win n (m+(k+1)) (6,15+(m:ℤ)) (5,14) (x,y) := by
  induction m generalizing x y with
  | zero => simpa using fifthContact big tail inside ys.1 (by omega) (by omega)
  | succ m ih =>
    by_cases near : 15+((m+1:ℕ):ℤ)≤y+1
    · exact liftBudget (fifthContact big tail inside ys.1 (by omega) (by omega)) (by omega)
    · have w : WMove n (6,15+((m+1:ℕ):ℤ)) (5,14) (x,y) (6,15+(m:ℤ)) (5,14) := by
        left
        geo
      have source : ¬(x=4 ∧ y=(14:ℤ)+1) := by simp [DefenseLine] at off; geo
      have live : ∃ z, BMove n (6,15+(m:ℤ)) (5,14) (x,y) z :=
        lineLive big (by decide) (by decide) (by decide) (by omega) ⟨ys.1,ys.2.1⟩
      rw [show m.succ+(k+1)=(m+(k+1))+1 by omega]
      refine ⟨_,_,w,Or.inr live,?_⟩
      rintro ⟨f,g⟩ ans
      obtain ⟨xb,gl,gn,gy,z⟩ := keepLine (by decide) (by omega : 0≤x ∧ x<5)
        (by omega : (14:ℤ)+1≤y) (by omega) ans
      exact ⟨by geo,ih (by omega) (by omega) ⟨gl,gn,by omega⟩ z⟩

theorem payFifthSeal {n k : ℕ} (big : 25≤n) (tail : DeepTail n k) :
    Win n ((n-22)+(k+1)+1) (6,(n:ℤ)-7) (6,15) (4,16) := by
  have live : BMove n (6,(n:ℤ)-7) (5,14) (4,16) (4,17) :=
    (fifthSealReplies big).2 (by omega)
  have hi : 15+((n-22:ℕ):ℤ)=(n:ℤ)-7 := by omega
  refine ⟨_,_,fifthSeal big,Or.inr ⟨_,live⟩,?_⟩
  rintro ⟨f,g⟩ ans
  obtain ⟨xb,gl,gn,gy,off⟩ := keepLine (by decide) (by decide : (0:ℤ)≤4 ∧ (4:ℤ)<5)
    (by decide : (14:ℤ)+1≤16) (by decide) ans
  have paid := fifthMarch big tail (n-22) (by omega) (by omega : 0≤f ∧ f≤4) ⟨gl,gn,by omega⟩ off
  exact ⟨by geo,by simpa only [hi] using paid⟩

#print axioms fifthSeal
#print axioms fifthSealReplies
#print axioms fifthContactReplies
#print axioms fifthMarch
#print axioms payFifthSeal
end OMA.S_oeis_a225551.SolRim4


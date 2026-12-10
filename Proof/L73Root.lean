import L73Price
import L38AllQ

namespace OMA.S_oeis_a225551.SolLower73
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower72
open private legalOff57 from L57Vane
open private prefixStart68 from L68Root
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def old73 (l : ℕ) : P45 := (1,(l:ℤ)+3)
def oldLocal73 (l : ℕ) : P45 := (1-(l:ℤ),3)
def seat73 (j : ℕ) : P45 := if j%2=0 then (2,2) else (3,2)

local macro "geo73" : tactic =>
  `(tactic| (simp [at73,O73,loc72,pt71,uf71,diagC69,add45,sub45,OnBoard,KAdj,Apart,close57,abs_le,
    Prod.ext_iff,DefenseLine,farK68,sideDist42,dec68,old73,oldLocal73,orig38,Cap38,white73,queen73] at * <;> omega))

theorem oldShift73 (l : ℕ) : loc72 l (oldLocal73 l)=old73 l := by geo73

theorem firstQueen73 {l : ℕ} (big : 9≤l) :
    WMove (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (0,0) (old73 l) := by
  refine Or.inr ⟨rfl,by geo73,by geo73,by geo73,(0,1),by decide,l+3,by omega,by geo73,?_⟩
  intro j _ _ h
  rcases h with h|h <;> geo73

theorem rootSeed73 {l : ℕ} (big : 9≤l) :
    BMove (2*l+1) (0,0) (old73 l) (orig38 (l:ℤ)) (loc72 l (2,2)) ∧ loc72 l (2,2)≠old73 l :=
  legalOff57 (by geo73) (by geo73) (by geo73) (by geo73)

theorem approach73 {l j : ℕ} (big : 9≤l) (room : j≤l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) j 1 ((j:ℤ),(j:ℤ)) (old73 l) (loc72 l (seat73 j)) := by
  induction j with
  | zero =>
    have rep := rootSeed73 big
    exact RootLine38.queen RootLine38.nil (firstQueen73 big) (by geo73) rep.1 rep.2
  | succ j ih =>
    have h := ih (by omega)
    have either : (seat73 j=(2,2) ∧ seat73 (j+1)=(3,2)) ∨
        (seat73 j=(3,2) ∧ seat73 (j+1)=(2,2)) := by
      by_cases e : j%2=0
      · simp [seat73,e,(by omega : (j+1)%2=1)]
      · simp [seat73,e,(by omega : (j+1)%2=0)]
    have step (x y : ℤ) (xy : (x=2 ∧ y=3) ∨ (x=3 ∧ y=2))
        (pre : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) j 1 ((j:ℤ),(j:ℤ))
          (old73 l) (loc72 l (x,2))) :
        RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (j+1) 1 (((j+1:ℕ):ℤ),((j+1:ℕ):ℤ))
          (old73 l) (loc72 l (y,2)) := by
      rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have m : WMove (2*l+1) ((j:ℤ),(j:ℤ)) (old73 l) (loc72 l (2,2))
            (((j+1:ℕ):ℤ),((j+1:ℕ):ℤ)) (old73 l) :=
          Or.inl ⟨rfl,by geo73,by geo73,by geo73,by geo73,by geo73⟩
        have r := legalOff57 (n:=2*l+1) (b:=loc72 l (2,2)) (f:=loc72 l (3,2))
          (w:=(((j+1:ℕ):ℤ),((j+1:ℕ):ℤ))) (q:=old73 l) (by geo73) (by geo73) (by geo73) (by geo73)
        exact pre.king m r.1 r.2
      · have m : WMove (2*l+1) ((j:ℤ),(j:ℤ)) (old73 l) (loc72 l (3,2))
            (((j+1:ℕ):ℤ),((j+1:ℕ):ℤ)) (old73 l) :=
          Or.inl ⟨rfl,by geo73,by geo73,by geo73,by geo73,by geo73⟩
        have r := legalOff57 (n:=2*l+1) (b:=loc72 l (3,2)) (f:=loc72 l (2,2))
          (w:=(((j+1:ℕ):ℤ),((j+1:ℕ):ℤ))) (q:=old73 l) (by geo73) (by geo73) (by geo73) (by geo73)
        exact pre.king m r.1 r.2
    rcases either with ⟨α,β⟩|⟨α,β⟩ <;> rw [α] at h <;> rw [β]
    · exact step 2 3 (Or.inl ⟨rfl,rfl⟩) h
    · exact step 3 2 (Or.inr ⟨rfl,rfl⟩) h

theorem beforeContactWide73 {l j : ℕ} (earlier : j<l) :
    modeWide38 l 4 ((j:ℤ),(j:ℤ)) (loc72 l (seat73 j)) := by
  exact Or.inl (by simp; omega)

abbrev contactW73 (l : ℕ) := loc72 l (0,0)
abbrev contactB73 (l : ℕ) := loc72 l (seat73 l)

theorem contact73 {l : ℕ} (big : 9≤l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) l 1 (contactW73 l) (old73 l) (contactB73 l) ∧
    Pair38 (2*l+1) (2*(l:ℤ)+4) ((l:ℤ)+3) (old73 l) (contactB73 l) ∧
    ¬modeWide38 l 4 (contactW73 l) (contactB73 l) := by
  refine ⟨approach73 big le_rfl,?_,?_⟩
  · by_cases h : l%2=0
    · simp only [contactB73,seat73,if_pos h]
      exact ⟨loc72 l (3,2),by geo73,by geo73,by geo73,by geo73,by geo73,by geo73,by geo73,by geo73⟩
    · simp only [contactB73,seat73,if_neg h]
      exact ⟨loc72 l (2,2),by geo73,by geo73,by geo73,by geo73,by geo73,by geo73,by geo73,by geo73⟩
  · unfold modeWide38 Far38
    by_cases h : l%2=0 <;> simp [contactW73,contactB73,seat73,h,loc72,diagC69,add45] <;> omega

theorem startContact73 {l : ℕ} (big : 9≤l) :
    Start (2*l+1) (contactW73 l) (old73 l) (contactB73 l) := by
  have orig : Start (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) := by
    have h : ¬DefenseLine (1,0) (orig38 (l:ℤ)) := by simp [DefenseLine]; omega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked h⟩ <;>
      simp [OnBoard,orig38,KAdj,abs_le,Prod.ext_iff] <;> omega
  exact prefixStart68 orig (contact73 big).1

/-- All required old-ray shelves are off the row y=3, within two
rows of it and at least one file to the right of the centre. -/
private theorem oldStatic73 {l : ℕ} {R : List P45} (big : 9≤l)
    (shape : Static61 (-20,3) R)
    (box : ∀ p∈R, 1≤p.1 ∧ 1≤p.2 ∧ p.2≤5 ∧ p.2≠3) :
    Static61 (oldLocal73 l) R := by
  refine ⟨?_,shape.2⟩
  intro p hp
  have h := box p hp
  simp [DefenseLine,oldLocal73,Prod.ext_iff]
  omega

def lowShelf73 : List P45 := [(2,1),(2,2),(3,1),(3,2),(4,1),(4,2)]
def highShelf73 : List P45 := [(4,4),(4,5),(5,4),(5,5)]

theorem lowHot73 {l k : ℕ} {w b : P45} (big : 9≤l) (hb : b∈lowShelf73) :
    Keep45 (2*l+1) (floors45 (2*l+1) (fun s => baseF73 l s+1)) (old73 l) k w (loc72 l b) := by
  have geom := reserveCertified69 (by decide : reserveCheck69 (-20,3) lowShelf73=true)
  have all (p : P45) (hp : p∈lowShelf73) :
      (1≤p.1 ∧ 1≤p.2 ∧ p.2≤5 ∧ p.2≠3) ∧
      floors45 (2*l+1) (fun s => baseF73 l s+1) (loc72 l p) := by
    simp [lowShelf73] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by decide,?_⟩ <;> intro s <;> cases s <;> geo73
  have keep := keepTranslated71 (k:=k) (O:=diagC69 l) (w:=w) (by intro s; geo73)
    (oldStatic73 big geom (fun p hp => (all p hp).1)) (fun p hp => (all p hp).2) hb
  simpa only [oldShift73] using keep

theorem highHold73 {l k : ℕ} {w b : P45} (big : 9≤l) (hb : b∈highShelf73) :
    Keep45 (2*l+1) (floors45 (2*l+1) (baseF73 l)) (old73 l) k w (loc72 l b) := by
  have geom := reserveCertified69 (by decide : reserveCheck69 (-20,3) highShelf73=true)
  have all (p : P45) (hp : p∈highShelf73) :
      (1≤p.1 ∧ 1≤p.2 ∧ p.2≤5 ∧ p.2≠3) ∧
      floors45 (2*l+1) (baseF73 l) (loc72 l p) := by
    simp [highShelf73] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> refine ⟨by decide,?_⟩ <;> intro s <;> cases s <;> geo73
  have keep := keepTranslated71 (k:=k) (O:=diagC69 l) (w:=w) (by intro s; geo73)
    (oldStatic73 big geom (fun p hp => (all p hp).1)) (fun p hp => (all p hp).2) hb
  simpa only [oldShift73] using keep

theorem lowHold73 {l k : ℕ} {w b : P45} (big : 9≤l) (hb : b∈lowShelf73) :
    Keep45 (2*l+1) (floors45 (2*l+1) (baseF73 l)) (old73 l) k w (loc72 l b) := by
  apply weakenKeep72 _ (lowHot73 big hb)
  intro p h s
  have b := h s
  change baseF73 l s + 1 ≤ _ at b
  omega

/-- At the temporarily blocked old queen row, there are two seats
straddling it, both with full old Keep. A White King cannot block
both while remaining nonadjacent to the gate. -/
theorem gateHold73 {l k : ℕ} {w : P45} (big : 9≤l) :
    Keep45 (2*l+1) (floors45 (2*l+1) (baseF73 l)) (old73 l) k w (loc72 l (4,3)) := by
  have here : floors45 (2*l+1) (baseF73 l) (loc72 l (4,3)) := by intro s; cases s <;> geo73
  cases k with
  | zero => exact here
  | succ k =>
    refine ⟨here,?_⟩
    intro U _ _ safe
    have options : ¬close57 (loc72 l (4,2)) U ∨ ¬close57 (loc72 l (4,4)) U := by
      by_contra! bad
      change OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Apart U (loc72 l (4,3)) at safe
      simp [OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.Apart,close57,loc72,diagC69,add45,abs_le] at safe bad
      omega
    rcases options with a|a
    · have r := legalOff57 (n:=2*l+1) (q:=old73 l) (b:=loc72 l (4,3)) (f:=loc72 l (4,2))
        (by geo73) (by geo73) a (by geo73)
      exact ⟨_,r.1,Or.inr (lowHold73 big (by decide : ((4,2):P45)∈lowShelf73))⟩
    · have r := legalOff57 (n:=2*l+1) (q:=old73 l) (b:=loc72 l (4,3)) (f:=loc72 l (4,4))
        (by geo73) (by geo73) a (by geo73)
      exact ⟨_,r.1,Or.inr (highHold73 big (by decide : ((4,4):P45)∈highShelf73))⟩

theorem shieldGate73 {l : ℕ} (big : 9≤l) :
    ¬Attacked (loc72 l (1,3)) (old73 l) (loc72 l (4,3)) := by
  rintro ⟨d,listed,k,pos,hit,clear⟩
  simp [dirs] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [loc72,diagC69,add45,old73,Prod.ext_iff] at hit
  all_goals
    first
    | omega
    | exact clear l (by omega) (by omega) (by geo73)

theorem blankGateReply73 {l : ℕ} {b : ℤ} (big : 9≤l) (bv : b=3 ∨ b=4) :
    BMove (2*l+1) (loc72 l (1,3)) (old73 l) (loc72 l (b,2)) (loc72 l (4,3)) ∧
      loc72 l (4,3)≠old73 l := by
  rcases bv with rfl|rfl <;>
    exact ⟨⟨by geo73,by geo73,by geo73,by geo73,Or.inr (shieldGate73 big)⟩,by geo73⟩

/-- All five chosen King replies before the test are legal and
their intermediate floors have full Keep: below the ray, at the
shielded gate, and on the cold side of the old Queen's row. -/
theorem coldPath73 {l : ℕ} (big : 9≤l) :
    BankLine68 (2*l+1) (contactW73 l) (old73 l) (contactB73 l) 5 0 0 false
      (at73 l white73) (old73 l) (at73 l (0,0)) := by
  let a : ℤ := if l%2=0 then 2 else 3
  let b : ℤ := if l%2=0 then 3 else 4
  let c : ℤ := if l%2=0 then 4 else 3
  have alt : (a=2 ∧ b=3 ∧ c=4) ∨ (a=3 ∧ b=4 ∧ c=3) := by
    by_cases h : l%2=0 <;> simp [a,b,c,h]
  have initial : contactB73 l=loc72 l (a,2) := by
    by_cases h : l%2=0 <;> simp [contactB73,seat73,a,h]
  have z : BankLine68 (2*l+1) (contactW73 l) (old73 l) (loc72 l (a,2)) 0 0 0 true
      (contactW73 l) (old73 l) (loc72 l (a,2)) := .nil
  have w1 : WMove (2*l+1) (contactW73 l) (old73 l) (loc72 l (a,2)) (loc72 l (0,1)) (old73 l) :=
    Or.inl ⟨rfl,by geo73,by geo73,by geo73,by (rcases alt with ⟨A,_,_⟩|⟨A,_,_⟩ <;> rw [A] <;> geo73),
      by (rcases alt with ⟨A,_,_⟩|⟨A,_,_⟩ <;> rw [A] <;> geo73)⟩
  have r1 : BMove (2*l+1) (loc72 l (0,1)) (old73 l) (loc72 l (a,2)) (loc72 l (b,2)) ∧
      loc72 l (b,2)≠old73 l := by
    rcases alt with ⟨A,B,_⟩|⟨A,B,_⟩ <;> rw [A,B] <;> exact legalOff57 (by geo73) (by geo73) (by geo73) (by geo73)
  have w2 : WMove (2*l+1) (loc72 l (0,1)) (old73 l) (loc72 l (b,2)) (loc72 l (1,2)) (old73 l) := by
    rcases alt with ⟨_,B,_⟩|⟨_,B,_⟩ <;> rw [B] <;> exact Or.inl ⟨rfl,by geo73,by geo73,by geo73,by geo73,by geo73⟩
  have r2 : BMove (2*l+1) (loc72 l (1,2)) (old73 l) (loc72 l (b,2)) (loc72 l (c,2)) ∧
      loc72 l (c,2)≠old73 l := by
    rcases alt with ⟨_,B,C⟩|⟨_,B,C⟩ <;> rw [B,C] <;> exact legalOff57 (by geo73) (by geo73) (by geo73) (by geo73)
  have w3 : WMove (2*l+1) (loc72 l (1,2)) (old73 l) (loc72 l (c,2)) (loc72 l (1,3)) (old73 l) := by
    rcases alt with ⟨_,_,C⟩|⟨_,_,C⟩ <;> rw [C] <;> exact Or.inl ⟨rfl,by geo73,by geo73,by geo73,by geo73,by geo73⟩
  have r3 := blankGateReply73 (b:=c) big (by
    rcases alt with ⟨_,_,h⟩|⟨_,_,h⟩
    · exact Or.inr h
    · exact Or.inl h)
  have w4 : WMove (2*l+1) (loc72 l (1,3)) (old73 l) (loc72 l (4,3)) (loc72 l (1,4)) (old73 l) :=
    Or.inl ⟨rfl,by geo73,by geo73,by geo73,by geo73,by geo73⟩
  have r4 : BMove (2*l+1) (loc72 l (1,4)) (old73 l) (loc72 l (4,3)) (loc72 l (4,4)) ∧
      loc72 l (4,4)≠old73 l := legalOff57 (by geo73) (by geo73) (by geo73) (by geo73)
  have w5 : WMove (2*l+1) (loc72 l (1,4)) (old73 l) (loc72 l (4,4)) (loc72 l (2,4)) (old73 l) :=
    Or.inl ⟨rfl,by geo73,by geo73,by geo73,by geo73,by geo73⟩
  have r5 : BMove (2*l+1) (loc72 l (2,4)) (old73 l) (loc72 l (4,4)) (loc72 l (5,5)) ∧
      loc72 l (5,5)≠old73 l := legalOff57 (by geo73) (by geo73) (by geo73) (by geo73)
  have h1 := z.king (next:=true) w1 r1.1 r1.2
  have h2 := h1.king (next:=true) w2 r2.1 r2.2
  have h3 := h2.king (next:=true) w3 r3.1 r3.2
  have h4 := h3.king (next:=true) w4 r4.1 r4.2
  have h5 := h4.king (next:=false) w5 r5.1 r5.2
  rw [initial]
  simpa [at73,O73,loc72,diagC69,add45,white73,sub_eq_add_neg,add_assoc] using h5

theorem coldMove73 {l : ℕ} (big : 9≤l) :
    WMove (2*l+1) (at73 l white73) (old73 l) (at73 l (0,0)) (at73 l white73) (at73 l queen73) := by
  refine Or.inr ⟨rfl,by geo73,by geo73,by geo73,(1,0),by decide,l+3,by omega,by geo73,?_⟩
  intro i _ _ hit
  rcases hit with h|h <;> geo73

theorem rootedCorner73 {l : ℕ} (big : 9≤l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+5) 1 (at73 l white73) (old73 l) (at73 l (0,0)) ∧
    Bill68 (baseF73 l) (baseF73 l) (fun _ => 0) 0 0 ∧
    (∀ k, Keep45 (2*l+1) (floors45 (2*l+1) (baseF73 l)) (old73 l) k (at73 l white73) (at73 l (0,0))) ∧
    WMove (2*l+1) (at73 l white73) (old73 l) (at73 l (0,0)) (at73 l white73) (at73 l queen73) := by
  refine ⟨joinTrace70 (contact73 big).1 (bankRoot72 (coldPath73 big)),?_,?_,coldMove73 big⟩
  · simp [Bill68,total68]
  · intro k
    have keep := highHold73 (k:=k) (w:=at73 l white73) big (by decide : ((5,5):P45)∈highShelf73)
    simpa [at73,O73,loc72,diagC69,add45] using keep

#print axioms approach73
#print axioms beforeContactWide73
#print axioms contact73
#print axioms gateHold73
#print axioms shieldGate73
#print axioms rootedCorner73
end OMA.S_oeis_a225551.SolLower73
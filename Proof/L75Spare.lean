import L75Relay

namespace OMA.S_oeis_a225551.SolLower75
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower57 SolLower61 SolLower68 SolLower69 SolLower70 SolLower71 SolLower73 SolLower74
open private pos41 from L41Rebate
open private prefixStart68 from L68Root
open private legalOff57 from L57Vane
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-- The old shelf must remain geometrically usable after the
actual slide. Its safety is uniform over all future King moves,
not inferred from the first reply having stock. -/
theorem clearShelf75 {n k : ℕ} {F : R45} {w q Q b : P45} {S : List P45}
    (old : Static61 q S) (newRay : ∀ f∈S, ¬DefenseLine Q f)
    (on : ∀ f∈S, OnBoard n f) (fit : ∀ f∈S, floors45 n (plus75 F 1) f)
    (seat : b∈S) (sep : Apart w b) :
    ∃ f, BMove n w Q b f ∧ f≠Q ∧ Keep45 n (floors45 n (plus75 F 1)) Q k w f := by
  have shape : Static61 Q S := ⟨newRay,old.2⟩
  have gap := pos41 sep
  obtain ⟨f,r,nq,hf⟩ := staticStep61 seat shape on (kingFar61 gap.1 gap.2)
  exact ⟨f,r,nq,keepSeatProperty73 shape on fit hf⟩

/-- With the actual first slide staying clear of the old shelf,
the next arbitrary-length King phase and actual second Queen
fit the original residual clock unconditionally on directions. -/
theorem clearSlideRelay75 {n k : ℕ} {F : R45} {w q Q b : P45} {S : List P45}
    (old : Static61 q S) (newRay : ∀ f∈S, ¬DefenseLine Q f)
    (on : ∀ f∈S, OnBoard n f) (fit : ∀ f∈S, floors45 n (plus75 F 1) f)
    (seat : b∈S) (sep : Apart w b) (pos : ∀ s, 1≤F s)
    (room : width45 n (plus75 F (-1))) (st : Start n w q b)
    (slide : WMove n w q b w Q)
    (all : ∀ f, BMove n w Q b f → f≠Q ∧ Win n k w Q f) :
    ∃ f, BMove n w Q b f ∧ f≠Q ∧ Nonempty (RelayOne75 n k w Q f (plus75 F (-1))) := by
  obtain ⟨f,r,nq,heat⟩ := clearShelf75 (k:=k) old newRay on fit seat sep
  have eq : plus75 (plus75 F (-1)) 2=plus75 F 1 := by
    funext s
    simp [plus75]
    omega
  exact ⟨f,r,nq,relayOne75 (by intro s; have h := pos s; change 0≤F s-1; omega)
    room (eq.symm ▸ heat) (stepStart st slide r nq) (all f r).2⟩

abbrev Fnamed75 (l : ℕ) := frame74 l 3
abbrev inwardSeat75 (l : ℕ) := atL74 l (1,0)
def inwardShelf75 : List P45 := [(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0)]

local macro "geo75" : tactic =>
  `(tactic| (simp [atL74,KAdj,abs_le,Prod.ext_iff,Apart,close57,DefenseLine,OnBoard,Cap38,
    add45,sub45,uf71,frame74,plus75,sideDist42,orig38] at * <;> omega))

/-- Keep the first Black reply of the named root, but do not
re-enter the old pair at the second opening Queen. This is a
real Black alternative on the same original clock. It does
not assert the old diagonal score for the new seats. -/
theorem namedInward75 {l k : ℕ} (big : 9≤l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) 0 2 (0,0) (qOld74 l) (inwardSeat75 l) ∧
    Keep45 (2*l+1) (floors45 (2*l+1) (plus75 (Fnamed75 l) 3))
      (qOld74 l) k (0,0) (inwardSeat75 l) := by
  have first := nFirstRep74 big
  have tr : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) 0 1 (0,0) (qFirst74 l) (qSeed74 l) :=
    .queen .nil (nFirst74 big) (by geo75) first.1 first.2
  have r : BMove (2*l+1) (0,0) (qOld74 l) (qSeed74 l) (inwardSeat75 l) ∧ inwardSeat75 l≠qOld74 l :=
    legalOff57 (by geo75) (by geo75) (by geo75) (by geo75)
  have geom := reserveCertified69 (by decide : reserveCheck69 (2,2) inwardShelf75=true)
  have fit (p : P45) (hp : p∈inwardShelf75) :
      floors45 (2*l+1) (plus75 (Fnamed75 l) 3) (atL74 l p) := by
    simp [inwardShelf75] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> cases s <;> geo75
  exact ⟨tr.queen (nReset74 big) (by geo75) r.1 r.2,
    keepTranslated71 (by intro s; geo75) geom fit (by decide)⟩

structure NamedRepair75 (l k : ℕ) where
  out : RelayTwo75 (2*l+1) k (0,0) (qOld74 l) (inwardSeat75 l)
    (Fnamed75 l) (Fnamed75 l) (fun _ => 0) 0 0
  actual : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ))
    (out.first.j+out.second.j) 4 out.second.w out.second.q out.second.b
  clock : 2+out.first.j+1+out.second.j+1+out.second.k=k+2

/-- Same opening White moves, actual earlier different Black
reply. Arbitrary King runs on either side of the first ordinary
relocation. No new clock is issued after the earlier switch. -/
theorem namedTwoOrdinary75 {l k : ℕ} (big : 9≤l)
    (win : Win (2*l+1) k (0,0) (qOld74 l) (inwardSeat75 l)) :
    Nonempty (NamedRepair75 l k) := by
  have path := namedInward75 (k:=k) big
  have base := originalStart74 (n:=2*l+1) (L:=(l:ℤ)) (by omega) (by omega)
  have st := prefixStart68 base path.1
  have width : width45 (2*l+1) (plus75 (Fnamed75 l) 1) := by
    simp [width45,plus75,frame74,uf71]
    omega
  have bill : Bill68 (Fnamed75 l) (Fnamed75 l) (fun _ => 0) 0 0 := by simp [Bill68,total68]
  obtain ⟨rel⟩ := relayTwo75 (by intro s; geo75) width path.2 bill st win
  have time := rel.clock
  exact ⟨⟨rel,by simpa using joinTrace70 path.1 rel.allMoves,by omega⟩⟩



/-- The same actual inward opening reply can even start a lower
score-1 quiet pair. The two-ordinary relay uses the wider 6-seat
area, whose minimum score need not remain 1. -/
theorem namedInwardPair75 {l : ℕ} (big : 9≤l) :
    Pair38 (2*l+1) (2*(l:ℤ)+1) ((l:ℤ)+1) (qOld74 l) (inwardSeat75 l) :=
  ⟨atL74 l (0,1),by geo75,by geo75,by geo75,by geo75,by geo75,by geo75,by geo75,by geo75⟩

/-- The stronger box is not available for free in the old
diagonal accounting at the second opening Queen. Within the two-step square,
any off-ray seat has coordinate-sum at most 1, not the old 2. -/
theorem inwardScoreConflict75 {p : P45}
    (x : p.1≤2) (y : p.2≤2) (safe : ¬DefenseLine ((2,2):P45) p) : p.1+p.2≤1 := by
  simp [DefenseLine] at safe
  omega

#print axioms inwardScoreConflict75
#print axioms clearShelf75
#print axioms clearSlideRelay75
#print axioms namedInward75
#print axioms namedInwardPair75
#print axioms namedTwoOrdinary75
end OMA.S_oeis_a225551.SolLower75

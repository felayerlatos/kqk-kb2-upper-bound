import L50Geometry

namespace OMA.S_oeis_a225551.SolLower50
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46
open SolLower47 SolLower48 SolLower49
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def wMarch50 (L : ℤ) (i : ℕ) : P45 := loc45 L ((i:ℤ)-1) (-(i:ℤ)-1)
def bMarch50 (L : ℤ) (i : ℕ) : P45 := loc45 L (3+max 0 ((i:ℤ)-2)) (-(i:ℤ))

def altWest50 (L : ℤ) (g : ℕ) : P45 := loc45 L ((g:ℤ)+3) (-(g:ℤ)-3)
def altNorth50 (L : ℤ) (g : ℕ) : P45 := loc45 L ((g:ℤ)+4) (-(g:ℤ)-1)
def tightB50 (L : ℤ) (g : ℕ) : P45 := nose50 L ((g:ℤ)+4)
def tightW50 (L : ℤ) (g : ℕ) : P45 := muzzle50 L ((g:ℤ)+3)
def clashW50 (L : ℤ) (g : ℕ) : P45 := muzzle50 L ((g:ℤ)+4)
def remain50 (L : ℤ) (g : ℕ) : ℕ := (2*L-2*(g:ℤ)-8).toNat

local macro "pathGeo50" : tactic =>
  `(tactic| (simp [wMarch50,bMarch50,altWest50,altNorth50,tightB50,tightW50,clashW50,
    nose50,muzzle50,longQ50,orig38,outer38,loc45,OnBoard,KAdj,DefenseLine,Prod.ext_iff,abs_le] at * <;> omega))

theorem march50 {n i : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1)
    (room : (i:ℤ)+6≤L) :
    Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) i 0 0 false
      (wMarch50 L i) (checkQ43 L) (bMarch50 L i) := by
  induction i with
  | zero =>
    have w : wMarch50 L 0=lowWhite43 L := by pathGeo50
    have b : bMarch50 L 0=westSeat43 L := by pathGeo50
    rw [w,b]
    exact Tape41.nil
  | succ i ih =>
    have mv : WMove n (wMarch50 L i) (checkQ43 L) (bMarch50 L i)
        (wMarch50 L (i+1)) (checkQ43 L) :=
      Or.inl ⟨rfl,by pathGeo50,by pathGeo50,by pathGeo50,by pathGeo50,by pathGeo50⟩
    have rep : BMove n (wMarch50 L (i+1)) (checkQ43 L) (bMarch50 L i) (bMarch50 L (i+1)) :=
      ⟨by pathGeo50,by pathGeo50,by pathGeo50,by pathGeo50,
        Or.inr (centre_not_attacked (by pathGeo50))⟩
    exact (ih (by omega)).king mv rep (by pathGeo50)

theorem pivot50 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1)
    (pos : 1≤g) (room : (g:ℤ)+8≤L) :
    Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) (g+1) 1 0 true
      (wMarch50 L (g+1)) (longQ50 L) (nose50 L ((g:ℤ)+3)) := by
  have p := march50 (i:=g+1) board (by omega)
  have mv : WMove n (wMarch50 L (g+1)) (checkQ43 L) (bMarch50 L (g+1))
      (wMarch50 L (g+1)) (longQ50 L) := by
    right
    refine ⟨rfl,by pathGeo50,by pathGeo50,by pathGeo50,(-1,-1),by decide,1,
      by decide,by pathGeo50,?_⟩
    intro i lo hi _
    omega
  have rep : BMove n (wMarch50 L (g+1)) (longQ50 L) (bMarch50 L (g+1)) (nose50 L ((g:ℤ)+3)) :=
    ⟨by pathGeo50,by pathGeo50,by pathGeo50,by pathGeo50,
      Or.inr (centre_not_attacked (by pathGeo50))⟩
  exact p.queen mv (by pathGeo50) rep (by pathGeo50)

theorem chooseW50 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1)
    (pos : 1≤g) (room : (g:ℤ)+8≤L) :
    WMove n (wMarch50 L (g+1)) (longQ50 L) (nose50 L ((g:ℤ)+3)) (tightW50 L g) (longQ50 L) :=
  Or.inl ⟨rfl,by pathGeo50,by pathGeo50,by pathGeo50,by pathGeo50,by pathGeo50⟩

/-- At the SAME preceding white king move all three seats are real. -/
theorem priorSeats50 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1)
    (pos : 1≤g) (room : (g:ℤ)+8≤L) (f : P45) :
    BMove n (tightW50 L g) (longQ50 L) (nose50 L ((g:ℤ)+3)) f ↔
      f=altWest50 L g ∨ f=tightB50 L g ∨ f=altNorth50 L g := by
  have h := crossTable50 (x:=(g:ℤ)+3) board (by omega) (by omega) f
  change BMove n (muzzle50 L ((g:ℤ)+3)) (longQ50 L) (nose50 L ((g:ℤ)+3)) f ↔ _
  rw [h]
  simp [altWest50,tightB50,altNorth50,nose50,loc45,Prod.ext_iff] <;> omega

theorem jointPaths50 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1)
    (pos : 1≤g) (room : (g:ℤ)+8≤L) :
    Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) (g+2) 1 0 false
      (tightW50 L g) (longQ50 L) (tightB50 L g) ∧
    Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) (g+2) 1 0 false
      (tightW50 L g) (longQ50 L) (altWest50 L g) ∧
    Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) (g+2) 1 0 false
      (tightW50 L g) (longQ50 L) (altNorth50 L g) := by
  have p := pivot50 board pos room
  have mv := chooseW50 board pos room
  have s (f : P45) (x : f=altWest50 L g ∨ f=tightB50 L g ∨ f=altNorth50 L g) :
      Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) (g+2) 1 0 false
        (tightW50 L g) (longQ50 L) f := by
    have b := (priorSeats50 board pos room f).2 x
    refine p.king mv b ?_
    rcases x with h|h|h <;> rw [h] <;> pathGeo50
  exact ⟨s _ (Or.inr (Or.inl rfl)),s _ (Or.inl rfl),s _ (Or.inr (Or.inr rfl))⟩

theorem appendRoot50 {n j z i e d : ℕ} {A P C w q b U Q f : P45} {last : Bool}
    (p : RootLine38 n A P C j z w q b)
    (t : Tape41 n w q b i e d last U Q f) :
    RootLine38 n A P C (j+i) (z+e) U Q f := by
  induction t with
  | nil => exact p
  | @king t u d last w' q' b' U f _ mv r nc ih =>
    have h := ih.king mv r nc
    have e : j+(t+1)=j+t+1 := by omega
    rw [e]
    exact h
  | @queen t u d last w' q' b' Q f _ mv ch r nc ih =>
    have h := ih.queen mv ch r nc
    have e : z+(u+1)=z+u+1 := by omega
    rw [e]
    exact h

theorem chainRoot50 {n j z i e : ℕ} {A P C w q b U Q f : P45}
    (p : RootLine38 n A P C j z w q b)
    (t : RootLine38 n w q b i e U Q f) :
    RootLine38 n A P C (j+i) (z+e) U Q f := by
  induction t with
  | nil => exact p
  | @king t u w' q' b' U f _ mv r nc ih =>
    have h := ih.king mv r nc
    have e : j+(t+1)=j+t+1 := by omega
    rw [e]
    exact h
  | @queen t u w' q' b' Q f _ mv ch r nc ih =>
    have h := ih.queen mv ch r nc
    have e : z+(u+1)=z+u+1 := by omega
    rw [e]
    exact h

/-- Same fixed root as lower38/42, exact named depth L+4 for even L. -/
theorem namedPrefix50 (l : ℕ) (big : 6≤l) (even : l%2=0) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+1) 3
      (lowWhite43 (l:ℤ)) (checkQ43 (l:ℤ)) (westSeat43 (l:ℤ)) := by
  have board : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  obtain ⟨a,b,p,_⟩ := quietEntry42 l big even
  have first : RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) 0 1
      (0,0) (2,0) (outer38 (l:ℤ)) :=
    RootLine38.nil.queen a (by decide) b (by pathGeo50)
  have t := chainRoot50 first p
  obtain ⟨s,_,mq⟩ := beforeBoxBreak43 (H:=0) board (by omega)
  have q := appendRoot50 t s.tape
  have rep := (pivotsSouthwest43 board (by omega)).1
  have h := q.queen mq (by pathGeo50) rep (by pathGeo50)
  simpa only [Nat.zero_add] using h

theorem rootJoint50 (l g : ℕ) (even : l%2=0) (pos : 1≤g) (room : g+8≤l) :
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+1+(g+2)) 4
      (tightW50 (l:ℤ) g) (longQ50 (l:ℤ)) (tightB50 (l:ℤ) g) ∧
    RootLine38 (2*l+1) (0,0) (1,0) (orig38 (l:ℤ)) (l+1+(g+2)) 4
      (tightW50 (l:ℤ) g) (longQ50 (l:ℤ)) (altWest50 (l:ℤ) g) := by
  have board : ((2*l+1:ℕ):ℤ)=2*(l:ℤ)+1 := by omega
  have entry := namedPrefix50 l (by omega) even
  obtain ⟨bad,good,_⟩ := jointPaths50 board pos (by omega)
  exact ⟨appendRoot50 entry bad,appendRoot50 entry good⟩

#print axioms march50
#print axioms priorSeats50
#print axioms jointPaths50
#print axioms namedPrefix50
#print axioms rootJoint50
end OMA.S_oeis_a225551.SolLower50

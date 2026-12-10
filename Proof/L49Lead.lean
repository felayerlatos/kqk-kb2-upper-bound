import L48Join
import L48Forced

namespace OMA.S_oeis_a225551.SolLower49
open KnightRun Shared SolLower1 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46 SolLower47 SolLower48
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def sumDepth49 (n : ℕ) (a : Side42) (w b : P45) : ℤ :=
  sideDist42 n a w+sideDist42 n a b

/-- Signed joint progress in excess of one layer per completed round.
Unlike a gross matched-move count this refunds opposite moves. -/
def lead49 (n : ℕ) (a : Side42) (A C w b : P45) (t : ℕ) : ℤ :=
  sumDepth49 n a A C - sumDepth49 n a w b - (t:ℤ)

theorem tapeBlackDepth49 {n j z d : ℕ} {A P C w q b : P45} {last : Bool}
    (p : Tape41 n A P C j z d last w q b) (a : Side42) :
    sideDist42 n a C ≤ (j:ℤ)+(z:ℤ)+sideDist42 n a b := by
  induction p with
  | nil => simp
  | king _ _ hop _ ih =>
    have step := (abs_le.mp (kingSide42 (n:=n) a hop.2.1)).2
    push_cast
    omega
  | queen _ _ _ hop _ ih =>
    have step := (abs_le.mp (kingSide42 (n:=n) a hop.2.1)).2
    push_cast
    omega

theorem taggedLead49 {n j z d : ℕ} {A Q C w q b : P45} {last : Bool}
    {p : Tape41 n A Q C j z d last w q b} {D P : R45} {h : List Round47}
    (tag : Tags47 n A Q C p h D P) (a : Side42) :
    lead49 n a A C w b (j+z)≤P a := by
  induction tag with
  | nil => simp [lead49]
  | @king j z d last w q b U B D P hist t mv rep noc pre ih =>
    have step := (kingPays47 (s:=a) mv rep).2.2
    simp only [whiteCost47] at step
    simp [lead49,sumDepth49] at ih ⊢
    omega
  | @queen j z d last w q b V B D P hist t mv change rep noc pre ih =>
    have step := (abs_le.mp (kingSide42 (n:=n) a rep.2.1)).2
    simp [lead49,sumDepth49] at ih ⊢
    omega

/-- Exactly the same budget and two kings at the cut, independent of
which declared frame floors are still in use. -/
theorem settleLead49 {n s k K : ℕ} {a : Side42} {A C w b : P45} {e : ℤ}
    (clock : s+k=K) (tail : sumDepth49 n a w b-e≤(k:ℤ)) :
    sumDepth49 n a A C-e≤(K:ℤ)+lead49 n a A C w b s := by
  unfold lead49
  omega

theorem wallLead49 {n s k K : ℕ} {v : View46} {A C w q b : P45}
    (clock : s+k=K) (nn : 2≤n) (st : Start n w q b) (win : Win n k w q b)
    (only : Only46 n k w b (target46 v)) (gap : (k:ℤ)+2≤(view46 n v w).2)
    (lip : (view46 n v b).2≤1) :
    sumDepth49 n (target46 v) A C-2≤
      (K:ℤ)+lead49 n (target46 v) A C w b s :=
  settleLead49 clock (by
    simpa only [sumDepth49,add_comm] using
      wallBill46 (m:=sideDist42 n (target46 v) b) nn st win only gap lip (le_refl _))

theorem railLead49 {n s k K : ℕ} {v : View46} {A C w q b : P45}
    (clock : s+k=K) (nn : 2≤n) (st : Start n w q b) (win : Win n k w q b)
    (only : Only46 n k w b (target46 v)) (gap : (k:ℤ)+2≤(view46 n v w).2)
    (pair : Rail46 n v (sideDist42 n (target46 v) b) q b) :
    sumDepth49 n (target46 v) A C-1≤
      (K:ℤ)+lead49 n (target46 v) A C w b s :=
  settleLead49 clock (by simpa only [sumDepth49,add_comm] using railBill46 nn st win only gap pair)

def eastWestOffset49 : Side42 → ℤ
  | .east => 0 | .west => 4 | .south => 1 | .north => 3

theorem namedSum49 {n : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (a : Side42) :
    sumDepth49 n a (lowWhite43 L) (westSeat43 L)=2*L-2+eastWestOffset49 a := by
  cases a <;> simp [sumDepth49,sideDist42,eastWestOffset49] <;> omega

/-- A real wall cut closes if the signed lead has not spent the
target's linear margin. This does not assert that all cuts are walls. -/
theorem namedWall49 {n j z d k K : ℕ} {L : ℤ} {last : Bool}
    {v : View46} {w q b : P45} (board : (n:ℤ)=2*L+1) (nn : 2≤n)
    (p : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) j z d last w q b)
    (clock : j+z+k=K) (st : Start n w q b) (win : Win n k w q b)
    (only : Only46 n k w b (target46 v)) (gap : (k:ℤ)+2≤(view46 n v w).2)
    (lip : (view46 n v b).2≤1) :
    3*L+eastWestOffset49 (target46 v)≤L+4+(K:ℤ)+
      lead49 n (target46 v) (lowWhite43 L) (westSeat43 L) w b (j+z) ∧
    L+4+sideDist42 n (retired46 v) (westSeat43 L)-
      sideDist42 n (retired46 v) b+sumDepth49 n (target46 v) w b-2 ≤ L+4+(K:ℤ) := by
  have main := wallLead49 (A:=lowWhite43 L) (C:=westSeat43 L) clock nn st win only gap lip
  rw [namedSum49 board] at main
  have walk := tapeBlackDepth49 p (retired46 v)
  have rest := wallBill46 (m:=sideDist42 n (target46 v) b) nn st win only gap lip (le_refl _)
  unfold sumDepth49
  constructor <;> omega

/-- Literal forced family of lower48. Physical time and signed lead
are both checked before any of the forced King's word is played. -/
theorem namedLipBill49 {n r j z d K : ℕ} {L : ℤ} {last : Bool}
    (board : (n:ℤ)=2*L+1) (space : 3*(r:ℤ)+9≤(n:ℤ))
    (p : Tape41 n (lowWhite43 L) (checkQ43 L) (westSeat43 L) j z d last
      (lipW48 n r 0 0) (lipQ48 n r 0) (lipX48 n r,0))
    (clock : j+z+(2*r+4)=K)
    (win : Win n (2*r+4) (lipW48 n r 0 0) (lipQ48 n r 0) (lipX48 n r,0)) :
    2*L+2*(r:ℤ)+8≤L+4+(K:ℤ) ∧
    3*L≤L+4+(K:ℤ)+lead49 n .east (lowWhite43 L) (westSeat43 L)
      (lipW48 n r 0 0) (lipX48 n r,0) (j+z) := by
  have travel := tapeBlackDepth49 p .south
  have h1 : L≤(j:ℤ)+(z:ℤ) := by simpa [sideDist42] using travel
  have legal := legalLip48 (n:=n) (r:=r) (h:=0) (by omega) (by decide)
  have only := (lipOnly48 (h:=0) (by omega : 3*(r:ℤ)+9+0≤(n:ℤ)) (by decide)
    (LipRun48.nil (n:=n) (r:=r) (h:=0))).2
  have h2 : Only46 n (2*r+4) (lipW48 n r 0 0) (lipX48 n r,0) .east := by simpa using only
  have b : 3*L≤L+4+(K:ℤ)+lead49 n .east (lowWhite43 L) (westSeat43 L)
      (lipW48 n r 0 0) (lipX48 n r,0) (j+z) := by
    have e := (namedWall49 (v:=.se) board (by omega : 2≤n) p clock legal win h2
      (by simp [view46,lipW48]; omega) (by simp [view46])).1
    simpa [target46,eastWestOffset49] using e
  constructor
  · omega
  · exact b

/-- Under lower48's room guard the retired wall cannot be reached
on any still-live reply history, not just the parked history. -/
theorem parkAvoid49 {n k j z d left : ℕ} {v : View46} {A Q C w q b : P45} {last : Bool}
    (g : ParkGuard48 n k v A C) (p : Tape41 n A Q C j z d last w q b)
    (time : j+z+left=k) :
    (left:ℤ)+1≤sideDist42 n (retired46 v) b ∧
    (left:ℤ)+1≤sideDist42 n (opposite46 (retired46 v)) b ∧
    (left:ℤ)+1≤sideDist42 n (opposite46 (target46 v)) b := by
  have lo := tapeBlackDepth49 p (retired46 v)
  have hi := tapeBlackDepth49 p (opposite46 (retired46 v))
  have away := tapeBlackDepth49 p (opposite46 (target46 v))
  rw [oppDepth46,←viewY46] at hi
  unfold ParkGuard48 at g
  rw [viewY46,viewX46] at g
  rw [viewY46] at hi
  rcases g with ⟨ex,glo,ghi,far⟩
  exact ⟨by omega,by omega,by omega⟩

/-- Same entrance, same exact surviving depth, whether or not an
older frame account is available. No post-entry matched charge. -/
theorem parkLead49 {n s k K : ℕ} {v : View46} {A C w q b : P45}
    (clock : s+k=K) (nn : 2≤n) (st : Start n w q b) (win : Win n k w q b)
    (only : Only46 n k w b (target46 v)) (g : ParkGuard48 n k v w b)
    (pair : Park48 n v (sideDist42 n (target46 v) b) q b) :
    sumDepth49 n (target46 v) A C-1≤
      (K:ℤ)+lead49 n (target46 v) A C w b s := by
  obtain ⟨cut⟩ := parkClock48 nn st win only g pair
  exact settleLead49 clock (by simpa only [sumDepth49,add_comm] using cut.bill)

#print axioms tapeBlackDepth49
#print axioms taggedLead49
#print axioms wallLead49
#print axioms railLead49
#print axioms namedWall49
#print axioms namedLipBill49
#print axioms parkAvoid49
#print axioms parkLead49
end OMA.S_oeis_a225551.SolLower49

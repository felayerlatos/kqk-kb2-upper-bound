import L88Rooted
import L86Link

namespace OMA.S_oeis_a225551.SolLower89
open KnightRun Shared SolLower1 SolLower38 SolLower42 SolLower45 SolLower68 SolLower69
  SolLower71 SolLower72 SolLower81 SolLower85 SolLower86 SolLower87 SolLower88

set_option linter.unusedSimpArgs false

/-- The integer CLOCK to exclude, not a claimed lower bound.
Strictly below the conditional 39T ≥ 98L−143. -/
def rootClock89 (l : ℤ) : ℤ := (98*l-144)/39
def paidCap89 (l : ℤ) : ℤ := (3*l-24)/2
def paidCutRoot89 (l d : ℤ) : ℤ := l+10+d+paidCap89 l
def paidGap89 (l d : ℤ) : ℤ := rootClock89 l-paidCutRoot89 l d

theorem targetClockExact89 (l t : ℤ) : 39*t<98*l-143 ↔ t≤rootClock89 l := by
  unfold rootClock89
  omega

theorem shiftClockExact89 (l t d u k : ℤ) (time : t=l+d+u+k) :
    2*k+24≤3*l ↔ t≤paidCutRoot89 l d+(u-10) := by
  unfold paidCutRoot89 paidCap89
  omega

theorem paidGapEven89 (m : ℤ) : paidGap89 (2*m) 1=(m-105)/39 := by
  unfold paidGap89 rootClock89 paidCutRoot89 paidCap89
  omega

theorem paidGapOdd89 (m : ℤ) : paidGap89 (2*m+1) 0=(m-46)/39 := by
  unfold paidGap89 rootClock89 paidCutRoot89 paidCap89
  omega

/- This is the exact numerical audit for the two geometrically
different entrances. The centred King-cross is not a paid mouth. -/
def deepLimit89 (l : ℤ) : ℤ := (5*l-5)/2
def deepGap89 (l : ℤ) : ℤ := rootClock89 l-deepLimit89 l

theorem deepGapEven89 (m : ℤ) : deepGap89 (2*m)=(m-27)/39 := by
  unfold deepGap89 rootClock89 deepLimit89
  omega

theorem deepGapOdd89 (m : ℤ) : deepGap89 (2*m+1)=(m-46)/39 := by
  unfold deepGap89 rootClock89 deepLimit89
  omega

/-- At the paid mouth South is three steps ahead of West.
At the first escape of the maximum slack to a different edge,
the common raw clock proof can tolerate five additional half-units. -/
def tieCap89 (l : ℤ) : ℤ := (3*l-19)/2

theorem tieGapEven89 (m : ℤ) :
    rootClock89 (2*m)-(2*m+11)-tieCap89 (2*m)=(m-183)/39 := by
  unfold rootClock89 tieCap89
  omega

theorem tieGapOdd89 (m : ℤ) :
    rootClock89 (2*m+1)-(2*m+1+10)-tieCap89 (2*m+1)=(m-163)/39 := by
  unfold rootClock89 tieCap89
  omega

theorem firstPaidHoles89 (m : ℤ) :
    (0<paidGap89 (2*m) 1 ↔ 144≤m) ∧ (0<paidGap89 (2*m+1) 0 ↔ 85≤m) := by
  rw [paidGapEven89,paidGapOdd89]
  omega

theorem firstTieHoles89 (m : ℤ) :
    (0<rootClock89 (2*m)-(2*m+11)-tieCap89 (2*m) ↔ 222≤m) ∧
    (0<rootClock89 (2*m+1)-(2*m+1+10)-tieCap89 (2*m+1) ↔ 202≤m) := by
  rw [tieGapEven89,tieGapOdd89]
  omega

theorem actualPaidEvenGap89 (m : ℕ) :
    paidGap89 ((2*m:ℕ):ℤ) (delay72 (2*m))=((m:ℤ)-105)/39 := by
  have h : delay72 (2*m)=1 := by simp [delay72]
  simp only [h,Nat.cast_ofNat,Nat.cast_mul]
  exact paidGapEven89 _

theorem actualPaidOddGap89 (m : ℕ) :
    paidGap89 ((2*m+1:ℕ):ℤ) (delay72 (2*m+1))=((m:ℤ)-46)/39 := by
  have h : delay72 (2*m+1)=0 := by simp [delay72]
  simp only [h,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  exact paidGapOdd89 _

/-- The user's exact comparison for the known, real second paid
entry. Both replies are the old legal replies, and no new long
clock is inferred from a discretionary earlier path. -/
theorem coveredOriginalPaid89 {l k t : ℕ} {f : P45}
    (big : 13≤l)
    (time : t=l+10+delay72 l+k)
    (short : 39*(t:ℤ)<98*(l:ℤ)-143)
    (covered : paidGap89 (l:ℤ) (delay72 l)≤0)
    (rep : BMove (2*l+1) (loc72 l beforeW81) (loc72 l newQ81) (loc72 l beforeB81) f) :
    ¬Win (2*l+1) k (loc72 l beforeW81) (loc72 l newQ81) f := by
  have lim := (targetClockExact89 _ _).1 short
  have guard : 2*k+24≤3*l := by
    unfold paidGap89 paidCutRoot89 paidCap89 at covered
    omega
  exact (originalPaidTail88 big guard rep).2.notWin

#print axioms targetClockExact89
#print axioms firstPaidHoles89
#print axioms firstTieHoles89
#print axioms actualPaidEvenGap89
#print axioms actualPaidOddGap89
#print axioms coveredOriginalPaid89
end OMA.S_oeis_a225551.SolLower89

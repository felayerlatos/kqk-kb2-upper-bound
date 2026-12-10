import L86Pace

namespace OMA.S_oeis_a225551.SolLower86
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45 SolLower68 SolLower71 SolLower82
set_option linter.unusedSimpArgs false

def gapWeights86 (fuel : ℕ) : List Mark86 → List ℕ
  | [] => []
  | .paid::r => fuel::gapWeights86 0 r
  | t::r => gapWeights86 (fuel+weight86 t) r

/-- Pay a total of five productive equivalents across each pair of
gaps, with two for a leftover gap. In particular, alternating a
two-King gap with a three-King gap is allowed indefinitely. -/
def GapPairs86 : List ℕ → Prop
  | [] => True
  | [a] => 2≤a
  | a::b::r => 5≤a+b ∧ GapPairs86 r

theorem gapLen86 (r : List Mark86) (f : ℕ) :
    (gapWeights86 f r).length=numPaid86 r := by
  induction r generalizing f with
  | nil => rfl
  | cons a r ih => cases a <;> simp [gapWeights86,numPaid86,ih,Nat.add_comm]

theorem gapMass86 (r : List Mark86) (f : ℕ) :
    (gapWeights86 f r).sum≤f+numKing86 r+3*numOff86 r+3*numOrd86 r := by
  induction r generalizing f with
  | nil => simp [gapWeights86,numKing86,numOff86,numOrd86]
  | cons a r ih =>
    cases a
    · have h := ih (f+1)
      simp [gapWeights86,numKing86,numOff86,numOrd86,weight86] at *
      omega
    · have h := ih (f+4)
      simp [gapWeights86,numKing86,numOff86,numOrd86,weight86] at *
      omega
    · have h := ih (f+3)
      simp [gapWeights86,numKing86,numOff86,numOrd86,weight86] at *
      omega
    · have h := ih 0
      simp [gapWeights86,numKing86,numOff86,numOrd86] at *
      omega

theorem pairMass86 : ∀ (l : List ℕ), GapPairs86 l → 5*l.length≤2*l.sum+1
  | [],_ => by simp
  | [a],h => by simp [GapPairs86] at h; simp; omega
  | a::b::r,h => by
      have a0 := h.1
      have rest := pairMass86 r h.2
      simp
      omega

/-- This variant allows a positive density of fast gaps, provided
the neighboring gaps pay. It uses the actual candidate edge
and the original cut's counts and clock. -/
theorem pairedFaceClock86 {n T : ℕ} {A Q B : P45} {M : R45} {e m : ℤ}
    (c : BankCut68 n T A Q B M) (deep : ∀ a, m≤M a) (s : Side42)
    (front : e≤sideDist42 n s A) (can : Eligible42 n c.k c.w c.b s) :
    ∃ r, Marks86 n s A Q B r c.w c.q c.b ∧
      (GapPairs86 (gapWeights86 3 r) →
        37*e+22*m+31*tempoLoss86 c s-77≤39*(T:ℤ)) := by
  obtain ⟨r,line,ks,zs,ps,slack⟩ := liftMarks86 c.line s
  refine ⟨r,line,?_⟩
  intro h
  have rate := pairMass86 _ h
  rw [gapLen86,ps] at rate
  have mass := gapMass86 r 3
  have thin := billedThin86 c deep
  have arrive := exactTravel86 c can
  have tm := c.time
  unfold tempoLoss86 at *
  omega

theorem pairedAtKingCross86 {l j k : ℕ} {w q b : P45}
    (c : BankCut68 (2*l+1) k w q b (uf71 ((l:ℤ)-3)))
    (board : 9≤l) (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (sum : 2*(l:ℤ)≤w.1+w.2) :
    ∃ s r, Eligible42 (2*l+1) c.k c.w c.b s ∧
      Marks86 (2*l+1) s w q b r c.w c.q c.b ∧
      (GapPairs86 (gapWeights86 3 r) → 98*(l:ℤ)-143≤39*((j+k:ℕ):ℤ)) := by
  obtain ⟨s,can⟩ := hasEligible42 (by omega : 2≤2*l+1) c.st c.win
  have front : 2*(l:ℤ)-(j:ℤ)≤sideDist42 (2*l+1) s w := by
    cases s <;> simp [sideDist42] <;> omega
  obtain ⟨r,line,imp⟩ := pairedFaceClock86 (m:=(l:ℤ)-3) c (fun _=>le_rfl) s front can
  refine ⟨s,r,can,line,?_⟩
  intro h
  have pace := imp h
  have loss := lossNonnegative86 c s
  omega

#print axioms pairMass86
#print axioms pairedFaceClock86
#print axioms pairedAtKingCross86
end OMA.S_oeis_a225551.SolLower86


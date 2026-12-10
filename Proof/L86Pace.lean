import L86Audit

namespace OMA.S_oeis_a225551.SolLower86
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45
  SolLower68 SolLower71 SolLower82

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1900000

def tempoLoss86 {n T : ℕ} {A Q B : P45} {M : R45}
    (c : BankCut68 n T A Q B M) (s : Side42) : ℤ :=
  (c.j:ℤ)+sideDist42 n s c.w-sideDist42 n s A

theorem lossNonnegative86 {n T : ℕ} {A Q B : P45} {M : R45}
    (c : BankCut68 n T A Q B M) (s : Side42) : 0≤tempoLoss86 c s := by
  have h := c.travel s
  unfold tempoLoss86
  omega

theorem billedThin86 {n T : ℕ} {A Q B : P45} {M : R45} {m : ℤ}
    (c : BankCut68 n T A Q B M) (depth : ∀ s, m≤M s) :
    2*m-3≤3*(c.z:ℤ)+(c.p:ℤ) := by
  obtain ⟨a,thin⟩ := c.thin
  have fee := c.budget.2.2.2 a
  have fair := (c.budget.2.1 a).2
  have base := depth a
  omega

theorem exactTravel86 {n T : ℕ} {A Q B : P45} {M : R45}
    (c : BankCut68 n T A Q B M) {s : Side42} (can : Eligible42 n c.k c.w c.b s) :
    sideDist42 n s A+tempoLoss86 c s-1≤(c.j:ℤ)+(c.k:ℤ) := by
  have h := can.2
  unfold tempoLoss86
  omega

/-- On the same chosen continuation, being within d doubled turns
of the old estimate forces both productive approach and almost no
ordinary or single-face Queen charges. -/
theorem nearTight86 {n T u : ℕ} {A Q B : P45} {M : R45} {e m d : ℤ}
    (c : BankCut68 n T A Q B M) (deep : ∀ a, m≤M a)
    (reserve : total68 c.R+(u:ℤ)≤(c.z:ℤ)-(c.p:ℤ))
    (near : 2*(T:ℤ)≤2*e+m+(u:ℤ)-3+d) (s : Side42)
    (front : e≤sideDist42 n s A) (can : Eligible42 n c.k c.w c.b s) :
    2*tempoLoss86 c s≤d ∧ (c.z:ℤ)-(c.p:ℤ)≤2*(u:ℤ)+1+2*d := by
  obtain ⟨a,thin⟩ := c.thin
  have h (s : Side42) := (c.budget.2.1 s).1
  have portion : c.R a≤total68 c.R := by
    have w := h .west; have e := h .east; have s := h .south; have n := h .north
    cases a <;> simp only [total68] <;> omega
  have price := c.budget.2.2.2 a
  have base := deep a
  have rate := billedThin86 c deep
  have travel := exactTravel86 c can
  have nonneg := lossNonnegative86 c s
  have time := c.time
  omega

inductive Mark86 where
  | forward | off | ordinary | paid
  deriving DecidableEq, BEq, Repr

def numKing86 : List Mark86 → ℕ
  | [] => 0
  | t::r => (if t=.forward ∨ t=.off then 1 else 0)+numKing86 r
def numOff86 : List Mark86 → ℕ
  | [] => 0
  | t::r => (if t=.off then 1 else 0)+numOff86 r
def numOrd86 : List Mark86 → ℕ
  | [] => 0
  | t::r => (if t=.ordinary then 1 else 0)+numOrd86 r
def numPaid86 : List Mark86 → ℕ
  | [] => 0
  | t::r => (if t=.paid then 1 else 0)+numPaid86 r

/-- Same legal plies as the Bank tape. The list is newest first.
A fast gap contains at most two productive King moves and no other
move between two successive paid Queens. -/
inductive Marks86 (n : ℕ) (s : Side42) (A Q0 B0 : P45) :
    List Mark86 → P45 → P45 → P45 → Prop where
  | nil : Marks86 n s A Q0 B0 [] A Q0 B0
  | king {r w q b U f} :
      Marks86 n s A Q0 B0 r w q b → WMove n w q b U q → BMove n U q b f → f≠q →
      Marks86 n s A Q0 B0
        ((if sideDist42 n s w=sideDist42 n s U+1 then .forward else .off)::r) U q f
  | ordinary {r w q b Q f} :
      Marks86 n s A Q0 B0 r w q b → WMove n w q b w Q → Q≠q → BMove n w Q b f → f≠Q →
      Marks86 n s A Q0 B0 (.ordinary::r) w Q f
  | paid {r w q b Q f} :
      Marks86 n s A Q0 B0 r w q b → ¬farK68 w b → ¬Across68 w Q b →
      WMove n w q b w Q → Q≠q → BMove n w Q b f → f≠Q →
      Marks86 n s A Q0 B0 (.paid::r) w Q f

theorem liftMarks86 {n j z p : ℕ} {A Q B w q b : P45} {hot : Bool}
    (line : BankLine68 n A Q B j z p hot w q b) (s : Side42) :
    ∃ r, Marks86 n s A Q B r w q b ∧ numKing86 r=j ∧ numOrd86 r+numPaid86 r=z ∧ numPaid86 r=p ∧
      (numOff86 r:ℤ)≤(j:ℤ)+sideDist42 n s w-sideDist42 n s A := by
  induction line with
  | nil => exact ⟨[],.nil,rfl,rfl,rfl,by simp [numOff86]⟩
  | @king j z p hot next w q b U f line m rep noc ih =>
    obtain ⟨r,tag,ks,zs,ps,loss⟩ := ih
    have path := Marks86.king tag m rep noc
    have actual := whiteSide42 s m
    by_cases forward : sideDist42 n s w=sideDist42 n s U+1
    · rw [if_pos forward] at path
      refine ⟨_,path,by simp [numKing86,ks,Nat.add_comm],by simp [numOrd86,numPaid86,zs],
        by simp [numPaid86,ps],?_⟩
      simp [numOff86]
      omega
    · rw [if_neg forward] at path
      refine ⟨_,path,by simp [numKing86,ks,Nat.add_comm],by simp [numOrd86,numPaid86,zs],
        by simp [numPaid86,ps],?_⟩
      simp [numOff86]
      omega
  | unarmed _ _ m diff rep no ih =>
    obtain ⟨r,tag,ks,zs,ps,loss⟩ := ih
    refine ⟨_,.ordinary tag m diff rep no,by simpa [numKing86] using ks,
      ?_,by simpa [numPaid86] using ps,by simpa [numOff86] using loss⟩
    simp [numOrd86,numPaid86]
    omega
  | armed _ m diff rep no ih =>
    obtain ⟨r,tag,ks,zs,ps,loss⟩ := ih
    refine ⟨_,.ordinary tag m diff rep no,by simpa [numKing86] using ks,
      ?_,by simpa [numPaid86] using ps,by simpa [numOff86] using loss⟩
    simp [numOrd86,numPaid86]
    omega
  | earned _ _ m diff rep no ih =>
    obtain ⟨r,tag,ks,zs,ps,loss⟩ := ih
    refine ⟨_,.ordinary tag m diff rep no,by simpa [numKing86] using ks,
      ?_,by simpa [numPaid86] using ps,by simpa [numOff86] using loss⟩
    simp [numOrd86,numPaid86]
    omega
  | paid _ near notAcross m diff rep no ih =>
    obtain ⟨r,tag,ks,zs,ps,loss⟩ := ih
    refine ⟨_,.paid tag near notAcross m diff rep no,by simpa [numKing86] using ks,
      ?_,by simp [numPaid86,ps,Nat.add_comm],by simpa [numOff86] using loss⟩
    simp [numOrd86,numPaid86]
    omega

def weight86 : Mark86 → ℕ
  | .forward => 1
  | .off => 4
  | .ordinary => 3
  | .paid => 0

/-- Debit only short gaps between successive paid turns.
Initial credit 3 exempts the first paid mark in the reverse trace. -/
def fast86 (fuel : ℕ) : List Mark86 → ℕ
  | [] => 0
  | .paid::r => (if fuel<3 then 1 else 0)+fast86 0 r
  | t::r => fast86 (fuel+weight86 t) r

theorem fastCount86 (r : List Mark86) (fuel : ℕ) :
    3*numPaid86 r ≤ fuel+numKing86 r+3*numOff86 r+3*numOrd86 r+3*fast86 fuel r := by
  induction r generalizing fuel with
  | nil => simp [numPaid86,numKing86,numOff86,numOrd86,fast86]
  | cons t r ih =>
    cases t
    · have h := ih (fuel+1)
      simp [numPaid86,numKing86,numOff86,numOrd86,fast86,weight86] at *
      omega
    · have h := ih (fuel+4)
      simp [numPaid86,numKing86,numOff86,numOrd86,fast86,weight86] at *
      omega
    · have h := ih (fuel+3)
      simp [numPaid86,numKing86,numOff86,numOrd86,fast86,weight86] at *
      omega
    · have h := ih 0
      simp [numPaid86,numKing86,numOff86,numOrd86,fast86] at *
      by_cases fee : fuel<3 <;> simp [fee] <;> omega

/-- One and the same eligible side and one and the same stamped
Bank cut. Short gaps, not the unweighted P/Z ratio, are the only
exception in this accounting bound. -/
theorem fastFaceClock86 {n T : ℕ} {A Q B : P45} {M : R45} {e m : ℤ}
    (c : BankCut68 n T A Q B M) (deep : ∀ a, m≤M a) (s : Side42)
    (front : e≤sideDist42 n s A) (can : Eligible42 n c.k c.w c.b s) :
    ∃ r, Marks86 n s A Q B r c.w c.q c.b ∧
      20*e+12*m+17*tempoLoss86 c s-41 ≤ 21*(T:ℤ)+3*(fast86 3 r:ℤ) := by
  obtain ⟨r,line,ks,zs,ps,slack⟩ := liftMarks86 c.line s
  have pace := fastCount86 r 3
  have thin := billedThin86 c deep
  have arrive := exactTravel86 c can
  have tm := c.time
  exact ⟨r,line,by unfold tempoLoss86 at *; omega⟩

/-- Exact coefficient at the depth L-2, pure-King crossover
used in lower85. This is a conditional settlement on one Bank
cut, and asserts no bound on the short gaps at that cut. -/
theorem fastAtKingCross86 {l j k : ℕ} {w q b : P45}
    (c : BankCut68 (2*l+1) k w q b (uf71 ((l:ℤ)-3)))
    (board : 9≤l) (cap : w.1≤(j:ℤ) ∧ w.2≤(j:ℤ)) (sum : 2*(l:ℤ)≤w.1+w.2) :
    ∃ s r, Eligible42 (2*l+1) c.k c.w c.b s ∧
      Marks86 (2*l+1) s w q b r c.w c.q c.b ∧
      53*(l:ℤ)-77+17*tempoLoss86 c s≤21*((j+k:ℕ):ℤ)+3*(fast86 3 r:ℤ) := by
  obtain ⟨s,can⟩ := hasEligible42 (by omega : 2≤2*l+1) c.st c.win
  have front : 2*(l:ℤ)-(j:ℤ)≤sideDist42 (2*l+1) s w := by cases s <;> simp [sideDist42] <;> omega
  obtain ⟨r,line,h⟩ := fastFaceClock86 (m:=(l:ℤ)-3) c (fun _=>le_rfl) s front can
  exact ⟨s,r,can,line,by omega⟩

#print axioms nearTight86
#print axioms liftMarks86
#print axioms fastCount86
#print axioms fastFaceClock86
#print axioms fastAtKingCross86
end OMA.S_oeis_a225551.SolLower86


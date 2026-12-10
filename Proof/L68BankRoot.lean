import L68Bank

namespace OMA.S_oeis_a225551.SolLower68
open KnightRun Shared SolLower1 SolLower38 SolLower41 SolLower42 SolLower45
open private uniform68 prefixStart68 from L68Root
set_option linter.unnecessarySeqFocus false
theorem rootBankClock68 {n k : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (win : Win n (k+1) (0,0) (1,0) (orig38 L)) :
    3*L-8≤((k+1:ℕ):ℤ) ∨
      ∃ (W Q B : P45) (d c _t : ℤ) (x : PairExitWide38 n L d c W Q B k)
        (y : BankCut68 n x.k x.w x.q x.b (fun _ => L-c-(x.z:ℤ)-2)),
        WMove n (0,0) (1,0) (orig38 L) W Q ∧ BMove n W Q (orig38 L) B ∧ B≠Q ∧
        ¬modeWide38 L d x.w x.b ∧
        1+x.j+x.z+y.j+y.z+y.k=k+1 ∧
        y.p≤y.j ∧ 8*L-17+(x.z:ℤ)≤3*((k+1:ℕ):ℤ)+(y.p:ℤ) ∧
        (∀ C : ℤ, 4*(y.p:ℤ)≤3*(y.z:ℤ)+C → 38*L-74+7*(x.z:ℤ)≤15*((k+1:ℕ):ℤ)+C) := by
  obtain ⟨W,Q,B,d,c,t,x,mv,r,noc,dd,cs,tt,wcap,exit⟩ := rootTrace41 board (by omega) win
  rcases exit with ⟨hi,paid⟩|⟨near,_,_,_⟩
  · exact Or.inl (by omega)
  have st : Start n (0,0) (1,0) (orig38 L) := by
    have s : ¬DefenseLine (1,0) (orig38 L) := by simp [DefenseLine]; omega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,centre_not_attacked s⟩ <;>
      simp [OnBoard,orig38,KAdj,abs_le,Prod.ext_iff] <;> omega
  have atX := prefixStart68 (stepStart st mv r noc) x.path
  have caps := rootLineCaps38 x.path
  have wc : x.w.1≤t+(x.j:ℤ) ∧ x.w.2≤t+(x.j:ℤ) := by omega
  let e := margin41 L d (t+(x.j:ℤ))
  let g := L-c-(x.z:ℤ)
  obtain ⟨wk,bk⟩ : Edge n e x.w ∧ Edge n g x.b :=
    pairMargins68 board (by omega) wc near x.onB x.pair
  have time := x.time
  have nn : 5≤n := by omega
  have sw : ∀ s, e≤sideDist42 n s x.w := uniform68.mp wk
  by_cases depth : 2≤g
  · have width : width45 n (fun _ => g-2) := by
      simp [width45,g]
      omega
    obtain ⟨y⟩ := traceBank68 width (initialKeep68 nn depth (by dsimp [g]; omega) bk atX.2.2.2.2.1) (by intro s; have gstock := (uniform68.mp bk) s; change g≤_ at gstock; change g-2+1≤_; omega) atX x.tail
    have clock := bankClock68 (by omega : 2≤n) sw (fun _ => le_rfl) y
    have more := y.time
    have score : 2≤3*d-2*c-3*t := by omega
    have out : 8*L-17+(x.z:ℤ)≤3*((k+1:ℕ):ℤ)+(y.p:ℤ) := by
      dsimp [e,g,margin41] at clock
      omega
    refine Or.inr ⟨W,Q,B,d,c,t,x,y,mv,r,noc,near,by omega,(countBank68 y.line).1,out,?_⟩
    intro C share
    have clock := bankQuarter68 (by omega : 2≤n) sw (fun _ => le_rfl) y share
    have reserve : 14≤15*d-8*c-15*t := by omega
    dsimp [e,g,margin41] at clock
    omega
  · left
    have a := approachEnd42 (by omega : 2≤n) atX (fun s _ => sw s) x.tail
    dsimp [e,g,margin41] at a depth
    omega

/-- A required linear amount of close Queen work on the actual
selected line, not a statement that White may be forced to play it. -/
theorem requiredNearRuns68 {n k : ℕ} {L C : ℤ} (board : (n:ℤ)=2*L+1) (big : 6≤L)
    (short : ((k+1:ℕ):ℤ)<3*L-8)
    (trial : 4*((k+1:ℕ):ℤ)≤10*L+C) (win : Win n (k+1) (0,0) (1,0) (orig38 L)) :
      ∃ (W Q B : P45) (d c : ℤ) (x : PairExitWide38 n L d c W Q B k)
        (y : BankCut68 n x.k x.w x.q x.b (fun _ => L-c-(x.z:ℤ)-2)),
        WMove n (0,0) (1,0) (orig38 L) W Q ∧ BMove n W Q (orig38 L) B ∧ B≠Q ∧
        ¬modeWide38 L d x.w x.b ∧ 1+x.j+x.z+y.j+y.z+y.k=k+1 ∧ y.p≤y.j ∧
        2*L-68-3*C+4*(x.z:ℤ)≤4*(y.p:ℤ) := by
  rcases rootBankClock68 board big win with high|⟨W,Q,B,d,c,t,x,y,mv,r,no,near,time,rank,clock,_⟩
  · omega
  · exact ⟨W,Q,B,d,c,x,y,mv,r,no,near,time,rank,by omega⟩


#print axioms rootBankClock68
#print axioms requiredNearRuns68
end OMA.S_oeis_a225551.SolLower68
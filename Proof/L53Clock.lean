import L53North

namespace OMA.S_oeis_a225551.SolLower53
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower42 SolLower45 SolLower46 SolLower47 SolLower49 SolLower50 SolLower51 SolLower52
open private southBack52 sealSouth52 insideReply52 from L52Break
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def StopReply53 (n k : ℕ) (w q b : P45) : Prop :=
  ∃ f, BMove n w q b f ∧ (f=q ∨ ¬Win n k w q f)

theorem southCut53 {n k : ℕ} {w q b U Q f : P45}
    (nn : 2≤n) (st : Start n w q b) (only : SoleSouth52 n (k+1) w q b)
    (m : WMove n w q b U Q) (r : BMove n U Q b f)
    (cut : (k:ℤ)≤sideDist42 n .south f ∨ (k:ℤ)+1<sideDist42 n .south U) :
    StopReply53 n k U Q b := by
  by_cases cap : f=Q
  · exact ⟨f,r,Or.inl cap⟩
  exact ⟨f,r,Or.inr (sealSouth52 nn (stepStart st m r cap) (southBack52 only m r) cut)⟩

theorem southTail53 {n k : ℕ} {w q b U Q f : P45}
    (st : Start n w q b) (only : SoleSouth52 n (k+1) w q b)
    (m : WMove n w q b U Q) (r : BMove n U Q b f)
    (shift : Start n U Q f → SoleSouth52 n k U Q f → ¬Win n k U Q f) :
    StopReply53 n k U Q b := by
  by_cases cap : f=Q
  · exact ⟨f,r,Or.inl cap⟩
  exact ⟨f,r,Or.inr (shift (stepStart st m r cap) (southBack52 only m r))⟩

theorem stopContradiction53 {n k : ℕ} {U Q b : P45}
    (all : ∀ f, BMove n U Q b f → f≠Q ∧ Win n k U Q f)
    (stop : StopReply53 n k U Q b) : False := by
  obtain ⟨f,rep,r⟩ := stop
  obtain ⟨no,tail⟩ := all f rep
  exact r.elim no (fun x=>x tail)

theorem kingAhead53 {n : ℕ} {w q b U Q : P45}
    (m : WMove n w q b U Q) (change : U≠w) :
    Q=q ∧ KAdj w U ∧ U≠b ∧ ¬KAdj U b := by
  rcases m with k|a
  · exact ⟨k.1,k.2.2.1,k.2.2.2.2.1,k.2.2.2.2.2⟩
  · exact (change a.1).elim

theorem southLate53 {n k : ℕ} {w q b U Q : P45}
    (nn : 2≤n) (st : Start n w q b) (only : SoleSouth52 n (k+1) w q b)
    (m : WMove n w q b U Q) (inside : Edge n 1 b)
    (live : Attacked U Q b ∨ ∃ f, BMove n U Q b f)
    (late : (k:ℤ)+1<sideDist42 n .south U) : StopReply53 n k U Q b := by
  obtain ⟨f,r⟩ := insideReply52 st m inside live
  exact southCut53 nn st only m r (Or.inr late)

/-- At the King approach deadline every remaining preparation
move must bring the King one square towards South. A queen move
or a detour may be handled by any legal reply, not by a special seat. -/
theorem tightSouth53 {n k : ℕ} {w q b : P45}
    (nn : 2≤n) (st : Start n w q b) (only : SoleSouth52 n (k+1) w q b)
    (d : sideDist42 n .south w=(k:ℤ)+2) (inside : Edge n 1 b)
    (ifSouth : ∀ U, WMove n w q b U q → sideDist42 n .south U=(k:ℤ)+1 →
      StopReply53 n k U q b) :
    ¬Win n (k+1) w q b := by
  intro win
  obtain ⟨U,Q,m,live,all⟩ := win
  apply stopContradiction53 all
  by_cases late : (k:ℤ)+1<sideDist42 n .south U
  · exact southLate53 nn st only m inside live late
  have clock := whiteSide42 .south m
  have newd : sideDist42 n .south U=(k:ℤ)+1 := by omega
  have step : U≠w := by intro e;rw [e] at newd;omega
  obtain ⟨eq,_,_,_⟩ := kingAhead53 m step
  subst Q
  exact ifSouth U m newd

#print axioms southCut53
#print axioms southTail53
#print axioms tightSouth53
end OMA.S_oeis_a225551.SolLower53

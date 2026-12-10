import L52Ray
import L51Delay

namespace OMA.S_oeis_a225551.SolLower52
open KnightRun Shared SolLower1 SolLower6 SolLower38 SolLower41 SolLower42 SolLower43 SolLower45 SolLower46
open SolLower47 SolLower48 SolLower49 SolLower50 SolLower51
open private mateEdge from L6Ledger
open private reverseHop47 from L47Fan
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

/-- Origin: the actual black seat after the edge queen probe. -/
def sb52 (L : ℤ) (g : ℕ) (p : P45) : P45 :=
  loc45 L ((g:ℤ)+3+p.1) (-(g:ℤ)-5+p.2)

local macro "sbgeo52" : tactic =>
  `(tactic| (simp [sb52,dp51,loc45,DefenseLine,KAdj,OnBoard,Prod.ext_iff,
     abs_le,sideDist42,Eligible42] at * <;> omega))

private theorem sbLine52 (L : ℤ) (g : ℕ) (p q : P45) :
    DefenseLine (sb52 L g p) (sb52 L g q) ↔ DefenseLine p q := by
  simp [sb52,loc45,DefenseLine] <;> omega

def SoleSouth52 (n k : ℕ) (w q b : P45) : Prop :=
  ∀ a, Face52 n k w q b a → a=.south

private theorem southBack52 {n k : ℕ} {w q b U Q f : P45}
    (only : SoleSouth52 n (k+1) w q b) (m : WMove n w q b U Q)
    (r : BMove n U Q b f) : SoleSouth52 n k U Q f :=
  fun a yes => only a (faceBack52 m r yes)

private theorem sealSouth52 {n k : ℕ} {w q b : P45} (nn : 2≤n) (st : Start n w q b)
    (only : SoleSouth52 n k w q b)
    (cut : (k:ℤ)≤sideDist42 n .south b ∨ ((k:ℤ)+1)<sideDist42 n .south w) :
    ¬Win n k w q b := by
  intro win
  obtain ⟨a,can⟩ := hasFace52 nn st win
  have eq := only a can
  subst a
  have d := can.1.1
  have h := can.1.2
  omega

private theorem insideReply52 {n : ℕ} {w q b U Q : P45}
    (st : Start n w q b) (m : WMove n w q b U Q) (inside : Edge n 1 b)
    (live : Attacked U Q b ∨ ∃ f, BMove n U Q b f) :
    ∃ f, BMove n U Q b f := by
  rcases live with check|next
  · by_contra! no
    exact mateEdge st m check (fun ⟨f,r⟩=>no f r) inside
  · exact next

/-- Only South still qualifies, and the next King step must go south.
That legal King step opens the fixed north-east reply. -/
private theorem southQuota52 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (r8 : L=(g:ℤ)+8)
    (st : Start n (sb52 L g (-1,2)) (sb52 L g (3,2)) (sb52 L g (0,0)))
    (only : SoleSouth52 n 4 (sb52 L g (-1,2)) (sb52 L g (3,2)) (sb52 L g (0,0))) :
    ¬Win n 4 (sb52 L g (-1,2)) (sb52 L g (3,2)) (sb52 L g (0,0)) := by
  intro win
  have nn : 2≤n := by omega
  obtain ⟨U,Q,m,live,all⟩ := win
  have stop {f : P45} (rep : BMove n U Q (sb52 L g (0,0)) f)
      (cut : (3:ℤ)≤sideDist42 n .south f ∨ (4:ℤ)<sideDist42 n .south U) : False := by
    obtain ⟨no,tail⟩ := all f rep
    exact sealSouth52 nn (stepStart st m rep no) (southBack52 only m rep) cut tail
  by_cases late : (4:ℤ)<sideDist42 n .south U
  · obtain ⟨f,r⟩ := insideReply52 st m (by simp [Edge,sb52,loc45];omega) live
    exact stop r (Or.inr late)
  rcases m with king|queen
  · have eq := king.1
    subst Q
    have hop := king.2.2.1
    have apart := king.2.2.2.2.2
    have west : U.1≤(sb52 L g (-2,1)).1 := by sbgeo52
    have rep : BMove n U (sb52 L g (3,2)) (sb52 L g (0,0)) (sb52 L g (1,1)) :=
      ⟨by sbgeo52,by sbgeo52,by sbgeo52,by sbgeo52,Or.inr (centre_not_attacked (by sbgeo52))⟩
    exact stop rep (Or.inl (by sbgeo52))
  · have eq := queen.1
    exfalso
    exact late (by rw [eq]; sbgeo52)

/-- Near Queen landings on the new black king's 1-neighborhood
from the actual old queen ray are only the two unprotected right-side seats. -/
private theorem southRayCapture52 {Q : P45}
    (ray : DefenseLine (5,4) Q) (near : KAdj Q (1,1)) : 1≤Q.1 := by
  sbgeo52

/-- Of the two reflected upper-wedge obstructions, only this one
can be reached by the queen that started on the east face. -/
private theorem southWedgeShape52 {Q : P45}
    (ray : DefenseLine (5,4) Q) (ne : Q≠(1,1)) (apart : ¬KAdj Q (1,1))
    (a : DefenseLine Q (2,1)) (b : DefenseLine Q (1,2)) (c : DefenseLine Q (2,2)) : Q=(3,2) := by
  let r : P45 := (1-Q.1,Q.2-1)
  have ne' : r≠(0,0) := by dsimp [r]; sbgeo52
  have far : ¬KAdj r (0,0) := by dsimp [r]; sbgeo52
  rcases upWedge49 ne' far with (x|y|z)|t|t
  · exact (x (by dsimp [r]; sbgeo52)).elim
  · exact (y (by dsimp [r]; sbgeo52)).elim
  · exact (z (by dsimp [r]; sbgeo52)).elim
  · dsimp [r] at t
    sbgeo52
  · dsimp [r] at t
    sbgeo52

/-- After the first king walk the reply covers every second white
move, including the one queen intersection which prevents the
three upper seats. No historical net account is used. -/
private theorem southSecond52 {n g : ℕ} {L : ℤ} {w : P45}
    (board : (n:ℤ)=2*L+1) (r8 : L=(g:ℤ)+8)
    (hopW : KAdj (sb52 L g (-2,2)) w) (apart0 : ¬KAdj w (sb52 L g (0,0)))
    (st : Start n w (sb52 L g (5,4)) (sb52 L g (1,1)))
    (only : SoleSouth52 n 5 w (sb52 L g (5,4)) (sb52 L g (1,1))) :
    ¬Win n 5 w (sb52 L g (5,4)) (sb52 L g (1,1)) := by
  intro win
  have nn : 2≤n := by omega
  obtain ⟨U,Q,m,_,all⟩ := win
  have stop {f : P45} (rep : BMove n U Q (sb52 L g (1,1)) f)
      (d : (4:ℤ)≤sideDist42 n .south f) : False := by
    obtain ⟨no,tail⟩ := all f rep
    exact sealSouth52 nn (stepStart st m rep no) (southBack52 only m rep) (Or.inl d) tail
  rcases m with king|queen
  · have eq := king.1
    subst Q
    have hop := king.2.2.1
    have rep : BMove n U (sb52 L g (5,4)) (sb52 L g (1,1)) (sb52 L g (2,2)) :=
      ⟨by sbgeo52,by sbgeo52,by sbgeo52,by sbgeo52,Or.inr (centre_not_attacked (by sbgeo52))⟩
    exact stop rep (by sbgeo52)
  · have eq := queen.1
    subst U
    let B := sb52 L g (0,0)
    let q : P45 := (Q.1-B.1,Q.2-B.2)
    have place : sb52 L g q=Q := by dsimp [q,B]; sbgeo52
    have ray : DefenseLine (5,4) q :=
      (sbLine52 L g (5,4) q).1 (by rw [place]; exact reachLine51 queen.2.2.2.2)
    by_cases adj : KAdj Q (sb52 L g (1,1))
    · have near : KAdj q (1,1) := by dsimp [q,B]; sbgeo52
      have right := southRayCapture52 ray near
      have wfree : w.1+2≤Q.1 := by dsimp [q,B] at right; sbgeo52
      have cap : BMove n w Q (sb52 L g (1,1)) Q :=
        ⟨queen.2.1,reverseHop47 adj,by sbgeo52,by sbgeo52,Or.inl rfl⟩
      exact ((all Q cap).1 rfl).elim
    by_cases a : ¬DefenseLine Q (sb52 L g (2,1))
    · have rep : BMove n w Q (sb52 L g (1,1)) (sb52 L g (2,1)) :=
        ⟨by sbgeo52,by sbgeo52,by sbgeo52,by sbgeo52,Or.inr (centre_not_attacked a)⟩
      exact stop rep (by sbgeo52)
    by_cases b : ¬DefenseLine Q (sb52 L g (1,2))
    · have rep : BMove n w Q (sb52 L g (1,1)) (sb52 L g (1,2)) :=
        ⟨by sbgeo52,by sbgeo52,by sbgeo52,by sbgeo52,Or.inr (centre_not_attacked b)⟩
      exact stop rep (by sbgeo52)
    by_cases c : ¬DefenseLine Q (sb52 L g (2,2))
    · have rep : BMove n w Q (sb52 L g (1,1)) (sb52 L g (2,2)) :=
        ⟨by sbgeo52,by sbgeo52,by sbgeo52,by sbgeo52,Or.inr (centre_not_attacked c)⟩
      exact stop rep (by sbgeo52)
    have notB : q≠(1,1) := by intro e; exact queen.2.2.2.1 (by rw [←place,e])
    have notAdj : ¬KAdj q (1,1) := by intro h; apply adj; dsimp [q,B] at h; sbgeo52
    have aa := (sbLine52 L g q (2,1)).1 (by rw [place]; exact Classical.not_not.1 a)
    have bb := (sbLine52 L g q (1,2)).1 (by rw [place]; exact Classical.not_not.1 b)
    have cc := (sbLine52 L g q (2,2)).1 (by rw [place]; exact Classical.not_not.1 c)
    have land : Q=sb52 L g (3,2) := by rw [←place,southWedgeShape52 ray notB notAdj aa bb cc]
    rw [land] at all queen stop
    by_cases far : ¬KAdj (sb52 L g (0,1)) w
    · have rep : BMove n w (sb52 L g (3,2)) (sb52 L g (1,1)) (sb52 L g (0,1)) :=
        ⟨by sbgeo52,by sbgeo52,by sbgeo52,far,Or.inr (centre_not_attacked (by sbgeo52))⟩
      exact stop rep (by sbgeo52)
    have near := Classical.not_not.1 far
    have exactW : w=sb52 L g (-1,2) := by sbgeo52
    subst w
    have rep : BMove n (sb52 L g (-1,2)) (sb52 L g (3,2)) (sb52 L g (1,1)) (sb52 L g (0,0)) :=
      ⟨by sbgeo52,by sbgeo52,by sbgeo52,by sbgeo52,Or.inr (centre_not_attacked (by sbgeo52))⟩
    obtain ⟨no,tail⟩ := all _ rep
    exact southQuota52 board r8 (stepStart st (Or.inr queen) rep no)
      (southBack52 only (Or.inr queen) rep) tail

theorem eastOnBreak52 {n g : ℕ} {L : ℤ} (board : (n:ℤ)=2*L+1) (r8 : L=(g:ℤ)+8) :
    Start n (sb52 L g (-2,2)) (sb52 L g (5,4)) (sb52 L g (0,0)) ∧
    Eligible42 n 6 (sb52 L g (-2,2)) (sb52 L g (0,0)) .east ∧
    ¬Face52 n 6 (sb52 L g (-2,2)) (sb52 L g (5,4)) (sb52 L g (0,0)) .east ∧
    Face52 n 6 (sb52 L g (-2,2)) (sb52 L g (5,4)) (sb52 L g (0,0)) .south ∧
    SoleSouth52 n 6 (sb52 L g (-2,2)) (sb52 L g (5,4)) (sb52 L g (0,0)) := by
  have st : Start n (sb52 L g (-2,2)) (sb52 L g (5,4)) (sb52 L g (0,0)) :=
    ⟨by sbgeo52,by sbgeo52,by sbgeo52,by sbgeo52,by sbgeo52,by sbgeo52,by sbgeo52,
      centre_not_attacked (by sbgeo52)⟩
  have E : ¬Face52 n 6 (sb52 L g (-2,2)) (sb52 L g (5,4)) (sb52 L g (0,0)) .east := by
    intro e
    have rear := e.2
    sbgeo52
  have S : Face52 n 6 (sb52 L g (-2,2)) (sb52 L g (5,4)) (sb52 L g (0,0)) .south :=
    ⟨by sbgeo52,Or.inl (by sbgeo52)⟩
  refine ⟨st,by sbgeo52,E,S,?_⟩
  intro a can
  cases a with
  | east => exact (E can).elim
  | north => have d := can.1.2; sbgeo52
  | west => have d := can.1.1; sbgeo52
  | south => rfl

/-- Complete first King-move class at the east-queen post-break
seat, keeping the same actual clock of six. -/
theorem brokenKingClass52 {n g : ℕ} {L : ℤ} {U : P45}
    (board : (n:ℤ)=2*L+1) (r8 : L=(g:ℤ)+8)
    (m : WMove n (sb52 L g (-2,2)) (sb52 L g (5,4)) (sb52 L g (0,0)) U (sb52 L g (5,4)))
    (moved : U≠sb52 L g (-2,2)) :
    BMove n U (sb52 L g (5,4)) (sb52 L g (0,0)) (sb52 L g (1,1)) ∧
    ¬Win n 5 U (sb52 L g (5,4)) (sb52 L g (1,1)) := by
  obtain ⟨start,_,_,_,only⟩ := eastOnBreak52 board r8
  rcases m with king|queen
  · have hop := king.2.2.1
    have apart := king.2.2.2.2.2
    have rep : BMove n U (sb52 L g (5,4)) (sb52 L g (0,0)) (sb52 L g (1,1)) :=
      ⟨by sbgeo52,by sbgeo52,by sbgeo52,by sbgeo52,Or.inr (centre_not_attacked (by sbgeo52))⟩
    exact ⟨rep,southSecond52 board r8 hop apart (stepStart start (Or.inl king) rep (by sbgeo52))
      (southBack52 only (Or.inl king) rep)⟩
  · exact (moved queen.1).elim

#print axioms eastOnBreak52
#print axioms brokenKingClass52
end OMA.S_oeis_a225551.SolLower52

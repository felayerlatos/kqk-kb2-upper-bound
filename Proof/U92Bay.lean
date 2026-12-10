import U92Belt
import U92Receivers

namespace OMA.S_oeis_a225551.SolUpper92
open KnightRun SolLower45 SolUpper91
open EdgeBridge (After tr)
open DeepArrival.FileMirror (rot twice attack black rotateWin)

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem mirrorAfter92 {n k : ℕ} {w q b : P45} (p : After n k w q b) :
    After n k (rot n w) (rot n q) (rot n b) := by
  refine ⟨p.1.imp (attack (n:=n)) (fun ⟨z,h⟩=>⟨rot n z,black h⟩),?_⟩
  intro f h
  have rep : BMove n w q b (rot n f) := by simpa using black h
  obtain ⟨nc,win⟩ := p.2 _ rep
  refine ⟨fun eq=>nc (by simp only [eq,twice]),?_⟩
  simpa using rotateWin win

/-- No receiver in the table borrows a second edge. The mirrored
tangential window fits whenever the bank reaches this true South bay. -/
theorem receive1192 {n k : ℕ} {a : Belt92} (free : 12<n) (bank : Bank92 n k a)
    (clearance : BayRoom92 n 15 13 a) (row : a.v≤11) (near : a.D=7) :
    After n k a.w a.q a.b := by
  let o : ℤ := (n:ℤ)-1-a.i
  have rr : a.i≥15 ∧ a.i+13<n := by
    simp [BayRoom92,Belt92.D] at clearance near
    omega
  have fit : Room91 n o house1192 := by
    simp [Room91,house1192,o]
    omega
  have low : 2≤a.v := bank.1.2.2.2.2.1
  have notAlready : a.face=false → 3≤a.v := bank.1.2.2.2.2.2.2
  have paid : a.v.toNat+17≤k := by
    have funds := bank.2.2
    simp [Belt92.cost,near] at funds
    omega
  have end_ := mirrorAfter92 (moreAfter91 (bayTable1192 fit ⟨low,row⟩ notAlready) paid)
  have w : rot n (tr o (0,4))=a.w := by simp [rot,tr,o,Belt92.w]
  have q : rot n (tr o (7,a.v))=a.q := by
    simp [rot,tr,o,Belt92.q,Belt92.D,Prod.ext_iff] at near ⊢
    omega
  have b : rot n (tr o (cutPoint92 a.v a.face))=a.b := by
    cases h:a.face <;>
      simp [rot,tr,o,Belt92.b,cutPoint92,h,Belt92.D,Prod.ext_iff] at near ⊢ <;> omega
  simpa only [w,q,b] using end_

/-- All subsequent Black replies win on their original clock once
the reflected low belt is entered with its geometric buffer. -/
theorem through1192 {n k : ℕ} {a : Belt92} (free : 12<n) (bank : Bank92 n k a)
    (clearance : BayRoom92 n 15 13 a) (row : a.v≤11) :
    After n k a.w a.q a.b :=
  beltToBay92 bank clearance row bank.2.2
    (fun book fit roof _ dist=>receive1192 free book fit roof dist)

#print axioms receive1192
#print axioms through1192
end OMA.S_oeis_a225551.SolUpper92

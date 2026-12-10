import U91Base
import U91HighGraph00
import U91HighGraph01
import U91HighGraph08

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91
open EdgeBridge (After tr)
set_option maxRecDepth 23000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false

private theorem forcedwestNode106_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-1,5,5⟩) :
    Win n 5 (tr a (3,1)) (tr a (0,3)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-2,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_114 g))

private theorem forcedwestNode106_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-1,5,5⟩) :
    Win n 5 (tr a (3,2)) (tr a (0,3)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-2,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_22 g))

private theorem forcedwestNode106_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-1,5,5⟩) :
    Win n 5 (tr a (3,2)) (tr a (0,3)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=true) (c:=⟨-1,2,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_21 g))

private theorem forcedwestNode106_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-1,5,5⟩) :
    Win n 5 (tr a (3,3)) (tr a (0,3)) (tr a (1,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-2,1,3⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_803 g))

private theorem forcedwestNode106_4 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-1,5,5⟩) :
    Win n 5 (tr a (3,3)) (tr a (0,3)) (tr a (2,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=2) (m:=true) (c:=⟨-1,2,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_802 g))

theorem pinFoot106_1_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-1,5,5⟩) :
    Win n 5 (tr a (3,1)) (tr a (0,3)) (tr a (1,0)) :=
  forcedwestNode106_0 fit

theorem pinFoot106_2_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-1,5,5⟩) :
    Win n 5 (tr a (3,2)) (tr a (0,3)) (tr a (1,0)) :=
  forcedwestNode106_1 fit

theorem pinFoot106_2_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-1,5,5⟩) :
    Win n 5 (tr a (3,2)) (tr a (0,3)) (tr a (2,0)) :=
  forcedwestNode106_2 fit

theorem pinFoot106_3_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-1,5,5⟩) :
    Win n 5 (tr a (3,3)) (tr a (0,3)) (tr a (1,0)) :=
  forcedwestNode106_3 fit

theorem pinFoot106_3_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-1,5,5⟩) :
    Win n 5 (tr a (3,3)) (tr a (0,3)) (tr a (2,0)) :=
  forcedwestNode106_4 fit

#print axioms pinFoot106_1_1
#print axioms pinFoot106_2_1
#print axioms pinFoot106_2_2
#print axioms pinFoot106_3_1
#print axioms pinFoot106_3_2
end OMA.S_oeis_a225551.SolUpper106

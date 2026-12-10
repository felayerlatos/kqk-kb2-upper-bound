import U91Base
import U91HighGraph01
import U91HighGraph24

namespace OMA.S_oeis_a225551.SolUpper106
open KnightRun Shared SolUpper91
open EdgeBridge (After tr)
set_option maxRecDepth 23000
set_option maxHeartbeats 13500000
set_option linter.unusedSimpArgs false

private theorem inwardqueenNode106_0 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-4,6,7⟩) :
    Win n 11 (tr a (3,2)) (tr a (-1,4)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-3,1,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_2451 g))

private theorem inwardqueenNode106_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-4,6,7⟩) :
    Win n 11 (tr a (3,2)) (tr a (-1,4)) (tr a (1,1)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-2,2,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_129 g))

private theorem inwardqueenNode106_2 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-4,6,7⟩) :
    Win n 11 (tr a (3,2)) (tr a (-1,4)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-2,2,4⟩)
      fit (by decide) (by decide) (fun _ g => highSeat91_2450 g))

theorem inwardFoot106_0_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-4,6,7⟩) :
    Win n 11 (tr a (3,2)) (tr a (-1,4)) (tr a (0,1)) :=
  inwardqueenNode106_0 fit

theorem inwardFoot106_1_1 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-4,6,7⟩) :
    Win n 11 (tr a (3,2)) (tr a (-1,4)) (tr a (1,1)) :=
  inwardqueenNode106_1 fit

theorem inwardFoot106_1_3 {n : ℕ} {a : ℤ} (fit : Room91 n a ⟨-4,6,7⟩) :
    Win n 11 (tr a (3,2)) (tr a (-1,4)) (tr a (1,3)) :=
  inwardqueenNode106_2 fit

#print axioms inwardFoot106_0_1
#print axioms inwardFoot106_1_1
#print axioms inwardFoot106_1_3
end OMA.S_oeis_a225551.SolUpper106

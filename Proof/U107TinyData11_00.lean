import U91Base
import U91HighGraph00
import U91HighGraph11
import U91HighGraph13
import U91HighGraph19
import U93Rows0300
import U93Rows0400
import U93Rows0401
import U93Rows0500
import U93Rows0501
import U93Rows0601
import U96Foot0400
import U96Foot0601

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_11_0 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 2 (tr a (-1,3)) (tr a (1,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=2) (d:=0) (m:=false) (c:=⟨-2,1,3⟩)
      room (by decide) (by decide) (fun _ g => highSeat91_10 g))

theorem tinyNode107_11_1 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 3 (tr a (-1,3)) (tr a (1,3)) (tr a (-1,0)) := by
  simpa [place91] using
    (link91 (k:=3) (d:=-1) (m:=false) (c:=⟨-3,2,3⟩)
      room (by decide) (by decide) (fun _ g => seat93_173 g))

theorem tinyNode107_11_2 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 4 (tr a (-2,4)) (tr a (1,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,1,4⟩)
      room (by decide) (by decide) (fun _ g => highSeat91_1917 g))

theorem tinyNode107_11_3 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 4 (tr a (-2,4)) (tr a (1,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-2,1,4⟩)
      room (by decide) (by decide) (fun _ g => highSeat91_1918 g))

theorem tinyNode107_11_4 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-2,1,4⟩)
      room (by decide) (by decide) (fun _ g => highSeat91_1344 g))

theorem tinyNode107_11_5 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 4 (tr a (-1,4)) (tr a (1,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-2,1,4⟩)
      room (by decide) (by decide) (fun _ g => highSeat91_1345 g))

theorem tinyNode107_11_6 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 4 (tr a (-1,4)) (tr a (2,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,2,4⟩)
      room (by decide) (by decide) (fun _ g => seat96_218 g))

theorem tinyNode107_11_7 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 4 (tr a (0,4)) (tr a (1,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,3,4⟩)
      room (by decide) (by decide) (fun _ g => seat93_3211 g))

theorem tinyNode107_11_8 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 4 (tr a (0,4)) (tr a (1,3)) (tr a (0,1)) := by
  apply checkedMove91 (k:=3) (u:=(-1,3)) (t:=(1,3))
    (children:=[(-1,0),(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_11_1 room, (liftBudget (tinyNode107_11_0 room) (by decide)), True.intro⟩

theorem tinyNode107_11_9 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 4 (tr a (0,4)) (tr a (2,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,2,4⟩)
      room (by decide) (by decide) (fun _ g => seat93_1617 g))

theorem tinyNode107_11_10 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 5 (tr a (-1,4)) (tr a (2,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-3,2,4⟩)
      room (by decide) (by decide) (fun _ g => highSeat91_1360 g))

theorem tinyNode107_11_11 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 5 (tr a (0,4)) (tr a (2,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-3,3,4⟩)
      room (by decide) (by decide) (fun _ g => highSeat91_1347 g))

theorem tinyNode107_11_12 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-4,4,4⟩)
      room (by decide) (by decide) (fun _ g => seat93_998 g))

theorem tinyNode107_11_13 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 5 (tr a (0,4)) (tr a (3,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-3,3,4⟩)
      room (by decide) (by decide) (fun _ g => highSeat91_1920 g))

theorem tinyNode107_11_14 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 5 (tr a (1,4)) (tr a (2,3)) (tr a (0,0)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=0) (m:=true) (c:=⟨-3,3,4⟩)
      room (by decide) (by decide) (fun _ g => seat93_3212 g))

theorem tinyNode107_11_15 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 5 (tr a (1,4)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=5) (d:=0) (m:=true) (c:=⟨-3,3,8⟩)
      room (by decide) (by decide) (fun _ g => seat93_2760 g))

theorem tinyNode107_11_16 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 6 (tr a (1,4)) (tr a (2,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-3,2,4⟩)
      room (by decide) (by decide) (fun _ g => seat93_3213 g))

theorem tinyNode107_11_17 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 6 (tr a (1,4)) (tr a (3,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-5,3,4⟩)
      room (by decide) (by decide) (fun _ g => highSeat91_1106 g))

theorem tinyNode107_11_18 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 6 (tr a (2,4)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-5,1,4⟩)
      room (by decide) (by decide) (fun _ g => seat96_852 g))

theorem tinyNode107_11_19 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-11,11,20⟩) :
    Win n 6 (tr a (2,4)) (tr a (3,3)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-4,2,4⟩)
      room (by decide) (by decide) (fun _ g => seat96_853 g))

#print axioms tinyNode107_11_19
end OMA.S_oeis_a225551.SolUpper107

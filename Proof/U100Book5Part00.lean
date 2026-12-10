import U100Book4Part00
import U91Graph00
import U91Graph01
import U91Graph02
import U91Graph04
import U91Graph05
import U91Graph06
import U91Graph09
import U91Graph10
import U91Graph11
import U91Graph12
import U91Graph13
import U91Graph14
import U91Graph15
import U91Graph16
import U91Graph19
import U91Graph20
import U91Graph21
import U91Graph22
import U91HighGraph12
import U91HighGraph13
import U91HighGraph18
import U91HighGraph19
import U92Plan00
import U92Plan01
import U92Plan03
import U93Rows0300
import U93Rows0400
import U93Rows0500
import U93Rows0501
import U93Rows0600
import U93Rows0601
import U93Rows0700
import U93Rows0701
import U93Rows0702
import U93Rows0800
import U93Rows0802
import U93Rows0803
import U93Rows0903
import U94Feet0800
import U96Foot0300
import U96Foot0400
import U96Foot0500
import U96Foot0600
import U96Foot0601
import U96Foot0700
import U96Foot0800
import U96Foot0801
import U96Top

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper96
open EdgeBridge (After tr)
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

theorem bookNode100_21 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-1,4)) (tr a (4,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=0) (m:=false) (c:=⟨-3,4,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_1319 fit))
theorem bookNode100_135 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,5)) (tr a (-3,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-3,4,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_100 fit))
theorem bookNode100_136 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,5)) (tr a (2,1)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=4) (w:=(-1,5)) (q:=(2,1)) (b:=(-1,0)) (u:=(-1,5)) (t:=(-3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_135 room),True.intro⟩
theorem bookNode100_143 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (0,3)) (tr a (-2,0)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=1) (m:=false) (c:=⟨-4,1,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_48 fit))
theorem bookNode100_172 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-2,3)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=true) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 5≤6) (fun _ fit=>seat93_1000 fit))
theorem bookNode100_180 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-2,3)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤6) (fun _ fit=>seat93_997 fit))
theorem bookNode100_207 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-2,3)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_999 fit))
theorem bookNode100_397 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_2813 fit))
theorem bookNode100_411 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (0,3)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=false) (c:=⟨-1,2,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_37 fit))
theorem bookNode100_412 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,3)) (tr a (0,3)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-1)) (m:=false) (c:=⟨-2,1,3⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat91_38 fit))
theorem bookNode100_440 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,3)) (tr a (1,1)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-2)) (m:=false) (c:=⟨-2,3,3⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat91_2 fit))
theorem bookNode100_442 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,3)) (tr a (1,1)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-1)) (m:=false) (c:=⟨-2,2,3⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat91_4 fit))
theorem bookNode100_462 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-1,4)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>highSeat91_1258 fit))
theorem bookNode100_463 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (1,1)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=3) (w:=(-1,4)) (q:=(1,1)) (b:=(-2,0)) (u:=(-1,4)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_462 room),True.intro⟩
theorem bookNode100_464 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (3,3)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=4) (w:=(-1,4)) (q:=(3,3)) (b:=(-1,0)) (u:=(-1,4)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_463 room),True.intro⟩
theorem bookNode100_478 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (3,3)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=false) (c:=⟨-3,7,9⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_1049 fit))
theorem bookNode100_481 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-1,3)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-3)) (m:=true) (c:=⟨-2,1,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_18 fit))
theorem bookNode100_484 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (-1,3)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-2)) (m:=true) (c:=⟨-1,2,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_21 fit))
theorem bookNode100_489 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (-1,3)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-1,2,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_21 fit))
theorem bookNode100_490 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (3,3)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=false) (c:=⟨-3,4,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_23 fit))
theorem bookNode100_491 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (3,3)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-3,3,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_49 fit))
theorem bookNode100_496 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (3,3)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=1) (m:=false) (c:=⟨-4,2,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_166 fit))
theorem bookNode100_500 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (3,3)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_43 fit))
theorem bookNode100_508 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-4,6,8⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_36 fit))
theorem bookNode100_510 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,4)) (tr a (3,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=0) (m:=false) (c:=⟨-3,3,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_1264 fit))
theorem bookNode100_565 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,5,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_269 fit))
theorem bookNode100_575 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-3,3)) (tr a (-1,3)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-3)) (m:=false) (c:=⟨-1,2,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_37 fit))
theorem bookNode100_576 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-3,3)) (tr a (-1,3)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-2)) (m:=false) (c:=⟨-2,1,3⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat91_38 fit))
theorem bookNode100_589 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-4,5,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_503 fit))
theorem bookNode100_593 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,5)) (tr a (3,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,3,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>highSeat91_1310 fit))
theorem bookNode100_596 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,5)) (tr a (4,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=1) (m:=false) (c:=⟨-4,3,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_1524 fit))
theorem bookNode100_599 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (3,3)) (tr a (0,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,5)) (q:=(3,3)) (b:=(0,1)) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_464 room),⟨(bookNode100_478 room),⟨(bookNode100_490 room),⟨(bookNode100_491 room),⟨(liftBudget (bookNode100_496 room) (by decide : 4≤5)),⟨(bookNode100_500 room),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_600 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (3,3)) (tr a (0,2)) := by
  exact checkedMove91 (k:=5) (w:=(-2,5)) (q:=(3,3)) (b:=(0,2)) (u:=(-1,4)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_478 room),⟨(bookNode100_490 room),⟨(bookNode100_508 room),⟨(bookNode100_500 room),True.intro⟩⟩⟩⟩
theorem bookNode100_601 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (3,3)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-5,1,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_592 fit))
theorem bookNode100_644 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (1,4)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,1,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_56 fit))
theorem bookNode100_686 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,3)) (tr a (-4,7)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-3)) (m:=true) (c:=⟨-6,1,7⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat91_1151 fit))
theorem bookNode100_687 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,7)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-3,2,7⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_2183 fit))
theorem bookNode100_688 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,7)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-3,2,7⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_2184 fit))
theorem bookNode100_731 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,5)) (tr a (3,4)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>highSeat91_1958 fit))
theorem bookNode100_732 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (3,4)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=2) (m:=false) (c:=⟨-6,4,5⟩) room (by decide) (by decide : 6≤7) (fun _ fit=>seat93_1415 fit))
theorem bookNode100_733 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,5)) (tr a (3,3)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_1200 fit))
theorem bookNode100_734 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (3,3)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-4,2,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1193 fit))
theorem bookNode100_741 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (3,4)) (tr a (2,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=2) (m:=false) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 6≤7) (fun _ fit=>seat91_280 fit))
theorem bookNode100_742 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (3,4)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,2,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_537 fit))
theorem bookNode100_748 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (3,4)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_692 fit))
theorem bookNode100_750 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (3,1)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-2)) (m:=false) (c:=⟨-2,5,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat96_618 fit))
theorem bookNode100_766 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (3,4)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-6,1,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_542 fit))
theorem bookNode100_773 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,5)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-1)) (m:=false) (c:=⟨-3,4,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_100 fit))
theorem bookNode100_774 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,5)) (tr a (1,1)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,5)) (q:=(1,1)) (b:=(-2,0)) (u:=(-2,5)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_773 room),True.intro⟩
theorem bookNode100_775 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (2,2)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=5) (w:=(-2,5)) (q:=(2,2)) (b:=(-1,0)) (u:=(-2,5)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_774 room),True.intro⟩
theorem bookNode100_777 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (2,2)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=4) (w:=(-1,4)) (q:=(2,2)) (b:=(-2,0)) (u:=(-1,4)) (t:=(-3,2)) (children:=[(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_776 room),True.intro⟩
theorem bookNode100_778 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (2,2)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(2,2)) (b:=(-3,0)) (u:=(-2,3)) (t:=(-4,2)) (children:=[(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_683 room),True.intro⟩
theorem bookNode100_783 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (2,2)) (tr a (-3,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-7,1,8⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_484 fit))
theorem bookNode100_786 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (2,2)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=false) (c:=⟨-2,6,8⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_1253 fit))
theorem bookNode100_787 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (2,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_190 fit))
theorem bookNode100_788 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (2,2)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=false) (c:=⟨-3,3,3⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_187 fit))
theorem bookNode100_789 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (2,2)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=4) (w:=(-1,4)) (q:=(2,2)) (b:=(-2,1)) (u:=(-2,3)) (t:=(2,2)) (children:=[(-3,0),(-3,1),(-2,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_778 room),⟨(bookNode100_783 room),⟨(liftBudget (bookNode100_786 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_787 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_788 room) (by decide : 3≤4)),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_790 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (2,2)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=4) (w:=(-1,4)) (q:=(2,2)) (b:=(-1,0)) (u:=(-1,4)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_463 room),True.intro⟩
theorem bookNode100_791 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (2,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,3,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_249 fit))
theorem bookNode100_792 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (2,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,5)) (q:=(2,2)) (b:=(-1,1)) (u:=(-1,4)) (t:=(2,2)) (children:=[(-2,0),(-2,1),(-1,0),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_777 room),⟨(bookNode100_789 room),⟨(bookNode100_790 room),⟨(liftBudget (bookNode100_791 room) (by decide : 4≤5)),True.intro⟩⟩⟩⟩
theorem bookNode100_793 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,5)) (tr a (2,2)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_789 fit))
theorem bookNode100_805 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,3)) (tr a (-4,4)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-3)) (m:=true) (c:=⟨-2,1,4⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat91_53 fit))
theorem bookNode100_809 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (0,0)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-2)) (m:=true) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_49 fit))
theorem bookNode100_832 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (4,4)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-5,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_200 fit))
theorem bookNode100_836 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (4,4)) (tr a (1,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(4,4)) (b:=(1,2)) (u:=(-2,5)) (t:=(3,3)) (children:=[(0,1),(0,2),(2,1)])
    room (by decide) (by decide) ⟨(bookNode100_599 room),⟨(bookNode100_600 room),⟨(bookNode100_601 room),True.intro⟩⟩⟩
theorem bookNode100_862 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (-3,3)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-1)) (m:=true) (c:=⟨-4,2,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_1617 fit))
theorem bookNode100_866 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-3,3)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_3212 fit))
theorem bookNode100_868 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-3,3)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,2,4⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_853 fit))
theorem bookNode100_869 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (-1,1)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=2) (m:=false) (c:=⟨-4,2,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat96_77 fit))
theorem bookNode100_870 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-3,3)) (tr a (1,0)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(-3,3)) (b:=(1,0)) (u:=(-2,4)) (t:=(-1,1)) (children:=[(2,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_869 room) (by decide : 4≤5)),True.intro⟩
theorem bookNode100_909 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (4,4)) (tr a (3,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-5,1,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_62 fit))
theorem bookNode100_912 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (2,1)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=3) (w:=(-2,4)) (q:=(2,1)) (b:=(-2,0)) (u:=(-2,4)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_749 room),True.intro⟩
theorem bookNode100_913 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,4)) (tr a (2,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=0) (m:=false) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_1447 fit))
theorem bookNode100_914 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,5)) (tr a (2,1)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,5)) (q:=(2,1)) (b:=(-1,0)) (u:=(-2,4)) (t:=(2,1)) (children:=[(-2,0),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_912 room),⟨(liftBudget (bookNode100_913 room) (by decide : 3≤4)),True.intro⟩⟩
theorem bookNode100_961 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (2,5)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-1)) (m:=false) (c:=⟨-2,3,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_502 fit))
theorem bookNode100_972 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (2,5)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_286 fit))
theorem bookNode100_973 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (2,5)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-5,1,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_287 fit))
theorem bookNode100_976 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (2,5)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-4,1,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_13 fit))
theorem bookNode100_977 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (2,5)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-4,5,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_539 fit))
theorem bookNode100_979 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (2,5)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_159 fit))
theorem bookNode100_1007 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (2,5)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_471 fit))
theorem bookNode100_1049 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (3,5)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-4,5,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_539 fit))
theorem bookNode100_1053 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (3,5)) (tr a (1,4)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-3,2,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_1381 fit))
theorem bookNode100_1110 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,5)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-1)) (m:=true) (c:=⟨-4,3,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_701 fit))
theorem bookNode100_1249 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,5)) (tr a (4,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=1) (m:=false) (c:=⟨-4,3,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>highSeat91_1310 fit))
theorem bookNode100_1255 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (5,2)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 5≤6) (fun _ fit=>seat93_791 fit))
theorem bookNode100_1271 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (5,2)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-5,3,9⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_792 fit))
theorem bookNode100_1285 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,6)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1004 fit))
theorem bookNode100_1286 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-4,5,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_213 fit))
theorem bookNode100_1287 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,5,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1003 fit))
theorem bookNode100_1453 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,5)) (tr a (1,1)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=4) (w:=(-1,5)) (q:=(1,1)) (b:=(-2,0)) (u:=(-1,5)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_1110 room),True.intro⟩
theorem bookNode100_1454 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (2,2)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=5) (w:=(-1,5)) (q:=(2,2)) (b:=(-1,0)) (u:=(-1,5)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_1453 room),True.intro⟩
theorem bookNode100_1455 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (2,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=5) (w:=(-1,5)) (q:=(2,2)) (b:=(-1,1)) (u:=(-1,4)) (t:=(2,2)) (children:=[(-2,0),(-2,1),(-1,0),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_777 room),⟨(bookNode100_789 room),⟨(bookNode100_790 room),⟨(liftBudget (bookNode100_791 room) (by decide : 4≤5)),True.intro⟩⟩⟩⟩
theorem bookNode100_1456 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,5)) (tr a (2,2)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_118 fit))
theorem bookNode100_1485 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (-4,3)) (tr a (-3,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-2,1,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_557 fit))
theorem bookNode100_1486 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (-4,3)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-2)) (m:=true) (c:=⟨-4,2,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_1617 fit))
theorem bookNode100_1488 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (-4,4)) (tr a (-3,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-4,1,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_176 fit))
theorem bookNode100_1489 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,3)) (tr a (-4,3)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-3)) (m:=true) (c:=⟨-2,1,3⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat91_38 fit))
theorem bookNode100_1490 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,3)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-1,2,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_37 fit))
theorem bookNode100_1494 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-4,4)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-2)) (m:=true) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_81 fit))
theorem bookNode100_1584 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (-3,3)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-2)) (m:=true) (c:=⟨-2,1,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_557 fit))
theorem bookNode100_1585 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (0,5)) (tr a (-3,3)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-2)) (m:=true) (c:=⟨-5,1,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_589 fit))
theorem bookNode100_1586 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (0,5)) (tr a (-3,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=true) (c:=⟨-4,3,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_701 fit))
theorem bookNode100_1587 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (0,5)) (tr a (-3,3)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=true) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_1023 fit))
theorem bookNode100_1588 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=true) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_1670 fit))
theorem bookNode100_1589 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-3,4)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=6) (w:=(0,5)) (q:=(-3,4)) (b:=(-2,1)) (u:=(0,5)) (t:=(-3,3)) (children:=[(-2,0),(-1,0),(-1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1585 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_1587 room) (by decide : 5≤6)),⟨(bookNode100_1588 room),True.intro⟩⟩⟩
theorem bookNode100_1605 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-3,4)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-6,3,9⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_119 fit))
theorem bookNode100_1624 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-3,4)) (tr a (-1,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-6,2,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_120 fit))
theorem bookNode100_1686 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (-4,3)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-4,1,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_2064 fit))
theorem bookNode100_1687 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (-4,3)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-2)) (m:=true) (c:=⟨-4,2,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat96_218 fit))
theorem bookNode100_1690 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (-4,3)) (tr a (-2,2)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-2)) (m:=true) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_1939 fit))
theorem bookNode100_1740 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (2,1)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-3,3,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_196 fit))
theorem bookNode100_1926 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (2,3)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=false) (c:=⟨-3,6,8⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_985 fit))
theorem bookNode100_1927 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (2,3)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_989 fit))
theorem bookNode100_1928 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (2,3)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-2,1,4⟩) room (by decide) (by decide : 4≤5) (fun _ fit=>seat91_991 fit))
theorem bookNode100_1930 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (2,3)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,2,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat96_218 fit))
theorem bookNode100_1933 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (0,5)) (tr a (3,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,3,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_701 fit))
theorem bookNode100_2155 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (2,6)) (tr a (0,1)) (tr a (3,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=3) (m:=false) (c:=⟨-3,5,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_990 fit))
theorem bookNode100_2209 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,6)) (tr a (-2,4)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-7,3,10⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_688 fit))
theorem bookNode100_2393 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (3,6)) (tr a (0,1)) (tr a (3,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=3) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_679 fit))
theorem bookNode100_2454 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (-2,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=7) (w:=(-1,7)) (q:=(-2,2)) (b:=(0,1)) (u:=(0,6)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)])
    room (by decide) (by decide) ⟨(bookNode100_1185 room),⟨(bookNode100_1190 room),⟨(bookNode100_1244 room),True.intro⟩⟩⟩
theorem bookNode100_2455 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 14 (tr a (-1,7)) (tr a (-2,6)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=13) (w:=(-1,7)) (q:=(-2,6)) (b:=(-1,0)) (u:=(-1,7)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2454 room) (by decide : 8≤13)),True.intro⟩
theorem bookNode100_2456 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (-2,3)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=9) (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 7≤9) (fun _ fit=>seat93_2729 fit))
theorem bookNode100_2457 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-3,5)) (tr a (3,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,3,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_1524 fit))
theorem bookNode100_2459 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,6)) (tr a (-2,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,3,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1371 fit))
theorem bookNode100_2463 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,6)) (tr a (-2,1)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1372 fit))
theorem bookNode100_2464 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,7)) (tr a (-2,1)) (tr a (1,0)) := by
  exact checkedMove91 (k:=6) (w:=(-1,7)) (q:=(-2,1)) (b:=(1,0)) (u:=(-2,6)) (t:=(-2,1)) (children:=[(0,0),(2,0)])
    room (by decide) (by decide) ⟨(bookNode100_2459 room),⟨(bookNode100_2463 room),True.intro⟩⟩
theorem bookNode100_2465 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (-2,3)) (tr a (0,0)) := by
  exact checkedMove91 (k:=7) (w:=(-1,7)) (q:=(-2,3)) (b:=(0,0)) (u:=(-1,7)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2464 room),True.intro⟩
theorem bookNode100_2467 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-3,5)) (tr a (2,1)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=4) (w:=(-3,5)) (q:=(2,1)) (b:=(-1,0)) (u:=(-2,4)) (t:=(2,1)) (children:=[(-2,0),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_912 room),⟨(liftBudget (bookNode100_913 room) (by decide : 3≤4)),True.intro⟩⟩
theorem bookNode100_2472 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=false) (c:=⟨-3,5,8⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_2762 fit))
theorem bookNode100_2473 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,5,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_698 fit))
theorem bookNode100_2474 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,4,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_705 fit))
theorem bookNode100_2475 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (-2,3)) (tr a (0,2)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(-2,3)) (b:=(0,2)) (u:=(-2,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_2472 room),⟨(bookNode100_2473 room),⟨(bookNode100_2474 room),True.intro⟩⟩⟩
theorem bookNode100_2476 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (-2,6)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(-2,6)) (b:=(-1,1)) (u:=(-1,7)) (t:=(-2,3)) (children:=[(-1,0),(0,0),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_2456 room),⟨(liftBudget (bookNode100_2465 room) (by decide : 8≤9)),⟨(bookNode100_2475 room),True.intro⟩⟩⟩
theorem bookNode100_2479 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,7)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=true) (c:=⟨-6,3,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1082 fit))
theorem bookNode100_2480 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,7)) (tr a (1,1)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=6) (w:=(-1,7)) (q:=(1,1)) (b:=(-2,0)) (u:=(-1,7)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2479 room),True.intro⟩
theorem bookNode100_2481 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (2,2)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=7) (w:=(-1,7)) (q:=(2,2)) (b:=(-1,0)) (u:=(-1,7)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_2480 room),True.intro⟩
theorem bookNode100_2482 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (-3,2)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-2)) (m:=true) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤8) (fun _ fit=>seat93_1083 fit))
theorem bookNode100_2483 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (-3,2)) (tr a (0,0)) := by
  exact checkedMove91 (k:=7) (w:=(-1,7)) (q:=(-3,2)) (b:=(0,0)) (u:=(-1,7)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2464 room),True.intro⟩
theorem bookNode100_2484 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,5)) (tr a (-3,2)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-2)) (m:=true) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_1068 fit))
theorem bookNode100_2485 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (-3,2)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,3,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1066 fit))
theorem bookNode100_2486 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (-3,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,4,9⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1067 fit))
theorem bookNode100_2521 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (-3,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-4,6,11⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1081 fit))
theorem bookNode100_2522 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (2,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(2,2)) (b:=(-1,1)) (u:=(-1,7)) (t:=(-3,2)) (children:=[(-2,0),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_2482 room),⟨(bookNode100_2483 room),⟨(bookNode100_2521 room),True.intro⟩⟩⟩
theorem bookNode100_2523 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,6)) (tr a (2,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,6)) (q:=(2,2)) (b:=(0,1)) (u:=(-2,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_775 room),⟨(bookNode100_792 room),⟨(liftBudget (bookNode100_793 room) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem bookNode100_2524 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (2,2)) (tr a (1,0)) := by
  exact checkedMove91 (k:=7) (w:=(-1,7)) (q:=(2,2)) (b:=(1,0)) (u:=(-2,6)) (t:=(2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_2523 room),True.intro⟩
theorem bookNode100_2525 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (-2,6)) (tr a (0,1)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(-2,6)) (b:=(0,1)) (u:=(-1,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2481 room) (by decide : 8≤9)),⟨(bookNode100_2522 room),⟨(liftBudget (bookNode100_2524 room) (by decide : 8≤9)),True.intro⟩⟩⟩
theorem bookNode100_2526 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,5)) (tr a (3,1)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,5)) (q:=(3,1)) (b:=(-2,0)) (u:=(-2,5)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_773 room),True.intro⟩
theorem bookNode100_2527 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,6)) (tr a (3,1)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=5) (w:=(-2,6)) (q:=(3,1)) (b:=(-1,0)) (u:=(-2,5)) (t:=(3,1)) (children:=[(-2,0),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_2526 room),⟨(liftBudget (bookNode100_593 room) (by decide : 4≤5)),True.intro⟩⟩
theorem bookNode100_2528 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,6)) (tr a (3,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-5,2,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_734 fit))
theorem bookNode100_2529 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,7)) (tr a (3,1)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(-1,7)) (q:=(3,1)) (b:=(0,0)) (u:=(-2,6)) (t:=(3,1)) (children:=[(-1,0),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2527 room),⟨(liftBudget (bookNode100_2528 room) (by decide : 5≤6)),True.intro⟩⟩
theorem bookNode100_2530 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (-2,6)) (tr a (1,0)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(-2,6)) (b:=(1,0)) (u:=(-1,7)) (t:=(3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2529 room) (by decide : 7≤8)),True.intro⟩
theorem bookNode100_2531 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (4,1)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=3) (w:=(-1,4)) (q:=(4,1)) (b:=(-2,0)) (u:=(-1,4)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_462 room),True.intro⟩
theorem bookNode100_2532 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,5)) (tr a (4,1)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,5)) (q:=(4,1)) (b:=(-1,0)) (u:=(-1,4)) (t:=(4,1)) (children:=[(-2,0),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_2531 room),⟨(liftBudget (bookNode100_21 room) (by decide : 3≤4)),True.intro⟩⟩
theorem bookNode100_2533 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,6)) (tr a (4,1)) (tr a (0,0)) := by
  exact checkedMove91 (k:=5) (w:=(-2,6)) (q:=(4,1)) (b:=(0,0)) (u:=(-2,5)) (t:=(4,1)) (children:=[(-1,0),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2532 room),⟨(liftBudget (bookNode100_596 room) (by decide : 4≤5)),True.intro⟩⟩
theorem bookNode100_2534 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,6)) (tr a (4,1)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-5,2,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_1166 fit))
theorem bookNode100_2535 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,7)) (tr a (4,1)) (tr a (1,0)) := by
  exact checkedMove91 (k:=6) (w:=(-1,7)) (q:=(4,1)) (b:=(1,0)) (u:=(-2,6)) (t:=(4,1)) (children:=[(0,0),(2,0)])
    room (by decide) (by decide) ⟨(bookNode100_2533 room),⟨(liftBudget (bookNode100_2534 room) (by decide : 5≤6)),True.intro⟩⟩
theorem bookNode100_2536 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (-1,1)) (tr a (2,0)) := by
  exact checkedMove91 (k:=7) (w:=(-1,7)) (q:=(-1,1)) (b:=(2,0)) (u:=(-1,7)) (t:=(4,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2535 room),True.intro⟩
theorem bookNode100_2537 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (-2,2)) (tr a (1,0)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(-2,2)) (b:=(1,0)) (u:=(-1,7)) (t:=(-1,1)) (children:=[(2,0)])
    room (by decide) (by decide) ⟨(bookNode100_2536 room),True.intro⟩
theorem bookNode100_2538 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,5)) (tr a (2,1)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,5)) (q:=(2,1)) (b:=(-2,0)) (u:=(-2,5)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_773 room),True.intro⟩
theorem bookNode100_2539 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,5)) (tr a (2,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,2,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>highSeat91_1845 fit))
theorem bookNode100_2540 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,6)) (tr a (2,1)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=5) (w:=(-2,6)) (q:=(2,1)) (b:=(-1,0)) (u:=(-2,5)) (t:=(2,1)) (children:=[(-2,0),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_2538 room),⟨(liftBudget (bookNode100_2539 room) (by decide : 4≤5)),True.intro⟩⟩
theorem bookNode100_2541 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,6)) (tr a (3,2)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(-2,6)) (q:=(3,2)) (b:=(0,0)) (u:=(-2,6)) (t:=(2,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2540 room),True.intro⟩
theorem bookNode100_2546 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-3,5)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=false) (c:=⟨-3,3,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat96_135 fit))
theorem bookNode100_2547 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-3,5)) (tr a (2,1)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=5) (w:=(-3,5)) (q:=(2,1)) (b:=(-2,0)) (u:=(-3,5)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2546 room),True.intro⟩
theorem bookNode100_2548 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-3,5)) (tr a (2,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,2,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>highSeat91_1956 fit))
theorem bookNode100_2549 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-3,5)) (tr a (3,2)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=6) (w:=(-3,5)) (q:=(3,2)) (b:=(-1,0)) (u:=(-3,5)) (t:=(2,1)) (children:=[(-2,0),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_2547 room),⟨(liftBudget (bookNode100_2548 room) (by decide : 4≤6)),True.intro⟩⟩
theorem bookNode100_2550 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (3,2)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(3,2)) (b:=(-3,0)) (u:=(-2,3)) (t:=(-4,2)) (children:=[(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_683 room),True.intro⟩
theorem bookNode100_2553 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (3,2)) (tr a (-3,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-6,1,9⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_332 fit))
theorem bookNode100_2554 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (-2,2)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(-2,2)) (b:=(-3,0)) (u:=(-2,3)) (t:=(-4,2)) (children:=[(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_683 room),True.intro⟩
theorem bookNode100_2555 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-3,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=0) (m:=false) (c:=⟨-3,3,3⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat96_21 fit))
theorem bookNode100_2556 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (-2,2)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(-2,2)) (b:=(-1,0)) (u:=(-2,3)) (t:=(-3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_2555 room),True.intro⟩
theorem bookNode100_2557 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,3)) (tr a (3,2)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=4) (w:=(-2,3)) (q:=(3,2)) (b:=(-2,1)) (u:=(-2,3)) (t:=(-2,2)) (children:=[(-3,0),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2554 room),⟨(bookNode100_2556 room),True.intro⟩⟩
theorem bookNode100_2558 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (3,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=false) (c:=⟨-2,6,8⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat92_6 fit))
theorem bookNode100_2559 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,3)) (tr a (3,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=4) (w:=(-2,3)) (q:=(3,2)) (b:=(-1,1)) (u:=(-2,3)) (t:=(0,5)) (children:=[(-2,0),(-2,1),(-1,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1534 room) (by decide : 3≤4)),⟨(bookNode100_1542 room),⟨(liftBudget (bookNode100_1536 room) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem bookNode100_2560 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-3,4)) (tr a (3,2)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=5) (w:=(-3,4)) (q:=(3,2)) (b:=(-2,0)) (u:=(-2,3)) (t:=(3,2)) (children:=[(-3,0),(-3,1),(-2,1),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2550 room) (by decide : 4≤5)),⟨(liftBudget (bookNode100_2553 room) (by decide : 4≤5)),⟨(bookNode100_2557 room),⟨(liftBudget (bookNode100_2558 room) (by decide : 3≤5)),⟨(bookNode100_2559 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_2561 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,2)) (tr a (3,2)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-3)) (m:=true) (c:=⟨-8,1,9⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat91_482 fit))
theorem bookNode100_2562 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 1 (tr a (-2,2)) (tr a (3,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=1) (d:=(-1)) (m:=false) (c:=⟨-1,4,2⟩) room (by decide) (by decide : 1≤1) (fun _ fit=>seat91_218 fit))
theorem bookNode100_2563 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (3,2)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=2) (w:=(-2,3)) (q:=(3,2)) (b:=(-2,0)) (u:=(-2,2)) (t:=(3,2)) (children:=[(-3,0),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2561 room),⟨(liftBudget (bookNode100_2562 room) (by decide : 1≤2)),True.intro⟩⟩
theorem bookNode100_2564 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-3,4)) (tr a (3,2)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=5) (w:=(-3,4)) (q:=(3,2)) (b:=(-2,1)) (u:=(-2,3)) (t:=(3,2)) (children:=[(-3,0),(-3,1),(-2,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2550 room) (by decide : 4≤5)),⟨(liftBudget (bookNode100_2553 room) (by decide : 4≤5)),⟨(liftBudget (bookNode100_2563 room) (by decide : 3≤5)),⟨(liftBudget (bookNode100_2558 room) (by decide : 3≤5)),⟨(bookNode100_2559 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_2565 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (0,2)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(0,2)) (b:=(-3,0)) (u:=(-2,3)) (t:=(-4,2)) (children:=[(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_683 room),True.intro⟩
theorem bookNode100_2566 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 1 (tr a (-2,2)) (tr a (-4,6)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=1) (d:=(-2)) (m:=true) (c:=⟨-4,2,6⟩) room (by decide) (by decide : 1≤1) (fun _ fit=>seat91_1144 fit))
theorem bookNode100_2567 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,3)) (tr a (-4,6)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-3)) (m:=true) (c:=⟨-5,1,6⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat91_1166 fit))
theorem bookNode100_2568 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,6)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-3,2,6⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat93_210 fit))
theorem bookNode100_2569 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,6)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-3,2,6⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat93_211 fit))
theorem bookNode100_2570 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (0,2)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(0,2)) (b:=(-3,1)) (u:=(-2,3)) (t:=(-4,6)) (children:=[(-3,0),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2567 room) (by decide : 2≤3)),⟨(bookNode100_2568 room),⟨(bookNode100_2569 room),True.intro⟩⟩⟩
theorem bookNode100_2571 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (0,2)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=2) (w:=(-2,3)) (q:=(0,2)) (b:=(-1,0)) (u:=(-2,3)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_440 room),True.intro⟩
theorem bookNode100_2572 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-3,4)) (tr a (0,2)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=4) (w:=(-3,4)) (q:=(0,2)) (b:=(-2,1)) (u:=(-2,3)) (t:=(0,2)) (children:=[(-3,0),(-3,1),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2565 room),⟨(bookNode100_2570 room),⟨(liftBudget (bookNode100_2571 room) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem bookNode100_2573 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-3,4)) (tr a (3,2)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=5) (w:=(-3,4)) (q:=(3,2)) (b:=(-1,0)) (u:=(-3,4)) (t:=(0,2)) (children:=[(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_2572 room),True.intro⟩
theorem bookNode100_2574 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-3,4)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,3,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>highSeat91_1830 fit))
theorem bookNode100_2575 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=0) (m:=false) (c:=⟨-3,3,3⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat92_8 fit))
theorem bookNode100_2576 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (3,2)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=1) (m:=false) (c:=⟨-3,3,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_1261 fit))
theorem bookNode100_2577 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-3,4)) (tr a (3,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=5) (w:=(-3,4)) (q:=(3,2)) (b:=(0,1)) (u:=(-2,3)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2558 room) (by decide : 3≤5)),⟨(bookNode100_2559 room),⟨(liftBudget (bookNode100_2575 room) (by decide : 3≤5)),⟨(liftBudget (bookNode100_2576 room) (by decide : 4≤5)),True.intro⟩⟩⟩⟩
theorem bookNode100_2578 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-3,5)) (tr a (3,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=6) (w:=(-3,5)) (q:=(3,2)) (b:=(-1,1)) (u:=(-3,4)) (t:=(3,2)) (children:=[(-2,0),(-2,1),(-1,0),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_2560 room),⟨(bookNode100_2564 room),⟨(bookNode100_2573 room),⟨(liftBudget (bookNode100_2574 room) (by decide : 4≤6)),⟨(bookNode100_2577 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_2579 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-3,5)) (tr a (3,2)) (tr a (0,0)) := by
  exact checkedMove91 (k:=5) (w:=(-3,5)) (q:=(3,2)) (b:=(0,0)) (u:=(-3,5)) (t:=(2,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2467 room),True.intro⟩
theorem bookNode100_2580 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (3,2)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,3,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_1250 fit))
theorem bookNode100_2583 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-3,5)) (tr a (3,2)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-5,3,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_862 fit))
theorem bookNode100_2584 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (3,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=7) (w:=(-2,6)) (q:=(3,2)) (b:=(0,1)) (u:=(-3,5)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)])
    room (by decide) (by decide) ⟨(bookNode100_2549 room),⟨(bookNode100_2578 room),⟨(liftBudget (bookNode100_2579 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_2583 room) (by decide : 6≤7)),True.intro⟩⟩⟩⟩
theorem bookNode100_2585 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (3,2)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤8) (fun _ fit=>seat93_1184 fit))
theorem bookNode100_2586 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (3,2)) (tr a (1,1)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(3,2)) (b:=(1,1)) (u:=(-2,6)) (t:=(3,2)) (children:=[(0,0),(0,1),(2,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2541 room) (by decide : 7≤8)),⟨(bookNode100_2584 room),⟨(bookNode100_2585 room),True.intro⟩⟩⟩
theorem bookNode100_2587 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 13 (tr a (-1,7)) (tr a (-2,2)) (tr a (2,0)) := by
  exact checkedMove91 (k:=12) (w:=(-1,7)) (q:=(-2,2)) (b:=(2,0)) (u:=(-1,7)) (t:=(3,2)) (children:=[(1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2586 room) (by decide : 9≤12)),True.intro⟩
theorem bookNode100_2588 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (4,2)) (tr a (1,0)) := by
  exact checkedMove91 (k:=7) (w:=(-1,7)) (q:=(4,2)) (b:=(1,0)) (u:=(-1,7)) (t:=(3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_2529 room),True.intro⟩
theorem bookNode100_2593 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,7)) (tr a (-3,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-3,6,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1058 fit))
theorem bookNode100_2594 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,7)) (tr a (2,1)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=6) (w:=(-1,7)) (q:=(2,1)) (b:=(-1,0)) (u:=(-1,7)) (t:=(-3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_2593 room),True.intro⟩
theorem bookNode100_2595 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (3,2)) (tr a (0,0)) := by
  exact checkedMove91 (k:=7) (w:=(-1,7)) (q:=(3,2)) (b:=(0,0)) (u:=(-1,7)) (t:=(2,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2594 room),True.intro⟩
theorem bookNode100_2598 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,6)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=false) (c:=⟨-3,5,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_990 fit))
theorem bookNode100_2599 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,6)) (tr a (2,1)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=5) (w:=(-2,6)) (q:=(2,1)) (b:=(-2,0)) (u:=(-2,6)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2598 room),True.intro⟩
theorem bookNode100_2600 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,6)) (tr a (2,1)) (tr a (0,0)) := by
  exact checkedMove91 (k:=5) (w:=(-2,6)) (q:=(2,1)) (b:=(0,0)) (u:=(-3,5)) (t:=(2,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2467 room),True.intro⟩
theorem bookNode100_2601 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,6)) (tr a (3,2)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=6) (w:=(-2,6)) (q:=(3,2)) (b:=(-1,0)) (u:=(-2,6)) (t:=(2,1)) (children:=[(-2,0),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_2599 room),⟨(bookNode100_2600 room),True.intro⟩⟩
theorem bookNode100_2602 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (-3,2)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=false) (c:=⟨-3,5,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_687 fit))
theorem bookNode100_2603 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (3,2)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(3,2)) (b:=(-2,0)) (u:=(-2,5)) (t:=(-3,2)) (children:=[(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_2602 room),True.intro⟩
theorem bookNode100_2604 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (-4,2)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=5) (w:=(-2,5)) (q:=(-4,2)) (b:=(-3,0)) (u:=(-2,4)) (t:=(-4,2)) (children:=[(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_1516 room),True.intro⟩
theorem bookNode100_2608 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (-4,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=false) (c:=⟨-3,4,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_142 fit))
theorem bookNode100_2609 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (-4,2)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-2)) (m:=true) (c:=⟨-4,2,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_2189 fit))
theorem bookNode100_2611 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (-4,2)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-4,3,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_104 fit))
theorem bookNode100_2612 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (0,3)) (tr a (-4,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=true) (c:=⟨-3,3,3⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_190 fit))
theorem bookNode100_2613 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (0,3)) (tr a (-4,2)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=true) (c:=⟨-3,3,3⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_187 fit))
theorem bookNode100_2620 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (-4,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-4,3,9⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_114 fit))
theorem bookNode100_2621 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (-4,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,5)) (q:=(-4,2)) (b:=(-1,1)) (u:=(-1,4)) (t:=(-4,2)) (children:=[(-2,1),(-1,0),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_2609 room),⟨(bookNode100_1748 room),⟨(bookNode100_2611 room),⟨(bookNode100_2620 room),True.intro⟩⟩⟩⟩
theorem bookNode100_2622 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (3,2)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(3,2)) (b:=(-2,1)) (u:=(-2,5)) (t:=(-4,2)) (children:=[(-3,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_2604 room),⟨(bookNode100_2608 room),⟨(bookNode100_2621 room),True.intro⟩⟩⟩
theorem bookNode100_2623 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (3,2)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=5) (w:=(-2,5)) (q:=(3,2)) (b:=(-1,0)) (u:=(-2,5)) (t:=(2,1)) (children:=[(-2,0),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_2538 room),⟨(liftBudget (bookNode100_2539 room) (by decide : 4≤5)),True.intro⟩⟩
theorem bookNode100_2624 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (3,2)) (tr a (0,0)) := by
  exact checkedMove91 (k:=5) (w:=(-2,5)) (q:=(3,2)) (b:=(0,0)) (u:=(-2,5)) (t:=(2,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_914 room),True.intro⟩
theorem bookNode100_2625 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (3,2)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(3,2)) (b:=(-1,0)) (u:=(-2,4)) (t:=(2,1)) (children:=[(-2,0),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_912 room),⟨(liftBudget (bookNode100_913 room) (by decide : 3≤4)),True.intro⟩⟩
theorem bookNode100_2629 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (3,2)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=false) (c:=⟨-3,4,9⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_705 fit))
theorem bookNode100_2632 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (3,2)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-4,4,7⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_1521 fit))
theorem bookNode100_2633 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,5)) (tr a (3,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,5,9⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_614 fit))
theorem bookNode100_2634 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (3,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=7) (w:=(-2,6)) (q:=(3,2)) (b:=(-1,1)) (u:=(-2,5)) (t:=(3,2)) (children:=[(-2,0),(-2,1),(-1,0),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_2603 room),⟨(bookNode100_2622 room),⟨(liftBudget (bookNode100_2623 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_2624 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_2633 room) (by decide : 6≤7)),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_2635 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-3,5)) (tr a (3,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=5) (w:=(-3,5)) (q:=(3,2)) (b:=(0,1)) (u:=(-2,4)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)])
    room (by decide) (by decide) ⟨(bookNode100_2625 room),⟨(bookNode100_2629 room),⟨(liftBudget (bookNode100_2580 room) (by decide : 4≤5)),⟨(bookNode100_2632 room),True.intro⟩⟩⟩⟩
theorem bookNode100_2637 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-3,5)) (tr a (3,2)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-6,2,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_794 fit))
theorem bookNode100_2638 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,6)) (tr a (3,2)) (tr a (1,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,6)) (q:=(3,2)) (b:=(1,1)) (u:=(-3,5)) (t:=(3,2)) (children:=[(0,0),(0,1),(2,0)])
    room (by decide) (by decide) ⟨(bookNode100_2579 room),⟨(bookNode100_2635 room),⟨(bookNode100_2637 room),True.intro⟩⟩⟩
theorem bookNode100_2639 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (3,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(3,2)) (b:=(0,1)) (u:=(-2,6)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2601 room) (by decide : 7≤8)),⟨(bookNode100_2634 room),⟨(liftBudget (bookNode100_2541 room) (by decide : 7≤8)),⟨(liftBudget (bookNode100_2638 room) (by decide : 7≤8)),True.intro⟩⟩⟩⟩
theorem bookNode100_2640 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (3,2)) (tr a (2,0)) := by
  exact checkedMove91 (k:=7) (w:=(-1,7)) (q:=(3,2)) (b:=(2,0)) (u:=(-1,7)) (t:=(4,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2535 room),True.intro⟩
theorem bookNode100_2641 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (4,2)) (tr a (1,1)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(4,2)) (b:=(1,1)) (u:=(-1,7)) (t:=(3,2)) (children:=[(0,0),(0,1),(2,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2595 room) (by decide : 8≤9)),⟨(bookNode100_2639 room),⟨(liftBudget (bookNode100_2640 room) (by decide : 8≤9)),True.intro⟩⟩⟩
theorem bookNode100_2645 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (-1,7)) (tr a (4,2)) (tr a (3,0)) := by
  simpa [place91] using (link91 (k:=11) (d:=3) (m:=false) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤11) (fun _ fit=>seat93_1245 fit))
theorem bookNode100_2646 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 15 (tr a (-1,7)) (tr a (-2,2)) (tr a (2,1)) := by
  exact checkedMove91 (k:=14) (w:=(-1,7)) (q:=(-2,2)) (b:=(2,1)) (u:=(-1,7)) (t:=(4,2)) (children:=[(1,0),(1,1),(3,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2588 room) (by decide : 8≤14)),⟨(liftBudget (bookNode100_2641 room) (by decide : 10≤14)),⟨(liftBudget (bookNode100_2645 room) (by decide : 11≤14)),True.intro⟩⟩⟩
theorem bookNode100_2647 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 16 (tr a (-1,7)) (tr a (-2,6)) (tr a (1,1)) := by
  exact checkedMove91 (k:=15) (w:=(-1,7)) (q:=(-2,6)) (b:=(1,1)) (u:=(-1,7)) (t:=(-2,2)) (children:=[(0,1),(1,0),(2,0),(2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2454 room) (by decide : 8≤15)),⟨(liftBudget (bookNode100_2537 room) (by decide : 9≤15)),⟨(liftBudget (bookNode100_2587 room) (by decide : 13≤15)),⟨(bookNode100_2646 room),True.intro⟩⟩⟩⟩
theorem bookNode100_2648 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,6)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=6) (w:=(0,5)) (q:=(-2,6)) (b:=(-1,0)) (u:=(0,5)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_163 room),True.intro⟩
theorem bookNode100_2654 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (1,3)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=4) (w:=(-1,4)) (q:=(1,3)) (b:=(-1,0)) (u:=(-1,4)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_463 room),True.intro⟩
theorem bookNode100_2655 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (1,3)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_559 fit))
theorem bookNode100_2657 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (1,3)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-2,1,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_560 fit))
theorem bookNode100_2661 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,6)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-5,3,8⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>highSeat91_1268 fit))
theorem bookNode100_2662 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (0,5)) (tr a (-2,6)) (tr a (0,0)) := by
  exact checkedMove91 (k:=4) (w:=(0,5)) (q:=(-2,6)) (b:=(0,0)) (u:=(0,5)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_179 room),True.intro⟩
theorem bookNode100_2664 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (2,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=true) (c:=⟨-4,3,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1066 fit))
theorem bookNode100_2665 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (2,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=5) (w:=(0,5)) (q:=(2,2)) (b:=(-1,1)) (u:=(-1,4)) (t:=(2,2)) (children:=[(-2,0),(-2,1),(-1,0),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_777 room),⟨(bookNode100_789 room),⟨(bookNode100_790 room),⟨(liftBudget (bookNode100_791 room) (by decide : 4≤5)),True.intro⟩⟩⟩⟩
theorem bookNode100_2666 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (0,5)) (tr a (2,2)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_1068 fit))
theorem bookNode100_2667 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,6)) (tr a (0,1)) := by
  exact checkedMove91 (k:=6) (w:=(0,5)) (q:=(-2,6)) (b:=(0,1)) (u:=(0,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2664 room),⟨(bookNode100_2665 room),⟨(liftBudget (bookNode100_2666 room) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem bookNode100_2676 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,6)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-4,4,6⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat92_103 fit))
theorem bookNode100_2677 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-2,6)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(-2,6)) (b:=(-1,1)) (u:=(0,5)) (t:=(-2,6)) (children:=[(-1,0),(-1,2),(0,0),(0,1),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_2648 room),⟨(bookNode100_2661 room),⟨(liftBudget (bookNode100_2662 room) (by decide : 5≤7)),⟨(bookNode100_2667 room),⟨(bookNode100_2676 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_2679 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-2,6)) (tr a (-1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-5,3,8⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat94_14 fit))
theorem bookNode100_2680 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,6)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=6) (w:=(0,5)) (q:=(-2,6)) (b:=(-1,1)) (u:=(0,5)) (t:=(-2,3)) (children:=[(-1,0),(0,0),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_172 room),⟨(bookNode100_180 room),⟨(bookNode100_207 room),True.intro⟩⟩⟩
theorem bookNode100_2681 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (0,5)) (tr a (-2,6)) (tr a (1,0)) := by
  exact checkedMove91 (k:=4) (w:=(0,5)) (q:=(-2,6)) (b:=(1,0)) (u:=(0,5)) (t:=(3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_1933 room),True.intro⟩
theorem bookNode100_2682 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (1,4)) (tr a (-2,6)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=true) (c:=⟨-4,2,6⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>highSeat91_1259 fit))
theorem bookNode100_2683 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (1,4)) (tr a (-2,6)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-4,3,6⟩) room (by decide) (by decide : 5≤6) (fun _ fit=>seat91_1926 fit))
theorem bookNode100_2684 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (1,4)) (tr a (-2,6)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_250 fit))
theorem bookNode100_2685 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (1,4)) (tr a (-2,6)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-4,4,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_2263 fit))
theorem bookNode100_2686 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (1,4)) (tr a (-2,6)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-3,3,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_1929 fit))
theorem bookNode100_2687 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (1,4)) (tr a (-2,6)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-4,4,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_252 fit))
theorem bookNode100_2697 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (1,4)) (tr a (-2,6)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-4,6,8⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_1919 fit))
theorem bookNode100_2698 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,6)) (tr a (1,1)) := by
  exact checkedMove91 (k:=6) (w:=(0,5)) (q:=(-2,6)) (b:=(1,1)) (u:=(1,4)) (t:=(-2,6)) (children:=[(0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2682 room) (by decide : 4≤6)),⟨(bookNode100_2683 room),⟨(bookNode100_2684 room),⟨(liftBudget (bookNode100_2685 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_2686 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_2687 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_2697 room) (by decide : 5≤6)),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem bookNode100_2705 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,6)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-4,4,6⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_258 fit))
theorem bookNode100_2706 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-2,6)) (tr a (0,1)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(-2,6)) (b:=(0,1)) (u:=(0,5)) (t:=(-2,6)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_2648 room),⟨(bookNode100_2680 room),⟨(bookNode100_2661 room),⟨(liftBudget (bookNode100_2662 room) (by decide : 5≤7)),⟨(bookNode100_2676 room),⟨(liftBudget (bookNode100_2681 room) (by decide : 5≤7)),⟨(bookNode100_2698 room),⟨(bookNode100_2705 room),True.intro⟩⟩⟩⟩⟩⟩⟩⟩
theorem bookNode100_2707 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (-2,6)) (tr a (0,2)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(-2,6)) (b:=(0,2)) (u:=(-1,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_397 room) (by decide : 7≤8)),⟨(bookNode100_565 room),⟨(bookNode100_589 room),True.intro⟩⟩⟩
theorem bookNode100_2711 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (-2,6)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-4,5,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat92_310 fit))
theorem bookNode100_2712 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (-2,6)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(-2,6)) (b:=(-1,2)) (u:=(-1,6)) (t:=(-2,6)) (children:=[(-1,1),(-1,3),(0,1),(0,2),(0,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2677 room) (by decide : 8≤9)),⟨(liftBudget (bookNode100_2679 room) (by decide : 8≤9)),⟨(liftBudget (bookNode100_2706 room) (by decide : 8≤9)),⟨(bookNode100_2707 room),⟨(bookNode100_2711 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_2713 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (-2,6)) (tr a (0,0)) := by
  exact checkedMove91 (k:=7) (w:=(-1,7)) (q:=(-2,6)) (b:=(0,0)) (u:=(-1,7)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2464 room),True.intro⟩
theorem bookNode100_2714 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1355 fit))
theorem bookNode100_2716 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,5)) (tr a (-2,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-3,3,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat96_278 fit))
theorem bookNode100_2717 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,5)) (tr a (-2,1)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-4,3,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat96_279 fit))
theorem bookNode100_2718 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,6)) (tr a (-2,1)) (tr a (1,0)) := by
  exact checkedMove91 (k:=5) (w:=(-1,6)) (q:=(-2,1)) (b:=(1,0)) (u:=(-2,5)) (t:=(-2,1)) (children:=[(0,0),(2,0)])
    room (by decide) (by decide) ⟨(bookNode100_2716 room),⟨(bookNode100_2717 room),True.intro⟩⟩
theorem bookNode100_2719 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (-2,3)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(-1,6)) (q:=(-2,3)) (b:=(0,0)) (u:=(-1,6)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2718 room),True.intro⟩
theorem bookNode100_2725 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=false) (c:=⟨-3,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_3214 fit))
theorem bookNode100_2726 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-5,1,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat96_267 fit))
theorem bookNode100_2727 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (-2,3)) (tr a (1,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(-2,3)) (b:=(1,2)) (u:=(-2,5)) (t:=(3,3)) (children:=[(0,1),(0,2),(2,1)])
    room (by decide) (by decide) ⟨(bookNode100_599 room),⟨(bookNode100_600 room),⟨(bookNode100_601 room),True.intro⟩⟩⟩
theorem bookNode100_2728 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-2,3)) (tr a (0,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(-2,3)) (b:=(0,2)) (u:=(-2,5)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_2725 room),⟨(bookNode100_2726 room),⟨(bookNode100_2727 room),True.intro⟩⟩⟩
theorem bookNode100_2729 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-2,3)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 7≤8) (fun _ fit=>seat93_1627 fit))
theorem bookNode100_2730 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-2,3)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-6,5,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_276 fit))
theorem bookNode100_2737 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-2,3)) (tr a (2,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-6,4,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_280 fit))
theorem bookNode100_2738 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (-2,3)) (tr a (1,1)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(-2,3)) (b:=(1,1)) (u:=(-1,6)) (t:=(-2,3)) (children:=[(0,0),(0,2),(1,2),(2,0),(2,1),(2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2719 room) (by decide : 7≤8)),⟨(bookNode100_2728 room),⟨(bookNode100_589 room),⟨(bookNode100_2729 room),⟨(bookNode100_2730 room),⟨(bookNode100_2737 room),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_2739 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (-2,3)) (tr a (1,2)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(-2,3)) (b:=(1,2)) (u:=(-1,6)) (t:=(-2,3)) (children:=[(0,2),(1,1),(2,1),(2,2)])
    room (by decide) (by decide) ⟨(bookNode100_2728 room),⟨(bookNode100_565 room),⟨(bookNode100_2730 room),⟨(bookNode100_2737 room),True.intro⟩⟩⟩⟩
theorem bookNode100_2740 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (-2,6)) (tr a (0,2)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(-2,6)) (b:=(0,2)) (u:=(-1,7)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2714 room) (by decide : 8≤9)),⟨(bookNode100_2738 room),⟨(bookNode100_2739 room),True.intro⟩⟩⟩
theorem bookNode100_2741 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,7)) (tr a (-2,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-2,6,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_3067 fit))
theorem bookNode100_2742 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (-2,1)) (tr a (2,0)) := by
  exact checkedMove91 (k:=7) (w:=(-1,7)) (q:=(-2,1)) (b:=(2,0)) (u:=(-1,7)) (t:=(4,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2535 room),True.intro⟩
theorem bookNode100_2743 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (0,3)) (tr a (1,0)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(0,3)) (b:=(1,0)) (u:=(-1,7)) (t:=(-2,1)) (children:=[(0,0),(2,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2741 room) (by decide : 6≤8)),⟨(bookNode100_2742 room),True.intro⟩⟩
theorem bookNode100_2745 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (0,3)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-6,3,7⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_4711 fit))
theorem bookNode100_2746 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (0,3)) (tr a (2,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-6,5,8⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_4712 fit))
theorem bookNode100_2747 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (0,4)) (tr a (1,1)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(0,4)) (b:=(1,1)) (u:=(-1,7)) (t:=(0,3)) (children:=[(1,0),(2,0),(2,2)])
    room (by decide) (by decide) ⟨(bookNode100_2743 room),⟨(liftBudget (bookNode100_2745 room) (by decide : 8≤9)),⟨(bookNode100_2746 room),True.intro⟩⟩⟩
theorem bookNode100_2748 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (0,2)) (tr a (1,0)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(0,2)) (b:=(1,0)) (u:=(-1,7)) (t:=(-1,1)) (children:=[(2,0)])
    room (by decide) (by decide) ⟨(bookNode100_2536 room),True.intro⟩
theorem bookNode100_2751 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (0,2)) (tr a (3,0)) := by
  simpa [place91] using (link91 (k:=9) (d:=3) (m:=false) (c:=⟨-6,3,7⟩) room (by decide) (by decide : 8≤9) (fun _ fit=>seat93_3222 fit))
theorem bookNode100_2752 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (5,2)) (tr a (2,0)) := by
  exact checkedMove91 (k:=7) (w:=(-1,7)) (q:=(5,2)) (b:=(2,0)) (u:=(-1,7)) (t:=(4,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2535 room),True.intro⟩
theorem bookNode100_2753 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,6)) (tr a (5,2)) (tr a (1,0)) := by
  exact checkedMove91 (k:=6) (w:=(-2,6)) (q:=(5,2)) (b:=(1,0)) (u:=(-2,6)) (t:=(4,1)) (children:=[(0,0),(2,0)])
    room (by decide) (by decide) ⟨(bookNode100_2533 room),⟨(liftBudget (bookNode100_2534 room) (by decide : 5≤6)),True.intro⟩⟩
theorem bookNode100_2754 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,5)) (tr a (4,1)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=4) (w:=(-1,5)) (q:=(4,1)) (b:=(-1,0)) (u:=(-1,5)) (t:=(-3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_135 room),True.intro⟩
theorem bookNode100_2755 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (5,2)) (tr a (0,0)) := by
  exact checkedMove91 (k:=5) (w:=(-1,5)) (q:=(5,2)) (b:=(0,0)) (u:=(-1,5)) (t:=(4,1)) (children:=[(-1,0),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2754 room),⟨(liftBudget (bookNode100_1249 room) (by decide : 4≤5)),True.intro⟩⟩
theorem bookNode100_2775 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (5,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,5,11⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1721 fit))
theorem bookNode100_2776 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,5)) (tr a (5,2)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-5,4,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_856 fit))
theorem bookNode100_2777 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,6)) (tr a (5,2)) (tr a (1,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,6)) (q:=(5,2)) (b:=(1,1)) (u:=(-1,5)) (t:=(5,2)) (children:=[(0,0),(0,1),(1,0),(2,0),(2,1)])
    room (by decide) (by decide) ⟨(bookNode100_2755 room),⟨(bookNode100_2775 room),⟨(liftBudget (bookNode100_2776 room) (by decide : 5≤6)),⟨(bookNode100_1255 room),⟨(bookNode100_1271 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_2778 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,6)) (tr a (5,2)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_855 fit))
theorem bookNode100_2779 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,6)) (tr a (5,2)) (tr a (3,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-6,3,9⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1805 fit))
theorem bookNode100_2780 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (5,2)) (tr a (2,1)) := by
  exact checkedMove91 (k:=7) (w:=(-1,7)) (q:=(5,2)) (b:=(2,1)) (u:=(-2,6)) (t:=(5,2)) (children:=[(1,0),(1,1),(2,0),(3,1)])
    room (by decide) (by decide) ⟨(bookNode100_2753 room),⟨(bookNode100_2777 room),⟨(liftBudget (bookNode100_2778 room) (by decide : 6≤7)),⟨(bookNode100_2779 room),True.intro⟩⟩⟩⟩
theorem bookNode100_2781 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,7)) (tr a (5,2)) (tr a (4,0)) := by
  simpa [place91] using (link91 (k:=8) (d:=4) (m:=false) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤8) (fun _ fit=>seat93_1198 fit))
theorem bookNode100_2782 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,7)) (tr a (0,2)) (tr a (3,1)) := by
  exact checkedMove91 (k:=8) (w:=(-1,7)) (q:=(0,2)) (b:=(3,1)) (u:=(-1,7)) (t:=(5,2)) (children:=[(2,0),(2,1),(4,0)])
    room (by decide) (by decide) ⟨(bookNode100_2752 room),⟨(bookNode100_2780 room),⟨(bookNode100_2781 room),True.intro⟩⟩⟩

#print axioms bookNode100_2782
end OMA.S_oeis_a225551.SolUpper100

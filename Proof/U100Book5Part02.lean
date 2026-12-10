import U100Book4Part00
import U100Book5Part00
import U100Book5Part01
import U91Graph00
import U91Graph02
import U91Graph05
import U91Graph06
import U91Graph07
import U91Graph10
import U91Graph13
import U91Graph19
import U91HighGraph12
import U91HighGraph13
import U92Plan01
import U92Plan02
import U92Plan03
import U92Plan04
import U93Rows0100
import U93Rows0200
import U93Rows0400
import U93Rows0500
import U93Rows0600
import U93Rows0700
import U93Rows0701
import U93Rows0702
import U93Rows0703
import U93Rows0800
import U93Rows0802
import U93Rows0900
import U93Rows0901
import U93Rows0902
import U93Rows1000
import U93Rows1100
import U94Feet0300
import U94Feet0400
import U94Feet0600
import U94Feet0700
import U94Feet0800
import U94Feet0900
import U94Feet1000
import U94Feet1200
import U96Foot0600
import U96Foot0601
import U96Foot0700
import U96Foot0800
import U96Foot0801
import U96Foot0900
import U96Foot1000
import U96Top

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper96
open EdgeBridge (After tr)
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

theorem bookNode100_3541 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (1,4)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(1,4)) (b:=(-1,3)) (u:=(-1,5)) (t:=(-2,1)) (children:=[(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3540 room),True.intro⟩
theorem bookNode100_3545 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (1,4)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 6≤8) (fun _ fit=>seat91_545 fit))
theorem bookNode100_3546 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (1,4)) (tr a (0,2)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(1,4)) (b:=(0,2)) (u:=(-1,5)) (t:=(1,4)) (children:=[(-1,1),(-1,3),(0,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3539 room) (by decide : 7≤8)),⟨(bookNode100_3541 room),⟨(bookNode100_3545 room),True.intro⟩⟩⟩
theorem bookNode100_3547 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (1,7)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(1,7)) (b:=(-1,3)) (u:=(-1,6)) (t:=(1,4)) (children:=[(-2,2),(-2,3),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3530 room),⟨(bookNode100_3531 room),⟨(bookNode100_3546 room),True.intro⟩⟩⟩
theorem bookNode100_3560 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (1,7)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-4,5,7⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat96_465 fit))
theorem bookNode100_3561 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-4,6)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(-4,6)) (b:=(-3,0)) (u:=(-2,4)) (t:=(-4,3)) (children:=[(-3,1),(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_1485 room),⟨(bookNode100_1486 room),True.intro⟩⟩
theorem bookNode100_3562 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-4,6)) (tr a (-3,2)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(-4,6)) (b:=(-3,2)) (u:=(-2,4)) (t:=(-4,4)) (children:=[(-3,1),(-2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1488 room) (by decide : 4≤5)),⟨(bookNode100_1494 room),True.intro⟩⟩
theorem bookNode100_3563 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (-4,6)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=3) (w:=(-2,4)) (q:=(-4,6)) (b:=(-2,0)) (u:=(-2,4)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_749 room),True.intro⟩
theorem bookNode100_3564 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (-4,6)) (tr a (-3,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-2,1,6⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_1925 fit))
theorem bookNode100_3565 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,6)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=false) (c:=⟨-3,3,6⟩) room (by decide) (by decide : 2≤3) (fun _ fit=>seat91_1362 fit))
theorem bookNode100_3566 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,6)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=false) (c:=⟨-3,2,6⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_1363 fit))
theorem bookNode100_3567 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-4,6)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(-4,6)) (b:=(-2,1)) (u:=(-2,3)) (t:=(-4,6)) (children:=[(-3,0),(-3,1),(-2,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2567 room) (by decide : 2≤4)),⟨(bookNode100_3564 room),⟨(liftBudget (bookNode100_2568 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_3565 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_3566 room) (by decide : 3≤4)),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3568 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-4,6)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(-4,6)) (b:=(-2,2)) (u:=(-2,4)) (t:=(-4,2)) (children:=[(-2,1),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_1516 room),⟨(bookNode100_1523 room),True.intro⟩⟩
theorem bookNode100_3569 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (1,6)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,4)) (q:=(1,6)) (b:=(-3,1)) (u:=(-2,4)) (t:=(-4,6)) (children:=[(-3,0),(-3,2),(-2,0),(-2,1),(-2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3561 room) (by decide : 5≤6)),⟨(bookNode100_3562 room),⟨(liftBudget (bookNode100_3563 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_3567 room) (by decide : 5≤6)),⟨(bookNode100_3568 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3570 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,3)) (tr a (1,6)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,3)) (q:=(1,6)) (b:=(-3,0)) (u:=(-2,3)) (t:=(-4,6)) (children:=[(-3,1),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_3564 room),⟨(liftBudget (bookNode100_2568 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_2569 room) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem bookNode100_3571 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (1,6)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(1,6)) (b:=(-3,1)) (u:=(-2,3)) (t:=(-4,6)) (children:=[(-3,0),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2567 room) (by decide : 2≤3)),⟨(bookNode100_2568 room),⟨(bookNode100_2569 room),True.intro⟩⟩⟩
theorem bookNode100_3572 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,2)) (tr a (1,6)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=1) (w:=(-2,2)) (q:=(1,6)) (b:=(-3,0)) (u:=(-2,2)) (t:=(-4,6)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_2566 room),True.intro⟩
theorem bookNode100_3573 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 1 (tr a (-2,2)) (tr a (1,6)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=1) (d:=(-1)) (m:=false) (c:=⟨-1,2,6⟩) room (by decide) (by decide : 1≤1) (fun _ fit=>seat91_1354 fit))
theorem bookNode100_3574 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (1,6)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=2) (w:=(-2,3)) (q:=(1,6)) (b:=(-2,0)) (u:=(-2,2)) (t:=(1,6)) (children:=[(-3,0),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_3572 room),⟨(liftBudget (bookNode100_3573 room) (by decide : 1≤2)),True.intro⟩⟩
theorem bookNode100_3575 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (1,6)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=2) (w:=(-2,3)) (q:=(1,6)) (b:=(-1,0)) (u:=(-2,3)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_440 room),True.intro⟩
theorem bookNode100_3576 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (1,6)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=2) (w:=(-2,3)) (q:=(1,6)) (b:=(-1,1)) (u:=(-2,3)) (t:=(1,1)) (children:=[(-2,0),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_440 room),⟨(bookNode100_442 room),True.intro⟩⟩
theorem bookNode100_3577 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (1,6)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(1,6)) (b:=(-2,1)) (u:=(-2,3)) (t:=(1,6)) (children:=[(-3,0),(-3,1),(-2,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_3570 room),⟨(liftBudget (bookNode100_3571 room) (by decide : 4≤5)),⟨(liftBudget (bookNode100_3574 room) (by decide : 3≤5)),⟨(liftBudget (bookNode100_3575 room) (by decide : 3≤5)),⟨(liftBudget (bookNode100_3576 room) (by decide : 3≤5)),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3578 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (1,6)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(1,6)) (b:=(-1,1)) (u:=(-2,4)) (t:=(1,2)) (children:=[(-2,0),(-2,1),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_3008 room),⟨(bookNode100_743 room),⟨(bookNode100_3009 room),True.intro⟩⟩⟩
theorem bookNode100_3579 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (1,6)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(1,6)) (b:=(-1,2)) (u:=(-2,4)) (t:=(1,2)) (children:=[(-2,1),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_743 room),⟨(bookNode100_744 room),True.intro⟩⟩
theorem bookNode100_3580 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (1,6)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(1,6)) (b:=(-2,2)) (u:=(-2,4)) (t:=(1,6)) (children:=[(-3,1),(-2,1),(-1,1),(-1,2)])
    room (by decide) (by decide) ⟨(bookNode100_3569 room),⟨(liftBudget (bookNode100_3577 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_3578 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_3579 room) (by decide : 6≤7)),True.intro⟩⟩⟩⟩
theorem bookNode100_3581 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (1,6)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(1,6)) (b:=(-1,2)) (u:=(-1,5)) (t:=(1,3)) (children:=[(-2,1),(-2,2),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_3443 room),⟨(bookNode100_1724 room),⟨(liftBudget (bookNode100_3444 room) (by decide : 6≤7)),True.intro⟩⟩⟩
theorem bookNode100_3588 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (1,6)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-4,5,6⟩) room (by decide) (by decide : 7≤8) (fun _ fit=>seat96_287 fit))
theorem bookNode100_3599 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (1,6)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=false) (c:=⟨-4,5,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>highSeat91_1265 fit))
theorem bookNode100_3600 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (1,6)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(1,6)) (b:=(-1,3)) (u:=(-1,5)) (t:=(1,6)) (children:=[(-2,2),(-1,2),(0,2),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_3580 room),⟨(bookNode100_3581 room),⟨(bookNode100_3588 room),⟨(bookNode100_3599 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3601 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (1,6)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(1,6)) (b:=(-1,3)) (u:=(-1,5)) (t:=(1,3)) (children:=[(-2,2),(-1,2)])
    room (by decide) (by decide) ⟨(bookNode100_1724 room),⟨(bookNode100_1734 room),True.intro⟩⟩
theorem bookNode100_3602 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (1,6)) (tr a (0,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(1,6)) (b:=(0,3)) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3581 room),⟨(bookNode100_3601 room),⟨(bookNode100_3588 room),True.intro⟩⟩⟩
theorem bookNode100_3603 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (1,7)) (tr a (0,4)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(1,7)) (b:=(0,4)) (u:=(-1,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_3600 room),⟨(bookNode100_3602 room),True.intro⟩⟩
theorem bookNode100_3604 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (-1,7)) (tr a (1,7)) (tr a (-1,4)) := by
  exact checkedMove91 (k:=10) (w:=(-1,7)) (q:=(1,7)) (b:=(-1,4)) (u:=(-1,6)) (t:=(1,7)) (children:=[(-2,3),(-1,3),(0,3),(0,4)])
    room (by decide) (by decide) ⟨(bookNode100_3529 room),⟨(bookNode100_3547 room),⟨(liftBudget (bookNode100_3560 room) (by decide : 9≤10)),⟨(bookNode100_3603 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3605 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,5)) (tr a (1,4)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=7) (w:=(0,5)) (q:=(1,4)) (b:=(-2,2)) (u:=(0,5)) (t:=(-3,4)) (children:=[(-2,1),(-1,1),(-1,3)])
    room (by decide) (by decide) ⟨(bookNode100_1589 room),⟨(bookNode100_1605 room),⟨(bookNode100_1624 room),True.intro⟩⟩⟩
theorem bookNode100_3606 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,5)) (tr a (1,4)) (tr a (-2,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-2)) (m:=true) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_1471 fit))
theorem bookNode100_3607 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (1,4)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-3,1,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_348 fit))
theorem bookNode100_3608 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (1,4)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(1,4)) (b:=(-1,3)) (u:=(0,5)) (t:=(1,4)) (children:=[(-2,2),(-2,3),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3605 room),⟨(bookNode100_3606 room),⟨(liftBudget (bookNode100_3607 room) (by decide : 6≤8)),True.intro⟩⟩⟩
theorem bookNode100_3609 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (1,7)) (tr a (-1,4)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(1,7)) (b:=(-1,4)) (u:=(-1,6)) (t:=(1,4)) (children:=[(-2,3),(-1,3)])
    room (by decide) (by decide) ⟨(bookNode100_3531 room),⟨(bookNode100_3608 room),True.intro⟩⟩
theorem bookNode100_3610 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (-1,7)) (tr a (1,7)) (tr a (0,4)) := by
  exact checkedMove91 (k:=10) (w:=(-1,7)) (q:=(1,7)) (b:=(0,4)) (u:=(-1,6)) (t:=(1,7)) (children:=[(-1,3),(-1,4),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_3547 room),⟨(bookNode100_3609 room),⟨(liftBudget (bookNode100_3560 room) (by decide : 9≤10)),True.intro⟩⟩⟩
theorem bookNode100_3611 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (-1,7)) (tr a (2,6)) (tr a (0,5)) := by
  exact checkedMove91 (k:=11) (w:=(-1,7)) (q:=(2,6)) (b:=(0,5)) (u:=(-1,7)) (t:=(1,7)) (children:=[(-1,4),(0,4)])
    room (by decide) (by decide) ⟨(bookNode100_3604 room),⟨(bookNode100_3610 room),True.intro⟩⟩
theorem bookNode100_3612 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (2,1)) (tr a (-3,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,4)) (q:=(2,1)) (b:=(-3,2)) (u:=(-2,4)) (t:=(-4,7)) (children:=[(-3,1),(-2,1),(-2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3486 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_3491 room) (by decide : 5≤6)),⟨(bookNode100_3504 room),True.intro⟩⟩⟩
theorem bookNode100_3613 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (2,1)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(2,1)) (b:=(-1,2)) (u:=(-2,4)) (t:=(1,2)) (children:=[(-2,1),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_743 room),⟨(bookNode100_744 room),True.intro⟩⟩
theorem bookNode100_3614 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (2,1)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(2,1)) (b:=(-2,2)) (u:=(-2,4)) (t:=(2,1)) (children:=[(-3,2),(-1,2)])
    room (by decide) (by decide) ⟨(bookNode100_3612 room),⟨(liftBudget (bookNode100_3613 room) (by decide : 6≤7)),True.intro⟩⟩
theorem bookNode100_3615 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (2,1)) (tr a (-2,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-2)) (m:=true) (c:=⟨-4,2,5⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat94_43 fit))
theorem bookNode100_3616 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (2,1)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(2,1)) (b:=(-1,3)) (u:=(-1,5)) (t:=(-2,1)) (children:=[(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3540 room),True.intro⟩
theorem bookNode100_3617 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (2,1)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-3,3,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat94_40 fit))
theorem bookNode100_3618 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (2,1)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(2,1)) (b:=(-1,2)) (u:=(-1,5)) (t:=(2,1)) (children:=[(-2,2),(-2,3),(-1,3),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3614 room),⟨(bookNode100_3615 room),⟨(bookNode100_3616 room),⟨(liftBudget (bookNode100_3617 room) (by decide : 7≤8)),True.intro⟩⟩⟩⟩
theorem bookNode100_3619 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (2,1)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,4)) (q:=(2,1)) (b:=(-2,2)) (u:=(-2,4)) (t:=(-3,6)) (children:=[(-2,1),(-1,1),(-1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_851 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_858 room) (by decide : 5≤6)),⟨(bookNode100_859 room),True.intro⟩⟩⟩
theorem bookNode100_3620 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (2,1)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,2,4⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_1257 fit))
theorem bookNode100_3621 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (2,1)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(2,1)) (b:=(-1,2)) (u:=(-2,4)) (t:=(2,1)) (children:=[(-2,2),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3619 room),⟨(liftBudget (bookNode100_3620 room) (by decide : 6≤7)),True.intro⟩⟩
theorem bookNode100_3622 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (2,1)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(2,1)) (b:=(-1,3)) (u:=(-1,5)) (t:=(2,1)) (children:=[(-2,2),(-2,3),(-1,2),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3614 room),⟨(bookNode100_3615 room),⟨(bookNode100_3621 room),⟨(liftBudget (bookNode100_3617 room) (by decide : 7≤8)),True.intro⟩⟩⟩⟩
theorem bookNode100_3623 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (2,1)) (tr a (1,3)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(2,1)) (b:=(1,3)) (u:=(0,5)) (t:=(2,1)) (children:=[(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_1740 room),True.intro⟩
theorem bookNode100_3624 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (2,1)) (tr a (0,2)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(2,1)) (b:=(0,2)) (u:=(-1,6)) (t:=(2,1)) (children:=[(-1,2),(-1,3),(1,3)])
    room (by decide) (by decide) ⟨(bookNode100_3618 room),⟨(bookNode100_3622 room),⟨(liftBudget (bookNode100_3623 room) (by decide : 8≤9)),True.intro⟩⟩⟩
theorem bookNode100_3625 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,6)) (tr a (2,1)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=8) (w:=(0,6)) (q:=(2,1)) (b:=(-1,3)) (u:=(-1,5)) (t:=(2,1)) (children:=[(-2,2),(-2,3),(-1,2),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3614 room),⟨(bookNode100_3615 room),⟨(bookNode100_3621 room),⟨(liftBudget (bookNode100_3617 room) (by decide : 7≤8)),True.intro⟩⟩⟩⟩
theorem bookNode100_3628 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,6)) (tr a (2,1)) (tr a (1,4)) := by
  simpa [place91] using (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-5,3,8⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat94_45 fit))
theorem bookNode100_3629 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (-1,7)) (tr a (2,1)) (tr a (0,4)) := by
  exact checkedMove91 (k:=10) (w:=(-1,7)) (q:=(2,1)) (b:=(0,4)) (u:=(0,6)) (t:=(2,1)) (children:=[(-1,3),(1,3),(1,4)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3625 room) (by decide : 9≤10)),⟨(liftBudget (bookNode100_1741 room) (by decide : 8≤10)),⟨(bookNode100_3628 room),True.intro⟩⟩⟩
theorem bookNode100_3630 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (-1,7)) (tr a (2,1)) (tr a (1,4)) := by
  exact checkedMove91 (k:=10) (w:=(-1,7)) (q:=(2,1)) (b:=(1,4)) (u:=(0,6)) (t:=(2,1)) (children:=[(0,4),(1,3)])
    room (by decide) (by decide) ⟨(bookNode100_1738 room),⟨(liftBudget (bookNode100_1741 room) (by decide : 8≤10)),True.intro⟩⟩
theorem bookNode100_3631 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (-1,7)) (tr a (2,6)) (tr a (1,3)) := by
  exact checkedMove91 (k:=11) (w:=(-1,7)) (q:=(2,6)) (b:=(1,3)) (u:=(-1,7)) (t:=(2,1)) (children:=[(0,2),(0,4),(1,4)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3624 room) (by decide : 10≤11)),⟨(bookNode100_3629 room),⟨(bookNode100_3630 room),True.intro⟩⟩⟩
theorem bookNode100_3632 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 13 (tr a (-1,7)) (tr a (0,6)) (tr a (1,4)) := by
  exact checkedMove91 (k:=12) (w:=(-1,7)) (q:=(0,6)) (b:=(1,4)) (u:=(-1,7)) (t:=(2,6)) (children:=[(0,3),(0,5),(1,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3477 room) (by decide : 11≤12)),⟨(bookNode100_3611 room),⟨(bookNode100_3631 room),True.intro⟩⟩⟩
theorem bookNode100_3633 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (-1,7)) (tr a (3,5)) (tr a (0,3)) := by
  exact checkedMove91 (k:=10) (w:=(-1,7)) (q:=(3,5)) (b:=(0,3)) (u:=(-1,7)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_3451 room),⟨(bookNode100_3458 room),⟨(bookNode100_3476 room),True.intro⟩⟩⟩
theorem bookNode100_3634 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (3,5)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,4)) (q:=(3,5)) (b:=(-3,1)) (u:=(-2,4)) (t:=(-4,5)) (children:=[(-3,0),(-3,2),(-2,0),(-2,1),(-2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1487 room) (by decide : 5≤6)),⟨(bookNode100_1495 room),⟨(liftBudget (bookNode100_1496 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_1510 room) (by decide : 5≤6)),⟨(bookNode100_1524 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3635 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (3,5)) (tr a (-3,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,4)) (q:=(3,5)) (b:=(-3,2)) (u:=(-2,4)) (t:=(-4,5)) (children:=[(-3,1),(-2,1),(-2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1546 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_1510 room) (by decide : 5≤6)),⟨(bookNode100_1524 room),True.intro⟩⟩⟩
theorem bookNode100_3636 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (-4,12)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(-4,12)) (b:=(-3,1)) (u:=(-2,3)) (t:=(-4,3)) (children:=[(-3,0),(-2,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1489 room) (by decide : 2≤3)),⟨(bookNode100_1490 room),True.intro⟩⟩
theorem bookNode100_3637 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,12)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-3,2,12⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>highSeat91_1328 fit))
theorem bookNode100_3638 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,12)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-3,2,12⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>highSeat91_1329 fit))
theorem bookNode100_3639 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,3)) (tr a (3,5)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,3)) (q:=(3,5)) (b:=(-3,0)) (u:=(-2,3)) (t:=(-4,12)) (children:=[(-3,1),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_3636 room),⟨(liftBudget (bookNode100_3637 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_3638 room) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem bookNode100_3640 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (3,5)) (tr a (-3,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-6,1,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat94_27 fit))
theorem bookNode100_3642 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (3,5)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=false) (c:=⟨-1,4,5⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat94_24 fit))
theorem bookNode100_3643 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (3,5)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(3,5)) (b:=(-2,1)) (u:=(-2,3)) (t:=(3,5)) (children:=[(-3,0),(-3,1),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_3639 room),⟨(liftBudget (bookNode100_3640 room) (by decide : 4≤5)),⟨(liftBudget (bookNode100_3642 room) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem bookNode100_3644 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (3,5)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=5) (w:=(-1,4)) (q:=(3,5)) (b:=(-2,1)) (u:=(-2,3)) (t:=(3,5)) (children:=[(-3,0),(-3,1),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_3639 room),⟨(liftBudget (bookNode100_3640 room) (by decide : 4≤5)),⟨(liftBudget (bookNode100_3642 room) (by decide : 3≤5)),True.intro⟩⟩⟩
theorem bookNode100_3645 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (3,5)) (tr a (-2,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-2)) (m:=true) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat94_29 fit))
theorem bookNode100_3646 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (3,5)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-2,3,5⟩) room (by decide) (by decide : 4≤6) (fun _ fit=>seat91_502 fit))
theorem bookNode100_3647 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (3,5)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,4)) (q:=(3,5)) (b:=(-1,2)) (u:=(-1,4)) (t:=(3,5)) (children:=[(-2,1),(-2,2),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_3644 room),⟨(bookNode100_3645 room),⟨(bookNode100_3646 room),True.intro⟩⟩⟩
theorem bookNode100_3648 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (3,5)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(3,5)) (b:=(-2,2)) (u:=(-2,4)) (t:=(3,5)) (children:=[(-3,1),(-3,2),(-2,1),(-1,2)])
    room (by decide) (by decide) ⟨(bookNode100_3634 room),⟨(bookNode100_3635 room),⟨(liftBudget (bookNode100_3643 room) (by decide : 6≤7)),⟨(bookNode100_3647 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3662 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (-3,11)) (tr a (-2,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-2)) (m:=true) (c:=⟨-5,2,11⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_4899 fit))
theorem bookNode100_3663 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (-3,11)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(-3,11)) (b:=(-1,2)) (u:=(-1,5)) (t:=(-3,3)) (children:=[(-2,1),(0,1),(0,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_864 room) (by decide : 6≤7)),⟨(bookNode100_873 room),⟨(bookNode100_885 room),True.intro⟩⟩⟩
theorem bookNode100_3664 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (-3,11)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(-3,11)) (b:=(-1,3)) (u:=(-1,5)) (t:=(-3,3)) (children:=[(-1,2),(0,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_898 room) (by decide : 6≤7)),⟨(bookNode100_885 room),True.intro⟩⟩
theorem bookNode100_3665 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,5)) (tr a (3,5)) (tr a (-2,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,5)) (q:=(3,5)) (b:=(-2,3)) (u:=(-1,5)) (t:=(-3,11)) (children:=[(-2,2),(-1,2),(-1,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3662 room) (by decide : 7≤8)),⟨(bookNode100_3663 room),⟨(bookNode100_3664 room),True.intro⟩⟩⟩
theorem bookNode100_3666 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (3,5)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=6) (w:=(-1,5)) (q:=(3,5)) (b:=(-1,2)) (u:=(-1,4)) (t:=(3,5)) (children:=[(-2,1),(-2,2),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_3644 room),⟨(bookNode100_3645 room),⟨(bookNode100_3646 room),True.intro⟩⟩⟩
theorem bookNode100_3667 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (3,5)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(3,5)) (b:=(-1,3)) (u:=(-1,5)) (t:=(3,5)) (children:=[(-2,2),(-2,3),(-1,2),(0,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3648 room) (by decide : 8≤9)),⟨(bookNode100_3665 room),⟨(liftBudget (bookNode100_3666 room) (by decide : 7≤9)),⟨(liftBudget (bookNode100_3236 room) (by decide : 8≤9)),True.intro⟩⟩⟩⟩
theorem bookNode100_3668 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (0,8)) (tr a (-2,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(0,8)) (b:=(-2,3)) (u:=(-1,6)) (t:=(-4,4)) (children:=[(-3,2),(-1,2),(-1,3)])
    room (by decide) (by decide) ⟨(bookNode100_3416 room),⟨(bookNode100_3427 room),⟨(bookNode100_3429 room),True.intro⟩⟩⟩
theorem bookNode100_3670 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (0,8)) (tr a (-2,4)) := by
  simpa [place91] using (link91 (k:=9) (d:=(-2)) (m:=true) (c:=⟨-6,2,8⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_226 fit))
theorem bookNode100_3671 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (0,8)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(0,8)) (b:=(-3,1)) (u:=(-2,4)) (t:=(-4,4)) (children:=[(-3,0),(-3,2),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_3403 room),⟨(bookNode100_3407 room),⟨(liftBudget (bookNode100_3408 room) (by decide : 4≤5)),⟨(bookNode100_1494 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3672 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (0,8)) (tr a (-3,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-3)) (m:=true) (c:=⟨-4,1,8⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_177 fit))
theorem bookNode100_3673 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,3)) (tr a (0,8)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,3)) (q:=(0,8)) (b:=(-3,0)) (u:=(-2,3)) (t:=(-4,4)) (children:=[(-3,1),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_1491 room),⟨(liftBudget (bookNode100_806 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_807 room) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem bookNode100_3674 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (0,8)) (tr a (-3,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-4,1,8⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_181 fit))
theorem bookNode100_3675 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,2)) (tr a (0,8)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-3)) (m:=true) (c:=⟨-3,1,8⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat93_167 fit))
theorem bookNode100_3676 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,2)) (tr a (0,8)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-1)) (m:=false) (c:=⟨-2,1,8⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat93_168 fit))
theorem bookNode100_3677 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (0,8)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=2) (w:=(-2,3)) (q:=(0,8)) (b:=(-2,0)) (u:=(-2,2)) (t:=(0,8)) (children:=[(-3,0),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_3675 room),⟨(bookNode100_3676 room),True.intro⟩⟩
theorem bookNode100_3679 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,3)) (tr a (0,8)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-1)) (m:=false) (c:=⟨-2,1,8⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat93_112 fit))
theorem bookNode100_3680 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (0,8)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(0,8)) (b:=(-1,1)) (u:=(-2,3)) (t:=(0,3)) (children:=[(-2,0),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_411 room),⟨(liftBudget (bookNode100_412 room) (by decide : 2≤3)),True.intro⟩⟩
theorem bookNode100_3681 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (0,8)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(0,8)) (b:=(-2,1)) (u:=(-2,3)) (t:=(0,8)) (children:=[(-3,0),(-3,1),(-2,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_3673 room),⟨(liftBudget (bookNode100_3674 room) (by decide : 4≤5)),⟨(liftBudget (bookNode100_3677 room) (by decide : 3≤5)),⟨(liftBudget (bookNode100_3679 room) (by decide : 2≤5)),⟨(liftBudget (bookNode100_3680 room) (by decide : 4≤5)),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3682 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (0,8)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(0,8)) (b:=(-2,1)) (u:=(-2,3)) (t:=(-3,5)) (children:=[(-2,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1539 room) (by decide : 2≤3)),⟨(bookNode100_1540 room),⟨(bookNode100_1541 room),True.intro⟩⟩⟩
theorem bookNode100_3683 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (0,8)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(0,8)) (b:=(-1,1)) (u:=(-2,3)) (t:=(0,8)) (children:=[(-2,0),(-2,1),(-1,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3677 room) (by decide : 3≤4)),⟨(bookNode100_3682 room),⟨(liftBudget (bookNode100_3679 room) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem bookNode100_3684 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (0,8)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=false) (c:=⟨-3,2,8⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_185 fit))
theorem bookNode100_3685 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (0,8)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(0,8)) (b:=(-2,2)) (u:=(-2,4)) (t:=(0,8)) (children:=[(-3,1),(-3,2),(-2,1),(-1,1),(-1,2)])
    room (by decide) (by decide) ⟨(bookNode100_3671 room),⟨(bookNode100_3672 room),⟨(bookNode100_3681 room),⟨(liftBudget (bookNode100_3683 room) (by decide : 5≤6)),⟨(bookNode100_3684 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3695 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (0,8)) (tr a (-2,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-2)) (m:=false) (c:=⟨-2,4,8⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_221 fit))
theorem bookNode100_3696 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-1,7)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(-1,7)) (b:=(-3,1)) (u:=(-2,4)) (t:=(-4,4)) (children:=[(-3,0),(-3,2),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_3403 room),⟨(bookNode100_3407 room),⟨(liftBudget (bookNode100_3408 room) (by decide : 4≤5)),⟨(bookNode100_1494 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3697 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-1,7)) (tr a (-3,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-3)) (m:=true) (c:=⟨-4,1,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_242 fit))
theorem bookNode100_3698 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,3)) (tr a (-1,7)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,3)) (q:=(-1,7)) (b:=(-3,0)) (u:=(-2,3)) (t:=(-4,4)) (children:=[(-3,1),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_1491 room),⟨(liftBudget (bookNode100_806 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_807 room) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem bookNode100_3699 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (-1,7)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(-1,7)) (b:=(-3,1)) (u:=(-2,3)) (t:=(-4,4)) (children:=[(-3,0),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_805 room) (by decide : 2≤3)),⟨(bookNode100_806 room),⟨(bookNode100_807 room),True.intro⟩⟩⟩
theorem bookNode100_3700 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 1 (tr a (-3,2)) (tr a (-1,7)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=1) (d:=(-3)) (m:=false) (c:=⟨-1,2,7⟩) room (by decide) (by decide : 1≤1) (fun _ fit=>seat93_105 fit))
theorem bookNode100_3701 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,3)) (tr a (-1,7)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=1) (w:=(-2,3)) (q:=(-1,7)) (b:=(-2,0)) (u:=(-3,2)) (t:=(-1,7)) (children:=[(-3,0)])
    room (by decide) (by decide) ⟨(bookNode100_3700 room),True.intro⟩
theorem bookNode100_3702 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-1,7)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(-1,7)) (b:=(-2,1)) (u:=(-2,3)) (t:=(-1,7)) (children:=[(-3,0),(-3,1),(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_3698 room),⟨(liftBudget (bookNode100_3699 room) (by decide : 4≤5)),⟨(liftBudget (bookNode100_3701 room) (by decide : 2≤5)),True.intro⟩⟩⟩
theorem bookNode100_3703 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (0,8)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,4)) (q:=(0,8)) (b:=(-2,2)) (u:=(-2,4)) (t:=(-1,7)) (children:=[(-3,1),(-3,2),(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_3696 room),⟨(bookNode100_3697 room),⟨(bookNode100_3702 room),True.intro⟩⟩⟩
theorem bookNode100_3704 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,5)) (tr a (0,8)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=7) (w:=(-2,5)) (q:=(0,8)) (b:=(-1,2)) (u:=(-2,4)) (t:=(0,8)) (children:=[(-2,1),(-2,2),(-1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3681 room) (by decide : 6≤7)),⟨(bookNode100_3703 room),⟨(liftBudget (bookNode100_3683 room) (by decide : 5≤7)),True.intro⟩⟩⟩
theorem bookNode100_3705 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (0,8)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(0,8)) (b:=(-1,3)) (u:=(-2,5)) (t:=(0,8)) (children:=[(-2,2),(-2,3),(-1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3685 room) (by decide : 7≤8)),⟨(bookNode100_3695 room),⟨(bookNode100_3704 room),True.intro⟩⟩⟩
theorem bookNode100_3706 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (3,5)) (tr a (-1,4)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(3,5)) (b:=(-1,4)) (u:=(-1,6)) (t:=(0,8)) (children:=[(-2,3),(-2,4),(-1,3)])
    room (by decide) (by decide) ⟨(bookNode100_3668 room),⟨(bookNode100_3670 room),⟨(bookNode100_3705 room),True.intro⟩⟩⟩
theorem bookNode100_3707 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (3,5)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(3,5)) (b:=(-1,3)) (u:=(-1,5)) (t:=(1,3)) (children:=[(-2,2),(-1,2)])
    room (by decide) (by decide) ⟨(bookNode100_1724 room),⟨(bookNode100_1734 room),True.intro⟩⟩
theorem bookNode100_3708 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (3,5)) (tr a (0,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(3,5)) (b:=(0,3)) (u:=(-1,5)) (t:=(3,5)) (children:=[(-1,2),(-1,3),(1,2),(1,4)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3666 room) (by decide : 7≤8)),⟨(bookNode100_3707 room),⟨(liftBudget (bookNode100_1049 room) (by decide : 7≤8)),⟨(liftBudget (bookNode100_1053 room) (by decide : 7≤8)),True.intro⟩⟩⟩⟩
theorem bookNode100_3709 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (-1,7)) (tr a (3,5)) (tr a (0,4)) := by
  exact checkedMove91 (k:=10) (w:=(-1,7)) (q:=(3,5)) (b:=(0,4)) (u:=(-1,6)) (t:=(3,5)) (children:=[(-1,3),(-1,4),(0,3),(1,4)])
    room (by decide) (by decide) ⟨(bookNode100_3667 room),⟨(bookNode100_3706 room),⟨(liftBudget (bookNode100_3708 room) (by decide : 9≤10)),⟨(liftBudget (bookNode100_3238 room) (by decide : 9≤10)),True.intro⟩⟩⟩⟩
theorem bookNode100_3710 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (3,3)) (tr a (0,1)) := by
  exact checkedMove91 (k:=7) (w:=(-2,6)) (q:=(3,3)) (b:=(0,1)) (u:=(-2,5)) (t:=(3,3)) (children:=[(-1,0),(-1,1),(-1,2),(0,2),(1,0),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3224 room) (by decide : 6≤7)),⟨(bookNode100_3228 room),⟨(bookNode100_3229 room),⟨(liftBudget (bookNode100_600 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_733 room) (by decide : 5≤7)),⟨(liftBudget (bookNode100_734 room) (by decide : 6≤7)),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_3711 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (3,3)) (tr a (0,2)) := by
  exact checkedMove91 (k:=7) (w:=(-2,6)) (q:=(3,3)) (b:=(0,2)) (u:=(-2,5)) (t:=(3,3)) (children:=[(-1,1),(-1,2),(0,1),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_3228 room),⟨(bookNode100_3229 room),⟨(liftBudget (bookNode100_599 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_734 room) (by decide : 6≤7)),True.intro⟩⟩⟩⟩
theorem bookNode100_3712 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-2,6)) (tr a (3,3)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 7≤8) (fun _ fit=>seat93_1249 fit))
theorem bookNode100_3713 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,6)) (tr a (3,5)) (tr a (1,2)) := by
  exact checkedMove91 (k:=8) (w:=(-2,6)) (q:=(3,5)) (b:=(1,2)) (u:=(-2,6)) (t:=(3,3)) (children:=[(0,1),(0,2),(2,1)])
    room (by decide) (by decide) ⟨(bookNode100_3710 room),⟨(bookNode100_3711 room),⟨(bookNode100_3712 room),True.intro⟩⟩⟩
theorem bookNode100_3714 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,6)) (tr a (3,5)) (tr a (1,4)) := by
  simpa [place91] using (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-5,2,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1271 fit))
theorem bookNode100_3715 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-2,6)) (tr a (3,5)) (tr a (2,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 8≤9) (fun _ fit=>seat96_780 fit))
theorem bookNode100_3716 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,7)) (tr a (3,5)) (tr a (2,3)) := by
  exact checkedMove91 (k:=9) (w:=(-1,7)) (q:=(3,5)) (b:=(2,3)) (u:=(-2,6)) (t:=(3,5)) (children:=[(1,2),(1,4),(2,2)])
    room (by decide) (by decide) ⟨(bookNode100_3713 room),⟨(bookNode100_3714 room),⟨(bookNode100_3715 room),True.intro⟩⟩⟩
theorem bookNode100_3717 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (-1,7)) (tr a (4,6)) (tr a (1,4)) := by
  exact checkedMove91 (k:=11) (w:=(-1,7)) (q:=(4,6)) (b:=(1,4)) (u:=(-1,7)) (t:=(3,5)) (children:=[(0,3),(0,4),(2,3)])
    room (by decide) (by decide) ⟨(bookNode100_3633 room),⟨(bookNode100_3709 room),⟨(liftBudget (bookNode100_3716 room) (by decide : 10≤11)),True.intro⟩⟩⟩
theorem bookNode100_3718 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (4,6)) (tr a (0,4)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(4,6)) (b:=(0,4)) (u:=(-1,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_3600 room),⟨(bookNode100_3602 room),True.intro⟩⟩
theorem bookNode100_3719 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (-4,0)) (tr a (-3,2)) := by
  exact checkedMove91 (k:=5) (w:=(-1,4)) (q:=(-4,0)) (b:=(-3,2)) (u:=(-1,4)) (t:=(-4,4)) (children:=[(-3,1),(-2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3432 room) (by decide : 4≤5)),⟨(bookNode100_3433 room),True.intro⟩⟩
theorem bookNode100_3720 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (0,3)) (tr a (-4,2)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-3,1,3⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_212 fit))
theorem bookNode100_3721 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (0,3)) (tr a (-4,0)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=4) (w:=(0,3)) (q:=(-4,0)) (b:=(-2,1)) (u:=(0,3)) (t:=(-4,2)) (children:=[(-3,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_3720 room),⟨(liftBudget (bookNode100_2612 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_2613 room) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem bookNode100_3722 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (0,3)) (tr a (-4,0)) (tr a (0,1)) := by
  exact checkedMove91 (k:=4) (w:=(0,3)) (q:=(-4,0)) (b:=(0,1)) (u:=(0,3)) (t:=(-2,0)) (children:=[(1,1)])
    room (by decide) (by decide) ⟨(bookNode100_143 room),True.intro⟩
theorem bookNode100_3723 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (-4,0)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=5) (w:=(-1,4)) (q:=(-4,0)) (b:=(-1,1)) (u:=(0,3)) (t:=(-4,0)) (children:=[(-2,1),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_3721 room),⟨(bookNode100_3722 room),True.intro⟩⟩
theorem bookNode100_3724 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (-4,0)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=5) (w:=(-1,4)) (q:=(-4,0)) (b:=(-1,2)) (u:=(-1,4)) (t:=(0,0)) (children:=[(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_809 room),True.intro⟩
theorem bookNode100_3725 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,4)) (tr a (2,6)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=6) (w:=(-1,4)) (q:=(2,6)) (b:=(-2,1)) (u:=(-1,4)) (t:=(-4,0)) (children:=[(-3,2),(-1,1),(-1,2)])
    room (by decide) (by decide) ⟨(bookNode100_3719 room),⟨(bookNode100_3723 room),⟨(bookNode100_3724 room),True.intro⟩⟩⟩
theorem bookNode100_3726 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (-1,3)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(-1,3)) (b:=(-2,1)) (u:=(-3,3)) (t:=(-1,3)) (children:=[(-3,0),(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_575 room),⟨(liftBudget (bookNode100_576 room) (by decide : 2≤3)),True.intro⟩⟩
theorem bookNode100_3727 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (-1,3)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=4) (w:=(-1,4)) (q:=(-1,3)) (b:=(-2,0)) (u:=(-2,3)) (t:=(-1,3)) (children:=[(-3,0),(-2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_481 room) (by decide : 3≤4)),⟨(bookNode100_3726 room),True.intro⟩⟩
theorem bookNode100_3729 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (-1,3)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-3,3,4⟩) room (by decide) (by decide : 4≤5) (fun _ fit=>seat91_19 fit))
theorem bookNode100_3730 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (2,6)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=5) (w:=(-1,4)) (q:=(2,6)) (b:=(-1,1)) (u:=(-1,4)) (t:=(-1,3)) (children:=[(-2,0),(-2,1),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_3727 room),⟨(liftBudget (bookNode100_484 room) (by decide : 4≤5)),⟨(bookNode100_3729 room),⟨(liftBudget (bookNode100_489 room) (by decide : 4≤5)),True.intro⟩⟩⟩⟩
theorem bookNode100_3732 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (2,6)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,6,6⟩) room (by decide) (by decide : 5≤6) (fun _ fit=>seat91_1365 fit))
theorem bookNode100_3733 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (2,6)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-4,5,8⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_1061 fit))
theorem bookNode100_3734 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,5)) (tr a (2,6)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=7) (w:=(0,5)) (q:=(2,6)) (b:=(-1,2)) (u:=(-1,4)) (t:=(2,6)) (children:=[(-2,1),(-1,1),(0,1),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3725 room),⟨(liftBudget (bookNode100_3730 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_3732 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_3733 room) (by decide : 6≤7)),True.intro⟩⟩⟩⟩
theorem bookNode100_3735 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (2,6)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-4,4,6⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat92_103 fit))
theorem bookNode100_3745 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (2,6)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-5,3,8⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>highSeat91_1268 fit))
theorem bookNode100_3746 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,5)) (tr a (2,6)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat91_262 fit))
theorem bookNode100_3747 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (2,6)) (tr a (0,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,6)) (q:=(2,6)) (b:=(0,3)) (u:=(0,5)) (t:=(2,6)) (children:=[(-1,2),(0,2),(1,2),(1,3)])
    room (by decide) (by decide) ⟨(bookNode100_3734 room),⟨(liftBudget (bookNode100_3735 room) (by decide : 7≤8)),⟨(liftBudget (bookNode100_3745 room) (by decide : 7≤8)),⟨(bookNode100_3746 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3749 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (2,6)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,3,8⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_302 fit))
theorem bookNode100_3750 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (4,6)) (tr a (1,4)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(4,6)) (b:=(1,4)) (u:=(-1,6)) (t:=(2,6)) (children:=[(0,3),(1,3)])
    room (by decide) (by decide) ⟨(bookNode100_3747 room),⟨(liftBudget (bookNode100_3749 room) (by decide : 8≤9)),True.intro⟩⟩
theorem bookNode100_3753 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (4,6)) (tr a (2,5)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-4,5,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat91_542 fit))
theorem bookNode100_3754 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (-1,7)) (tr a (4,6)) (tr a (1,5)) := by
  exact checkedMove91 (k:=11) (w:=(-1,7)) (q:=(4,6)) (b:=(1,5)) (u:=(-1,6)) (t:=(4,6)) (children:=[(0,4),(1,4),(2,5)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3718 room) (by decide : 10≤11)),⟨(liftBudget (bookNode100_3750 room) (by decide : 10≤11)),⟨(liftBudget (bookNode100_3753 room) (by decide : 9≤11)),True.intro⟩⟩⟩
theorem bookNode100_3757 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (-1,7)) (tr a (4,6)) (tr a (3,4)) := by
  simpa [place91] using (link91 (k:=12) (d:=3) (m:=false) (c:=⟨-7,3,10⟩) room (by decide) (by decide : 10≤12) (fun _ fit=>seat93_753 fit))
theorem bookNode100_3758 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 13 (tr a (-1,7)) (tr a (0,6)) (tr a (2,5)) := by
  exact checkedMove91 (k:=12) (w:=(-1,7)) (q:=(0,6)) (b:=(2,5)) (u:=(-1,7)) (t:=(4,6)) (children:=[(1,4),(1,5),(3,4)])
    room (by decide) (by decide) ⟨(bookNode100_3717 room),⟨(bookNode100_3754 room),⟨(bookNode100_3757 room),True.intro⟩⟩⟩
theorem bookNode100_3759 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 14 (tr a (-1,7)) (tr a (-2,6)) (tr a (1,5)) := by
  exact checkedMove91 (k:=13) (w:=(-1,7)) (q:=(-2,6)) (b:=(1,5)) (u:=(-1,7)) (t:=(0,6)) (children:=[(1,4),(2,5)])
    room (by decide) (by decide) ⟨(bookNode100_3632 room),⟨(bookNode100_3758 room),True.intro⟩⟩
theorem bookNode100_3760 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,7)) (tr a (-2,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=7) (w:=(0,7)) (q:=(-2,2)) (b:=(0,1)) (u:=(0,6)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)])
    room (by decide) (by decide) ⟨(bookNode100_1185 room),⟨(bookNode100_1190 room),⟨(bookNode100_1244 room),True.intro⟩⟩⟩
theorem bookNode100_3761 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (-2,6)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=8) (w:=(0,7)) (q:=(-2,6)) (b:=(-1,0)) (u:=(0,7)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_3760 room),True.intro⟩
theorem bookNode100_3762 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (-2,3)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=9) (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 7≤9) (fun _ fit=>seat93_3207 fit))
theorem bookNode100_3763 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,7)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-3,6,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1058 fit))
theorem bookNode100_3764 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,7)) (tr a (-2,3)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤8) (fun _ fit=>seat93_1573 fit))
theorem bookNode100_3765 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (-2,3)) (tr a (0,2)) := by
  exact checkedMove91 (k:=8) (w:=(0,7)) (q:=(-2,3)) (b:=(0,2)) (u:=(-1,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_397 room) (by decide : 7≤8)),⟨(bookNode100_565 room),⟨(bookNode100_589 room),True.intro⟩⟩⟩
theorem bookNode100_3766 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (-2,6)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=9) (w:=(0,7)) (q:=(-2,6)) (b:=(-1,1)) (u:=(0,7)) (t:=(-2,3)) (children:=[(-1,0),(0,0),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3762 room),⟨(liftBudget (bookNode100_3764 room) (by decide : 8≤9)),⟨(bookNode100_3765 room),True.intro⟩⟩⟩
theorem bookNode100_3769 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,7)) (tr a (2,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-6,3,7⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1080 fit))
theorem bookNode100_3770 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,7)) (tr a (-3,2)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-2)) (m:=true) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤8) (fun _ fit=>seat93_1072 fit))
theorem bookNode100_3771 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,7)) (tr a (-3,2)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 7≤8) (fun _ fit=>seat93_1059 fit))
theorem bookNode100_3772 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,7)) (tr a (-3,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-6,4,11⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1070 fit))
theorem bookNode100_3773 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (2,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=8) (w:=(0,7)) (q:=(2,2)) (b:=(-1,1)) (u:=(0,7)) (t:=(-3,2)) (children:=[(-2,0),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_3770 room),⟨(bookNode100_3771 room),⟨(bookNode100_3772 room),True.intro⟩⟩⟩
theorem bookNode100_3774 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (2,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=6) (w:=(-1,6)) (q:=(2,2)) (b:=(0,1)) (u:=(-2,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_775 room),⟨(bookNode100_792 room),⟨(liftBudget (bookNode100_793 room) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem bookNode100_3775 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,7)) (tr a (2,2)) (tr a (1,0)) := by
  exact checkedMove91 (k:=7) (w:=(0,7)) (q:=(2,2)) (b:=(1,0)) (u:=(-1,6)) (t:=(2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_3774 room),True.intro⟩
theorem bookNode100_3776 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (-2,6)) (tr a (0,1)) := by
  exact checkedMove91 (k:=9) (w:=(0,7)) (q:=(-2,6)) (b:=(0,1)) (u:=(0,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3769 room) (by decide : 8≤9)),⟨(bookNode100_3773 room),⟨(liftBudget (bookNode100_3775 room) (by decide : 8≤9)),True.intro⟩⟩⟩
theorem bookNode100_3777 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,7)) (tr a (3,1)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(0,7)) (q:=(3,1)) (b:=(0,0)) (u:=(0,7)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_3763 room),True.intro⟩
theorem bookNode100_3778 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (-2,6)) (tr a (1,0)) := by
  exact checkedMove91 (k:=8) (w:=(0,7)) (q:=(-2,6)) (b:=(1,0)) (u:=(0,7)) (t:=(3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3777 room) (by decide : 7≤8)),True.intro⟩
theorem bookNode100_3779 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,6)) (tr a (-1,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-4,3,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1371 fit))
theorem bookNode100_3780 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,6)) (tr a (-1,1)) (tr a (3,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=3) (m:=false) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1372 fit))
theorem bookNode100_3781 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,7)) (tr a (-1,1)) (tr a (2,0)) := by
  exact checkedMove91 (k:=6) (w:=(0,7)) (q:=(-1,1)) (b:=(2,0)) (u:=(-1,6)) (t:=(-1,1)) (children:=[(1,0),(3,0)])
    room (by decide) (by decide) ⟨(bookNode100_3779 room),⟨(bookNode100_3780 room),True.intro⟩⟩
theorem bookNode100_3782 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,7)) (tr a (-2,2)) (tr a (1,0)) := by
  exact checkedMove91 (k:=7) (w:=(0,7)) (q:=(-2,2)) (b:=(1,0)) (u:=(0,7)) (t:=(-1,1)) (children:=[(2,0)])
    room (by decide) (by decide) ⟨(bookNode100_3781 room),True.intro⟩
theorem bookNode100_3783 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (3,2)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(-1,6)) (q:=(3,2)) (b:=(0,0)) (u:=(-1,6)) (t:=(2,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_395 room),True.intro⟩
theorem bookNode100_3784 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,5)) (tr a (3,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,5)) (q:=(3,2)) (b:=(-1,1)) (u:=(-3,4)) (t:=(3,2)) (children:=[(-2,0),(-2,1),(-1,0),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_2560 room),⟨(bookNode100_2564 room),⟨(bookNode100_2573 room),⟨(liftBudget (bookNode100_2574 room) (by decide : 4≤6)),⟨(bookNode100_2577 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3785 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (3,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(3,2)) (b:=(0,1)) (u:=(-2,5)) (t:=(3,2)) (children:=[(-1,0),(-1,1),(0,0),(1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2623 room) (by decide : 6≤7)),⟨(bookNode100_3784 room),⟨(liftBudget (bookNode100_2624 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_3112 room) (by decide : 6≤7)),True.intro⟩⟩⟩⟩
theorem bookNode100_3786 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,6)) (tr a (3,2)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_687 fit))
theorem bookNode100_3787 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (3,2)) (tr a (1,1)) := by
  exact checkedMove91 (k:=8) (w:=(0,7)) (q:=(3,2)) (b:=(1,1)) (u:=(-1,6)) (t:=(3,2)) (children:=[(0,0),(0,1),(2,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3783 room) (by decide : 7≤8)),⟨(bookNode100_3785 room),⟨(liftBudget (bookNode100_3786 room) (by decide : 6≤8)),True.intro⟩⟩⟩
theorem bookNode100_3788 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (0,7)) (tr a (-2,2)) (tr a (2,0)) := by
  exact checkedMove91 (k:=11) (w:=(0,7)) (q:=(-2,2)) (b:=(2,0)) (u:=(0,7)) (t:=(3,2)) (children:=[(1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3787 room) (by decide : 9≤11)),True.intro⟩
theorem bookNode100_3789 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,7)) (tr a (4,2)) (tr a (1,0)) := by
  exact checkedMove91 (k:=7) (w:=(0,7)) (q:=(4,2)) (b:=(1,0)) (u:=(0,7)) (t:=(3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_3777 room),True.intro⟩
theorem bookNode100_3790 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,7)) (tr a (-3,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-6,3,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1082 fit))
theorem bookNode100_3791 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,7)) (tr a (2,1)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=6) (w:=(0,7)) (q:=(2,1)) (b:=(-1,0)) (u:=(0,7)) (t:=(-3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_3790 room),True.intro⟩
theorem bookNode100_3792 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,7)) (tr a (3,2)) (tr a (0,0)) := by
  exact checkedMove91 (k:=7) (w:=(0,7)) (q:=(3,2)) (b:=(0,0)) (u:=(0,7)) (t:=(2,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_3791 room),True.intro⟩
theorem bookNode100_3793 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (3,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=9) (w:=(0,7)) (q:=(3,2)) (b:=(0,1)) (u:=(0,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3769 room) (by decide : 8≤9)),⟨(bookNode100_3773 room),⟨(liftBudget (bookNode100_3775 room) (by decide : 8≤9)),True.intro⟩⟩⟩
theorem bookNode100_3794 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,6)) (tr a (4,1)) (tr a (0,0)) := by
  exact checkedMove91 (k:=5) (w:=(-1,6)) (q:=(4,1)) (b:=(0,0)) (u:=(-2,5)) (t:=(4,1)) (children:=[(-1,0),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2532 room),⟨(liftBudget (bookNode100_596 room) (by decide : 4≤5)),True.intro⟩⟩
theorem bookNode100_3795 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,6)) (tr a (4,1)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-5,2,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_734 fit))
theorem bookNode100_3796 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,7)) (tr a (4,1)) (tr a (1,0)) := by
  exact checkedMove91 (k:=6) (w:=(0,7)) (q:=(4,1)) (b:=(1,0)) (u:=(-1,6)) (t:=(4,1)) (children:=[(0,0),(2,0)])
    room (by decide) (by decide) ⟨(bookNode100_3794 room),⟨(liftBudget (bookNode100_3795 room) (by decide : 5≤6)),True.intro⟩⟩
theorem bookNode100_3797 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (3,2)) (tr a (2,0)) := by
  exact checkedMove91 (k:=9) (w:=(0,7)) (q:=(3,2)) (b:=(2,0)) (u:=(0,7)) (t:=(4,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3796 room) (by decide : 7≤9)),True.intro⟩
theorem bookNode100_3798 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (0,7)) (tr a (4,2)) (tr a (1,1)) := by
  exact checkedMove91 (k:=11) (w:=(0,7)) (q:=(4,2)) (b:=(1,1)) (u:=(0,7)) (t:=(3,2)) (children:=[(0,0),(0,1),(2,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3792 room) (by decide : 8≤11)),⟨(liftBudget (bookNode100_3793 room) (by decide : 10≤11)),⟨(liftBudget (bookNode100_3797 room) (by decide : 10≤11)),True.intro⟩⟩⟩
theorem bookNode100_3800 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (0,7)) (tr a (4,2)) (tr a (3,0)) := by
  simpa [place91] using (link91 (k:=11) (d:=3) (m:=false) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤11) (fun _ fit=>seat93_1134 fit))
theorem bookNode100_3801 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 16 (tr a (0,7)) (tr a (-2,2)) (tr a (2,1)) := by
  exact checkedMove91 (k:=15) (w:=(0,7)) (q:=(-2,2)) (b:=(2,1)) (u:=(0,7)) (t:=(4,2)) (children:=[(1,0),(1,1),(3,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3789 room) (by decide : 8≤15)),⟨(liftBudget (bookNode100_3798 room) (by decide : 12≤15)),⟨(liftBudget (bookNode100_3800 room) (by decide : 11≤15)),True.intro⟩⟩⟩
theorem bookNode100_3802 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 17 (tr a (0,7)) (tr a (-2,6)) (tr a (1,1)) := by
  exact checkedMove91 (k:=16) (w:=(0,7)) (q:=(-2,6)) (b:=(1,1)) (u:=(0,7)) (t:=(-2,2)) (children:=[(0,1),(1,0),(2,0),(2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3760 room) (by decide : 8≤16)),⟨(liftBudget (bookNode100_3782 room) (by decide : 8≤16)),⟨(liftBudget (bookNode100_3788 room) (by decide : 12≤16)),⟨(bookNode100_3801 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3804 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,6)) (tr a (1,1)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-2)) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_676 fit))
theorem bookNode100_3805 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,6)) (tr a (-2,4)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=6) (w:=(0,6)) (q:=(-2,4)) (b:=(-1,0)) (u:=(0,6)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_3804 room),True.intro⟩
theorem bookNode100_3806 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,4)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-4,1,5⟩) room (by decide) (by decide : 6≤7) (fun _ fit=>seat92_240 fit))
theorem bookNode100_3807 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,4)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-5,3,9⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_2752 fit))
theorem bookNode100_3808 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,4)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_2753 fit))
theorem bookNode100_3809 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,4)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=7) (w:=(0,6)) (q:=(-2,4)) (b:=(-1,2)) (u:=(0,5)) (t:=(-2,4)) (children:=[(-1,1),(0,1),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_3806 room),⟨(bookNode100_3807 room),⟨(bookNode100_3808 room),True.intro⟩⟩⟩
theorem bookNode100_3810 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,6)) (tr a (-2,4)) (tr a (0,0)) := by
  exact checkedMove91 (k:=5) (w:=(0,6)) (q:=(-2,4)) (b:=(0,0)) (u:=(0,6)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_1130 room),True.intro⟩
theorem bookNode100_3811 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (-2,4)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=8) (w:=(0,7)) (q:=(-2,4)) (b:=(-1,1)) (u:=(0,6)) (t:=(-2,4)) (children:=[(-1,0),(-1,2),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3805 room) (by decide : 7≤8)),⟨(bookNode100_3809 room),⟨(liftBudget (bookNode100_3810 room) (by decide : 6≤8)),⟨(bookNode100_2861 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3812 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,7)) (tr a (-2,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1083 fit))
theorem bookNode100_3838 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,7)) (tr a (-2,2)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-4,6,11⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1081 fit))
theorem bookNode100_3839 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (-2,4)) (tr a (0,1)) := by
  exact checkedMove91 (k:=8) (w:=(0,7)) (q:=(-2,4)) (b:=(0,1)) (u:=(0,7)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3812 room) (by decide : 7≤8)),⟨(bookNode100_3782 room),⟨(bookNode100_3838 room),True.intro⟩⟩⟩
theorem bookNode100_3843 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (-2,4)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-6,2,7⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1581 fit))
theorem bookNode100_3844 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (-2,6)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=9) (w:=(0,7)) (q:=(-2,6)) (b:=(-1,2)) (u:=(0,7)) (t:=(-2,4)) (children:=[(-1,1),(0,1),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_3811 room),⟨(bookNode100_3839 room),⟨(bookNode100_3843 room),True.intro⟩⟩⟩
theorem bookNode100_3845 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,7)) (tr a (-2,6)) (tr a (0,0)) := by
  exact checkedMove91 (k:=7) (w:=(0,7)) (q:=(-2,6)) (b:=(0,0)) (u:=(0,7)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3763 room) (by decide : 6≤7)),True.intro⟩
theorem bookNode100_3846 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,7)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1056 fit))
theorem bookNode100_3847 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (-2,3)) (tr a (1,1)) := by
  exact checkedMove91 (k:=8) (w:=(0,7)) (q:=(-2,3)) (b:=(1,1)) (u:=(-1,6)) (t:=(-2,3)) (children:=[(0,0),(0,2),(1,2),(2,0),(2,1),(2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2719 room) (by decide : 7≤8)),⟨(bookNode100_2728 room),⟨(bookNode100_589 room),⟨(bookNode100_2729 room),⟨(bookNode100_2730 room),⟨(bookNode100_2737 room),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_3848 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (-2,3)) (tr a (1,2)) := by
  exact checkedMove91 (k:=8) (w:=(0,7)) (q:=(-2,3)) (b:=(1,2)) (u:=(-1,6)) (t:=(-2,3)) (children:=[(0,2),(1,1),(2,1),(2,2)])
    room (by decide) (by decide) ⟨(bookNode100_2728 room),⟨(bookNode100_565 room),⟨(bookNode100_2730 room),⟨(bookNode100_2737 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3849 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (-2,6)) (tr a (0,2)) := by
  exact checkedMove91 (k:=9) (w:=(0,7)) (q:=(-2,6)) (b:=(0,2)) (u:=(0,7)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3846 room) (by decide : 8≤9)),⟨(bookNode100_3847 room),⟨(bookNode100_3848 room),True.intro⟩⟩⟩
theorem bookNode100_3851 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,3)) (tr a (2,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-6,4,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1361 fit))
theorem bookNode100_3854 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,3)) (tr a (3,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=3) (m:=false) (c:=⟨-7,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_2736 fit))
theorem bookNode100_3858 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,3)) (tr a (3,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=3) (m:=false) (c:=⟨-7,4,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_2739 fit))
theorem bookNode100_3859 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (-2,3)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-6,5,10⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1027 fit))
theorem bookNode100_3860 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,3)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-5,5,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_222 fit))
theorem bookNode100_3861 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (-2,3)) (tr a (2,2)) := by
  exact checkedMove91 (k:=8) (w:=(0,7)) (q:=(-2,3)) (b:=(2,2)) (u:=(0,6)) (t:=(-2,3)) (children:=[(1,1),(1,2),(2,1),(3,1),(3,2)])
    room (by decide) (by decide) ⟨(bookNode100_1286 room),⟨(bookNode100_1287 room),⟨(bookNode100_3860 room),⟨(bookNode100_3854 room),⟨(bookNode100_3858 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3862 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (-2,6)) (tr a (1,2)) := by
  exact checkedMove91 (k:=9) (w:=(0,7)) (q:=(-2,6)) (b:=(1,2)) (u:=(0,7)) (t:=(-2,3)) (children:=[(0,2),(1,1),(2,1),(2,2)])
    room (by decide) (by decide) ⟨(bookNode100_3765 room),⟨(bookNode100_3847 room),⟨(bookNode100_3859 room),⟨(bookNode100_3861 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3863 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (-2,6)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=9) (w:=(0,7)) (q:=(-2,6)) (b:=(-1,3)) (u:=(0,6)) (t:=(-2,6)) (children:=[(-1,2),(-1,4),(0,2),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_2863 room),⟨(bookNode100_2866 room),⟨(bookNode100_2867 room),⟨(bookNode100_2868 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3864 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (-2,4)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=(-1)) (m:=true) (c:=⟨-6,1,7⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat96_2 fit))
theorem bookNode100_3869 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,7)) (tr a (-1,3)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1355 fit))
theorem bookNode100_3870 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (-1,3)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-6,5,7⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1362 fit))
theorem bookNode100_3871 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,7)) (tr a (-1,3)) (tr a (2,2)) := by
  exact checkedMove91 (k:=8) (w:=(0,7)) (q:=(-1,3)) (b:=(2,2)) (u:=(0,6)) (t:=(-1,3)) (children:=[(1,2),(2,1),(3,1),(3,2)])
    room (by decide) (by decide) ⟨(bookNode100_2890 room),⟨(bookNode100_2915 room),⟨(bookNode100_2901 room),⟨(bookNode100_2907 room),True.intro⟩⟩⟩⟩
theorem bookNode100_3872 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (-2,4)) (tr a (1,2)) := by
  exact checkedMove91 (k:=9) (w:=(0,7)) (q:=(-2,4)) (b:=(1,2)) (u:=(0,7)) (t:=(-1,3)) (children:=[(0,1),(2,1),(2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3869 room) (by decide : 8≤9)),⟨(bookNode100_3870 room),⟨(bookNode100_3871 room),True.intro⟩⟩⟩
theorem bookNode100_3886 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (-2,4)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-5,7,7⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat96_257 fit))
theorem bookNode100_3887 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (0,7)) (tr a (-2,6)) (tr a (0,3)) := by
  exact checkedMove91 (k:=10) (w:=(0,7)) (q:=(-2,6)) (b:=(0,3)) (u:=(0,7)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3864 room) (by decide : 9≤10)),⟨(bookNode100_3872 room),⟨(bookNode100_3886 room),True.intro⟩⟩⟩
theorem bookNode100_3888 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (-2,6)) (tr a (-1,4)) := by
  simpa [place91] using (link91 (k:=10) (d:=(-1)) (m:=true) (c:=⟨-6,3,7⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat92_264 fit))
theorem bookNode100_3889 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,6)) (tr a (-2,6)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-5,4,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat92_107 fit))
theorem bookNode100_3905 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (2,5)) (tr a (1,3)) (tr a (4,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=4) (m:=false) (c:=⟨-6,1,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_2764 fit))
theorem bookNode100_3924 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (0,7)) (tr a (-2,6)) (tr a (1,4)) := by
  simpa [place91] using (link91 (k:=12) (d:=1) (m:=false) (c:=⟨-5,6,8⟩) room (by decide) (by decide : 12≤12) (fun _ fit=>seat94_12 fit))
theorem bookNode100_3925 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (0,7)) (tr a (1,3)) (tr a (-1,4)) := by
  exact checkedMove91 (k:=11) (w:=(0,7)) (q:=(1,3)) (b:=(-1,4)) (u:=(-1,6)) (t:=(1,3)) (children:=[(-2,4)])
    room (by decide) (by decide) ⟨(bookNode100_3358 room),True.intro⟩
theorem bookNode100_3926 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 16 (tr a (0,7)) (tr a (-2,6)) (tr a (0,5)) := by
  exact checkedMove91 (k:=15) (w:=(0,7)) (q:=(-2,6)) (b:=(0,5)) (u:=(0,7)) (t:=(1,3)) (children:=[(-1,4)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3925 room) (by decide : 12≤15)),True.intro⟩
theorem bookNode100_3943 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (-3,5)) (tr a (-2,3)) := by
  simpa [place91] using (link91 (k:=10) (d:=(-2)) (m:=true) (c:=⟨-8,2,7⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat96_793 fit))
theorem bookNode100_3981 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (-3,5)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-7,4,7⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat96_555 fit))
theorem bookNode100_3983 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (-3,5)) (tr a (0,4)) := by
  simpa [place91] using (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-6,4,7⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat92_497 fit))
theorem bookNode100_3984 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (0,7)) (tr a (2,5)) (tr a (-1,4)) := by
  exact checkedMove91 (k:=10) (w:=(0,7)) (q:=(2,5)) (b:=(-1,4)) (u:=(0,7)) (t:=(-3,5)) (children:=[(-2,3),(0,3),(0,4)])
    room (by decide) (by decide) ⟨(bookNode100_3943 room),⟨(bookNode100_3981 room),⟨(bookNode100_3983 room),True.intro⟩⟩⟩
theorem bookNode100_3985 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (2,5)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,4)) (q:=(2,5)) (b:=(-3,1)) (u:=(-2,4)) (t:=(-4,5)) (children:=[(-3,0),(-3,2),(-2,0),(-2,1),(-2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1487 room) (by decide : 5≤6)),⟨(bookNode100_1495 room),⟨(liftBudget (bookNode100_1496 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_1510 room) (by decide : 5≤6)),⟨(bookNode100_1524 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_3986 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (2,5)) (tr a (-3,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,4)) (q:=(2,5)) (b:=(-3,2)) (u:=(-2,4)) (t:=(-4,5)) (children:=[(-3,1),(-2,1),(-2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1546 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_1510 room) (by decide : 5≤6)),⟨(bookNode100_1524 room),True.intro⟩⟩⟩
theorem bookNode100_3987 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (2,5)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(2,5)) (b:=(-2,2)) (u:=(-2,4)) (t:=(2,5)) (children:=[(-3,1),(-3,2),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_3985 room),⟨(bookNode100_3986 room),⟨(liftBudget (bookNode100_961 room) (by decide : 4≤7)),True.intro⟩⟩⟩
theorem bookNode100_3990 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,5)) (tr a (2,5)) (tr a (-2,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=(-2)) (m:=true) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat94_33 fit))
theorem bookNode100_3991 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (2,5)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(2,5)) (b:=(-1,3)) (u:=(-1,5)) (t:=(2,5)) (children:=[(-2,2),(-2,3),(0,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3987 room) (by decide : 8≤9)),⟨(bookNode100_3990 room),⟨(liftBudget (bookNode100_1007 room) (by decide : 7≤9)),True.intro⟩⟩⟩
theorem bookNode100_3992 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (2,5)) (tr a (-1,4)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(2,5)) (b:=(-1,4)) (u:=(-1,6)) (t:=(1,4)) (children:=[(-2,3),(-1,3)])
    room (by decide) (by decide) ⟨(bookNode100_3531 room),⟨(bookNode100_3608 room),True.intro⟩⟩
theorem bookNode100_3993 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (2,5)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-4,2,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_278 fit))
theorem bookNode100_3994 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (0,7)) (tr a (2,5)) (tr a (0,4)) := by
  exact checkedMove91 (k:=10) (w:=(0,7)) (q:=(2,5)) (b:=(0,4)) (u:=(-1,6)) (t:=(2,5)) (children:=[(-1,3),(-1,4),(1,3)])
    room (by decide) (by decide) ⟨(bookNode100_3991 room),⟨(bookNode100_3992 room),⟨(liftBudget (bookNode100_3993 room) (by decide : 8≤10)),True.intro⟩⟩⟩
theorem bookNode100_3995 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (0,7)) (tr a (2,2)) (tr a (0,5)) := by
  exact checkedMove91 (k:=11) (w:=(0,7)) (q:=(2,2)) (b:=(0,5)) (u:=(0,7)) (t:=(2,5)) (children:=[(-1,4),(0,4)])
    room (by decide) (by decide) ⟨(bookNode100_3984 room),⟨(bookNode100_3994 room),True.intro⟩⟩
theorem bookNode100_3996 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,7)) (tr a (2,2)) (tr a (1,4)) := by
  simpa [place91] using (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-5,3,8⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat94_58 fit))
theorem bookNode100_3997 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 17 (tr a (0,7)) (tr a (-2,6)) (tr a (1,5)) := by
  exact checkedMove91 (k:=16) (w:=(0,7)) (q:=(-2,6)) (b:=(1,5)) (u:=(0,7)) (t:=(2,2)) (children:=[(0,5),(1,4)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3995 room) (by decide : 12≤16)),⟨(liftBudget (bookNode100_3996 room) (by decide : 10≤16)),True.intro⟩⟩
theorem bookNode100_3998 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,7)) (tr a (-2,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-6,4,10⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1219 fit))
theorem bookNode100_3999 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,7)) (tr a (-2,6)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=8) (w:=(1,7)) (q:=(-2,6)) (b:=(-1,0)) (u:=(1,7)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_3998 room),True.intro⟩
theorem bookNode100_4000 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,7)) (tr a (-2,3)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=8) (w:=(1,7)) (q:=(-2,3)) (b:=(-1,0)) (u:=(1,7)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_3998 room),True.intro⟩
theorem bookNode100_4001 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (1,7)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=true) (c:=⟨-6,3,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1082 fit))
theorem bookNode100_4002 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,7)) (tr a (-2,3)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤8) (fun _ fit=>seat93_1676 fit))
theorem bookNode100_4003 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,7)) (tr a (-2,3)) (tr a (0,2)) := by
  exact checkedMove91 (k:=8) (w:=(1,7)) (q:=(-2,3)) (b:=(0,2)) (u:=(0,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1285 room) (by decide : 7≤8)),⟨(bookNode100_1286 room),⟨(bookNode100_1287 room),True.intro⟩⟩⟩
theorem bookNode100_4004 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (1,7)) (tr a (-2,6)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=9) (w:=(1,7)) (q:=(-2,6)) (b:=(-1,1)) (u:=(1,7)) (t:=(-2,3)) (children:=[(-1,0),(0,0),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_4000 room),⟨(liftBudget (bookNode100_4002 room) (by decide : 8≤9)),⟨(bookNode100_4003 room),True.intro⟩⟩⟩
theorem bookNode100_4007 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,7)) (tr a (2,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-6,3,7⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_3004 fit))
theorem bookNode100_4011 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,7)) (tr a (2,2)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=9) (d:=(-1)) (m:=true) (c:=⟨-8,3,11⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_3005 fit))
theorem bookNode100_4012 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,6)) (tr a (2,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=6) (w:=(0,6)) (q:=(2,2)) (b:=(0,1)) (u:=(-1,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_1454 room),⟨(bookNode100_1455 room),⟨(liftBudget (bookNode100_1456 room) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem bookNode100_4013 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,7)) (tr a (2,2)) (tr a (1,0)) := by
  exact checkedMove91 (k:=7) (w:=(1,7)) (q:=(2,2)) (b:=(1,0)) (u:=(0,6)) (t:=(2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_4012 room),True.intro⟩
theorem bookNode100_4014 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 14 (tr a (1,7)) (tr a (-2,6)) (tr a (0,1)) := by
  exact checkedMove91 (k:=13) (w:=(1,7)) (q:=(-2,6)) (b:=(0,1)) (u:=(1,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_4007 room) (by decide : 8≤13)),⟨(liftBudget (bookNode100_4011 room) (by decide : 9≤13)),⟨(liftBudget (bookNode100_4013 room) (by decide : 8≤13)),True.intro⟩⟩⟩
theorem bookNode100_4015 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,7)) (tr a (3,1)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(1,7)) (q:=(3,1)) (b:=(0,0)) (u:=(1,7)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_4001 room),True.intro⟩
theorem bookNode100_4016 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,7)) (tr a (-2,6)) (tr a (1,0)) := by
  exact checkedMove91 (k:=8) (w:=(1,7)) (q:=(-2,6)) (b:=(1,0)) (u:=(1,7)) (t:=(3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_4015 room) (by decide : 7≤8)),True.intro⟩
theorem bookNode100_4028 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,7)) (tr a (-2,2)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1059 fit))
theorem bookNode100_4033 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,7)) (tr a (-2,2)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-6,5,7⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1217 fit))
theorem bookNode100_4101 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,7)) (tr a (-2,2)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-5,6,12⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1218 fit))
theorem bookNode100_4102 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (1,7)) (tr a (-2,6)) (tr a (1,1)) := by
  exact checkedMove91 (k:=11) (w:=(1,7)) (q:=(-2,6)) (b:=(1,1)) (u:=(1,7)) (t:=(-2,2)) (children:=[(0,1),(1,0),(2,0),(2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3998 room) (by decide : 8≤11)),⟨(liftBudget (bookNode100_4028 room) (by decide : 7≤11)),⟨(liftBudget (bookNode100_4033 room) (by decide : 8≤11)),⟨(liftBudget (bookNode100_4101 room) (by decide : 8≤11)),True.intro⟩⟩⟩⟩
theorem bookNode100_4103 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,7)) (tr a (-2,4)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=8) (w:=(1,7)) (q:=(-2,4)) (b:=(-1,1)) (u:=(0,6)) (t:=(-2,4)) (children:=[(-1,0),(-1,2),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_3805 room) (by decide : 7≤8)),⟨(bookNode100_3809 room),⟨(liftBudget (bookNode100_3810 room) (by decide : 6≤8)),⟨(bookNode100_2861 room),True.intro⟩⟩⟩⟩
theorem bookNode100_4107 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,7)) (tr a (-2,4)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-8,3,11⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1601 fit))
theorem bookNode100_4108 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,7)) (tr a (-2,4)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-6,2,7⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1032 fit))
theorem bookNode100_4109 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (1,7)) (tr a (-2,6)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=9) (w:=(1,7)) (q:=(-2,6)) (b:=(-1,2)) (u:=(1,7)) (t:=(-2,4)) (children:=[(-1,1),(0,1),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_4103 room),⟨(bookNode100_4107 room),⟨(bookNode100_4108 room),True.intro⟩⟩⟩
theorem bookNode100_4110 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,7)) (tr a (-2,6)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(1,7)) (q:=(-2,6)) (b:=(0,0)) (u:=(1,7)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_4001 room),True.intro⟩
theorem bookNode100_4111 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,7)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1086 fit))
theorem bookNode100_4150 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,7)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-7,5,11⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1084 fit))
theorem bookNode100_4151 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,7)) (tr a (-2,3)) (tr a (1,2)) := by
  exact checkedMove91 (k:=8) (w:=(1,7)) (q:=(-2,3)) (b:=(1,2)) (u:=(0,6)) (t:=(-2,3)) (children:=[(0,2),(1,1),(2,1),(2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1182 room) (by decide : 7≤8)),⟨(bookNode100_1286 room),⟨(bookNode100_3860 room),⟨(bookNode100_3851 room),True.intro⟩⟩⟩⟩
theorem bookNode100_4152 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (1,7)) (tr a (-2,6)) (tr a (0,2)) := by
  exact checkedMove91 (k:=9) (w:=(1,7)) (q:=(-2,6)) (b:=(0,2)) (u:=(1,7)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_4111 room) (by decide : 8≤9)),⟨(bookNode100_4150 room),⟨(bookNode100_4151 room),True.intro⟩⟩⟩
theorem bookNode100_4153 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,7)) (tr a (-2,3)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-6,6,11⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1590 fit))
theorem bookNode100_4154 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,7)) (tr a (-2,3)) (tr a (2,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=false) (c:=⟨-6,6,11⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1591 fit))
theorem bookNode100_4155 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (1,7)) (tr a (-2,6)) (tr a (1,2)) := by
  exact checkedMove91 (k:=9) (w:=(1,7)) (q:=(-2,6)) (b:=(1,2)) (u:=(1,7)) (t:=(-2,3)) (children:=[(0,2),(1,1),(2,1),(2,2)])
    room (by decide) (by decide) ⟨(bookNode100_4003 room),⟨(bookNode100_4150 room),⟨(bookNode100_4153 room),⟨(bookNode100_4154 room),True.intro⟩⟩⟩⟩
theorem bookNode100_4156 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (1,7)) (tr a (-2,6)) (tr a (-1,3)) := by
  simpa [place91] using (link91 (k:=10) (d:=(-1)) (m:=true) (c:=⟨-7,3,8⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat93_267 fit))
theorem bookNode100_4158 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,6)) (tr a (-2,4)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_97 fit))
theorem bookNode100_4260 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,6)) (tr a (-2,4)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_96 fit))
theorem bookNode100_4262 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (1,7)) (tr a (-2,6)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-8,2,7⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat96_515 fit))
theorem bookNode100_4264 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (1,7)) (tr a (-2,6)) (tr a (-1,4)) := by
  simpa [place91] using (link91 (k:=10) (d:=(-1)) (m:=true) (c:=⟨-6,3,8⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat93_1607 fit))
theorem bookNode100_4268 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,6)) (tr a (-2,4)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-6,1,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat96_600 fit))
theorem bookNode100_4269 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,6)) (tr a (-2,6)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat92_282 fit))
theorem bookNode100_4272 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,6)) (tr a (-2,6)) (tr a (0,5)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-3,4,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat92_313 fit))
theorem bookNode100_4273 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (2,6)) (tr a (-2,6)) (tr a (2,3)) := by
  simpa [place91] using (link91 (k:=10) (d:=2) (m:=true) (c:=⟨-6,5,6⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat92_312 fit))
theorem bookNode100_4298 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (2,6)) (tr a (-2,6)) (tr a (2,4)) := by
  simpa [place91] using (link91 (k:=10) (d:=2) (m:=true) (c:=⟨-6,4,6⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat91_656 fit))
theorem bookNode100_4299 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (1,7)) (tr a (-2,6)) (tr a (1,4)) := by
  exact checkedMove91 (k:=10) (w:=(1,7)) (q:=(-2,6)) (b:=(1,4)) (u:=(2,6)) (t:=(-2,6)) (children:=[(0,3),(0,5),(2,3),(2,4)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_4269 room) (by decide : 9≤10)),⟨(liftBudget (bookNode100_4272 room) (by decide : 9≤10)),⟨(bookNode100_4273 room),⟨(bookNode100_4298 room),True.intro⟩⟩⟩⟩
theorem bookNode100_4363 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (1,7)) (tr a (-2,6)) (tr a (0,5)) := by
  simpa [place91] using (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 11≤11) (fun _ fit=>seat93_266 fit))
theorem bookNode100_4364 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,6)) (tr a (1,6)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=8) (w:=(0,6)) (q:=(1,6)) (b:=(-1,3)) (u:=(-1,5)) (t:=(1,6)) (children:=[(-2,2),(-1,2),(0,2),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_3580 room),⟨(bookNode100_3581 room),⟨(bookNode100_3588 room),⟨(bookNode100_3599 room),True.intro⟩⟩⟩⟩
theorem bookNode100_4365 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,6)) (tr a (1,6)) (tr a (0,3)) := by
  exact checkedMove91 (k:=8) (w:=(0,6)) (q:=(1,6)) (b:=(0,3)) (u:=(-1,5)) (t:=(1,6)) (children:=[(-1,2),(-1,3),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_3581 room),⟨(bookNode100_3601 room),⟨(bookNode100_3588 room),True.intro⟩⟩⟩
theorem bookNode100_4366 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (1,7)) (tr a (1,6)) (tr a (0,4)) := by
  exact checkedMove91 (k:=9) (w:=(1,7)) (q:=(1,6)) (b:=(0,4)) (u:=(0,6)) (t:=(1,6)) (children:=[(-1,3),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_4364 room),⟨(bookNode100_4365 room),True.intro⟩⟩
theorem bookNode100_4440 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (1,7)) (tr a (1,6)) (tr a (2,4)) := by
  simpa [place91] using (link91 (k:=10) (d:=2) (m:=false) (c:=⟨-4,6,7⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat91_710 fit))
theorem bookNode100_4441 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (1,7)) (tr a (-2,6)) (tr a (1,5)) := by
  exact checkedMove91 (k:=10) (w:=(1,7)) (q:=(-2,6)) (b:=(1,5)) (u:=(1,7)) (t:=(1,6)) (children:=[(0,4),(2,4)])
    room (by decide) (by decide) ⟨(bookNode100_4366 room),⟨(bookNode100_4440 room),True.intro⟩⟩
theorem bookNode100_4442 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,7)) (tr a (-2,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-7,3,10⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1116 fit))
theorem bookNode100_4443 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,7)) (tr a (-2,6)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=8) (w:=(2,7)) (q:=(-2,6)) (b:=(-1,0)) (u:=(2,7)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_4442 room),True.intro⟩
theorem bookNode100_4444 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,7)) (tr a (-2,3)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=8) (w:=(2,7)) (q:=(-2,3)) (b:=(-1,0)) (u:=(2,7)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_4442 room),True.intro⟩
theorem bookNode100_4445 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (2,7)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=true) (c:=⟨-6,3,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1071 fit))
theorem bookNode100_4446 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (2,7)) (tr a (-2,3)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(2,7)) (q:=(-2,3)) (b:=(0,0)) (u:=(2,7)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_4445 room),True.intro⟩
theorem bookNode100_4447 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,7)) (tr a (-2,3)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-7,4,10⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1222 fit))
theorem bookNode100_4448 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (2,7)) (tr a (-2,6)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=9) (w:=(2,7)) (q:=(-2,6)) (b:=(-1,1)) (u:=(2,7)) (t:=(-2,3)) (children:=[(-1,0),(0,0),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_4444 room),⟨(liftBudget (bookNode100_4446 room) (by decide : 7≤9)),⟨(bookNode100_4447 room),True.intro⟩⟩⟩
theorem bookNode100_4450 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (2,7)) (tr a (1,1)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-2)) (m:=true) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_2733 fit))
theorem bookNode100_4451 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,7)) (tr a (2,2)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=7) (w:=(2,7)) (q:=(2,2)) (b:=(-1,0)) (u:=(2,7)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_4450 room),True.intro⟩
theorem bookNode100_4457 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,7)) (tr a (-3,2)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-7,3,10⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1234 fit))
theorem bookNode100_4458 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,7)) (tr a (1,2)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=8) (w:=(2,7)) (q:=(1,2)) (b:=(-2,0)) (u:=(2,7)) (t:=(-3,2)) (children:=[(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_4457 room),True.intro⟩
theorem bookNode100_4459 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,6)) (tr a (-4,2)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=6) (w:=(1,6)) (q:=(-4,2)) (b:=(-2,1)) (u:=(0,5)) (t:=(-4,2)) (children:=[(-3,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_3417 room),⟨(liftBudget (bookNode100_1754 room) (by decide : 5≤6)),⟨(bookNode100_3418 room),True.intro⟩⟩⟩
theorem bookNode100_4460 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,7)) (tr a (-4,2)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=7) (w:=(2,7)) (q:=(-4,2)) (b:=(-3,0)) (u:=(1,6)) (t:=(-4,2)) (children:=[(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_4459 room),True.intro⟩
theorem bookNode100_4462 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,7)) (tr a (-4,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 7≤8) (fun _ fit=>seat93_1183 fit))

#print axioms bookNode100_4462
end OMA.S_oeis_a225551.SolUpper100

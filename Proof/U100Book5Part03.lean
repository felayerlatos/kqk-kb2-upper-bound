import U100Book4Part00
import U100Book5Part00
import U100Book5Part01
import U100Book5Part02
import U91Graph01
import U91Graph02
import U91Graph04
import U91Graph05
import U91Graph12
import U91HighGraph02
import U91HighGraph05
import U91HighGraph12
import U92Plan02
import U92Plan03
import U92Plan04
import U92Plan06
import U93Rows0300
import U93Rows0500
import U93Rows0600
import U93Rows0601
import U93Rows0700
import U93Rows0701
import U93Rows0702
import U93Rows0800
import U93Rows0802
import U93Rows0900
import U93Rows0901
import U93Rows1000
import U93Rows1100
import U96Foot0900
import U96Foot1000
import U96Top

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper96
open EdgeBridge (After tr)
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

theorem bookNode100_4464 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,6)) (tr a (-4,2)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-6,4,6⟩) room (by decide) (by decide : 6≤7) (fun _ fit=>seat93_1179 fit))
theorem bookNode100_4465 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-4,2)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_703 fit))
theorem bookNode100_4483 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-4,2)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-5,4,11⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_721 fit))
theorem bookNode100_4484 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,6)) (tr a (-4,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=6) (w:=(1,6)) (q:=(-4,2)) (b:=(0,1)) (u:=(0,5)) (t:=(-4,2)) (children:=[(-1,0),(-1,1),(0,0),(1,0),(1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1754 room) (by decide : 5≤6)),⟨(bookNode100_3418 room),⟨(bookNode100_1755 room),⟨(bookNode100_4465 room),⟨(bookNode100_4483 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_4485 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,7)) (tr a (-4,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=7) (w:=(2,7)) (q:=(-4,2)) (b:=(-1,1)) (u:=(1,6)) (t:=(-4,2)) (children:=[(-2,1),(-1,0),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_4459 room),⟨(bookNode100_1753 room),⟨(bookNode100_4464 room),⟨(bookNode100_4484 room),True.intro⟩⟩⟩⟩
theorem bookNode100_4486 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,7)) (tr a (1,2)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=8) (w:=(2,7)) (q:=(1,2)) (b:=(-2,1)) (u:=(2,7)) (t:=(-4,2)) (children:=[(-3,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_4460 room),⟨(bookNode100_4462 room),⟨(bookNode100_4485 room),True.intro⟩⟩⟩
theorem bookNode100_4491 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,7)) (tr a (1,2)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-6,3,7⟩) room (by decide) (by decide : 8≤9) (fun _ fit=>seat93_3220 fit))
theorem bookNode100_4492 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (2,7)) (tr a (2,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=9) (w:=(2,7)) (q:=(2,2)) (b:=(-1,1)) (u:=(2,7)) (t:=(1,2)) (children:=[(-2,0),(-2,1),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_4458 room),⟨(bookNode100_4486 room),⟨(bookNode100_4491 room),True.intro⟩⟩⟩
theorem bookNode100_4493 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,6)) (tr a (2,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=6) (w:=(1,6)) (q:=(2,2)) (b:=(0,1)) (u:=(0,5)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2664 room),⟨(bookNode100_2665 room),⟨(liftBudget (bookNode100_2666 room) (by decide : 5≤6)),True.intro⟩⟩⟩
theorem bookNode100_4494 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,7)) (tr a (2,2)) (tr a (1,0)) := by
  exact checkedMove91 (k:=7) (w:=(2,7)) (q:=(2,2)) (b:=(1,0)) (u:=(1,6)) (t:=(2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_4493 room),True.intro⟩
theorem bookNode100_4495 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 18 (tr a (2,7)) (tr a (-2,6)) (tr a (0,1)) := by
  exact checkedMove91 (k:=17) (w:=(2,7)) (q:=(-2,6)) (b:=(0,1)) (u:=(2,7)) (t:=(2,2)) (children:=[(-1,0),(-1,1),(1,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_4451 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_4492 room) (by decide : 10≤17)),⟨(liftBudget (bookNode100_4494 room) (by decide : 8≤17)),True.intro⟩⟩⟩
theorem bookNode100_4496 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (2,7)) (tr a (3,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1079 fit))
theorem bookNode100_4497 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,7)) (tr a (-2,6)) (tr a (1,0)) := by
  exact checkedMove91 (k:=7) (w:=(2,7)) (q:=(-2,6)) (b:=(1,0)) (u:=(2,7)) (t:=(3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_4496 room),True.intro⟩
theorem bookNode100_4499 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (2,7)) (tr a (-2,2)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1113 fit))
theorem bookNode100_4500 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (2,7)) (tr a (-3,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=true) (c:=⟨-6,4,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1174 fit))
theorem bookNode100_4502 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (2,7)) (tr a (-3,1)) (tr a (3,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_3452 fit))
theorem bookNode100_4503 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,7)) (tr a (-2,2)) (tr a (2,0)) := by
  exact checkedMove91 (k:=7) (w:=(2,7)) (q:=(-2,2)) (b:=(2,0)) (u:=(2,7)) (t:=(-3,1)) (children:=[(1,0),(3,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_4500 room) (by decide : 6≤7)),⟨(bookNode100_4502 room),True.intro⟩⟩
theorem bookNode100_4504 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,7)) (tr a (-2,2)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=true) (c:=⟨-6,5,12⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1112 fit))
theorem bookNode100_4505 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (2,7)) (tr a (-2,6)) (tr a (1,1)) := by
  exact checkedMove91 (k:=11) (w:=(2,7)) (q:=(-2,6)) (b:=(1,1)) (u:=(2,7)) (t:=(-2,2)) (children:=[(0,1),(1,0),(2,0),(2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_4442 room) (by decide : 8≤11)),⟨(liftBudget (bookNode100_4499 room) (by decide : 7≤11)),⟨(liftBudget (bookNode100_4503 room) (by decide : 8≤11)),⟨(liftBudget (bookNode100_4504 room) (by decide : 8≤11)),True.intro⟩⟩⟩⟩
theorem bookNode100_4607 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 15 (tr a (2,7)) (tr a (-2,6)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=15) (d:=(-1)) (m:=true) (c:=⟨-9,3,9⟩) room (by decide) (by decide : 11≤15) (fun _ fit=>seat92_302 fit))
theorem bookNode100_4608 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (2,7)) (tr a (-2,6)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(2,7)) (q:=(-2,6)) (b:=(0,0)) (u:=(2,7)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_4445 room),True.intro⟩
theorem bookNode100_4618 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 18 (tr a (2,7)) (tr a (-2,6)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=18) (d:=0) (m:=true) (c:=⟨-8,4,9⟩) room (by decide) (by decide : 11≤18) (fun _ fit=>seat92_290 fit))
theorem bookNode100_4619 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (2,6)) (tr a (3,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_676 fit))
theorem bookNode100_4620 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (2,6)) (tr a (0,4)) (tr a (1,0)) := by
  exact checkedMove91 (k:=6) (w:=(2,6)) (q:=(0,4)) (b:=(1,0)) (u:=(2,6)) (t:=(3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_4619 room),True.intro⟩
theorem bookNode100_4621 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,6)) (tr a (0,4)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-6,4,9⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_2812 fit))
theorem bookNode100_4622 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (2,6)) (tr a (0,4)) (tr a (2,0)) := by
  exact checkedMove91 (k:=5) (w:=(2,6)) (q:=(0,4)) (b:=(2,0)) (u:=(2,6)) (t:=(0,1)) (children:=[(3,0)])
    room (by decide) (by decide) ⟨(bookNode100_2155 room),True.intro⟩
theorem bookNode100_4623 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,6)) (tr a (0,4)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=true) (c:=⟨-6,4,10⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_695 fit))
theorem bookNode100_4624 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,7)) (tr a (0,4)) (tr a (1,1)) := by
  exact checkedMove91 (k:=8) (w:=(2,7)) (q:=(0,4)) (b:=(1,1)) (u:=(2,6)) (t:=(0,4)) (children:=[(1,0),(1,2),(2,0),(2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_4620 room) (by decide : 7≤8)),⟨(bookNode100_4621 room),⟨(liftBudget (bookNode100_4622 room) (by decide : 6≤8)),⟨(bookNode100_4623 room),True.intro⟩⟩⟩⟩
theorem bookNode100_4625 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (3,6)) (tr a (3,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1356 fit))
theorem bookNode100_4626 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,6)) (tr a (0,4)) (tr a (1,0)) := by
  exact checkedMove91 (k:=6) (w:=(3,6)) (q:=(0,4)) (b:=(1,0)) (u:=(3,6)) (t:=(3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_4625 room),True.intro⟩
theorem bookNode100_4627 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,6)) (tr a (0,4)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-7,4,8⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat91_575 fit))
theorem bookNode100_4628 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,6)) (tr a (0,4)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-7,4,8⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat91_466 fit))
theorem bookNode100_4629 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (3,6)) (tr a (0,4)) (tr a (2,0)) := by
  exact checkedMove91 (k:=5) (w:=(3,6)) (q:=(0,4)) (b:=(2,0)) (u:=(3,6)) (t:=(0,1)) (children:=[(3,0)])
    room (by decide) (by decide) ⟨(bookNode100_2393 room),True.intro⟩
theorem bookNode100_4630 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (4,5)) (tr a (2,2)) (tr a (3,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=3) (m:=true) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_1068 fit))
theorem bookNode100_4639 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (4,5)) (tr a (2,2)) (tr a (5,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=5) (m:=false) (c:=⟨-4,3,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1066 fit))
theorem bookNode100_4640 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (5,4)) (tr a (2,2)) (tr a (4,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=4) (m:=true) (c:=⟨-4,3,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_249 fit))
theorem bookNode100_4643 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (5,4)) (tr a (8,1)) (tr a (5,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=5) (m:=false) (c:=⟨-3,3,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>highSeat91_1258 fit))
theorem bookNode100_4644 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (5,4)) (tr a (3,1)) (tr a (6,0)) := by
  exact checkedMove91 (k:=3) (w:=(5,4)) (q:=(3,1)) (b:=(6,0)) (u:=(5,4)) (t:=(8,1)) (children:=[(5,0)])
    room (by decide) (by decide) ⟨(bookNode100_4643 room),True.intro⟩
theorem bookNode100_4645 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (5,4)) (tr a (2,2)) (tr a (5,0)) := by
  exact checkedMove91 (k:=4) (w:=(5,4)) (q:=(2,2)) (b:=(5,0)) (u:=(5,4)) (t:=(3,1)) (children:=[(6,0)])
    room (by decide) (by decide) ⟨(bookNode100_4644 room),True.intro⟩
theorem bookNode100_4651 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (5,4)) (tr a (7,2)) (tr a (5,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=5) (m:=false) (c:=⟨-4,3,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>highSeat91_213 fit))
theorem bookNode100_4652 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (5,4)) (tr a (2,2)) (tr a (6,0)) := by
  exact checkedMove91 (k:=4) (w:=(5,4)) (q:=(2,2)) (b:=(6,0)) (u:=(5,4)) (t:=(7,2)) (children:=[(5,1)])
    room (by decide) (by decide) ⟨(bookNode100_4651 room),True.intro⟩
theorem bookNode100_4653 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (6,3)) (tr a (2,2)) (tr a (5,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=5) (m:=true) (c:=⟨-3,3,3⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_190 fit))
theorem bookNode100_4656 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (6,3)) (tr a (2,2)) (tr a (5,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=5) (m:=true) (c:=⟨-3,3,3⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_187 fit))
theorem bookNode100_4661 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (6,3)) (tr a (2,2)) (tr a (6,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=6) (m:=true) (c:=⟨-2,6,8⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_1253 fit))
theorem bookNode100_4665 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (6,3)) (tr a (8,2)) (tr a (6,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=6) (m:=false) (c:=⟨-3,2,3⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat93_3285 fit))
theorem bookNode100_4666 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (6,3)) (tr a (2,2)) (tr a (7,0)) := by
  exact checkedMove91 (k:=3) (w:=(6,3)) (q:=(2,2)) (b:=(7,0)) (u:=(6,3)) (t:=(8,2)) (children:=[(6,1)])
    room (by decide) (by decide) ⟨(bookNode100_4665 room),True.intro⟩
theorem bookNode100_4670 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (6,3)) (tr a (2,2)) (tr a (7,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=7) (m:=false) (c:=⟨-7,1,8⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_484 fit))
theorem bookNode100_4671 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (5,4)) (tr a (2,2)) (tr a (6,1)) := by
  exact checkedMove91 (k:=4) (w:=(5,4)) (q:=(2,2)) (b:=(6,1)) (u:=(6,3)) (t:=(2,2)) (children:=[(5,0),(5,1),(6,0),(7,0),(7,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_4653 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_4656 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_4661 room) (by decide : 3≤4)),⟨(bookNode100_4666 room),⟨(bookNode100_4670 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_4672 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (4,5)) (tr a (2,2)) (tr a (5,1)) := by
  exact checkedMove91 (k:=5) (w:=(4,5)) (q:=(2,2)) (b:=(5,1)) (u:=(5,4)) (t:=(2,2)) (children:=[(4,1),(5,0),(6,0),(6,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_4640 room) (by decide : 4≤5)),⟨(bookNode100_4645 room),⟨(bookNode100_4652 room),⟨(bookNode100_4671 room),True.intro⟩⟩⟩⟩
theorem bookNode100_4673 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,6)) (tr a (2,2)) (tr a (4,1)) := by
  exact checkedMove91 (k:=6) (w:=(3,6)) (q:=(2,2)) (b:=(4,1)) (u:=(4,5)) (t:=(2,2)) (children:=[(3,0),(5,0),(5,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_4630 room) (by decide : 5≤6)),⟨(bookNode100_4639 room),⟨(bookNode100_4672 room),True.intro⟩⟩⟩
theorem bookNode100_4674 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,6)) (tr a (0,4)) (tr a (3,0)) := by
  exact checkedMove91 (k:=7) (w:=(3,6)) (q:=(0,4)) (b:=(3,0)) (u:=(3,6)) (t:=(2,2)) (children:=[(4,1)])
    room (by decide) (by decide) ⟨(bookNode100_4673 room),True.intro⟩
theorem bookNode100_4752 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,6)) (tr a (0,4)) (tr a (3,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=3) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1031 fit))
theorem bookNode100_4753 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,7)) (tr a (0,4)) (tr a (2,1)) := by
  exact checkedMove91 (k:=8) (w:=(2,7)) (q:=(0,4)) (b:=(2,1)) (u:=(3,6)) (t:=(0,4)) (children:=[(1,0),(1,1),(1,2),(2,0),(3,0),(3,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_4626 room) (by decide : 7≤8)),⟨(bookNode100_4627 room),⟨(bookNode100_4628 room),⟨(liftBudget (bookNode100_4629 room) (by decide : 6≤8)),⟨(bookNode100_4674 room),⟨(bookNode100_4752 room),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_4769 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,7)) (tr a (0,4)) (tr a (2,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=true) (c:=⟨-6,2,7⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1581 fit))
theorem bookNode100_4770 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 16 (tr a (2,7)) (tr a (-2,6)) (tr a (1,2)) := by
  exact checkedMove91 (k:=15) (w:=(2,7)) (q:=(-2,6)) (b:=(1,2)) (u:=(2,7)) (t:=(0,4)) (children:=[(1,1),(2,1),(2,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_4624 room) (by decide : 9≤15)),⟨(liftBudget (bookNode100_4753 room) (by decide : 9≤15)),⟨(liftBudget (bookNode100_4769 room) (by decide : 9≤15)),True.intro⟩⟩⟩
theorem bookNode100_4771 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,6)) (tr a (-2,6)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=(-1)) (m:=true) (c:=⟨-6,1,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat92_261 fit))
theorem bookNode100_4772 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,6)) (tr a (-2,6)) (tr a (-1,4)) := by
  exact checkedMove91 (k:=8) (w:=(1,6)) (q:=(-2,6)) (b:=(-1,4)) (u:=(1,5)) (t:=(-2,6)) (children:=[(-1,3),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_2864 room),⟨(liftBudget (bookNode100_2865 room) (by decide : 7≤8)),True.intro⟩⟩
theorem bookNode100_4773 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,6)) (tr a (-2,6)) (tr a (0,2)) := by
  exact checkedMove91 (k:=8) (w:=(1,6)) (q:=(-2,6)) (b:=(0,2)) (u:=(1,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1868 room) (by decide : 7≤8)),⟨(bookNode100_1923 room),⟨(bookNode100_1942 room),True.intro⟩⟩⟩
theorem bookNode100_4774 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (2,7)) (tr a (-2,6)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=9) (w:=(2,7)) (q:=(-2,6)) (b:=(-1,3)) (u:=(1,6)) (t:=(-2,6)) (children:=[(-1,2),(-1,4),(0,2),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_4771 room),⟨(bookNode100_4772 room),⟨(bookNode100_4773 room),⟨(bookNode100_3889 room),True.intro⟩⟩⟩⟩
theorem bookNode100_4778 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (2,7)) (tr a (-2,6)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-8,3,10⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat93_1712 fit))
theorem bookNode100_4780 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (2,7)) (tr a (-2,6)) (tr a (-1,4)) := by
  simpa [place91] using (link91 (k:=10) (d:=(-1)) (m:=true) (c:=⟨-6,3,7⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat92_303 fit))
theorem bookNode100_4817 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,6)) (tr a (-1,5)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat96_565 fit))
theorem bookNode100_4825 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,6)) (tr a (-1,5)) (tr a (1,4)) := by
  simpa [place91] using (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-6,5,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat91_468 fit))
theorem bookNode100_4827 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,6)) (tr a (-1,5)) (tr a (2,4)) := by
  simpa [place91] using (link91 (k:=9) (d:=2) (m:=true) (c:=⟨-6,4,9⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat92_629 fit))
theorem bookNode100_4832 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,6)) (tr a (1,3)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=true) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 7≤8) (fun _ fit=>seat93_1004 fit))
theorem bookNode100_4849 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,6)) (tr a (1,3)) (tr a (4,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=4) (m:=false) (c:=⟨-7,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_996 fit))
theorem bookNode100_4861 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (2,5)) (tr a (1,3)) (tr a (3,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-6,5,8⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_582 fit))
theorem bookNode100_4866 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (2,5)) (tr a (1,3)) (tr a (5,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=5) (m:=false) (c:=⟨-6,3,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_2765 fit))
theorem bookNode100_4909 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (2,5)) (tr a (1,3)) (tr a (5,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=5) (m:=false) (c:=⟨-6,2,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_2766 fit))
theorem bookNode100_4910 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,6)) (tr a (1,3)) (tr a (4,2)) := by
  exact checkedMove91 (k:=7) (w:=(3,6)) (q:=(1,3)) (b:=(4,2)) (u:=(2,5)) (t:=(1,3)) (children:=[(3,2),(4,1),(5,1),(5,2)])
    room (by decide) (by decide) ⟨(bookNode100_4861 room),⟨(bookNode100_3905 room),⟨(bookNode100_4866 room),⟨(bookNode100_4909 room),True.intro⟩⟩⟩⟩
theorem bookNode100_4911 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,6)) (tr a (-1,5)) (tr a (3,2)) := by
  exact checkedMove91 (k:=8) (w:=(3,6)) (q:=(-1,5)) (b:=(3,2)) (u:=(3,6)) (t:=(1,3)) (children:=[(2,1),(4,1),(4,2)])
    room (by decide) (by decide) ⟨(bookNode100_4832 room),⟨(bookNode100_4849 room),⟨(bookNode100_4910 room),True.intro⟩⟩⟩
theorem bookNode100_5000 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,6)) (tr a (-1,5)) (tr a (3,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=3) (m:=true) (c:=⟨-5,5,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat92_496 fit))
theorem bookNode100_5001 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,6)) (tr a (-1,5)) (tr a (3,4)) := by
  simpa [place91] using (link91 (k:=9) (d:=3) (m:=true) (c:=⟨-5,5,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>highSeat91_569 fit))
theorem bookNode100_5005 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (2,7)) (tr a (-2,6)) (tr a (1,4)) := by
  simpa [place91] using (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-7,5,7⟩) room (by decide) (by decide : 11≤11) (fun _ fit=>seat92_314 fit))
theorem bookNode100_5045 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (2,7)) (tr a (-2,6)) (tr a (0,5)) := by
  simpa [place91] using (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-7,4,7⟩) room (by decide) (by decide : 11≤11) (fun _ fit=>seat92_305 fit))
theorem bookNode100_5050 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (2,7)) (tr a (-2,6)) (tr a (1,5)) := by
  simpa [place91] using (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-7,5,7⟩) room (by decide) (by decide : 11≤11) (fun _ fit=>seat92_315 fit))
theorem bookNode100_5051 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,7)) (tr a (-2,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-7,3,10⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1234 fit))
theorem bookNode100_5052 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,7)) (tr a (-2,6)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=8) (w:=(3,7)) (q:=(-2,6)) (b:=(-1,0)) (u:=(3,7)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_5051 room),True.intro⟩
theorem bookNode100_5053 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,7)) (tr a (-2,3)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=8) (w:=(3,7)) (q:=(-2,3)) (b:=(-1,0)) (u:=(3,7)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_5051 room),True.intro⟩
theorem bookNode100_5054 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (3,7)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=true) (c:=⟨-6,3,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1133 fit))
theorem bookNode100_5055 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,7)) (tr a (-2,3)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(3,7)) (q:=(-2,3)) (b:=(0,0)) (u:=(3,7)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_5054 room),True.intro⟩
theorem bookNode100_5056 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,7)) (tr a (-2,3)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-8,4,10⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1137 fit))
theorem bookNode100_5057 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (3,7)) (tr a (-2,6)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=9) (w:=(3,7)) (q:=(-2,6)) (b:=(-1,1)) (u:=(3,7)) (t:=(-2,3)) (children:=[(-1,0),(0,0),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_5053 room),⟨(liftBudget (bookNode100_5055 room) (by decide : 7≤9)),⟨(bookNode100_5056 room),True.intro⟩⟩⟩
theorem bookNode100_5060 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,7)) (tr a (-2,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1245 fit))
theorem bookNode100_5062 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,7)) (tr a (-2,2)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1233 fit))
theorem bookNode100_5064 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,7)) (tr a (-2,2)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-7,4,11⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1243 fit))
theorem bookNode100_5065 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,7)) (tr a (-2,6)) (tr a (0,1)) := by
  exact checkedMove91 (k:=8) (w:=(3,7)) (q:=(-2,6)) (b:=(0,1)) (u:=(3,7)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_5060 room) (by decide : 7≤8)),⟨(liftBudget (bookNode100_5062 room) (by decide : 7≤8)),⟨(bookNode100_5064 room),True.intro⟩⟩⟩
theorem bookNode100_5066 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,7)) (tr a (3,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1574 fit))
theorem bookNode100_5067 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,7)) (tr a (-2,6)) (tr a (1,0)) := by
  exact checkedMove91 (k:=7) (w:=(3,7)) (q:=(-2,6)) (b:=(1,0)) (u:=(3,7)) (t:=(3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_5066 room),True.intro⟩
theorem bookNode100_5068 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (3,7)) (tr a (-3,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=true) (c:=⟨-6,4,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1287 fit))
theorem bookNode100_5072 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (3,7)) (tr a (5,1)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=2) (m:=true) (c:=⟨-3,6,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1058 fit))
theorem bookNode100_5073 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,7)) (tr a (-3,1)) (tr a (3,0)) := by
  exact checkedMove91 (k:=6) (w:=(3,7)) (q:=(-3,1)) (b:=(3,0)) (u:=(3,7)) (t:=(5,1)) (children:=[(2,0)])
    room (by decide) (by decide) ⟨(bookNode100_5072 room),True.intro⟩
theorem bookNode100_5074 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,7)) (tr a (-2,2)) (tr a (2,0)) := by
  exact checkedMove91 (k:=7) (w:=(3,7)) (q:=(-2,2)) (b:=(2,0)) (u:=(3,7)) (t:=(-3,1)) (children:=[(1,0),(3,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_5068 room) (by decide : 6≤7)),⟨(bookNode100_5073 room),True.intro⟩⟩
theorem bookNode100_5075 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,7)) (tr a (-2,2)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=true) (c:=⟨-6,5,12⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1232 fit))
theorem bookNode100_5076 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (3,7)) (tr a (-2,6)) (tr a (1,1)) := by
  exact checkedMove91 (k:=11) (w:=(3,7)) (q:=(-2,6)) (b:=(1,1)) (u:=(3,7)) (t:=(-2,2)) (children:=[(0,1),(1,0),(2,0),(2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_5051 room) (by decide : 8≤11)),⟨(liftBudget (bookNode100_5062 room) (by decide : 7≤11)),⟨(liftBudget (bookNode100_5074 room) (by decide : 8≤11)),⟨(liftBudget (bookNode100_5075 room) (by decide : 8≤11)),True.intro⟩⟩⟩⟩
theorem bookNode100_5079 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (2,6)) (tr a (1,1)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-2)) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1626 fit))
theorem bookNode100_5080 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (2,6)) (tr a (-2,4)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=6) (w:=(2,6)) (q:=(-2,4)) (b:=(-1,0)) (u:=(2,6)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_5079 room),True.intro⟩
theorem bookNode100_5081 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (2,6)) (tr a (-2,4)) (tr a (0,0)) := by
  exact checkedMove91 (k:=5) (w:=(2,6)) (q:=(-2,4)) (b:=(0,0)) (u:=(2,6)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_2132 room),True.intro⟩
theorem bookNode100_5082 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,7)) (tr a (-2,4)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=8) (w:=(3,7)) (q:=(-2,4)) (b:=(-1,1)) (u:=(2,6)) (t:=(-2,4)) (children:=[(-1,0),(-1,2),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_5080 room) (by decide : 7≤8)),⟨(bookNode100_4268 room),⟨(liftBudget (bookNode100_5081 room) (by decide : 6≤8)),⟨(bookNode100_2209 room),True.intro⟩⟩⟩⟩
theorem bookNode100_5083 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,7)) (tr a (-2,4)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-8,3,11⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1915 fit))
theorem bookNode100_5084 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,7)) (tr a (-2,4)) (tr a (0,3)) := by
  exact checkedMove91 (k:=8) (w:=(3,7)) (q:=(-2,4)) (b:=(0,3)) (u:=(2,6)) (t:=(-2,4)) (children:=[(-1,2),(1,2),(1,3)])
    room (by decide) (by decide) ⟨(bookNode100_4268 room),⟨(bookNode100_4260 room),⟨(bookNode100_4158 room),True.intro⟩⟩⟩
theorem bookNode100_5085 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (3,7)) (tr a (-2,6)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=10) (w:=(3,7)) (q:=(-2,6)) (b:=(-1,2)) (u:=(3,7)) (t:=(-2,4)) (children:=[(-1,1),(0,1),(0,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_5082 room) (by decide : 9≤10)),⟨(liftBudget (bookNode100_5083 room) (by decide : 9≤10)),⟨(liftBudget (bookNode100_5084 room) (by decide : 9≤10)),True.intro⟩⟩⟩
theorem bookNode100_5086 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,7)) (tr a (-2,6)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(3,7)) (q:=(-2,6)) (b:=(0,0)) (u:=(3,7)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_5054 room),True.intro⟩
theorem bookNode100_5087 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,7)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1168 fit))
theorem bookNode100_5088 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,7)) (tr a (-1,2)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1134 fit))
theorem bookNode100_5089 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,7)) (tr a (0,1)) (tr a (3,0)) := by
  exact checkedMove91 (k:=6) (w:=(3,7)) (q:=(0,1)) (b:=(3,0)) (u:=(3,7)) (t:=(5,1)) (children:=[(2,0)])
    room (by decide) (by decide) ⟨(bookNode100_5072 room),True.intro⟩
theorem bookNode100_5090 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,7)) (tr a (-1,2)) (tr a (2,0)) := by
  exact checkedMove91 (k:=7) (w:=(3,7)) (q:=(-1,2)) (b:=(2,0)) (u:=(3,7)) (t:=(0,1)) (children:=[(3,0)])
    room (by decide) (by decide) ⟨(bookNode100_5089 room),True.intro⟩
theorem bookNode100_5091 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,7)) (tr a (-1,2)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=true) (c:=⟨-6,4,11⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1132 fit))
theorem bookNode100_5092 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,7)) (tr a (-2,3)) (tr a (1,1)) := by
  exact checkedMove91 (k:=8) (w:=(3,7)) (q:=(-2,3)) (b:=(1,1)) (u:=(3,7)) (t:=(-1,2)) (children:=[(0,0),(2,0),(2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_5088 room) (by decide : 7≤8)),⟨(bookNode100_5090 room),⟨(bookNode100_5091 room),True.intro⟩⟩⟩
theorem bookNode100_5099 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,7)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-7,4,11⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1163 fit))
theorem bookNode100_5100 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 18 (tr a (3,7)) (tr a (-2,6)) (tr a (0,2)) := by
  exact checkedMove91 (k:=17) (w:=(3,7)) (q:=(-2,6)) (b:=(0,2)) (u:=(3,7)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_5087 room) (by decide : 8≤17)),⟨(liftBudget (bookNode100_5092 room) (by decide : 9≤17)),⟨(liftBudget (bookNode100_5099 room) (by decide : 9≤17)),True.intro⟩⟩⟩
theorem bookNode100_5101 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,7)) (tr a (0,4)) (tr a (1,1)) := by
  exact checkedMove91 (k:=8) (w:=(3,7)) (q:=(0,4)) (b:=(1,1)) (u:=(2,6)) (t:=(0,4)) (children:=[(1,0),(1,2),(2,0),(2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_4620 room) (by decide : 7≤8)),⟨(bookNode100_4621 room),⟨(liftBudget (bookNode100_4622 room) (by decide : 6≤8)),⟨(bookNode100_4623 room),True.intro⟩⟩⟩⟩
theorem bookNode100_5102 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,7)) (tr a (0,2)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=true) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1072 fit))
theorem bookNode100_5107 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (3,7)) (tr a (6,1)) (tr a (3,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=3) (m:=false) (c:=⟨-6,3,7⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1082 fit))
theorem bookNode100_5108 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,7)) (tr a (1,1)) (tr a (4,0)) := by
  exact checkedMove91 (k:=6) (w:=(3,7)) (q:=(1,1)) (b:=(4,0)) (u:=(3,7)) (t:=(6,1)) (children:=[(3,0)])
    room (by decide) (by decide) ⟨(bookNode100_5107 room),True.intro⟩
theorem bookNode100_5109 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,7)) (tr a (0,2)) (tr a (3,0)) := by
  exact checkedMove91 (k:=7) (w:=(3,7)) (q:=(0,2)) (b:=(3,0)) (u:=(3,7)) (t:=(1,1)) (children:=[(4,0)])
    room (by decide) (by decide) ⟨(bookNode100_5108 room),True.intro⟩
theorem bookNode100_5111 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,7)) (tr a (5,2)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=true) (c:=⟨-6,3,7⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1080 fit))
theorem bookNode100_5128 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,7)) (tr a (5,2)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=true) (c:=⟨-4,6,11⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1081 fit))
theorem bookNode100_5129 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,7)) (tr a (5,2)) (tr a (4,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=4) (m:=false) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1083 fit))
theorem bookNode100_5130 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,7)) (tr a (0,2)) (tr a (3,1)) := by
  exact checkedMove91 (k:=8) (w:=(3,7)) (q:=(0,2)) (b:=(3,1)) (u:=(3,7)) (t:=(5,2)) (children:=[(2,0),(2,1),(4,0)])
    room (by decide) (by decide) ⟨(bookNode100_5111 room),⟨(bookNode100_5128 room),⟨(liftBudget (bookNode100_5129 room) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem bookNode100_5131 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (3,7)) (tr a (0,4)) (tr a (2,1)) := by
  exact checkedMove91 (k:=9) (w:=(3,7)) (q:=(0,4)) (b:=(2,1)) (u:=(3,7)) (t:=(0,2)) (children:=[(1,0),(3,0),(3,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_5102 room) (by decide : 7≤9)),⟨(liftBudget (bookNode100_5109 room) (by decide : 8≤9)),⟨(bookNode100_5130 room),True.intro⟩⟩⟩
theorem bookNode100_5132 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (3,7)) (tr a (0,4)) (tr a (2,3)) := by
  simpa [place91] using (link91 (k:=10) (d:=2) (m:=true) (c:=⟨-6,2,7⟩) room (by decide) (by decide : 9≤10) (fun _ fit=>seat93_1032 fit))
theorem bookNode100_5133 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 12 (tr a (3,7)) (tr a (-2,6)) (tr a (1,2)) := by
  exact checkedMove91 (k:=11) (w:=(3,7)) (q:=(-2,6)) (b:=(1,2)) (u:=(3,7)) (t:=(0,4)) (children:=[(1,1),(2,1),(2,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_5101 room) (by decide : 9≤11)),⟨(liftBudget (bookNode100_5131 room) (by decide : 10≤11)),⟨(liftBudget (bookNode100_5132 room) (by decide : 10≤11)),True.intro⟩⟩⟩
theorem bookNode100_5137 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (3,7)) (tr a (-2,6)) (tr a (-1,3)) := by
  simpa [place91] using (link91 (k:=11) (d:=(-1)) (m:=true) (c:=⟨-7,2,7⟩) room (by decide) (by decide : 10≤11) (fun _ fit=>seat96_1019 fit))
theorem bookNode100_5141 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (3,7)) (tr a (-2,6)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-8,3,7⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat96_1017 fit))
theorem bookNode100_5149 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (3,7)) (tr a (-2,6)) (tr a (-1,4)) := by
  simpa [place91] using (link91 (k:=10) (d:=(-1)) (m:=true) (c:=⟨-7,3,10⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat93_753 fit))
theorem bookNode100_5162 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (3,7)) (tr a (-1,5)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=10) (d:=0) (m:=true) (c:=⟨-8,3,7⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat96_663 fit))
theorem bookNode100_5163 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (3,7)) (tr a (-1,5)) (tr a (2,3)) := by
  exact checkedMove91 (k:=9) (w:=(3,7)) (q:=(-1,5)) (b:=(2,3)) (u:=(3,6)) (t:=(-1,5)) (children:=[(1,2),(1,4),(2,4),(3,2),(3,3),(3,4)])
    room (by decide) (by decide) ⟨(bookNode100_4817 room),⟨(bookNode100_4825 room),⟨(bookNode100_4827 room),⟨(bookNode100_4911 room),⟨(bookNode100_5000 room),⟨(bookNode100_5001 room),True.intro⟩⟩⟩⟩⟩⟩
theorem bookNode100_5164 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (3,7)) (tr a (-1,5)) (tr a (2,4)) := by
  simpa [place91] using (link91 (k:=10) (d:=2) (m:=true) (c:=⟨-6,4,7⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat93_730 fit))
theorem bookNode100_5165 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (3,7)) (tr a (-2,6)) (tr a (1,4)) := by
  exact checkedMove91 (k:=10) (w:=(3,7)) (q:=(-2,6)) (b:=(1,4)) (u:=(3,7)) (t:=(-1,5)) (children:=[(0,3),(2,3),(2,4)])
    room (by decide) (by decide) ⟨(bookNode100_5162 room),⟨(bookNode100_5163 room),⟨(bookNode100_5164 room),True.intro⟩⟩⟩
theorem bookNode100_5166 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (3,7)) (tr a (-2,6)) (tr a (0,5)) := by
  simpa [place91] using (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 11≤11) (fun _ fit=>seat93_1266 fit))
theorem bookNode100_5172 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (3,7)) (tr a (-2,6)) (tr a (1,5)) := by
  simpa [place91] using (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-7,3,7⟩) room (by decide) (by decide : 11≤11) (fun _ fit=>seat93_750 fit))

#print axioms bookNode100_5172
end OMA.S_oeis_a225551.SolUpper100

import U91Graph00
import U91Graph01
import U91Graph02
import U91Graph04
import U91Graph05
import U91Graph06
import U91Graph07
import U91Graph09
import U91Graph10
import U91Graph11
import U91Graph13
import U91Graph14
import U91Graph15
import U91Graph16
import U91Graph18
import U91Graph19
import U91Graph21
import U91Graph22
import U91HighGraph02
import U92Plan02
import U92Plan03
import U93Rows0200
import U93Rows0300
import U93Rows0400
import U93Rows0500
import U93Rows0600
import U93Rows0601
import U93Rows0700
import U93Rows0701
import U93Rows0702
import U93Rows0800
import U93Rows0802
import U93Rows0900
import U93Rows0902
import U94Feet0800
import U94Feet1000
import U96Foot0600
import U96Foot0601
import U96Foot0700
import U96Foot0701
import U96Foot0800
import U96Foot0801
import U96Foot0802
import U96Foot0900
import U96Foot0901
import U96Foot0902
import U96Foot1000
import U96Top

namespace OMA.S_oeis_a225551.SolUpper100
open KnightRun SolUpper91 SolUpper92 SolUpper93 SolUpper94 SolUpper96
open EdgeBridge (After tr)
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

theorem bookNode100_14 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (0,5)) (tr a (-2,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=true) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_1068 fit))
theorem bookNode100_25 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-2,2)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-4,3,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1066 fit))
theorem bookNode100_63 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-2,2)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-4,4,9⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1067 fit))
theorem bookNode100_64 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (-2,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=6) (w:=(-1,6)) (q:=(-2,2)) (b:=(0,1)) (u:=(0,5)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_14 room) (by decide : 5≤6)),⟨(bookNode100_25 room),⟨(bookNode100_63 room),True.intro⟩⟩⟩
theorem bookNode100_65 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 13 (tr a (-1,6)) (tr a (-2,5)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=12) (w:=(-1,6)) (q:=(-2,5)) (b:=(-1,0)) (u:=(-1,6)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_64 room) (by decide : 7≤12)),True.intro⟩
theorem bookNode100_95 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (-2,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-3,5,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_687 fit))
theorem bookNode100_96 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (-2,5)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=6) (w:=(-1,5)) (q:=(-2,5)) (b:=(-1,0)) (u:=(-1,5)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_95 room),True.intro⟩
theorem bookNode100_128 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (-2,5)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=true) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_2146 fit))
theorem bookNode100_137 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (-2,5)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=false) (c:=⟨-2,4,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_683 fit))
theorem bookNode100_160 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (-2,5)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-3,3,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_2143 fit))
theorem bookNode100_161 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (-2,5)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_458 fit))
theorem bookNode100_162 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-2,5)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(-2,5)) (b:=(-1,1)) (u:=(-1,5)) (t:=(-2,5)) (children:=[(-1,0),(-1,2),(0,0),(0,1),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_96 room),⟨(liftBudget (bookNode100_128 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_137 room) (by decide : 6≤7)),⟨(bookNode100_160 room),⟨(bookNode100_161 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_163 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-2,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_139 fit))
theorem bookNode100_164 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,5)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=6) (w:=(0,5)) (q:=(-2,5)) (b:=(-1,0)) (u:=(0,5)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_163 room),True.intro⟩
theorem bookNode100_179 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (0,5)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=1) (m:=false) (c:=⟨-3,4,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_100 fit))
theorem bookNode100_208 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,5)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-4,3,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat96_1272 fit))
theorem bookNode100_209 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,5)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 6≤7) (fun _ fit=>seat91_1826 fit))
theorem bookNode100_210 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (0,5)) (tr a (-2,5)) (tr a (0,0)) := by
  exact checkedMove91 (k:=4) (w:=(0,5)) (q:=(-2,5)) (b:=(0,0)) (u:=(0,5)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_179 room),True.intro⟩
theorem bookNode100_211 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,5)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat91_153 fit))
theorem bookNode100_214 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-2,5)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-3,4,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_1274 fit))
theorem bookNode100_220 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (1,4)) (tr a (-2,5)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-4,2,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_95 fit))
theorem bookNode100_236 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,5)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-3,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat96_1275 fit))
theorem bookNode100_237 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-2,5)) (tr a (0,1)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(-2,5)) (b:=(0,1)) (u:=(0,5)) (t:=(-2,5)) (children:=[(-1,0),(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)])
    room (by decide) (by decide) ⟨(bookNode100_164 room),⟨(bookNode100_208 room),⟨(bookNode100_209 room),⟨(liftBudget (bookNode100_210 room) (by decide : 5≤7)),⟨(bookNode100_211 room),⟨(liftBudget (bookNode100_214 room) (by decide : 6≤7)),⟨(bookNode100_236 room),True.intro⟩⟩⟩⟩⟩⟩⟩
theorem bookNode100_238 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,6)) (tr a (-2,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-2,5,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_1017 fit))
theorem bookNode100_247 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,6)) (tr a (-2,1)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=2) (m:=false) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1018 fit))
theorem bookNode100_248 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (-2,5)) (tr a (1,0)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(-2,5)) (b:=(1,0)) (u:=(-1,6)) (t:=(-2,1)) (children:=[(0,0),(2,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_238 room) (by decide : 5≤9)),⟨(liftBudget (bookNode100_247 room) (by decide : 6≤9)),True.intro⟩⟩
theorem bookNode100_249 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (0,3)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-5,4,6⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_3209 fit))
theorem bookNode100_259 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (0,3)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=2) (m:=false) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_3210 fit))
theorem bookNode100_291 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (0,3)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-3,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_3214 fit))
theorem bookNode100_300 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (0,3)) (tr a (3,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-6,3,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_3215 fit))
theorem bookNode100_364 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (0,3)) (tr a (3,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-6,2,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_3216 fit))
theorem bookNode100_365 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (0,3)) (tr a (2,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=2) (m:=false) (c:=⟨-5,4,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_3217 fit))
theorem bookNode100_366 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 17 (tr a (-1,6)) (tr a (-2,5)) (tr a (1,1)) := by
  exact checkedMove91 (k:=16) (w:=(-1,6)) (q:=(-2,5)) (b:=(1,1)) (u:=(-1,6)) (t:=(0,3)) (children:=[(1,0),(2,0),(2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_249 room) (by decide : 7≤16)),⟨(liftBudget (bookNode100_259 room) (by decide : 7≤16)),⟨(liftBudget (bookNode100_365 room) (by decide : 8≤16)),True.intro⟩⟩⟩
theorem bookNode100_376 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (1,4)) (tr a (-2,5)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=true) (c:=⟨-4,1,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_1009 fit))
theorem bookNode100_377 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,5)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=6) (w:=(0,5)) (q:=(-2,5)) (b:=(-1,3)) (u:=(1,4)) (t:=(-2,5)) (children:=[(-1,2),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_376 room),⟨(bookNode100_220 room),True.intro⟩⟩
theorem bookNode100_378 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,5)) (tr a (-2,5)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-6,3,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat96_1384 fit))
theorem bookNode100_379 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-2,5)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,6)) (q:=(-2,5)) (b:=(-1,2)) (u:=(0,5)) (t:=(-2,5)) (children:=[(-1,1),(-1,3),(0,1),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_208 room),⟨(bookNode100_377 room),⟨(bookNode100_378 room),⟨(bookNode100_211 room),True.intro⟩⟩⟩⟩
theorem bookNode100_394 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,6)) (tr a (-3,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-3,5,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_990 fit))
theorem bookNode100_395 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,6)) (tr a (2,1)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=5) (w:=(-1,6)) (q:=(2,1)) (b:=(-1,0)) (u:=(-1,6)) (t:=(-3,1)) (children:=[(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_394 room),True.intro⟩
theorem bookNode100_396 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,6)) (tr a (-2,5)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(-1,6)) (q:=(-2,5)) (b:=(0,0)) (u:=(-1,6)) (t:=(2,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_395 room),True.intro⟩
theorem bookNode100_439 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (3,3)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-3,3,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_1526 fit))
theorem bookNode100_448 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (3,3)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-3,3,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_2243 fit))
theorem bookNode100_454 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (3,3)) (tr a (2,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-4,1,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_1530 fit))
theorem bookNode100_590 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,6)) (tr a (-2,5)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=false) (c:=⟨-4,6,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat96_1281 fit))
theorem bookNode100_591 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,6)) (tr a (-2,5)) (tr a (-1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-4,2,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat94_19 fit))
theorem bookNode100_683 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,2)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-3,2,3⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat93_3285 fit))
theorem bookNode100_684 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (1,2)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(1,2)) (b:=(-3,0)) (u:=(-2,3)) (t:=(-4,2)) (children:=[(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_683 room),True.intro⟩
theorem bookNode100_689 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (1,2)) (tr a (-3,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-6,1,7⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_2187 fit))
theorem bookNode100_692 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 1 (tr a (-2,2)) (tr a (-4,5)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=1) (d:=(-2)) (m:=true) (c:=⟨-3,2,5⟩) room (by decide) (by decide : 1≤1) (fun _ fit=>seat91_142 fit))
theorem bookNode100_698 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (1,2)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-2)) (m:=false) (c:=⟨-2,3,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_2170 fit))
theorem bookNode100_699 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (1,2)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-1)) (m:=false) (c:=⟨-3,2,3⟩) room (by decide) (by decide : 3≤4) (fun _ fit=>seat91_1082 fit))
theorem bookNode100_702 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (1,2)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=false) (c:=⟨-2,5,7⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_1413 fit))
theorem bookNode100_719 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (1,2)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=4) (w:=(-1,4)) (q:=(1,2)) (b:=(-2,1)) (u:=(-2,3)) (t:=(1,2)) (children:=[(-3,0),(-3,1),(-2,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_684 room),⟨(bookNode100_689 room),⟨(liftBudget (bookNode100_702 room) (by decide : 3≤4)),⟨(bookNode100_699 room),True.intro⟩⟩⟩⟩
theorem bookNode100_720 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (1,2)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-3,2,3⟩) room (by decide) (by decide : 3≤4) (fun _ fit=>seat91_248 fit))
theorem bookNode100_743 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (1,2)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(1,2)) (b:=(-2,1)) (u:=(-2,3)) (t:=(1,2)) (children:=[(-3,0),(-3,1),(-2,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_684 room),⟨(bookNode100_689 room),⟨(liftBudget (bookNode100_702 room) (by decide : 3≤4)),⟨(bookNode100_699 room),True.intro⟩⟩⟩⟩
theorem bookNode100_744 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (1,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(1,2)) (b:=(-1,1)) (u:=(-2,3)) (t:=(1,2)) (children:=[(-2,0),(-2,1),(0,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_702 room) (by decide : 3≤4)),⟨(bookNode100_698 room),⟨(bookNode100_720 room),True.intro⟩⟩⟩
theorem bookNode100_749 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,4)) (tr a (-4,1)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=false) (c:=⟨-3,3,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat93_115 fit))
theorem bookNode100_776 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (-3,2)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-1)) (m:=true) (c:=⟨-4,3,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>highSeat91_213 fit))
theorem bookNode100_806 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,4)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_59 fit))
theorem bookNode100_807 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,4)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat93_45 fit))
theorem bookNode100_818 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (2,4)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_84 fit))
theorem bookNode100_846 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (-2,5)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-5,5,6⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat96_842 fit))
theorem bookNode100_848 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-1,3)) (tr a (-3,6)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-2)) (m:=true) (c:=⟨-5,1,6⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat91_1166 fit))
theorem bookNode100_849 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-1,3)) (tr a (-3,6)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=true) (c:=⟨-3,3,6⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_1164 fit))
theorem bookNode100_850 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-1,3)) (tr a (-3,6)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=true) (c:=⟨-3,3,6⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_1165 fit))
theorem bookNode100_851 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (-3,6)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=3) (w:=(-2,4)) (q:=(-3,6)) (b:=(-2,1)) (u:=(-1,3)) (t:=(-3,6)) (children:=[(-2,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_848 room) (by decide : 2≤3)),⟨(bookNode100_849 room),⟨(bookNode100_850 room),True.intro⟩⟩⟩
theorem bookNode100_855 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,3)) (tr a (-3,6)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-2)) (m:=true) (c:=⟨-2,1,6⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_1925 fit))
theorem bookNode100_856 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,3)) (tr a (-3,6)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-3,3,6⟩) room (by decide) (by decide : 2≤4) (fun _ fit=>seat91_1362 fit))
theorem bookNode100_857 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,3)) (tr a (-3,6)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-3,2,6⟩) room (by decide) (by decide : 3≤4) (fun _ fit=>seat91_1363 fit))
theorem bookNode100_858 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-3,6)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(-3,6)) (b:=(-1,1)) (u:=(-1,3)) (t:=(-3,6)) (children:=[(-2,0),(-2,1),(-1,0),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_848 room) (by decide : 2≤4)),⟨(bookNode100_855 room),⟨(liftBudget (bookNode100_849 room) (by decide : 3≤4)),⟨(bookNode100_856 room),⟨(bookNode100_857 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_859 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-3,6)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(-3,6)) (b:=(-1,2)) (u:=(-2,4)) (t:=(1,2)) (children:=[(-2,1),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_743 room),⟨(bookNode100_744 room),True.intro⟩⟩
theorem bookNode100_860 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (-3,6)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=6) (w:=(-1,5)) (q:=(-3,6)) (b:=(-2,2)) (u:=(-2,4)) (t:=(-3,6)) (children:=[(-2,1),(-1,1),(-1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_851 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_858 room) (by decide : 5≤6)),⟨(bookNode100_859 room),True.intro⟩⟩⟩
theorem bookNode100_864 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (-3,3)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-2)) (m:=true) (c:=⟨-5,2,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1618 fit))
theorem bookNode100_867 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_3213 fit))
theorem bookNode100_871 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-3,3)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-5,1,4⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_854 fit))
theorem bookNode100_872 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-3,3)) (tr a (1,2)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(-3,3)) (b:=(1,2)) (u:=(-2,4)) (t:=(3,3)) (children:=[(0,1),(0,2),(2,1)])
    room (by decide) (by decide) ⟨(bookNode100_439 room),⟨(bookNode100_448 room),⟨(bookNode100_454 room),True.intro⟩⟩⟩
theorem bookNode100_873 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (-3,3)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=false) (c:=⟨-4,4,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat96_230 fit))
theorem bookNode100_874 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (1,1)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=3) (w:=(-2,4)) (q:=(1,1)) (b:=(-2,0)) (u:=(-2,4)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_749 room),True.intro⟩
theorem bookNode100_875 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (1,3)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(1,3)) (b:=(-1,0)) (u:=(-2,4)) (t:=(1,1)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_874 room),True.intro⟩
theorem bookNode100_880 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (1,3)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=false) (c:=⟨-3,2,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_1939 fit))
theorem bookNode100_883 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (1,3)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,3,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_1944 fit))
theorem bookNode100_884 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-3,3)) (tr a (0,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(-3,3)) (b:=(0,1)) (u:=(-2,4)) (t:=(1,3)) (children:=[(-1,0),(-1,2),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_875 room),⟨(bookNode100_880 room),⟨(liftBudget (bookNode100_883 room) (by decide : 4≤5)),True.intro⟩⟩⟩
theorem bookNode100_885 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (-3,3)) (tr a (0,2)) := by
  exact checkedMove91 (k:=6) (w:=(-1,5)) (q:=(-3,3)) (b:=(0,2)) (u:=(-2,4)) (t:=(-3,3)) (children:=[(-1,2),(0,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_867 room),⟨(bookNode100_884 room),⟨(bookNode100_871 room),⟨(bookNode100_872 room),True.intro⟩⟩⟩⟩
theorem bookNode100_886 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (-3,6)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(-3,6)) (b:=(-1,2)) (u:=(-1,5)) (t:=(-3,3)) (children:=[(-2,1),(0,1),(0,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_864 room) (by decide : 6≤7)),⟨(bookNode100_873 room),⟨(bookNode100_885 room),True.intro⟩⟩⟩
theorem bookNode100_898 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (-3,3)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=true) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_999 fit))
theorem bookNode100_899 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (-3,6)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(-3,6)) (b:=(-1,3)) (u:=(-1,5)) (t:=(-3,3)) (children:=[(-1,2),(0,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_898 room) (by decide : 6≤7)),⟨(bookNode100_885 room),True.intro⟩⟩
theorem bookNode100_900 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,5)) (tr a (1,2)) (tr a (-2,3)) := by
  exact checkedMove91 (k:=8) (w:=(-1,5)) (q:=(1,2)) (b:=(-2,3)) (u:=(-1,5)) (t:=(-3,6)) (children:=[(-2,2),(-1,2),(-1,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_860 room) (by decide : 7≤8)),⟨(bookNode100_886 room),⟨(bookNode100_899 room),True.intro⟩⟩⟩
theorem bookNode100_901 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (1,2)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(1,2)) (b:=(-1,3)) (u:=(-1,5)) (t:=(1,2)) (children:=[(-2,3)])
    room (by decide) (by decide) ⟨(bookNode100_900 room),True.intro⟩
theorem bookNode100_902 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (-1,6)) (tr a (-2,5)) (tr a (0,4)) := by
  exact checkedMove91 (k:=10) (w:=(-1,6)) (q:=(-2,5)) (b:=(0,4)) (u:=(-1,6)) (t:=(1,2)) (children:=[(-1,3)])
    room (by decide) (by decide) ⟨(bookNode100_901 room),True.intro⟩
theorem bookNode100_996 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (0,5)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-5,5,6⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat96_755 fit))
theorem bookNode100_1010 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (0,5)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat91_721 fit))
theorem bookNode100_1048 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,5)) (tr a (0,5)) (tr a (3,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=3) (m:=false) (c:=⟨-5,1,5⟩) room (by decide) (by decide : 8≤9) (fun _ fit=>seat93_4043 fit))
theorem bookNode100_1105 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (-1,5)) (tr a (0,5)) (tr a (3,4)) := by
  simpa [place91] using (link91 (k:=9) (d:=3) (m:=false) (c:=⟨-6,2,5⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_4044 fit))
theorem bookNode100_1106 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (-1,6)) (tr a (0,5)) (tr a (2,4)) := by
  exact checkedMove91 (k:=9) (w:=(-1,6)) (q:=(0,5)) (b:=(2,4)) (u:=(-1,5)) (t:=(0,5)) (children:=[(1,3),(3,3),(3,4)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1010 room) (by decide : 8≤9)),⟨(bookNode100_1048 room),⟨(bookNode100_1105 room),True.intro⟩⟩⟩
theorem bookNode100_1107 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 17 (tr a (-1,6)) (tr a (-2,5)) (tr a (1,4)) := by
  exact checkedMove91 (k:=16) (w:=(-1,6)) (q:=(-2,5)) (b:=(1,4)) (u:=(-1,6)) (t:=(0,5)) (children:=[(1,3),(2,4)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_996 room) (by decide : 10≤16)),⟨(liftBudget (bookNode100_1106 room) (by decide : 10≤16)),True.intro⟩⟩
theorem bookNode100_1108 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,6)) (tr a (-2,2)) (tr a (0,1)) := by
  exact checkedMove91 (k:=6) (w:=(0,6)) (q:=(-2,2)) (b:=(0,1)) (u:=(0,5)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_14 room) (by decide : 5≤6)),⟨(bookNode100_25 room),⟨(bookNode100_63 room),True.intro⟩⟩⟩
theorem bookNode100_1109 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,5)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=7) (w:=(0,6)) (q:=(-2,5)) (b:=(-1,0)) (u:=(0,6)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_1108 room),True.intro⟩
theorem bookNode100_1121 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,6)) (tr a (-2,3)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 6≤7) (fun _ fit=>seat93_995 fit))
theorem bookNode100_1130 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (0,6)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=false) (c:=⟨-3,5,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_990 fit))
theorem bookNode100_1131 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,6)) (tr a (-2,3)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_991 fit))
theorem bookNode100_1182 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,6)) (tr a (-2,3)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_992 fit))
theorem bookNode100_1183 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,5)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=7) (w:=(0,6)) (q:=(-2,5)) (b:=(-1,1)) (u:=(0,6)) (t:=(-2,3)) (children:=[(-1,0),(0,0),(0,2)])
    room (by decide) (by decide) ⟨(bookNode100_1121 room),⟨(liftBudget (bookNode100_1131 room) (by decide : 6≤7)),⟨(bookNode100_1182 room),True.intro⟩⟩⟩
theorem bookNode100_1185 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,6)) (tr a (-2,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤7) (fun _ fit=>seat93_680 fit))
theorem bookNode100_1190 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,6)) (tr a (-2,2)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_677 fit))
theorem bookNode100_1244 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,6)) (tr a (-2,2)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-4,5,10⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_678 fit))
theorem bookNode100_1245 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,5)) (tr a (0,1)) := by
  exact checkedMove91 (k:=7) (w:=(0,6)) (q:=(-2,5)) (b:=(0,1)) (u:=(0,6)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)])
    room (by decide) (by decide) ⟨(bookNode100_1185 room),⟨(bookNode100_1190 room),⟨(bookNode100_1244 room),True.intro⟩⟩⟩
theorem bookNode100_1246 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (0,6)) (tr a (-2,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=true) (c:=⟨-5,2,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_1060 fit))
theorem bookNode100_1247 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (0,6)) (tr a (-2,1)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=2) (m:=false) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤7) (fun _ fit=>seat93_1061 fit))
theorem bookNode100_1248 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,5)) (tr a (1,0)) := by
  exact checkedMove91 (k:=7) (w:=(0,6)) (q:=(-2,5)) (b:=(1,0)) (u:=(0,6)) (t:=(-2,1)) (children:=[(0,0),(2,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1246 room) (by decide : 5≤7)),⟨(bookNode100_1247 room),True.intro⟩⟩
theorem bookNode100_1251 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (0,2)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=false) (c:=⟨-2,4,5⟩) room (by decide) (by decide : 6≤7) (fun _ fit=>seat96_713 fit))
theorem bookNode100_1254 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (0,2)) (tr a (3,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat96_714 fit))
theorem bookNode100_1273 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (0,2)) (tr a (3,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=3) (m:=false) (c:=⟨-6,3,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat96_716 fit))
theorem bookNode100_1274 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 15 (tr a (0,6)) (tr a (0,2)) (tr a (2,1)) := by
  exact checkedMove91 (k:=14) (w:=(0,6)) (q:=(0,2)) (b:=(2,1)) (u:=(-1,5)) (t:=(0,2)) (children:=[(1,0),(3,0),(3,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1251 room) (by decide : 7≤14)),⟨(liftBudget (bookNode100_1254 room) (by decide : 7≤14)),⟨(liftBudget (bookNode100_1273 room) (by decide : 7≤14)),True.intro⟩⟩⟩
theorem bookNode100_1275 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 16 (tr a (0,6)) (tr a (0,3)) (tr a (1,0)) := by
  exact checkedMove91 (k:=15) (w:=(0,6)) (q:=(0,3)) (b:=(1,0)) (u:=(0,6)) (t:=(0,2)) (children:=[(2,1)])
    room (by decide) (by decide) ⟨(bookNode100_1274 room),True.intro⟩
theorem bookNode100_1279 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,6)) (tr a (0,1)) (tr a (3,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=3) (m:=false) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1356 fit))
theorem bookNode100_1280 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,6)) (tr a (0,3)) (tr a (2,0)) := by
  exact checkedMove91 (k:=8) (w:=(0,6)) (q:=(0,3)) (b:=(2,0)) (u:=(0,6)) (t:=(0,1)) (children:=[(3,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1279 room) (by decide : 6≤8)),True.intro⟩
theorem bookNode100_1281 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 14 (tr a (0,6)) (tr a (0,3)) (tr a (2,2)) := by
  exact checkedMove91 (k:=13) (w:=(0,6)) (q:=(0,3)) (b:=(2,2)) (u:=(0,5)) (t:=(0,3)) (children:=[(1,1),(3,1),(3,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_291 room) (by decide : 7≤13)),⟨(liftBudget (bookNode100_300 room) (by decide : 7≤13)),⟨(liftBudget (bookNode100_364 room) (by decide : 7≤13)),True.intro⟩⟩⟩
theorem bookNode100_1282 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 17 (tr a (0,6)) (tr a (-2,5)) (tr a (1,1)) := by
  exact checkedMove91 (k:=16) (w:=(0,6)) (q:=(-2,5)) (b:=(1,1)) (u:=(0,6)) (t:=(0,3)) (children:=[(1,0),(2,0),(2,2)])
    room (by decide) (by decide) ⟨(bookNode100_1275 room),⟨(liftBudget (bookNode100_1280 room) (by decide : 9≤16)),⟨(liftBudget (bookNode100_1281 room) (by decide : 14≤16)),True.intro⟩⟩⟩
theorem bookNode100_1283 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,5)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-6,1,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat92_330 fit))
theorem bookNode100_1284 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,6)) (tr a (-2,5)) (tr a (0,0)) := by
  exact checkedMove91 (k:=5) (w:=(0,6)) (q:=(-2,5)) (b:=(0,0)) (u:=(0,6)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_1130 room),True.intro⟩
theorem bookNode100_1288 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,6)) (tr a (-2,5)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat96_1644 fit))
theorem bookNode100_1289 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (-2,5)) (tr a (-1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat91_672 fit))
theorem bookNode100_1481 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,6)) (tr a (-2,5)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=10) (d:=1) (m:=false) (c:=⟨-4,5,6⟩) room (by decide) (by decide : 10≤10) (fun _ fit=>seat94_34 fit))
theorem bookNode100_1487 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-4,5)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-3)) (m:=true) (c:=⟨-4,1,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_2139 fit))
theorem bookNode100_1491 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (-4,4)) (tr a (-3,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-2,1,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_54 fit))
theorem bookNode100_1495 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-4,5)) (tr a (-3,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-3)) (m:=true) (c:=⟨-4,1,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat91_152 fit))
theorem bookNode100_1496 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (-4,5)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=3) (w:=(-2,4)) (q:=(-4,5)) (b:=(-2,0)) (u:=(-2,4)) (t:=(-4,1)) (children:=[(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_749 room),True.intro⟩
theorem bookNode100_1497 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,3)) (tr a (-4,5)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-3)) (m:=true) (c:=⟨-4,1,5⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat91_1338 fit))
theorem bookNode100_1499 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,5)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-3,2,5⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_1616 fit))
theorem bookNode100_1510 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-4,5)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-2)) (m:=true) (c:=⟨-3,2,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_1619 fit))
theorem bookNode100_1511 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,3)) (tr a (-4,2)) (tr a (-3,0)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-3,1,3⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_2172 fit))
theorem bookNode100_1514 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-1,3)) (tr a (-4,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=true) (c:=⟨-3,3,3⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_245 fit))
theorem bookNode100_1515 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-1,3)) (tr a (-4,2)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=true) (c:=⟨-3,3,3⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_246 fit))
theorem bookNode100_1516 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-4,2)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(-4,2)) (b:=(-2,1)) (u:=(-1,3)) (t:=(-4,2)) (children:=[(-3,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_1511 room),⟨(liftBudget (bookNode100_1514 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_1515 room) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem bookNode100_1523 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (-4,2)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=false) (c:=⟨-3,3,8⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_337 fit))
theorem bookNode100_1524 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (-4,5)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(-4,5)) (b:=(-2,2)) (u:=(-2,4)) (t:=(-4,2)) (children:=[(-2,1),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_1516 room),⟨(bookNode100_1523 room),True.intro⟩⟩
theorem bookNode100_1525 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (0,5)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=6) (w:=(-2,4)) (q:=(0,5)) (b:=(-3,1)) (u:=(-2,4)) (t:=(-4,5)) (children:=[(-3,0),(-3,2),(-2,0),(-2,1),(-2,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1487 room) (by decide : 5≤6)),⟨(bookNode100_1495 room),⟨(liftBudget (bookNode100_1496 room) (by decide : 4≤6)),⟨(liftBudget (bookNode100_1510 room) (by decide : 5≤6)),⟨(bookNode100_1524 room),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_1526 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (-4,9)) (tr a (-3,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-4,1,9⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_1474 fit))
theorem bookNode100_1527 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,9)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-3,2,9⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat93_329 fit))
theorem bookNode100_1528 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,9)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-3,2,9⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat93_330 fit))
theorem bookNode100_1529 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,3)) (tr a (0,5)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,3)) (q:=(0,5)) (b:=(-3,0)) (u:=(-2,3)) (t:=(-4,9)) (children:=[(-3,1),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_1526 room),⟨(liftBudget (bookNode100_1527 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_1528 room) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem bookNode100_1530 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-4,5)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-3,2,5⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat93_129 fit))
theorem bookNode100_1531 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (0,5)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(0,5)) (b:=(-3,1)) (u:=(-2,3)) (t:=(-4,5)) (children:=[(-3,0),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1497 room) (by decide : 2≤3)),⟨(bookNode100_1499 room),⟨(bookNode100_1530 room),True.intro⟩⟩⟩
theorem bookNode100_1532 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,2)) (tr a (0,5)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=1) (w:=(-2,2)) (q:=(0,5)) (b:=(-3,0)) (u:=(-2,2)) (t:=(-4,5)) (children:=[(-2,0)])
    room (by decide) (by decide) ⟨(bookNode100_692 room),True.intro⟩
theorem bookNode100_1533 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,2)) (tr a (0,5)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-1)) (m:=false) (c:=⟨-2,1,5⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat91_1615 fit))
theorem bookNode100_1534 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (0,5)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=2) (w:=(-2,3)) (q:=(0,5)) (b:=(-2,0)) (u:=(-2,2)) (t:=(0,5)) (children:=[(-3,0),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_1532 room),⟨(bookNode100_1533 room),True.intro⟩⟩
theorem bookNode100_1536 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,3)) (tr a (0,5)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-1)) (m:=false) (c:=⟨-2,1,5⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat93_131 fit))
theorem bookNode100_1537 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (0,5)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-1)) (m:=false) (c:=⟨-2,1,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_1618 fit))
theorem bookNode100_1538 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (0,5)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=5) (w:=(-2,4)) (q:=(0,5)) (b:=(-2,1)) (u:=(-2,3)) (t:=(0,5)) (children:=[(-3,0),(-3,1),(-2,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_1529 room),⟨(liftBudget (bookNode100_1531 room) (by decide : 4≤5)),⟨(liftBudget (bookNode100_1534 room) (by decide : 3≤5)),⟨(liftBudget (bookNode100_1536 room) (by decide : 2≤5)),⟨(liftBudget (bookNode100_1537 room) (by decide : 4≤5)),True.intro⟩⟩⟩⟩⟩
theorem bookNode100_1539 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,3)) (tr a (-3,5)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-2)) (m:=true) (c:=⟨-2,1,5⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat93_190 fit))
theorem bookNode100_1540 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-3,5)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=false) (c:=⟨-2,3,5⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat93_188 fit))
theorem bookNode100_1541 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-2,3)) (tr a (-3,5)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat93_189 fit))
theorem bookNode100_1542 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (0,5)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=3) (w:=(-2,3)) (q:=(0,5)) (b:=(-2,1)) (u:=(-2,3)) (t:=(-3,5)) (children:=[(-2,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1539 room) (by decide : 2≤3)),⟨(bookNode100_1540 room),⟨(bookNode100_1541 room),True.intro⟩⟩⟩
theorem bookNode100_1543 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,4)) (tr a (0,5)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=4) (w:=(-2,4)) (q:=(0,5)) (b:=(-1,1)) (u:=(-2,3)) (t:=(0,5)) (children:=[(-2,0),(-2,1),(-1,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1534 room) (by decide : 3≤4)),⟨(bookNode100_1542 room),⟨(liftBudget (bookNode100_1536 room) (by decide : 2≤4)),True.intro⟩⟩⟩
theorem bookNode100_1544 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-2,4)) (tr a (0,5)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=false) (c:=⟨-3,1,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat92_227 fit))
theorem bookNode100_1545 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (0,5)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(0,5)) (b:=(-2,2)) (u:=(-2,4)) (t:=(0,5)) (children:=[(-3,1),(-2,1),(-1,1),(-1,2)])
    room (by decide) (by decide) ⟨(bookNode100_1525 room),⟨(liftBudget (bookNode100_1538 room) (by decide : 6≤7)),⟨(liftBudget (bookNode100_1543 room) (by decide : 5≤7)),⟨(liftBudget (bookNode100_1544 room) (by decide : 6≤7)),True.intro⟩⟩⟩⟩
theorem bookNode100_1546 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (-4,5)) (tr a (-3,1)) := by
  exact checkedMove91 (k:=3) (w:=(-2,4)) (q:=(-4,5)) (b:=(-3,1)) (u:=(-2,3)) (t:=(-4,5)) (children:=[(-3,0),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1497 room) (by decide : 2≤3)),⟨(bookNode100_1499 room),⟨(bookNode100_1530 room),True.intro⟩⟩⟩
theorem bookNode100_1547 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,4)) (tr a (-4,5)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-1)) (m:=false) (c:=⟨-3,2,5⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_148 fit))
theorem bookNode100_1548 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-2,4)) (tr a (0,5)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=6) (w:=(-2,4)) (q:=(0,5)) (b:=(-2,2)) (u:=(-2,4)) (t:=(-4,5)) (children:=[(-3,1),(-3,2),(-2,1),(-1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1546 room) (by decide : 4≤6)),⟨(bookNode100_1495 room),⟨(liftBudget (bookNode100_1510 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_1547 room) (by decide : 4≤6)),True.intro⟩⟩⟩⟩
theorem bookNode100_1549 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (0,5)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(0,5)) (b:=(-1,2)) (u:=(-2,4)) (t:=(0,5)) (children:=[(-2,1),(-2,2),(-1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1538 room) (by decide : 6≤7)),⟨(bookNode100_1548 room),⟨(liftBudget (bookNode100_1543 room) (by decide : 5≤7)),True.intro⟩⟩⟩
theorem bookNode100_1550 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,6)) (tr a (0,5)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=8) (w:=(0,6)) (q:=(0,5)) (b:=(-1,3)) (u:=(-1,5)) (t:=(0,5)) (children:=[(-2,2),(-1,2)])
    room (by decide) (by decide) ⟨(bookNode100_1545 room),⟨(bookNode100_1549 room),True.intro⟩⟩
theorem bookNode100_1580 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,6)) (tr a (0,5)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=1) (m:=false) (c:=⟨-5,5,6⟩) room (by decide) (by decide : 8≤9) (fun _ fit=>seat91_461 fit))
theorem bookNode100_1581 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,6)) (tr a (-2,5)) (tr a (0,4)) := by
  exact checkedMove91 (k:=9) (w:=(0,6)) (q:=(-2,5)) (b:=(0,4)) (u:=(0,6)) (t:=(0,5)) (children:=[(-1,3),(1,3)])
    room (by decide) (by decide) ⟨(bookNode100_1550 room),⟨(bookNode100_1580 room),True.intro⟩⟩
theorem bookNode100_1662 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,6)) (tr a (2,4)) (tr a (-1,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_2815 fit))
theorem bookNode100_1663 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-2,3)) (tr a (2,4)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=4) (w:=(-2,3)) (q:=(2,4)) (b:=(-3,0)) (u:=(-2,3)) (t:=(-4,4)) (children:=[(-3,1),(-2,0),(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_1491 room),⟨(liftBudget (bookNode100_806 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_807 room) (by decide : 3≤4)),True.intro⟩⟩⟩
theorem bookNode100_1664 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-2,3)) (tr a (2,4)) (tr a (-3,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-5,1,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_51 fit))
theorem bookNode100_1665 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 2 (tr a (-2,3)) (tr a (2,4)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=2) (d:=(-1)) (m:=false) (c:=⟨-1,3,4⟩) room (by decide) (by decide : 2≤2) (fun _ fit=>seat91_1172 fit))
theorem bookNode100_1666 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (2,4)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=5) (w:=(-1,4)) (q:=(2,4)) (b:=(-2,1)) (u:=(-2,3)) (t:=(2,4)) (children:=[(-3,0),(-3,1),(-1,0)])
    room (by decide) (by decide) ⟨(bookNode100_1663 room),⟨(liftBudget (bookNode100_1664 room) (by decide : 4≤5)),⟨(liftBudget (bookNode100_1665 room) (by decide : 2≤5)),True.intro⟩⟩⟩
theorem bookNode100_1667 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (-3,9)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-2)) (m:=true) (c:=⟨-4,1,9⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_1476 fit))
theorem bookNode100_1678 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (-3,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-3,3,8⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_337 fit))
theorem bookNode100_1679 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (-3,9)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=true) (c:=⟨-3,3,9⟩) room (by decide) (by decide : 5≤6) (fun _ fit=>seat93_1475 fit))
theorem bookNode100_1680 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (-3,9)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=5) (w:=(-1,4)) (q:=(-3,9)) (b:=(-1,2)) (u:=(-1,4)) (t:=(-3,2)) (children:=[(-1,1),(0,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_776 room) (by decide : 4≤5)),⟨(bookNode100_1678 room),True.intro⟩⟩
theorem bookNode100_1681 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,4)) (tr a (2,4)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=6) (w:=(-1,4)) (q:=(2,4)) (b:=(-2,2)) (u:=(-1,4)) (t:=(-3,9)) (children:=[(-2,1),(-1,1),(-1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1667 room) (by decide : 4≤6)),⟨(bookNode100_1679 room),⟨(bookNode100_1680 room),True.intro⟩⟩⟩
theorem bookNode100_1682 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (2,4)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(2,4)) (b:=(-1,2)) (u:=(-1,4)) (t:=(2,4)) (children:=[(-2,1),(-2,2),(0,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1666 room) (by decide : 6≤7)),⟨(bookNode100_1681 room),⟨(liftBudget (bookNode100_818 room) (by decide : 5≤7)),True.intro⟩⟩⟩
theorem bookNode100_1715 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-1,3)) (tr a (-4,3)) (tr a (-2,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=(-2)) (m:=true) (c:=⟨-1,2,4⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_8 fit))
theorem bookNode100_1716 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 3 (tr a (-1,3)) (tr a (-4,3)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=3) (d:=0) (m:=false) (c:=⟨-4,2,3⟩) room (by decide) (by decide : 3≤3) (fun _ fit=>seat91_967 fit))
theorem bookNode100_1721 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,3)) (tr a (-4,3)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-4,1,8⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat93_2759 fit))
theorem bookNode100_1724 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (1,3)) (tr a (-2,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-2)) (m:=true) (c:=⟨-6,2,5⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1620 fit))
theorem bookNode100_1728 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (1,3)) (tr a (-2,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-2)) (m:=true) (c:=⟨-5,2,4⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat96_234 fit))
theorem bookNode100_1729 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (-4,3)) (tr a (-3,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=(-3)) (m:=true) (c:=⟨-2,1,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_991 fit))
theorem bookNode100_1730 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (-4,3)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=4) (w:=(-1,4)) (q:=(-4,3)) (b:=(-1,1)) (u:=(-1,3)) (t:=(-4,3)) (children:=[(-2,0),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1715 room) (by decide : 3≤4)),⟨(liftBudget (bookNode100_1716 room) (by decide : 3≤4)),⟨(bookNode100_1721 room),True.intro⟩⟩⟩
theorem bookNode100_1731 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (-4,3)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=true) (c:=⟨-3,3,4⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat91_989 fit))
theorem bookNode100_1732 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,4)) (tr a (1,3)) (tr a (-2,2)) := by
  exact checkedMove91 (k:=5) (w:=(-1,4)) (q:=(1,3)) (b:=(-2,2)) (u:=(-1,4)) (t:=(-4,3)) (children:=[(-3,1),(-1,1),(-1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1729 room) (by decide : 4≤5)),⟨(bookNode100_1730 room),⟨(bookNode100_1731 room),True.intro⟩⟩⟩
theorem bookNode100_1733 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (1,3)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=4) (d:=0) (m:=false) (c:=⟨-2,1,4⟩) room (by decide) (by decide : 4≤4) (fun _ fit=>seat91_557 fit))
theorem bookNode100_1734 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (-1,5)) (tr a (1,3)) (tr a (-1,2)) := by
  exact checkedMove91 (k:=6) (w:=(-1,5)) (q:=(1,3)) (b:=(-1,2)) (u:=(-1,4)) (t:=(1,3)) (children:=[(-2,1),(-2,2),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_1728 room),⟨(bookNode100_1732 room),⟨(liftBudget (bookNode100_1733 room) (by decide : 4≤6)),True.intro⟩⟩⟩
theorem bookNode100_1735 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (-1,5)) (tr a (2,4)) (tr a (-1,3)) := by
  exact checkedMove91 (k:=7) (w:=(-1,5)) (q:=(2,4)) (b:=(-1,3)) (u:=(-1,5)) (t:=(1,3)) (children:=[(-2,2),(-1,2)])
    room (by decide) (by decide) ⟨(bookNode100_1724 room),⟨(bookNode100_1734 room),True.intro⟩⟩
theorem bookNode100_1736 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (-1,5)) (tr a (2,4)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=false) (c:=⟨-4,1,5⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_691 fit))
theorem bookNode100_1737 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (0,6)) (tr a (2,4)) (tr a (0,3)) := by
  exact checkedMove91 (k:=8) (w:=(0,6)) (q:=(2,4)) (b:=(0,3)) (u:=(-1,5)) (t:=(2,4)) (children:=[(-1,2),(-1,3),(1,2)])
    room (by decide) (by decide) ⟨(bookNode100_1682 room),⟨(bookNode100_1735 room),⟨(liftBudget (bookNode100_1736 room) (by decide : 6≤8)),True.intro⟩⟩⟩
theorem bookNode100_1738 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (0,6)) (tr a (2,1)) (tr a (0,4)) := by
  exact checkedMove91 (k:=9) (w:=(0,6)) (q:=(2,1)) (b:=(0,4)) (u:=(0,6)) (t:=(2,4)) (children:=[(-1,3),(0,3)])
    room (by decide) (by decide) ⟨(bookNode100_1662 room),⟨(bookNode100_1737 room),True.intro⟩⟩
theorem bookNode100_1741 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (0,6)) (tr a (2,1)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=false) (c:=⟨-4,2,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat94_10 fit))
theorem bookNode100_1742 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 13 (tr a (0,6)) (tr a (-2,5)) (tr a (1,4)) := by
  exact checkedMove91 (k:=12) (w:=(0,6)) (q:=(-2,5)) (b:=(1,4)) (u:=(0,6)) (t:=(2,1)) (children:=[(0,4),(1,3)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1738 room) (by decide : 10≤12)),⟨(liftBudget (bookNode100_1741 room) (by decide : 8≤12)),True.intro⟩⟩
theorem bookNode100_1743 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,6)) (tr a (-2,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-5,3,9⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1069 fit))
theorem bookNode100_1744 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,6)) (tr a (-2,5)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=7) (w:=(1,6)) (q:=(-2,5)) (b:=(-1,0)) (u:=(1,6)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_1743 room),True.intro⟩
theorem bookNode100_1745 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,6)) (tr a (-3,2)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-6,3,9⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_726 fit))
theorem bookNode100_1746 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,6)) (tr a (1,2)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=7) (w:=(1,6)) (q:=(1,2)) (b:=(-2,0)) (u:=(1,6)) (t:=(-3,2)) (children:=[(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_1745 room),True.intro⟩
theorem bookNode100_1747 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 4 (tr a (-1,4)) (tr a (-4,2)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=3) (w:=(-1,4)) (q:=(-4,2)) (b:=(-3,0)) (u:=(-2,3)) (t:=(-4,2)) (children:=[(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_683 room),True.intro⟩
theorem bookNode100_1748 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (-4,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=true) (c:=⟨-4,3,4⟩) room (by decide) (by decide : 4≤5) (fun _ fit=>seat93_116 fit))
theorem bookNode100_1749 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (-4,2)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=true) (c:=⟨-3,3,8⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_206 fit))
theorem bookNode100_1750 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-4,2)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=5) (w:=(0,5)) (q:=(-4,2)) (b:=(-2,1)) (u:=(-1,4)) (t:=(-4,2)) (children:=[(-3,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1747 room) (by decide : 4≤5)),⟨(bookNode100_1748 room),⟨(bookNode100_1749 room),True.intro⟩⟩⟩
theorem bookNode100_1751 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,6)) (tr a (-4,2)) (tr a (-3,0)) := by
  exact checkedMove91 (k:=6) (w:=(1,6)) (q:=(-4,2)) (b:=(-3,0)) (u:=(0,5)) (t:=(-4,2)) (children:=[(-2,1)])
    room (by decide) (by decide) ⟨(bookNode100_1750 room),True.intro⟩
theorem bookNode100_1753 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,6)) (tr a (-4,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 6≤7) (fun _ fit=>seat93_1180 fit))
theorem bookNode100_1754 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (0,5)) (tr a (-4,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=(-1)) (m:=true) (c:=⟨-5,3,5⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_723 fit))
theorem bookNode100_1755 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-4,2)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-5,4,5⟩) room (by decide) (by decide : 5≤6) (fun _ fit=>seat93_722 fit))
theorem bookNode100_1773 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (-4,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-4,4,10⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1119 fit))
theorem bookNode100_1774 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,6)) (tr a (-4,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=6) (w:=(1,6)) (q:=(-4,2)) (b:=(-1,1)) (u:=(0,5)) (t:=(-4,2)) (children:=[(-2,1),(-1,0),(0,0),(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_1750 room),⟨(liftBudget (bookNode100_1754 room) (by decide : 5≤6)),⟨(bookNode100_1755 room),⟨(bookNode100_1773 room),True.intro⟩⟩⟩⟩
theorem bookNode100_1775 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,6)) (tr a (1,2)) (tr a (-2,1)) := by
  exact checkedMove91 (k:=7) (w:=(1,6)) (q:=(1,2)) (b:=(-2,1)) (u:=(1,6)) (t:=(-4,2)) (children:=[(-3,0),(-1,0),(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_1751 room),⟨(bookNode100_1753 room),⟨(bookNode100_1774 room),True.intro⟩⟩⟩
theorem bookNode100_1776 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (1,2)) (tr a (-2,0)) := by
  exact checkedMove91 (k:=4) (w:=(-1,4)) (q:=(1,2)) (b:=(-2,0)) (u:=(-1,4)) (t:=(-3,2)) (children:=[(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_776 room),True.intro⟩
theorem bookNode100_1777 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (-1,4)) (tr a (1,2)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=false) (c:=⟨-4,2,4⟩) room (by decide) (by decide : 4≤5) (fun _ fit=>seat93_338 fit))
theorem bookNode100_1778 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (0,5)) (tr a (1,2)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=5) (w:=(0,5)) (q:=(1,2)) (b:=(-1,1)) (u:=(-1,4)) (t:=(1,2)) (children:=[(-2,0),(-2,1),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_1776 room),⟨(bookNode100_719 room),⟨(bookNode100_1777 room),True.intro⟩⟩⟩
theorem bookNode100_1779 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,6)) (tr a (1,2)) (tr a (0,0)) := by
  exact checkedMove91 (k:=6) (w:=(1,6)) (q:=(1,2)) (b:=(0,0)) (u:=(0,5)) (t:=(1,2)) (children:=[(-1,1)])
    room (by decide) (by decide) ⟨(bookNode100_1778 room),True.intro⟩
theorem bookNode100_1780 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,6)) (tr a (-2,5)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=8) (w:=(1,6)) (q:=(-2,5)) (b:=(-1,1)) (u:=(1,6)) (t:=(1,2)) (children:=[(-2,0),(-2,1),(0,0)])
    room (by decide) (by decide) ⟨(bookNode100_1746 room),⟨(bookNode100_1775 room),⟨(liftBudget (bookNode100_1779 room) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem bookNode100_1781 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,6)) (tr a (-2,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤7) (fun _ fit=>seat93_1115 fit))
theorem bookNode100_1791 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (1,6)) (tr a (-2,2)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=true) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1064 fit))
theorem bookNode100_1792 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,6)) (tr a (-2,2)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=true) (c:=⟨-5,4,10⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1114 fit))
theorem bookNode100_1793 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,6)) (tr a (-2,5)) (tr a (0,1)) := by
  exact checkedMove91 (k:=8) (w:=(1,6)) (q:=(-2,5)) (b:=(0,1)) (u:=(1,6)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1781 room) (by decide : 7≤8)),⟨(liftBudget (bookNode100_1791 room) (by decide : 6≤8)),⟨(liftBudget (bookNode100_1792 room) (by decide : 7≤8)),True.intro⟩⟩⟩
theorem bookNode100_1794 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (1,6)) (tr a (-2,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=true) (c:=⟨-5,2,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_699 fit))
theorem bookNode100_1803 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (1,6)) (tr a (-2,1)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=2) (m:=false) (c:=⟨-4,5,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_698 fit))
theorem bookNode100_1804 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,6)) (tr a (-2,5)) (tr a (1,0)) := by
  exact checkedMove91 (k:=7) (w:=(1,6)) (q:=(-2,5)) (b:=(1,0)) (u:=(1,6)) (t:=(-2,1)) (children:=[(0,0),(2,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1794 room) (by decide : 5≤7)),⟨(liftBudget (bookNode100_1803 room) (by decide : 5≤7)),True.intro⟩⟩
theorem bookNode100_1851 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 15 (tr a (1,6)) (tr a (-2,5)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=15) (d:=1) (m:=true) (c:=⟨-6,5,6⟩) room (by decide) (by decide : 9≤15) (fun _ fit=>seat96_1380 fit))
theorem bookNode100_1855 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (1,6)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_679 fit))
theorem bookNode100_1865 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,6)) (tr a (-2,4)) (tr a (0,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=0) (m:=true) (c:=⟨-7,4,9⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat91_1194 fit))
theorem bookNode100_1866 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,6)) (tr a (-2,5)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 8≤9) (fun _ fit=>seat96_1392 fit))
theorem bookNode100_1867 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (1,6)) (tr a (-2,5)) (tr a (0,0)) := by
  exact checkedMove91 (k:=5) (w:=(1,6)) (q:=(-2,5)) (b:=(0,0)) (u:=(1,6)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(bookNode100_1855 room),True.intro⟩
theorem bookNode100_1868 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (1,6)) (tr a (-2,3)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1046 fit))
theorem bookNode100_1923 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,6)) (tr a (-2,3)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-6,4,10⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1016 fit))
theorem bookNode100_1942 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,6)) (tr a (-2,3)) (tr a (1,2)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-5,5,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_1008 fit))
theorem bookNode100_1943 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,6)) (tr a (-2,5)) (tr a (0,2)) := by
  exact checkedMove91 (k:=8) (w:=(1,6)) (q:=(-2,5)) (b:=(0,2)) (u:=(1,6)) (t:=(-2,3)) (children:=[(-1,1),(1,1),(1,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_1868 room) (by decide : 7≤8)),⟨(bookNode100_1923 room),⟨(bookNode100_1942 room),True.intro⟩⟩⟩
theorem bookNode100_1944 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,6)) (tr a (-2,5)) (tr a (-1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-4,2,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat93_278 fit))
theorem bookNode100_2068 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,6)) (tr a (-2,5)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-5,5,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_276 fit))
theorem bookNode100_2118 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (1,6)) (tr a (-2,4)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=1) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat91_1902 fit))
theorem bookNode100_2119 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,6)) (tr a (-2,5)) (tr a (0,4)) := by
  exact checkedMove91 (k:=8) (w:=(1,6)) (q:=(-2,5)) (b:=(0,4)) (u:=(1,6)) (t:=(-2,4)) (children:=[(0,3),(1,3)])
    room (by decide) (by decide) ⟨(bookNode100_1865 room),⟨(bookNode100_2118 room),True.intro⟩⟩
theorem bookNode100_2120 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (1,6)) (tr a (-2,5)) (tr a (1,4)) := by
  simpa [place91] using (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-5,5,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_277 fit))
theorem bookNode100_2123 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (2,6)) (tr a (-2,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-6,3,9⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_726 fit))
theorem bookNode100_2124 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,6)) (tr a (-2,5)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=8) (w:=(2,6)) (q:=(-2,5)) (b:=(-1,0)) (u:=(2,6)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2123 room) (by decide : 7≤8)),True.intro⟩
theorem bookNode100_2132 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (2,6)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_675 fit))
theorem bookNode100_2135 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (2,6)) (tr a (-2,5)) (tr a (-1,1)) := by
  simpa [place91] using (link91 (k:=10) (d:=(-1)) (m:=true) (c:=⟨-6,1,6⟩) room (by decide) (by decide : 8≤10) (fun _ fit=>seat92_286 fit))
theorem bookNode100_2142 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (2,6)) (tr a (-2,5)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=11) (d:=0) (m:=true) (c:=⟨-8,2,9⟩) room (by decide) (by decide : 9≤11) (fun _ fit=>seat92_285 fit))
theorem bookNode100_2143 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (2,6)) (tr a (-2,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=true) (c:=⟨-5,2,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_994 fit))
theorem bookNode100_2144 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (2,6)) (tr a (-2,1)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=2) (m:=true) (c:=⟨-5,4,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_993 fit))
theorem bookNode100_2145 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (2,6)) (tr a (-2,5)) (tr a (1,0)) := by
  exact checkedMove91 (k:=6) (w:=(2,6)) (q:=(-2,5)) (b:=(1,0)) (u:=(2,6)) (t:=(-2,1)) (children:=[(0,0),(2,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2143 room) (by decide : 5≤6)),⟨(liftBudget (bookNode100_2144 room) (by decide : 5≤6)),True.intro⟩⟩
theorem bookNode100_2207 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (2,6)) (tr a (-2,5)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=11) (d:=1) (m:=true) (c:=⟨-7,3,6⟩) room (by decide) (by decide : 8≤11) (fun _ fit=>seat92_294 fit))
theorem bookNode100_2211 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,6)) (tr a (-2,5)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=(-1)) (m:=true) (c:=⟨-6,1,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat92_234 fit))
theorem bookNode100_2212 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,6)) (tr a (-2,5)) (tr a (0,0)) := by
  exact checkedMove91 (k:=7) (w:=(2,6)) (q:=(-2,5)) (b:=(0,0)) (u:=(2,6)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2132 room) (by decide : 5≤7)),True.intro⟩
theorem bookNode100_2234 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,6)) (tr a (-2,5)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-8,2,9⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat92_232 fit))
theorem bookNode100_2237 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (2,6)) (tr a (-2,5)) (tr a (-1,3)) := by
  simpa [place91] using (link91 (k:=8) (d:=(-1)) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 8≤8) (fun _ fit=>seat91_473 fit))
theorem bookNode100_2338 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,6)) (tr a (-2,5)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-7,5,8⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat91_467 fit))
theorem bookNode100_2343 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,6)) (tr a (-2,5)) (tr a (0,4)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-6,4,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat91_2161 fit))
theorem bookNode100_2348 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (2,6)) (tr a (-2,5)) (tr a (1,4)) := by
  simpa [place91] using (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-7,5,8⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat91_470 fit))
theorem bookNode100_2353 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,6)) (tr a (-2,2)) (tr a (0,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-6,3,9⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1190 fit))
theorem bookNode100_2354 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,6)) (tr a (-2,5)) (tr a (-1,0)) := by
  exact checkedMove91 (k:=7) (w:=(3,6)) (q:=(-2,5)) (b:=(-1,0)) (u:=(3,6)) (t:=(-2,2)) (children:=[(0,1)])
    room (by decide) (by decide) ⟨(bookNode100_2353 room),True.intro⟩
theorem bookNode100_2359 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (3,6)) (tr a (-2,1)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=1) (m:=true) (c:=⟨-5,3,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_686 fit))
theorem bookNode100_2361 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,6)) (tr a (-2,3)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=7) (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 6≤7) (fun _ fit=>seat93_1279 fit))
theorem bookNode100_2362 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (3,6)) (tr a (-2,3)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=0) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1276 fit))
theorem bookNode100_2369 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,6)) (tr a (-2,3)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=7) (d:=0) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1274 fit))
theorem bookNode100_2370 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 11 (tr a (3,6)) (tr a (-2,5)) (tr a (-1,1)) := by
  exact checkedMove91 (k:=10) (w:=(3,6)) (q:=(-2,5)) (b:=(-1,1)) (u:=(3,6)) (t:=(-2,3)) (children:=[(-1,0),(0,0),(0,2)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2361 room) (by decide : 7≤10)),⟨(liftBudget (bookNode100_2362 room) (by decide : 6≤10)),⟨(liftBudget (bookNode100_2369 room) (by decide : 7≤10)),True.intro⟩⟩⟩
theorem bookNode100_2374 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (3,6)) (tr a (-2,2)) (tr a (-1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=(-1)) (m:=true) (c:=⟨-6,2,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1184 fit))
theorem bookNode100_2376 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 6 (tr a (3,6)) (tr a (-2,2)) (tr a (1,0)) := by
  simpa [place91] using (link91 (k:=6) (d:=1) (m:=true) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 6≤6) (fun _ fit=>seat93_1180 fit))
theorem bookNode100_2387 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 7 (tr a (3,6)) (tr a (-2,2)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=7) (d:=1) (m:=true) (c:=⟨-6,4,10⟩) room (by decide) (by decide : 7≤7) (fun _ fit=>seat93_1181 fit))
theorem bookNode100_2388 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 13 (tr a (3,6)) (tr a (-2,5)) (tr a (0,1)) := by
  exact checkedMove91 (k:=12) (w:=(3,6)) (q:=(-2,5)) (b:=(0,1)) (u:=(3,6)) (t:=(-2,2)) (children:=[(-1,0),(1,0),(1,1)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2374 room) (by decide : 6≤12)),⟨(liftBudget (bookNode100_2376 room) (by decide : 6≤12)),⟨(liftBudget (bookNode100_2387 room) (by decide : 7≤12)),True.intro⟩⟩⟩
theorem bookNode100_2389 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (3,6)) (tr a (-2,1)) (tr a (0,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=0) (m:=true) (c:=⟨-5,2,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_734 fit))
theorem bookNode100_2390 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 5 (tr a (3,6)) (tr a (-2,1)) (tr a (2,0)) := by
  simpa [place91] using (link91 (k:=5) (d:=2) (m:=true) (c:=⟨-5,4,6⟩) room (by decide) (by decide : 5≤5) (fun _ fit=>seat93_733 fit))
theorem bookNode100_2391 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 8 (tr a (3,6)) (tr a (-2,5)) (tr a (1,0)) := by
  exact checkedMove91 (k:=7) (w:=(3,6)) (q:=(-2,5)) (b:=(1,0)) (u:=(3,6)) (t:=(-2,1)) (children:=[(0,0),(2,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2389 room) (by decide : 5≤7)),⟨(liftBudget (bookNode100_2390 room) (by decide : 5≤7)),True.intro⟩⟩
theorem bookNode100_2396 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,6)) (tr a (-2,5)) (tr a (1,1)) := by
  simpa [place91] using (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-7,5,6⟩) room (by decide) (by decide : 8≤9) (fun _ fit=>seat96_869 fit))
theorem bookNode100_2403 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,6)) (tr a (-2,5)) (tr a (-1,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=(-1)) (m:=true) (c:=⟨-6,3,6⟩) room (by decide) (by decide : 8≤9) (fun _ fit=>seat96_780 fit))
theorem bookNode100_2404 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 10 (tr a (3,6)) (tr a (-2,5)) (tr a (0,0)) := by
  exact checkedMove91 (k:=9) (w:=(3,6)) (q:=(-2,5)) (b:=(0,0)) (u:=(3,6)) (t:=(-2,1)) (children:=[(1,0)])
    room (by decide) (by decide) ⟨(liftBudget (bookNode100_2359 room) (by decide : 5≤9)),True.intro⟩
theorem bookNode100_2427 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,6)) (tr a (-2,5)) (tr a (0,2)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-7,2,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat96_765 fit))
theorem bookNode100_2435 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,6)) (tr a (-2,5)) (tr a (-1,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=(-1)) (m:=true) (c:=⟨-5,1,6⟩) room (by decide) (by decide : 8≤9) (fun _ fit=>seat93_134 fit))
theorem bookNode100_2446 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,6)) (tr a (-2,5)) (tr a (1,3)) := by
  simpa [place91] using (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-6,5,9⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_127 fit))
theorem bookNode100_2447 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,6)) (tr a (-2,5)) (tr a (0,4)) := by
  simpa [place91] using (link91 (k:=9) (d:=0) (m:=true) (c:=⟨-5,2,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_1271 fit))
theorem bookNode100_2453 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-4,8,14⟩) : Win n 9 (tr a (3,6)) (tr a (-2,5)) (tr a (1,4)) := by
  simpa [place91] using (link91 (k:=9) (d:=1) (m:=true) (c:=⟨-7,3,6⟩) room (by decide) (by decide : 9≤9) (fun _ fit=>seat93_128 fit))

#print axioms bookNode100_2453
end OMA.S_oeis_a225551.SolUpper100

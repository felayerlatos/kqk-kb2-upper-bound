import U107TinyData14_04
import U107TinyData14_15
import U107TinyData14_16
import U107TinyData14_17
import U107TinyData14_18
import U107TinyData14_22
import U107TinyData14_23
import U107TinyData14_24
import U107TinyData14_25
import U91Base
import U93Rows1400
import U93Rows1401
import U93Rows1402

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1426 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (1,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5069 g))

theorem tinyNode107_14_1427 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (1,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(1,4))
    (children:=[(-1,1),(-1,3),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_740 room) (by decide)), tinyNode107_14_1085 room, (liftBudget (tinyNode107_14_741 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1428 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (1,10)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(1,4))
    (children:=[(-2,2),(-2,3),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1083 room, tinyNode107_14_1084 room, tinyNode107_14_1086 room, True.intro⟩

theorem tinyNode107_14_1429 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (1,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(1,4))
    (children:=[(-1,1),(-1,3),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_740 room) (by decide)), tinyNode107_14_1085 room, (liftBudget (tinyNode107_14_741 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1430 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (2,6)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5135 g))

theorem tinyNode107_14_1431 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (2,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(2,4))
    (children:=[(-1,2),(-1,3),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1097 room, tinyNode107_14_1098 room, tinyNode107_14_1100 room, True.intro⟩

theorem tinyNode107_14_1432 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (3,4)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(-4,4))
    (children:=[(-3,1),(-3,2),(-2,1),(-2,3),(-1,2),(-1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_727 room) (by decide)), tinyNode107_14_1062 room, (liftBudget (tinyNode107_14_728 room) (by decide)), tinyNode107_14_1063 room, tinyNode107_14_1064 room, tinyNode107_14_1065 room, True.intro⟩

theorem tinyNode107_14_1433 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (3,4)) (tr a (-2,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(-4,4))
    (children:=[(-3,2),(-1,2),(-1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1062 room, tinyNode107_14_1064 room, tinyNode107_14_1065 room, True.intro⟩

theorem tinyNode107_14_1434 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (3,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5412 g))

theorem tinyNode107_14_1435 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (3,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5422 g))

theorem tinyNode107_14_1436 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (3,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5156 g))

theorem tinyNode107_14_1437 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (3,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5157 g))

theorem tinyNode107_14_1438 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (3,5)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5423 g))

theorem tinyNode107_14_1439 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (3,6)) (tr a (2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=2) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5107 g))

theorem tinyNode107_14_1440 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (4,6)) (tr a (2,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=2) (m:=false) (c:=⟨-13,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5479 g))

theorem tinyNode107_14_1441 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (4,6)) (tr a (2,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=2) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5477 g))

theorem tinyNode107_14_1442 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (4,6)) (tr a (3,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=3) (m:=false) (c:=⟨-13,6,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5485 g))

theorem tinyNode107_14_1443 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,10)) (tr a (4,6)) (tr a (3,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=3) (m:=false) (c:=⟨-12,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5171 g))

theorem tinyNode107_14_1444 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,11)) (tr a (1,4)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(-2,10)) (t:=(1,4))
    (children:=[(-2,2),(-2,3),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1023 room, tinyNode107_14_1024 room, tinyNode107_14_1026 room, True.intro⟩

theorem tinyNode107_14_1445 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,11)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=13) (u:=(-2,10)) (t:=(1,4))
    (children:=[(-1,0),(-1,1),(0,0),(0,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_226 room) (by decide)), (liftBudget (tinyNode107_14_694 room) (by decide)), (liftBudget (tinyNode107_14_695 room) (by decide)), tinyNode107_14_1026 room, True.intro⟩

theorem tinyNode107_14_1446 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,11)) (tr a (1,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=13) (u:=(-1,11)) (t:=(1,3))
    (children:=[(-1,0),(-1,2),(0,0)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1113 room, tinyNode107_14_1114 room, tinyNode107_14_1115 room, True.intro⟩

theorem tinyNode107_14_1447 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,11)) (tr a (2,4)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=13) (u:=(-2,10)) (t:=(2,4))
    (children:=[(-2,1),(-2,2),(-2,3),(-1,3),(0,1),(0,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_701 room) (by decide)), tinyNode107_14_1033 room, tinyNode107_14_1034 room, tinyNode107_14_1035 room, (liftBudget (tinyNode107_14_702 room) (by decide)), tinyNode107_14_1036 room, True.intro⟩

theorem tinyNode107_14_1448 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,11)) (tr a (2,4)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(2,4))
    (children:=[(-2,2),(-2,3),(-1,2),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1095 room, tinyNode107_14_1096 room, tinyNode107_14_1097 room, tinyNode107_14_1099 room, True.intro⟩

theorem tinyNode107_14_1449 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,11)) (tr a (2,4)) (tr a (1,2)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(2,4))
    (children:=[(0,1),(0,3),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_750 room) (by decide)), tinyNode107_14_1099 room, (liftBudget (tinyNode107_14_752 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1450 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,11)) (tr a (2,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(-1,11)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1118 room, tinyNode107_14_1119 room, tinyNode107_14_1120 room, True.intro⟩

theorem tinyNode107_14_1451 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,11)) (tr a (3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-12,8,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5386 g))

theorem tinyNode107_14_1452 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,11)) (tr a (3,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5396 g))

theorem tinyNode107_14_1453 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (-1,11)) (tr a (3,4)) (tr a (2,2)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=2) (m:=false) (c:=⟨-13,6,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5410 g))

theorem tinyNode107_14_1454 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,9)) (tr a (-2,6)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4793 g))

theorem tinyNode107_14_1455 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,9)) (tr a (-2,6)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4794 g))

theorem tinyNode107_14_1456 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,9)) (tr a (0,8)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-6,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_2827 g))

theorem tinyNode107_14_1457 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,9)) (tr a (0,8)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-6,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_2827 g))

theorem tinyNode107_14_1458 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,9)) (tr a (1,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(-2,5))
    (children:=[(-1,3),(1,3),(1,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_792 room) (by decide)), tinyNode107_14_1129 room, tinyNode107_14_1130 room, True.intro⟩

theorem tinyNode107_14_1459 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,9)) (tr a (1,8)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(-1,8)) (t:=(1,8))
    (children:=[(-1,5),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1046 room, (liftBudget (tinyNode107_14_706 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1460 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,9)) (tr a (1,9)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(-3,5))
    (children:=[(-2,3),(0,3),(0,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_789 room) (by decide)), tinyNode107_14_1127 room, tinyNode107_14_1128 room, True.intro⟩

theorem tinyNode107_14_1461 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,9)) (tr a (2,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4793 g))

theorem tinyNode107_14_1462 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,9)) (tr a (2,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4794 g))

theorem tinyNode107_14_1463 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,9)) (tr a (3,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3022 g))

theorem tinyNode107_14_1464 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,9)) (tr a (3,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3023 g))

theorem tinyNode107_14_1465 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,9)) (tr a (3,7)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3104 g))

theorem tinyNode107_14_1466 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,9)) (tr a (3,7)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-9,7,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3105 g))

theorem tinyNode107_14_1467 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,9)) (tr a (3,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(3,5))
    (children:=[(-1,3),(-1,4),(0,3),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1147 room, tinyNode107_14_1148 room, tinyNode107_14_1149 room, (liftBudget (tinyNode107_14_822 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1468 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (-3,4)) (tr a (2,2)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(3,4))
    (children:=[(1,1),(1,3),(2,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_855 room) (by decide)), tinyNode107_14_1184 room, (liftBudget (tinyNode107_14_856 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1469 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (-3,4)) (tr a (2,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(0,4))
    (children:=[(1,2),(3,2),(3,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1169 room, tinyNode107_14_1170 room, tinyNode107_14_1171 room, True.intro⟩

theorem tinyNode107_14_1470 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (-3,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5135 g))

theorem tinyNode107_14_1471 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (-2,5)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-8,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5130 g))

#print axioms tinyNode107_14_1471
end OMA.S_oeis_a225551.SolUpper107

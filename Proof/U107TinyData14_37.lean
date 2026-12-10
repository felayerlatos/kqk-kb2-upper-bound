import U107TinyData14_06
import U107TinyData14_10
import U107TinyData14_16
import U107TinyData14_22
import U107TinyData14_23
import U107TinyData14_24
import U107TinyData14_25
import U107TinyData14_27
import U107TinyData14_30
import U107TinyData14_31
import U107TinyData14_32
import U107TinyData14_33
import U91Base
import U93Rows1500
import U93Rows1501
import U93Rows1502

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1702 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,9)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(0,9)) (t:=(0,8))
    (children:=[(-1,6),(1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1456 room, tinyNode107_14_1457 room, True.intro⟩

theorem tinyNode107_14_1703 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,9)) (tr a (3,8)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2838 g))

theorem tinyNode107_14_1704 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,9)) (tr a (3,8)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-9,9,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_2839 g))

theorem tinyNode107_14_1705 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (-3,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5133 g))

theorem tinyNode107_14_1706 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (-3,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5134 g))

theorem tinyNode107_14_1707 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (-3,7)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3156 g))

theorem tinyNode107_14_1708 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (-3,7)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3151 g))

theorem tinyNode107_14_1709 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (-3,7)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3152 g))

theorem tinyNode107_14_1710 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (-2,6)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=false) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5064 g))

theorem tinyNode107_14_1711 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (-2,6)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=false) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5065 g))

theorem tinyNode107_14_1712 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (-2,6)) (tr a (2,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=2) (m:=false) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6024 g))

theorem tinyNode107_14_1713 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (-2,6)) (tr a (2,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=2) (m:=false) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6027 g))

theorem tinyNode107_14_1714 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (1,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(0,10)) (t:=(1,5))
    (children:=[(-1,2),(-1,4),(0,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1172 room) (by decide)), tinyNode107_14_1479 room, (liftBudget (tinyNode107_14_1173 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1715 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (2,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=true) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6024 g))

theorem tinyNode107_14_1716 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (2,6)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=true) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6027 g))

theorem tinyNode107_14_1717 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (2,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5064 g))

theorem tinyNode107_14_1718 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (2,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-9,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5065 g))

theorem tinyNode107_14_1719 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (2,7)) (tr a (1,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(2,7))
    (children:=[(0,4),(0,6),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1392 room, tinyNode107_14_1393 room, (liftBudget (tinyNode107_14_1057 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1720 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (2,8)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5192 g))

theorem tinyNode107_14_1721 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (2,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(0,10)) (t:=(-2,5))
    (children:=[(-1,3),(1,3),(1,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1168 room) (by decide)), tinyNode107_14_1471 room, tinyNode107_14_1472 room, True.intro⟩

theorem tinyNode107_14_1722 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (3,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5133 g))

theorem tinyNode107_14_1723 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (3,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5134 g))

theorem tinyNode107_14_1724 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (3,7)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=14) (u:=(0,10)) (t:=(1,5))
    (children:=[(-2,3),(-2,4),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1477 room, tinyNode107_14_1478 room, (liftBudget (tinyNode107_14_1174 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1725 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (3,7)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3152 g))

theorem tinyNode107_14_1726 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (3,7)) (tr a (1,4)) := by
  apply checkedMove91 (k:=14) (u:=(0,10)) (t:=(3,5))
    (children:=[(0,3),(0,4),(2,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1486 room, tinyNode107_14_1487 room, (liftBudget (tinyNode107_14_1186 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1727 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,10)) (tr a (3,7)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=false) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_6030 g))

theorem tinyNode107_14_1728 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (-4,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=14) (u:=(0,11)) (t:=(-1,4))
    (children:=[(0,1),(1,1),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1494 room, tinyNode107_14_1495 room, tinyNode107_14_1496 room, True.intro⟩

theorem tinyNode107_14_1729 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (-4,4)) (tr a (1,2)) := by
  apply checkedMove91 (k:=14) (u:=(0,11)) (t:=(2,4))
    (children:=[(0,1),(0,3),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1194 room) (by decide)), tinyNode107_14_1502 room, tinyNode107_14_1503 room, True.intro⟩

theorem tinyNode107_14_1730 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (-4,4)) (tr a (1,3)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(-4,4))
    (children:=[(0,2),(0,3),(1,2),(2,2),(2,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1066 room) (by decide)), (liftBudget (tinyNode107_14_1067 room) (by decide)), tinyNode107_14_1405 room, tinyNode107_14_1406 room, tinyNode107_14_1407 room, True.intro⟩

theorem tinyNode107_14_1731 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (-3,4)) (tr a (1,2)) := by
  apply checkedMove91 (k:=14) (u:=(0,11)) (t:=(2,4))
    (children:=[(0,1),(0,3),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1194 room) (by decide)), tinyNode107_14_1502 room, tinyNode107_14_1503 room, True.intro⟩

theorem tinyNode107_14_1732 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (-3,4)) (tr a (1,3)) := by
  apply checkedMove91 (k:=14) (u:=(0,10)) (t:=(-3,4))
    (children:=[(0,2),(0,3),(1,2),(2,2),(2,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1159 room) (by decide)), (liftBudget (tinyNode107_14_1160 room) (by decide)), (liftBudget (tinyNode107_14_1162 room) (by decide)), tinyNode107_14_1468 room, tinyNode107_14_1469 room, True.intro⟩

theorem tinyNode107_14_1733 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (-2,5)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(-2,5))
    (children:=[(-1,2),(0,2),(0,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1074 room) (by decide)), (liftBudget (tinyNode107_14_1076 room) (by decide)), tinyNode107_14_1413 room, True.intro⟩

theorem tinyNode107_14_1734 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (-2,5)) (tr a (1,3)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(-2,5))
    (children:=[(0,2),(0,4),(1,4),(2,2),(2,3),(2,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1076 room) (by decide)), tinyNode107_14_1413 room, tinyNode107_14_1415 room, tinyNode107_14_1416 room, tinyNode107_14_1417 room, tinyNode107_14_1418 room, True.intro⟩

theorem tinyNode107_14_1735 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (-2,5)) (tr a (1,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(-2,5))
    (children:=[(0,4),(1,3),(2,3),(2,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1413 room, tinyNode107_14_1414 room, tinyNode107_14_1417 room, tinyNode107_14_1418 room, True.intro⟩

theorem tinyNode107_14_1736 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (1,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=14) (u:=(0,11)) (t:=(1,4))
    (children:=[(-1,1),(-1,3),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1497 room, tinyNode107_14_1498 room, tinyNode107_14_1499 room, True.intro⟩

theorem tinyNode107_14_1737 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (2,5)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=14) (u:=(1,10)) (t:=(2,5))
    (children:=[(-2,2),(-2,3),(-2,4),(-1,4),(0,2),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1529 room, tinyNode107_14_1530 room, tinyNode107_14_1531 room, tinyNode107_14_1533 room, (liftBudget (tinyNode107_14_1246 room) (by decide)), tinyNode107_14_1534 room, True.intro⟩

theorem tinyNode107_14_1738 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (2,5)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=14) (u:=(1,10)) (t:=(2,5))
    (children:=[(-2,3),(-2,4),(-1,3),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1530 room, tinyNode107_14_1531 room, tinyNode107_14_1532 room, tinyNode107_14_1534 room, True.intro⟩

theorem tinyNode107_14_1739 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (2,5)) (tr a (1,3)) := by
  apply checkedMove91 (k:=14) (u:=(1,10)) (t:=(2,5))
    (children:=[(0,2),(0,4),(1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1246 room) (by decide)), tinyNode107_14_1534 room, (liftBudget (tinyNode107_14_1247 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1740 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (3,4)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(3,4))
    (children:=[(-2,0),(-2,1),(-2,2),(-1,2),(0,0),(0,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_483 room) (by decide)), (liftBudget (tinyNode107_14_1102 room) (by decide)), tinyNode107_14_1432 room, (liftBudget (tinyNode107_14_1103 room) (by decide)), (liftBudget (tinyNode107_14_277 room) (by decide)), (liftBudget (tinyNode107_14_1105 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1741 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (3,4)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(3,4))
    (children:=[(-2,1),(-2,2),(-2,3),(-1,1),(-1,3),(0,2),(0,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1102 room) (by decide)), tinyNode107_14_1432 room, tinyNode107_14_1433 room, (liftBudget (tinyNode107_14_760 room) (by decide)), (liftBudget (tinyNode107_14_1104 room) (by decide)), (liftBudget (tinyNode107_14_1105 room) (by decide)), (liftBudget (tinyNode107_14_1106 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1742 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (0,11)) (tr a (3,4)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(3,4))
    (children:=[(-2,2),(-2,3),(-1,2),(0,2),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1432 room, tinyNode107_14_1433 room, (liftBudget (tinyNode107_14_1103 room) (by decide)), (liftBudget (tinyNode107_14_1105 room) (by decide)), (liftBudget (tinyNode107_14_1106 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1743 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,9)) (tr a (-4,8)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_1646 g))

theorem tinyNode107_14_1744 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,9)) (tr a (-4,8)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-10,6,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_1648 g))

theorem tinyNode107_14_1745 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,9)) (tr a (-4,8)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3042 g))

theorem tinyNode107_14_1746 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,9)) (tr a (-4,8)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3034 g))

theorem tinyNode107_14_1747 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (1,9)) (tr a (-4,8)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=true) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3030 g))

#print axioms tinyNode107_14_1747
end OMA.S_oeis_a225551.SolUpper107

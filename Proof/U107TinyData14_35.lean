import U107TinyData14_21
import U107TinyData14_22
import U107TinyData14_23
import U107TinyData14_28
import U107TinyData14_29
import U107TinyData14_30
import U107TinyData14_31
import U91Base
import U92Plan08
import U93Rows1500
import U93Rows1501

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1610 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (1,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(1,7))
    (children:=[(-1,4),(-1,6),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1334 room, tinyNode107_14_1335 room, (liftBudget (tinyNode107_14_1007 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1611 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (2,8)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4832 g))

theorem tinyNode107_14_1612 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (2,8)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=false) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2828 g))

theorem tinyNode107_14_1613 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (2,8)) (tr a (-2,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=false) (c:=⟨-9,9,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_2829 g))

theorem tinyNode107_14_1614 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (2,8)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-10,7,11⟩)
      room (by decide) (by decide) (fun _ g => seat93_3112 g))

theorem tinyNode107_14_1615 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (2,8)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-9,6,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_2836 g))

theorem tinyNode107_14_1616 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (2,9)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=false) (c:=⟨-10,6,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_4840 g))

theorem tinyNode107_14_1617 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (2,10)) (tr a (-2,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(2,6))
    (children:=[(-3,4),(-3,5),(-2,4),(-1,4),(-1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1344 room, tinyNode107_14_1345 room, tinyNode107_14_1346 room, (liftBudget (tinyNode107_14_1014 room) (by decide)), (liftBudget (tinyNode107_14_1015 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1618 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (2,10)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(2,6))
    (children:=[(-2,4),(-2,5),(-1,4),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1346 room, tinyNode107_14_1347 room, (liftBudget (tinyNode107_14_1014 room) (by decide)), (liftBudget (tinyNode107_14_1017 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1619 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (2,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(-2,6))
    (children:=[(-1,4),(1,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1325 room, tinyNode107_14_1326 room, tinyNode107_14_1327 room, True.intro⟩

theorem tinyNode107_14_1620 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (2,10)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4681 g))

theorem tinyNode107_14_1621 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (3,8)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3042 g))

theorem tinyNode107_14_1622 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (3,8)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3034 g))

theorem tinyNode107_14_1623 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (3,8)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-10,6,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_1648 g))

theorem tinyNode107_14_1624 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (3,8)) (tr a (1,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=false) (c:=⟨-9,6,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_3179 g))

theorem tinyNode107_14_1625 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,10)) (tr a (1,1)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=14) (u:=(-2,10)) (t:=(-3,5))
    (children:=[(-2,3),(0,3),(0,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1021 room) (by decide)), tinyNode107_14_1359 room, tinyNode107_14_1360 room, True.intro⟩

theorem tinyNode107_14_1626 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,10)) (tr a (1,1)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-2,10)) (t:=(-3,5))
    (children:=[(-1,4),(0,3),(1,3),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1358 room, tinyNode107_14_1359 room, tinyNode107_14_1361 room, tinyNode107_14_1362 room, True.intro⟩

theorem tinyNode107_14_1627 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,10)) (tr a (1,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=false) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5133 g))

theorem tinyNode107_14_1628 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,10)) (tr a (1,6)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5134 g))

theorem tinyNode107_14_1629 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,10)) (tr a (1,7)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=false) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3151 g))

theorem tinyNode107_14_1630 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,10)) (tr a (1,7)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=false) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3152 g))

theorem tinyNode107_14_1631 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,10)) (tr a (1,7)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3156 g))

theorem tinyNode107_14_1632 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,10)) (tr a (1,9)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-2,10)) (t:=(-3,5))
    (children:=[(-1,4),(0,3),(1,3),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1358 room, tinyNode107_14_1359 room, tinyNode107_14_1361 room, tinyNode107_14_1362 room, True.intro⟩

theorem tinyNode107_14_1633 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,10)) (tr a (1,10)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=14) (u:=(-2,10)) (t:=(1,5))
    (children:=[(-2,3),(-2,4),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1363 room, tinyNode107_14_1364 room, (liftBudget (tinyNode107_14_1027 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1634 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,10)) (tr a (1,10)) (tr a (0,4)) := by
  apply checkedMove91 (k:=14) (u:=(-2,10)) (t:=(1,6))
    (children:=[(-1,3),(-1,5),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1365 room, tinyNode107_14_1366 room, tinyNode107_14_1367 room, True.intro⟩

theorem tinyNode107_14_1635 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,10)) (tr a (2,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3086 g))

theorem tinyNode107_14_1636 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,10)) (tr a (2,7)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3087 g))

theorem tinyNode107_14_1637 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,10)) (tr a (2,7)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=false) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3110 g))

theorem tinyNode107_14_1638 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,10)) (tr a (2,8)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=1) (m:=false) (c:=⟨-11,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5198 g))

theorem tinyNode107_14_1639 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,11)) (tr a (1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(1,6))
    (children:=[(-1,2),(-1,3),(0,2),(0,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1090 room) (by decide)), tinyNode107_14_1424 room, (liftBudget (tinyNode107_14_1091 room) (by decide)), tinyNode107_14_1426 room, True.intro⟩

theorem tinyNode107_14_1640 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,11)) (tr a (1,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=14) (u:=(-2,11)) (t:=(1,4))
    (children:=[(-1,1),(-1,3),(0,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1377 room, tinyNode107_14_1378 room, tinyNode107_14_1379 room, True.intro⟩

theorem tinyNode107_14_1641 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,9)) (tr a (-3,5)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-8,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_2969 g))

theorem tinyNode107_14_1642 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,9)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(3,6))
    (children:=[(-1,4),(-1,5),(0,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1398 room, tinyNode107_14_1399 room, (liftBudget (tinyNode107_14_1059 room) (by decide)), (liftBudget (tinyNode107_14_1060 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1643 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,9)) (tr a (1,9)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-8,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_4837 g))

theorem tinyNode107_14_1644 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,9)) (tr a (1,10)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2959 g))

theorem tinyNode107_14_1645 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,9)) (tr a (1,10)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-9,9,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2972 g))

theorem tinyNode107_14_1646 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,9)) (tr a (2,8)) (tr a (0,7)) := by
  apply checkedMove91 (k:=14) (u:=(-2,8)) (t:=(2,8))
    (children:=[(-1,6),(1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1322 room, (liftBudget (tinyNode107_14_996 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1647 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,9)) (tr a (2,10)) (tr a (-2,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(2,6))
    (children:=[(-3,4),(-3,5),(-2,4),(-1,4),(-1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1386 room, tinyNode107_14_1387 room, tinyNode107_14_1388 room, (liftBudget (tinyNode107_14_1053 room) (by decide)), (liftBudget (tinyNode107_14_1054 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1648 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,9)) (tr a (2,10)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(2,6))
    (children:=[(-2,4),(-2,5),(-1,4),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1388 room, tinyNode107_14_1389 room, (liftBudget (tinyNode107_14_1053 room) (by decide)), (liftBudget (tinyNode107_14_1055 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1649 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,9)) (tr a (2,10)) (tr a (0,6)) := by
  apply checkedMove91 (k:=14) (u:=(-1,9)) (t:=(2,7))
    (children:=[(-1,5),(-1,6),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1390 room, tinyNode107_14_1391 room, tinyNode107_14_1394 room, True.intro⟩

theorem tinyNode107_14_1650 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,9)) (tr a (2,10)) (tr a (0,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=0) (m:=false) (c:=⟨-10,6,11⟩)
      room (by decide) (by decide) (fun _ g => seat92_858 g))

theorem tinyNode107_14_1651 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-5,8)) (tr a (-3,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(-5,5))
    (children:=[(-4,3),(-2,3),(-2,4)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_1061 room) (by decide)), tinyNode107_14_1401 room, tinyNode107_14_1402 room, True.intro⟩

theorem tinyNode107_14_1652 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-5,8)) (tr a (-2,4)) := by
  apply checkedMove91 (k:=14) (u:=(-1,10)) (t:=(-5,5))
    (children:=[(-3,4),(-2,3),(-1,3),(-1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1400 room, tinyNode107_14_1401 room, tinyNode107_14_1403 room, tinyNode107_14_1404 room, True.intro⟩

theorem tinyNode107_14_1653 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-4,7)) (tr a (-3,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-3) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3156 g))

theorem tinyNode107_14_1654 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-4,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_3151 g))

theorem tinyNode107_14_1655 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-1,10)) (tr a (-4,7)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=true) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3152 g))

#print axioms tinyNode107_14_1655
end OMA.S_oeis_a225551.SolUpper107

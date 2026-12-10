import U107TinyData14_05
import U107TinyData14_08
import U107TinyData14_10
import U107TinyData14_13
import U107TinyData14_16
import U107TinyData14_17
import U107TinyData14_18
import U107TinyData14_19
import U107TinyData14_23
import U107TinyData14_24
import U107TinyData14_25
import U107TinyData14_26
import U107TinyData14_27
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

theorem tinyNode107_14_1472 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (-2,5)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-7,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5131 g))

theorem tinyNode107_14_1473 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (-2,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5069 g))

theorem tinyNode107_14_1474 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (-2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(-2,4))
    (children:=[(-1,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1164 room, tinyNode107_14_1166 room, tinyNode107_14_1167 room, True.intro⟩

theorem tinyNode107_14_1475 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (-2,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5997 g))

theorem tinyNode107_14_1476 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (-2,6)) (tr a (2,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(0,4))
    (children:=[(1,2),(3,2),(3,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1169 room, tinyNode107_14_1170 room, tinyNode107_14_1171 room, True.intro⟩

theorem tinyNode107_14_1477 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (1,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5062 g))

theorem tinyNode107_14_1478 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (1,5)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5063 g))

theorem tinyNode107_14_1479 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (1,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-7,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5998 g))

theorem tinyNode107_14_1480 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (1,9)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(1,9))
    (children:=[(-1,1),(-1,2),(-1,3),(0,1),(0,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_812 room) (by decide)), (liftBudget (tinyNode107_14_813 room) (by decide)), tinyNode107_14_1136 room, (liftBudget (tinyNode107_14_814 room) (by decide)), tinyNode107_14_1137 room, True.intro⟩

theorem tinyNode107_14_1481 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (2,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5997 g))

theorem tinyNode107_14_1482 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (2,6)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5069 g))

theorem tinyNode107_14_1483 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (2,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(-3,4))
    (children:=[(-1,3),(0,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1158 room, tinyNode107_14_1159 room, tinyNode107_14_1162 room, tinyNode107_14_1163 room, True.intro⟩

theorem tinyNode107_14_1484 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (3,4)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(-3,4))
    (children:=[(-2,1),(-1,1),(-1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_830 room) (by decide)), (liftBudget (tinyNode107_14_831 room) (by decide)), tinyNode107_14_1158 room, True.intro⟩

theorem tinyNode107_14_1485 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (3,4)) (tr a (-2,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(-4,4))
    (children:=[(-3,2),(-1,2),(-1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1154 room, tinyNode107_14_1155 room, tinyNode107_14_1156 room, True.intro⟩

theorem tinyNode107_14_1486 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (3,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5087 g))

theorem tinyNode107_14_1487 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (3,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5098 g))

theorem tinyNode107_14_1488 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (3,6)) (tr a (2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=2) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5135 g))

theorem tinyNode107_14_1489 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,10)) (tr a (3,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(-2,4))
    (children:=[(-1,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1164 room, tinyNode107_14_1166 room, tinyNode107_14_1167 room, True.intro⟩

theorem tinyNode107_14_1490 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (-4,4)) (tr a (-1,2)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-12,8,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5386 g))

theorem tinyNode107_14_1491 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (-4,4)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5396 g))

theorem tinyNode107_14_1492 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (-3,4)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(-3,4))
    (children:=[(-2,2),(0,2),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1068 room, tinyNode107_14_1069 room, tinyNode107_14_1070 room, True.intro⟩

theorem tinyNode107_14_1493 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(-3,4))
    (children:=[(-1,1),(-1,3),(0,3),(1,1),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_831 room) (by decide)), tinyNode107_14_1158 room, tinyNode107_14_1160 room, tinyNode107_14_1161 room, tinyNode107_14_1162 room, tinyNode107_14_1163 room, True.intro⟩

theorem tinyNode107_14_1494 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (-1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=13) (u:=(1,10)) (t:=(-1,4))
    (children:=[(0,0),(0,2),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_605 room) (by decide)), tinyNode107_14_1229 room, (liftBudget (tinyNode107_14_375 room) (by decide)), (liftBudget (tinyNode107_14_899 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1495 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (-1,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(1,10)) (t:=(-1,4))
    (children:=[(0,0),(0,1),(0,2),(1,0),(2,0),(2,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_605 room) (by decide)), (liftBudget (tinyNode107_14_898 room) (by decide)), tinyNode107_14_1229 room, (liftBudget (tinyNode107_14_375 room) (by decide)), (liftBudget (tinyNode107_14_606 room) (by decide)), tinyNode107_14_1230 room, True.intro⟩

theorem tinyNode107_14_1496 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (-1,4)) (tr a (1,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(-1,4))
    (children:=[(0,2),(2,2),(2,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1077 room, tinyNode107_14_1079 room, tinyNode107_14_1080 room, True.intro⟩

theorem tinyNode107_14_1497 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (1,4)) (tr a (-1,1)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(1,4))
    (children:=[(-2,0),(-2,2),(-1,0),(0,0),(0,1),(0,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_477 room) (by decide)), tinyNode107_14_1083 room, (liftBudget (tinyNode107_14_268 room) (by decide)), (liftBudget (tinyNode107_14_478 room) (by decide)), (liftBudget (tinyNode107_14_741 room) (by decide)), tinyNode107_14_1086 room, True.intro⟩

theorem tinyNode107_14_1498 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (1,4)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(1,4))
    (children:=[(-2,2),(-2,3),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1083 room, tinyNode107_14_1084 room, tinyNode107_14_1086 room, True.intro⟩

theorem tinyNode107_14_1499 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (1,4)) (tr a (0,1)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(1,4))
    (children:=[(-1,0),(-1,1),(0,0),(0,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_268 room) (by decide)), (liftBudget (tinyNode107_14_740 room) (by decide)), (liftBudget (tinyNode107_14_478 room) (by decide)), tinyNode107_14_1086 room, True.intro⟩

theorem tinyNode107_14_1500 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (1,10)) (tr a (0,0)) := by
  apply checkedMove91 (k:=13) (u:=(0,11)) (t:=(1,3))
    (children:=[(-1,0),(0,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_858 room) (by decide)), tinyNode107_14_1190 room, True.intro⟩

theorem tinyNode107_14_1501 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (1,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=13) (u:=(0,11)) (t:=(1,3))
    (children:=[(-1,0),(-1,2),(0,0)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_858 room) (by decide)), tinyNode107_14_1188 room, tinyNode107_14_1189 room, True.intro⟩

theorem tinyNode107_14_1502 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (2,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(2,4))
    (children:=[(-1,2),(-1,3),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1097 room, tinyNode107_14_1098 room, tinyNode107_14_1100 room, True.intro⟩

theorem tinyNode107_14_1503 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (2,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(2,4))
    (children:=[(0,0),(0,1),(1,0),(1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_272 room) (by decide)), (liftBudget (tinyNode107_14_750 room) (by decide)), (liftBudget (tinyNode107_14_751 room) (by decide)), tinyNode107_14_1100 room, True.intro⟩

theorem tinyNode107_14_1504 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (2,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(0,11)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1191 room, tinyNode107_14_1192 room, tinyNode107_14_1193 room, True.intro⟩

theorem tinyNode107_14_1505 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(3,4))
    (children:=[(-1,2),(-1,3),(0,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1180 room, tinyNode107_14_1181 room, tinyNode107_14_1182 room, tinyNode107_14_1184 room, True.intro⟩

theorem tinyNode107_14_1506 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (3,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(1,10)) (t:=(3,4))
    (children:=[(0,0),(0,2),(1,0),(2,0),(2,1),(2,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_611 room) (by decide)), tinyNode107_14_1250 room, (liftBudget (tinyNode107_14_380 room) (by decide)), (liftBudget (tinyNode107_14_612 room) (by decide)), (liftBudget (tinyNode107_14_916 room) (by decide)), tinyNode107_14_1252 room, True.intro⟩

theorem tinyNode107_14_1507 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (3,4)) (tr a (1,3)) := by
  apply checkedMove91 (k:=13) (u:=(-1,10)) (t:=(3,4))
    (children:=[(0,2),(0,3),(2,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1105 room, tinyNode107_14_1106 room, tinyNode107_14_1107 room, True.intro⟩

theorem tinyNode107_14_1508 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (0,11)) (tr a (3,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=13) (u:=(0,11)) (t:=(3,2))
    (children:=[(-1,0),(-1,1),(0,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1196 room, tinyNode107_14_1197 room, (liftBudget (tinyNode107_14_861 room) (by decide)), (liftBudget (tinyNode107_14_862 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1509 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,8)) (tr a (2,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(1,8)) (t:=(-1,4))
    (children:=[(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1203 room, True.intro⟩

theorem tinyNode107_14_1510 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,8)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(1,8)) (t:=(2,6))
    (children:=[(-1,4),(-1,5),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1204 room, tinyNode107_14_1205 room, (liftBudget (tinyNode107_14_869 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1511 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,8)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(1,8)) (t:=(-4,7))
    (children:=[(-1,5),(-1,6),(0,5),(1,5),(1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1198 room, tinyNode107_14_1199 room, tinyNode107_14_1200 room, tinyNode107_14_1201 room, tinyNode107_14_1202 room, True.intro⟩

theorem tinyNode107_14_1512 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,9)) (tr a (-4,8)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3033 g))

theorem tinyNode107_14_1513 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,9)) (tr a (2,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4823 g))

theorem tinyNode107_14_1514 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,9)) (tr a (2,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4824 g))

theorem tinyNode107_14_1515 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,9)) (tr a (2,8)) (tr a (0,4)) := by
  apply checkedMove91 (k:=13) (u:=(1,9)) (t:=(2,5))
    (children:=[(-1,3),(-1,4),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1207 room, tinyNode107_14_1208 room, (liftBudget (tinyNode107_14_883 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1516 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,9)) (tr a (3,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=true) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4793 g))

theorem tinyNode107_14_1517 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,9)) (tr a (3,6)) (tr a (0,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4794 g))

#print axioms tinyNode107_14_1517
end OMA.S_oeis_a225551.SolUpper107

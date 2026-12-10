import U107TinyData14_08
import U107TinyData14_13
import U107TinyData14_20
import U107TinyData14_21
import U107TinyData14_22
import U107TinyData14_26
import U107TinyData14_27
import U107TinyData14_28
import U107TinyData14_29
import U91Base
import U92Plan08
import U93Rows1400
import U93Rows1401
import U93Rows1402
import U93Rows1500
import U93Rows1501
import U96Foot1400

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper92 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1564 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,9)) (tr a (-2,7)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=true) (c:=⟨-10,5,9⟩)
      room (by decide) (by decide) (fun _ g => seat96_1826 g))

theorem tinyNode107_14_1565 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,9)) (tr a (0,10)) (tr a (1,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=true) (c:=⟨-8,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2967 g))

theorem tinyNode107_14_1566 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,9)) (tr a (0,10)) (tr a (3,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=3) (m:=false) (c:=⟨-8,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2958 g))

theorem tinyNode107_14_1567 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,9)) (tr a (2,6)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4741 g))

theorem tinyNode107_14_1568 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,9)) (tr a (2,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4742 g))

theorem tinyNode107_14_1569 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,9)) (tr a (2,6)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=true) (c:=⟨-8,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_4704 g))

theorem tinyNode107_14_1570 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,9)) (tr a (2,8)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=true) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2825 g))

theorem tinyNode107_14_1571 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,9)) (tr a (3,5)) (tr a (-1,4)) := by
  apply checkedMove91 (k:=13) (u:=(1,9)) (t:=(3,5))
    (children:=[(-2,3),(-2,4),(-1,3),(0,3),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1211 room, tinyNode107_14_1212 room, tinyNode107_14_1213 room, tinyNode107_14_1214 room, tinyNode107_14_1215 room, True.intro⟩

theorem tinyNode107_14_1572 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (-3,4)) (tr a (2,2)) := by
  apply checkedMove91 (k:=13) (u:=(2,10)) (t:=(0,4))
    (children:=[(1,1),(1,2),(2,1),(2,3),(3,2),(3,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_966 room) (by decide)), tinyNode107_14_1292 room, (liftBudget (tinyNode107_14_967 room) (by decide)), tinyNode107_14_1293 room, tinyNode107_14_1294 room, tinyNode107_14_1295 room, True.intro⟩

theorem tinyNode107_14_1573 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (-3,4)) (tr a (2,3)) := by
  apply checkedMove91 (k:=13) (u:=(2,10)) (t:=(-1,4))
    (children:=[(1,3),(2,2),(3,2),(3,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1285 room, tinyNode107_14_1286 room, tinyNode107_14_1287 room, tinyNode107_14_1288 room, True.intro⟩

theorem tinyNode107_14_1574 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (-3,6)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-13,6,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5485 g))

theorem tinyNode107_14_1575 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (-3,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-12,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5171 g))

theorem tinyNode107_14_1576 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (-3,6)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-13,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5479 g))

theorem tinyNode107_14_1577 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (-3,6)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5477 g))

theorem tinyNode107_14_1578 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (-2,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5423 g))

theorem tinyNode107_14_1579 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (-2,5)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=true) (c:=⟨-11,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5156 g))

theorem tinyNode107_14_1580 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (-2,5)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5157 g))

theorem tinyNode107_14_1581 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (-2,5)) (tr a (2,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=2) (m:=true) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5412 g))

theorem tinyNode107_14_1582 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (-2,5)) (tr a (2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=2) (m:=true) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5422 g))

theorem tinyNode107_14_1583 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (-1,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(2,10)) (t:=(-3,4))
    (children:=[(-1,3),(0,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1274 room, tinyNode107_14_1275 room, tinyNode107_14_1277 room, tinyNode107_14_1278 room, True.intro⟩

theorem tinyNode107_14_1584 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (-1,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5135 g))

theorem tinyNode107_14_1585 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (3,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6018 g))

theorem tinyNode107_14_1586 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (3,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6023 g))

theorem tinyNode107_14_1587 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (3,5)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=true) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5062 g))

theorem tinyNode107_14_1588 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (3,5)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=true) (c:=⟨-7,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5998 g))

theorem tinyNode107_14_1589 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,10)) (tr a (3,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(2,10)) (t:=(-2,4))
    (children:=[(-1,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1279 room, tinyNode107_14_1280 room, tinyNode107_14_1281 room, True.intro⟩

theorem tinyNode107_14_1590 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,11)) (tr a (-3,4)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(1,10)) (t:=(-3,4))
    (children:=[(-2,2),(0,2),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1222 room, tinyNode107_14_1223 room, tinyNode107_14_1224 room, True.intro⟩

theorem tinyNode107_14_1591 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,11)) (tr a (-3,4)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(2,10)) (t:=(-3,4))
    (children:=[(-1,1),(-1,3),(0,3),(1,1),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_950 room) (by decide)), tinyNode107_14_1274 room, tinyNode107_14_1276 room, (liftBudget (tinyNode107_14_951 room) (by decide)), tinyNode107_14_1277 room, tinyNode107_14_1278 room, True.intro⟩

theorem tinyNode107_14_1592 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,11)) (tr a (-1,6)) (tr a (0,1)) := by
  apply checkedMove91 (k:=13) (u:=(2,10)) (t:=(-1,6))
    (children:=[(0,0),(0,2),(1,0),(1,1),(1,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_961 room) (by decide)), tinyNode107_14_1289 room, (liftBudget (tinyNode107_14_401 room) (by decide)), (liftBudget (tinyNode107_14_962 room) (by decide)), tinyNode107_14_1290 room, True.intro⟩

theorem tinyNode107_14_1593 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,11)) (tr a (-1,6)) (tr a (1,2)) := by
  apply checkedMove91 (k:=13) (u:=(2,11)) (t:=(-1,3))
    (children:=[(0,1),(2,1),(2,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1306 room, tinyNode107_14_1307 room, tinyNode107_14_1308 room, True.intro⟩

theorem tinyNode107_14_1594 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,11)) (tr a (0,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(2,10)) (t:=(0,4))
    (children:=[(1,0),(1,2),(2,0),(2,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_641 room) (by decide)), tinyNode107_14_1292 room, (liftBudget (tinyNode107_14_404 room) (by decide)), (liftBudget (tinyNode107_14_967 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1595 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,11)) (tr a (0,4)) (tr a (2,1)) := by
  apply checkedMove91 (k:=13) (u:=(2,10)) (t:=(0,4))
    (children:=[(1,0),(1,1),(1,2),(2,0),(3,0),(3,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_641 room) (by decide)), (liftBudget (tinyNode107_14_966 room) (by decide)), tinyNode107_14_1292 room, (liftBudget (tinyNode107_14_404 room) (by decide)), (liftBudget (tinyNode107_14_642 room) (by decide)), tinyNode107_14_1294 room, True.intro⟩

theorem tinyNode107_14_1596 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,11)) (tr a (0,4)) (tr a (2,3)) := by
  apply checkedMove91 (k:=13) (u:=(1,10)) (t:=(0,4))
    (children:=[(1,2),(3,2),(3,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1234 room, tinyNode107_14_1235 room, tinyNode107_14_1236 room, True.intro⟩

theorem tinyNode107_14_1597 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,11)) (tr a (3,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=13) (u:=(2,11)) (t:=(3,2))
    (children:=[(-1,0),(-1,1),(0,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1310 room, tinyNode107_14_1311 room, tinyNode107_14_1312 room, (liftBudget (tinyNode107_14_976 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1598 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-3,9)) (tr a (1,10)) (tr a (-1,5)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(-3,6))
    (children:=[(-2,4),(0,4),(0,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1313 room, tinyNode107_14_1314 room, tinyNode107_14_1315 room, True.intro⟩

theorem tinyNode107_14_1599 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-3,9)) (tr a (1,10)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-11,8,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_4681 g))

theorem tinyNode107_14_1600 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-3,9)) (tr a (1,10)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-3,9)) (t:=(1,7))
    (children:=[(-1,4),(-1,6),(0,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1316 room, tinyNode107_14_1317 room, (liftBudget (tinyNode107_14_986 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1601 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-3,10)) (tr a (1,6)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=false) (c:=⟨-11,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5100 g))

theorem tinyNode107_14_1602 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-3,10)) (tr a (1,6)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=false) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5101 g))

theorem tinyNode107_14_1603 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (-4,10)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=true) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2959 g))

theorem tinyNode107_14_1604 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (0,10)) (tr a (-2,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=false) (c:=⟨-10,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_2959 g))

theorem tinyNode107_14_1605 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (0,10)) (tr a (-2,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-2) (m:=false) (c:=⟨-9,9,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2972 g))

theorem tinyNode107_14_1606 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (1,8)) (tr a (0,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(3,6))
    (children:=[(-1,4),(-1,5),(0,4),(1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1354 room, tinyNode107_14_1355 room, (liftBudget (tinyNode107_14_1019 room) (by decide)), (liftBudget (tinyNode107_14_1020 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1607 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (1,9)) (tr a (-1,6)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-8,8,9⟩)
      room (by decide) (by decide) (fun _ g => seat93_1558 g))

theorem tinyNode107_14_1608 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (1,10)) (tr a (-2,5)) := by
  apply checkedMove91 (k:=14) (u:=(-2,9)) (t:=(1,6))
    (children:=[(-3,4),(-3,5),(-2,4),(-1,5)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1330 room, tinyNode107_14_1331 room, (liftBudget (tinyNode107_14_1001 room) (by decide)), (liftBudget (tinyNode107_14_1004 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1609 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 15 (tr a (-2,9)) (tr a (1,10)) (tr a (-1,7)) := by
  simpa [place91] using
    (link91 (k:=15) (d:=-1) (m:=false) (c:=⟨-10,6,11⟩)
      room (by decide) (by decide) (fun _ g => seat92_858 g))

#print axioms tinyNode107_14_1609
end OMA.S_oeis_a225551.SolUpper107

import U107TinyData14_08
import U107TinyData14_13
import U107TinyData14_17
import U107TinyData14_20
import U107TinyData14_21
import U107TinyData14_24
import U107TinyData14_25
import U107TinyData14_26
import U107TinyData14_27
import U107TinyData14_28
import U91Base
import U93Rows1400
import U93Rows1401
import U93Rows1402
import U96Foot1400

namespace OMA.S_oeis_a225551.SolUpper107
open KnightRun Shared SolUpper91 SolUpper93 SolUpper96
open EdgeBridge (tr)
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem tinyNode107_14_1518 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,9)) (tr a (3,10)) (tr a (0,6)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=true) (c:=⟨-8,8,10⟩)
      room (by decide) (by decide) (fun _ g => seat93_2958 g))

theorem tinyNode107_14_1519 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (-4,6)) (tr a (-3,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-3) (m:=true) (c:=⟨-13,6,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5485 g))

theorem tinyNode107_14_1520 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (-4,6)) (tr a (-3,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-3) (m:=true) (c:=⟨-12,6,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5171 g))

theorem tinyNode107_14_1521 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (-4,6)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-13,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5479 g))

theorem tinyNode107_14_1522 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (-4,6)) (tr a (-2,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5477 g))

theorem tinyNode107_14_1523 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (-2,5)) (tr a (1,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=true) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5087 g))

theorem tinyNode107_14_1524 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (-2,5)) (tr a (1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5098 g))

theorem tinyNode107_14_1525 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (-2,6)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(1,10)) (t:=(-4,4))
    (children:=[(-2,3),(-1,2),(0,2),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1218 room, tinyNode107_14_1219 room, tinyNode107_14_1220 room, tinyNode107_14_1221 room, True.intro⟩

theorem tinyNode107_14_1526 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (-2,6)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(1,10)) (t:=(-2,4))
    (children:=[(-1,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1225 room, tinyNode107_14_1226 room, tinyNode107_14_1227 room, True.intro⟩

theorem tinyNode107_14_1527 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (-1,6)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=true) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5069 g))

theorem tinyNode107_14_1528 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (-1,6)) (tr a (1,3)) := by
  apply checkedMove91 (k:=13) (u:=(1,10)) (t:=(-1,4))
    (children:=[(0,2),(2,2),(2,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1229 room, tinyNode107_14_1230 room, tinyNode107_14_1231 room, True.intro⟩

theorem tinyNode107_14_1529 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (2,5)) (tr a (-2,2)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(2,5))
    (children:=[(-3,1),(-3,2),(-3,3),(-2,3),(-1,1),(-1,3)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_815 room) (by decide)), tinyNode107_14_1138 room, tinyNode107_14_1139 room, tinyNode107_14_1140 room, (liftBudget (tinyNode107_14_816 room) (by decide)), tinyNode107_14_1141 room, True.intro⟩

theorem tinyNode107_14_1530 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (2,5)) (tr a (-2,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6018 g))

theorem tinyNode107_14_1531 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (2,5)) (tr a (-2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-9,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_6023 g))

theorem tinyNode107_14_1532 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (2,5)) (tr a (-1,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-10,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5062 g))

theorem tinyNode107_14_1533 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (2,5)) (tr a (-1,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-7,9,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5063 g))

theorem tinyNode107_14_1534 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (2,5)) (tr a (0,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=true) (c:=⟨-7,10,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5998 g))

theorem tinyNode107_14_1535 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (2,6)) (tr a (1,4)) := by
  apply checkedMove91 (k:=13) (u:=(0,9)) (t:=(2,6))
    (children:=[(0,3),(0,5),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1142 room, tinyNode107_14_1143 room, tinyNode107_14_1144 room, True.intro⟩

theorem tinyNode107_14_1536 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (2,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(1,10)) (t:=(2,4))
    (children:=[(-1,2),(-1,3),(1,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1243 room, tinyNode107_14_1244 room, tinyNode107_14_1245 room, True.intro⟩

theorem tinyNode107_14_1537 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (3,6)) (tr a (-2,3)) := by
  apply checkedMove91 (k:=13) (u:=(1,10)) (t:=(1,4))
    (children:=[(-3,2),(-3,3),(-2,2),(-1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1237 room, tinyNode107_14_1238 room, tinyNode107_14_1239 room, tinyNode107_14_1241 room, True.intro⟩

theorem tinyNode107_14_1538 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (3,6)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(1,10)) (t:=(1,4))
    (children:=[(-2,2),(-2,3),(0,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1239 room, tinyNode107_14_1240 room, tinyNode107_14_1242 room, True.intro⟩

theorem tinyNode107_14_1539 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (3,6)) (tr a (1,3)) := by
  apply checkedMove91 (k:=13) (u:=(1,10)) (t:=(3,4))
    (children:=[(0,2),(0,3),(2,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1250 room, tinyNode107_14_1251 room, tinyNode107_14_1252 room, True.intro⟩

theorem tinyNode107_14_1540 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (3,6)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=false) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5997 g))

theorem tinyNode107_14_1541 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (3,6)) (tr a (2,4)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=2) (m:=false) (c:=⟨-10,7,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5069 g))

theorem tinyNode107_14_1542 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,10)) (tr a (3,9)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(1,10)) (t:=(-2,4))
    (children:=[(-1,2),(1,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1225 room, tinyNode107_14_1226 room, tinyNode107_14_1227 room, True.intro⟩

theorem tinyNode107_14_1543 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (-3,4)) (tr a (-2,2)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-2) (m:=true) (c:=⟨-13,6,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5410 g))

theorem tinyNode107_14_1544 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (-3,4)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(-3,4))
    (children:=[(-2,2),(0,2),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1157 room, tinyNode107_14_1159 room, tinyNode107_14_1160 room, True.intro⟩

theorem tinyNode107_14_1545 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (-3,4)) (tr a (0,2)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=true) (c:=⟨-12,8,15⟩)
      room (by decide) (by decide) (fun _ g => seat93_5386 g))

theorem tinyNode107_14_1546 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (-3,4)) (tr a (0,3)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=0) (m:=true) (c:=⟨-10,8,13⟩)
      room (by decide) (by decide) (fun _ g => seat93_5396 g))

theorem tinyNode107_14_1547 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (0,4)) (tr a (1,1)) := by
  apply checkedMove91 (k:=13) (u:=(2,10)) (t:=(0,4))
    (children:=[(1,0),(1,2),(2,0),(2,1)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_641 room) (by decide)), tinyNode107_14_1292 room, (liftBudget (tinyNode107_14_404 room) (by decide)), (liftBudget (tinyNode107_14_967 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1548 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (0,4)) (tr a (2,1)) := by
  apply checkedMove91 (k:=13) (u:=(2,10)) (t:=(0,4))
    (children:=[(1,0),(1,1),(1,2),(2,0),(3,0),(3,2)]) room (by decide) (by decide)
  exact ⟨(liftBudget (tinyNode107_14_641 room) (by decide)), (liftBudget (tinyNode107_14_966 room) (by decide)), tinyNode107_14_1292 room, (liftBudget (tinyNode107_14_404 room) (by decide)), (liftBudget (tinyNode107_14_642 room) (by decide)), tinyNode107_14_1294 room, True.intro⟩

theorem tinyNode107_14_1549 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (0,4)) (tr a (2,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(0,4))
    (children:=[(1,2),(3,2),(3,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1169 room, tinyNode107_14_1170 room, tinyNode107_14_1171 room, True.intro⟩

theorem tinyNode107_14_1550 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (2,4)) (tr a (-1,2)) := by
  apply checkedMove91 (k:=13) (u:=(2,10)) (t:=(2,4))
    (children:=[(-2,1),(-2,2),(-2,3),(-1,3),(0,1),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1296 room, tinyNode107_14_1297 room, tinyNode107_14_1298 room, tinyNode107_14_1300 room, tinyNode107_14_1301 room, tinyNode107_14_1302 room, True.intro⟩

theorem tinyNode107_14_1551 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (2,4)) (tr a (-1,3)) := by
  apply checkedMove91 (k:=13) (u:=(2,10)) (t:=(2,4))
    (children:=[(-2,2),(-2,3),(-1,2),(0,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1297 room, tinyNode107_14_1298 room, tinyNode107_14_1299 room, tinyNode107_14_1302 room, True.intro⟩

theorem tinyNode107_14_1552 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (2,4)) (tr a (1,2)) := by
  apply checkedMove91 (k:=13) (u:=(2,10)) (t:=(2,4))
    (children:=[(0,1),(0,3),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1301 room, tinyNode107_14_1302 room, tinyNode107_14_1303 room, True.intro⟩

theorem tinyNode107_14_1553 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (2,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=13) (u:=(1,11)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(0,0),(0,2),(1,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1255 room, tinyNode107_14_1256 room, (liftBudget (tinyNode107_14_922 room) (by decide)), tinyNode107_14_1257 room, tinyNode107_14_1258 room, tinyNode107_14_1259 room, True.intro⟩

theorem tinyNode107_14_1554 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (2,10)) (tr a (0,2)) := by
  apply checkedMove91 (k:=13) (u:=(1,11)) (t:=(2,3))
    (children:=[(-1,1),(-1,2),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1255 room, tinyNode107_14_1256 room, tinyNode107_14_1259 room, True.intro⟩

theorem tinyNode107_14_1555 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (3,4)) (tr a (0,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(3,4))
    (children:=[(-1,2),(-1,3),(0,2),(1,3)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1180 room, tinyNode107_14_1181 room, tinyNode107_14_1182 room, tinyNode107_14_1184 room, True.intro⟩

theorem tinyNode107_14_1556 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (3,4)) (tr a (1,3)) := by
  apply checkedMove91 (k:=13) (u:=(0,10)) (t:=(3,4))
    (children:=[(0,2),(0,3),(2,2)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1182 room, tinyNode107_14_1183 room, tinyNode107_14_1185 room, True.intro⟩

theorem tinyNode107_14_1557 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (1,11)) (tr a (3,10)) (tr a (0,1)) := by
  apply checkedMove91 (k:=13) (u:=(1,11)) (t:=(3,2))
    (children:=[(-1,0),(-1,1),(0,0),(1,1)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1260 room, tinyNode107_14_1261 room, (liftBudget (tinyNode107_14_924 room) (by decide)), (liftBudget (tinyNode107_14_926 room) (by decide)), True.intro⟩

theorem tinyNode107_14_1558 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,8)) (tr a (3,7)) (tr a (0,5)) := by
  apply checkedMove91 (k:=13) (u:=(2,8)) (t:=(2,6))
    (children:=[(-1,4),(-1,5),(1,4)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1267 room, tinyNode107_14_1268 room, tinyNode107_14_1269 room, True.intro⟩

theorem tinyNode107_14_1559 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,8)) (tr a (3,7)) (tr a (0,6)) := by
  apply checkedMove91 (k:=13) (u:=(2,8)) (t:=(-3,7))
    (children:=[(-1,6),(0,5),(1,5),(1,6)]) room (by decide) (by decide)
  exact ⟨tinyNode107_14_1263 room, tinyNode107_14_1264 room, tinyNode107_14_1265 room, tinyNode107_14_1266 room, True.intro⟩

theorem tinyNode107_14_1560 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,9)) (tr a (-3,8)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_5544 g))

theorem tinyNode107_14_1561 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,9)) (tr a (-3,8)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=true) (c:=⟨-10,7,12⟩)
      room (by decide) (by decide) (fun _ g => seat93_3033 g))

theorem tinyNode107_14_1562 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,9)) (tr a (-2,7)) (tr a (-1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=-1) (m:=true) (c:=⟨-12,5,9⟩)
      room (by decide) (by decide) (fun _ g => seat96_1828 g))

theorem tinyNode107_14_1563 {n : ℕ} {a : ℤ} (room : Room91 n a ⟨-14,14,20⟩) :
    Win n 14 (tr a (2,9)) (tr a (-2,7)) (tr a (1,5)) := by
  simpa [place91] using
    (link91 (k:=14) (d:=1) (m:=true) (c:=⟨-10,6,9⟩)
      room (by decide) (by decide) (fun _ g => seat96_1757 g))

#print axioms tinyNode107_14_1563
end OMA.S_oeis_a225551.SolUpper107
